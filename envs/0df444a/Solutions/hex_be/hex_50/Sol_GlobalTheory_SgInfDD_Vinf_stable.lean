-- Prove2me | solution 1 for GlobalTheory.SgInfDD.Vinf_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:23:39.885644+00:00
-- url     : https://prove2.me/submissions/3cbd778c-5073-4b61-85fd-62d7be340f5a

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
import Theorems.hex_8a.hex_e1.Thm_GlobalTheory_SgInfDD_gg_mul
import Theorems.hex_2d.hex_fd.Thm_GlobalTheory_SgInfDD_lie_conj
import Theorems.hex_93.hex_0e.Thm_GlobalTheory_SgInfDD_dsigW_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SgInfDD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)}
namespace GlobalTheory.SgInfDD
theorem _root_.solution (hσ : IsURepOn (GG k r) σ) {w : H} (hw : IsSmoothVec (k := k) (r := r) σ w)
    {g : Mat k r} (hg : g ∈ GG k r) : Vinf σ w ≤ (Vinf σ w).comap (σ g : H →ₗ[ℂ] H) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨Ys, h, hYs, hh, rfl⟩
  show σ g (dsigW σ Ys (σ h w)) ∈ Vinf σ w
  rw [dsigW_conj hσ (Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hw hh) hg Ys hYs,
    ← ContinuousLinearMap.comp_apply, ← hσ.1.2 g hg h hh]
  refine Submodule.subset_span ⟨Ys.map fun Y => g * Y * g⁻¹, g * h, ?_, gg_mul hg hh, rfl⟩
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hY
  exact lie_conj hg (hYs X hX)
end GlobalTheory.SgInfDD
