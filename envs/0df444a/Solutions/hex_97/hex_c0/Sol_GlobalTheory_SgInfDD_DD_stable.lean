-- Prove2me | solution 1 for GlobalTheory.SgInfDD.DD_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:32:05.230529+00:00
-- url     : https://prove2.me/submissions/a26dc8e0-4ff6-43b9-839e-ab26e4f14821

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
import Theorems.hex_8a.hex_e1.Thm_GlobalTheory_SgInfDD_gg_mul
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_SgInf_mem_DD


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
theorem _root_.solution (hσ : IsURepOn (GG k r) σ) (w : H) {g : Mat k r} (hg : g ∈ GG k r) :
    DD σ w ≤ (DD σ w).comap (σ g : H →ₗ[ℂ] H) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨h, hh, rfl⟩
  show σ g (σ h w) ∈ DD σ w
  rw [← ContinuousLinearMap.comp_apply, ← hσ.1.2 g hg h hh]
  exact mem_DD σ w (gg_mul hg hh)
end GlobalTheory.SgInfDD
