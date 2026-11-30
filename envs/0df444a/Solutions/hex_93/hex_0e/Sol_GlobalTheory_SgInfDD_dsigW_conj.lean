-- Prove2me | solution 1 for GlobalTheory.SgInfDD.dsigW_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:12:35.760968+00:00
-- url     : https://prove2.me/submissions/2481c9da-5275-4deb-8861-38b8571f1451

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
import Theorems.hex_01.hex_ac.Thm_GlobalTheory_SgInfDD_dsig_conj
import Theorems.hex_57.hex_64.Thm_GlobalTheory_SgInfDD_smooth_dsigW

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
theorem _root_.solution (hσ : IsURepOn (GG k r) σ) {v : H} (hv : IsSmoothVec (k := k) (r := r) σ v)
    {g : Mat k r} (hg : g ∈ GG k r) :
    ∀ Ys : List (Mat k r), (∀ Y ∈ Ys, InLieHpk k r Y) →
      σ g (dsigW σ Ys v) = dsigW σ (Ys.map fun Y => g * Y * g⁻¹) (σ g v) := by
  intro Ys
  induction Ys with
  | nil => intro _; rfl
  | cons Y Ys ih =>
    intro h
    have h' : ∀ X ∈ Ys, InLieHpk k r X := fun X hX => h X (List.mem_cons_of_mem _ hX)
    show σ g (dsig σ Y (dsigW σ Ys v)) = dsig σ (g * Y * g⁻¹) (dsigW σ (Ys.map fun Y => g * Y * g⁻¹) (σ g v))
    rw [dsig_conj hσ (smooth_dsigW hσ hv Ys h') (h Y List.mem_cons_self) hg, ih h']
end GlobalTheory.SgInfDD
