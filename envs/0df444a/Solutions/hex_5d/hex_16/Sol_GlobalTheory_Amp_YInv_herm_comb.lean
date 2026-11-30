-- Prove2me | solution 1 for GlobalTheory.Amp.YInv.herm_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:43:33.064891+00:00
-- url     : https://prove2.me/submissions/6c1f29cc-f4c1-4d68-b619-1409332a32b4

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv
variable {k r : ℕ}
namespace GlobalTheory.Amp.YInv
theorem _root_.solution (w u : Fin (2 * r + k + 1) → ℂ) (M : Mat k r) (c : Fin r → ℂ) (v : Fin r → Fin (2 * r + k + 1) → ℂ)
    (hu : herm (Hpk k r) w (M *ᵥ u) = 0) (hv : ∀ b, herm (Hpk k r) w (M *ᵥ v b) = 0) :
    herm (Hpk k r) w (M *ᵥ (u + ∑ b, c b • v b)) = 0 := by
  unfold Formalism.QuantumDeterminants.herm at hu hv ⊢
  rw [Matrix.mulVec_add, Matrix.mulVec_sum, star_add, add_dotProduct, hu, zero_add, star_sum, sum_dotProduct]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, hv b, smul_zero]
end GlobalTheory.Amp.YInv
