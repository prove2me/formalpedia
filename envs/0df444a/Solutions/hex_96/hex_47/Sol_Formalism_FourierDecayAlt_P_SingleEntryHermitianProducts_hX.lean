-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.hX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:48:17.095501+00:00
-- url     : https://prove2.me/submissions/a0deefbf-4e2f-4cf2-b2bc-5193feb05e93

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Theorems.hex_a8.hex_b2.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hpk_mul_single_eI
import Theorems.hex_9d.hex_cb.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hpk_mul_single_esI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
variable (j : ℕ) (hj : j + 1 ≤ r) (a : Fin j → ℂ)
namespace Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
theorem _root_.solution : Hpk k r * Xn j hj a = ∑ b : Fin j, (a b • Matrix.single (eI k r ⟨j, by omega⟩) (esI k r ⟨b, by omega⟩) (1 : ℂ) -
    conj (a b) • Matrix.single (esI k r ⟨b, by omega⟩) (eI k r ⟨j, by omega⟩) (1 : ℂ)) := by
  unfold Xn
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hpk_mul_single_esI, hpk_mul_single_eI]
end Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
