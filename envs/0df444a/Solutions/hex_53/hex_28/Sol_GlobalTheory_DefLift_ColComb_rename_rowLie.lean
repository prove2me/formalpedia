-- Prove2me | solution 1 for GlobalTheory.DefLift.ColComb.rename_rowLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:33:23.504126+00:00
-- url     : https://prove2.me/submissions/38263686-ac34-441b-a24d-d9829b25f78e

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLieStatement
import Definitions.hex_b9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegree
import Theorems.hex_75.hex_88.Thm_GlobalTheory_DefLift_ColComb_sw_injective
import Theorems.hex_fd.hex_af.Thm_GlobalTheory_DefLift_colLie_apply
import Theorems.hex_7a.hex_c6.Thm_GlobalTheory_DefLift_rowLie_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.ColComb
variable {ι : Type} {m n : ℕ}
namespace GlobalTheory.DefLift.ColComb
theorem _root_.solution (τ : ι) (k l : Fin n) (Q : Pol ι n m) :
    MvPolynomial.rename (sw ι n m) (rowLie m τ k l Q) = colLie m τ k l (MvPolynomial.rename (sw ι n m) Q) := by
  rw [rowLie_apply, colLie_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.rename_X, ← MvPolynomial.pderiv_rename sw_injective]
  rfl
end GlobalTheory.DefLift.ColComb
