-- Prove2me | solution 1 for GlobalTheory.RowDivMem.rowDiv_isWH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T05:01:20.925387+00:00
-- url     : https://prove2.me/submissions/c2bee3e7-e685-42a2-aa67-1b8a1e22f8f6

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_16.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebra
import Theorems.hex_1c.hex_ca.Thm_GlobalTheory_RowDivMem_PSh_rowGen
import Theorems.hex_85.hex_38.Thm_GlobalTheory_RowDivMem_weight_wZ
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowDivMem
variable {O : Type} [CommRing O] {N : ℕ}
namespace GlobalTheory.RowDivMem
theorem _root_.solution (a b : Fin N) (hab : a ≠ b) (j : ℕ) (w : Fin N → ℕ) (f : MvPolynomial (Fin N × Fin N) O)
    (hf : IsWeightedHomogeneous (rowW N N) f w) :
    IsWeightedHomogeneous (wZ N) (rowDiv O a b j f) ((fun c => (w c : ℤ)) + (j : ℤ) • δ a b) := by
  have hf' : IsWeightedHomogeneous (wZ N) f (fun c => (w c : ℤ)) := by
    intro d hd
    funext c
    rw [weight_wZ, hf hd]
  exact PSh_rowGen a b hab _ f hf' j
end GlobalTheory.RowDivMem
