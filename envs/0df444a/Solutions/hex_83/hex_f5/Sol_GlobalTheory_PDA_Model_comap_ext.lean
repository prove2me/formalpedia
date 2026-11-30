-- Prove2me | solution 1 for GlobalTheory.PDA.Model.comap_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:14:35.367133+00:00
-- url     : https://prove2.me/submissions/b045c5f1-0591-40e1-b513-aa4c7bbaf07d

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
import Theorems.hex_44.hex_c4.Thm_GlobalTheory_PDA_Model_mem_ext_iff
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution (Q : PDPoly B) : (Q.ext J).comap (algebraMap B Q.P) = J := by
  ext a
  rw [Ideal.mem_comap, mem_ext_iff, Algebra.algebraMap_eq_smul_one, ← Q.e_zero]
  simp
end GlobalTheory.PDA.Model
