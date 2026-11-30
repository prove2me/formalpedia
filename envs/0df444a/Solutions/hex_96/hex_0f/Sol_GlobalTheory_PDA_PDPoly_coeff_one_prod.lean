-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.coeff_one_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:40:09.374191+00:00
-- url     : https://prove2.me/submissions/2227d41f-8d61-4670-98ab-181d712d9fdf

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_59.hex_4b.Thm_GlobalTheory_PDA_PDPoly_coeff_expTerm
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_PDA_PDPoly_expTerm_zero
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_PDA_PDPoly_expTerm_add
import Theorems.hex_66.hex_61.Thm_GlobalTheory_PDA_PDPoly_isExpSer_prod
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) (c : ℕ →₀ B) :
    coeff 1 (c.prod Q.expTerm) = c.sum fun k b ↦ if k = 0 then 0 else b • Q.e k := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' Q.expTerm_zero Q.expTerm_add, Finsupp.sum_add_index' (by simp)
      (fun k a b ↦ by split_ifs <;> simp [add_smul]), ← hf, ← hg, coeff_mul,
      Finset.Nat.sum_antidiagonal_succ]
    simp [(Q.isExpSer_prod f).1, (Q.isExpSer_prod g).1, add_comm]
  | single k b =>
    rw [Finsupp.prod_single_index (Q.expTerm_zero k), Finsupp.sum_single_index (by simp)]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [PDPoly.expTerm]
    · rw [Q.coeff_expTerm hk]; simp [hk, Algebra.smul_def, Nat.uniformBell_one_left]
end PDPoly
end GlobalTheory.PDA
