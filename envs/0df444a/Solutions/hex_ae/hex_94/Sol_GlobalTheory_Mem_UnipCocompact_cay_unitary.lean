-- Prove2me | solution 1 for GlobalTheory.Mem.UnipCocompact.cay_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:52:49.631938+00:00
-- url     : https://prove2.me/submissions/9725d358-58c0-4c1b-bbf1-b0aa1aa6fdc5

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bd.hex_51.Thm_GlobalTheory_TwoStepUnipotent_st_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.UnipCocompact
variable {S : Type} [Ring S] {st : S →+ S}
namespace GlobalTheory.Mem.UnipCocompact
theorem _root_.solution (hm : ∀ x y, st (x * y) = st y * st x) (hi : ∀ x, st (st x) = x) {M : ℕ} {y : S}
    (h0 : y ^ M = 0) (hy : st y = -y) : st (cay M y) * cay M y = 1 ∧ cay M y * st (cay M y) = 1 := by
  have h1 : st 1 = 1 := GlobalTheory.TwoStepUnipotent.st_one hm hi
  unfold cay
  generalize hG : ∑ j ∈ Finset.range M, y ^ j = G
  have a1 : (1 - y) * G = 1 := by rw [← hG, mul_neg_geom_sum, h0, sub_zero]
  have a2 : G * (1 - y) = 1 := by rw [← hG, geom_sum_mul_neg, h0, sub_zero]
  have b1 : st G * (1 + y) = 1 := by
    have := congrArg st a1
    rwa [hm, map_sub, h1, hy, sub_neg_eq_add] at this
  have b2 : (1 + y) * st G = 1 := by
    have := congrArg st a2
    rwa [hm, map_sub, h1, hy, sub_neg_eq_add] at this
  have c1 : st ((1 + y) * G) * ((1 + y) * G) = 1 := by
    rw [hm, map_add, h1, hy]
    calc st G * (1 + -y) * ((1 + y) * G) = (st G * (1 + y)) * ((1 - y) * G) := by noncomm_ring
      _ = 1 := by rw [a1, b1, one_mul]
  have c2 : ((1 + y) * G) * ((1 - y) * st G) = 1 := by
    rw [mul_assoc, ← mul_assoc G, a2, one_mul, b2]
  refine ⟨c1, ?_⟩
  rw [left_inv_eq_right_inv c1 c2, c2]
end GlobalTheory.Mem.UnipCocompact
