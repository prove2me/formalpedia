-- Prove2me | solution 1 for GlobalTheory.UnipApprox.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:57:06.148348+00:00
-- url     : https://prove2.me/submissions/6ecc6100-5127-4467-8fd5-1eed9fd63f0d

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ad.hex_db.Thm_GlobalTheory_TwoStepUnipotent_st_half
import Theorems.hex_bd.hex_51.Thm_GlobalTheory_TwoStepUnipotent_st_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open GlobalTheory.TwoStepUnipotent
variable {S : Type} [Ring S]
namespace GlobalTheory.UnipApprox
theorem _root_.solution {st : S →+ S} {p h : S} (hm : ∀ x y, st (x * y) = st y * st x) (hi : ∀ x, st (st x) = x)
    (hh : h + h = 1) (hc : ∀ x, h * x = x * h) (hp : p * p = p) (h0 : st p * p = 0) :
    ∃ e, e * e = e ∧ e * st e = 0 ∧ st e * e = 0 ∧ e * p = p ∧ p * e = e := by
  have hq : st p * st p = st p := by rw [← hm, hp]
  have hs : st (p * (1 - h * st p)) = (1 - h * p) * st p := by
    rw [hm, map_sub, hm, hi, st_one hm hi, st_half hm hi hh hc, hc]
  have e1 : p * (1 - h * st p) * p = p := by
    rw [mul_assoc, sub_mul, mul_assoc, h0, mul_zero, sub_zero, one_mul, hp]
  refine ⟨p * (1 - h * st p), by rw [← mul_assoc, e1], ?_, ?_, e1, by rw [← mul_assoc, hp]⟩
  · have e2 : p * (1 - h * st p) * (1 - h * p) = p * (1 - h * st p) - h * p := by
      rw [mul_sub _ 1, mul_one, ← mul_assoc, ← hc, mul_assoc h, e1]
    rw [hs, ← mul_assoc, e2, sub_mul, mul_assoc p, sub_mul, mul_assoc h, hq, one_mul, mul_sub, ← mul_assoc p h,
      ← hc p, sub_sub, ← add_mul, ← add_mul, hh, one_mul, sub_self]
  · rw [hs, mul_assoc, ← mul_assoc (st p), h0, zero_mul, mul_zero]
end GlobalTheory.UnipApprox
