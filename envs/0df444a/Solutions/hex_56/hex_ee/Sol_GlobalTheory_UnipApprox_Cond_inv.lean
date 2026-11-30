-- Prove2me | solution 1 for GlobalTheory.UnipApprox.Cond.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:43:49.072598+00:00
-- url     : https://prove2.me/submissions/66167f10-7d0e-43ff-8de9-d9c37519b7c4

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical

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
namespace Cond
theorem _root_.solution {st : S →+ S} {e : S} {g : Sˣ} (hi : ∀ x, st (st x) = x)
    (h : Cond st e (g : S)) : Cond st e ((g⁻¹ : Sˣ) : S) := by
  obtain ⟨a1, a2, a3⟩ := h
  have c1 : (g : S) * e = e := by rwa [sub_mul, one_mul, sub_eq_zero] at a2
  have c2 : ((g⁻¹ : Sˣ) : S) * e = e := by
    conv_lhs => rw [← c1, ← mul_assoc, Units.inv_mul, one_mul]
  have c3 : ((g : S) - 1) * (1 - st e) = e * (((g : S) - 1) * (1 - st e)) := by
    rwa [mul_assoc, sub_mul 1 e, one_mul, sub_eq_zero] at a3
  have c4 : ((g⁻¹ : Sˣ) : S) = st g := (Units.eq_inv_of_mul_eq_one_right a1).symm
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => enter [1]; rw [c4, hi]
    exact Units.mul_inv g
  · rw [sub_mul, c2, one_mul, sub_self]
  · have : (((g⁻¹ : Sˣ) : S) - 1) = -(((g⁻¹ : Sˣ) : S) * ((g : S) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [mul_assoc, this, neg_mul, mul_assoc, c3, ← mul_assoc _ e, c2, ← c3, mul_neg, ← mul_assoc, a3, neg_zero]
end Cond
end GlobalTheory.UnipApprox
