-- Prove2me | solution 1 for GlobalTheory.UnipApprox.Cond.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:43:32.303362+00:00
-- url     : https://prove2.me/submissions/ffa4f8ed-79bb-47b4-91d4-6c2bca1cb16a

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
theorem _root_.solution {st : S →+ S} {e g g' : S} (hm : ∀ x y, st (x * y) = st y * st x)
    (h : Cond st e g) (h' : Cond st e g') : Cond st e (g * g') := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  have c1 : g * e = e := by rwa [sub_mul, one_mul, sub_eq_zero] at a2
  have c2 : g' * e = e := by rwa [sub_mul, one_mul, sub_eq_zero] at b2
  have c3 : (g' - 1) * (1 - st e) = e * ((g' - 1) * (1 - st e)) := by
    rwa [mul_assoc, sub_mul 1 e, one_mul, sub_eq_zero] at b3
  refine ⟨?_, ?_, ?_⟩
  · rw [hm, mul_assoc, ← mul_assoc (st g), a1, one_mul, b1]
  · rw [sub_mul, mul_assoc, c2, c1, one_mul, sub_self]
  · have : (g * g' - 1) * (1 - st e) = g * ((g' - 1) * (1 - st e)) + (g - 1) * (1 - st e) := by noncomm_ring
    rw [mul_assoc, this, c3, ← mul_assoc g, c1, ← c3, mul_add, ← mul_assoc, ← mul_assoc, a3, b3, add_zero]
end Cond
end GlobalTheory.UnipApprox
