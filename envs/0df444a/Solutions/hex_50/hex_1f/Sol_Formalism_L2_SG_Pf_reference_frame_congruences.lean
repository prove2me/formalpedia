-- Prove2me | solution 1 for Formalism.L2.SG.Pf.reference_frame_congruences
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:26:47.585192+00:00
-- url     : https://prove2.me/submissions/f35f6f47-1d80-4065-b2c8-8617fbea4932

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_c9.hex_7e.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_symm
import Theorems.hex_2c.hex_9b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution :
    (∀ a b, a ≠ b → ZMod' X.B.I X.B.g (hA X.B.I (X.f0 a) (X.e0 b))) ∧
    (∀ a, ZMod' X.B.I X.B.g (hA X.B.I (X.f0 a) X.z0)) ∧
    (∀ i a, ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) (X.e0 a))) ∧
    (∀ i j, i ≠ j → ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) (X.bw j))) := by
  refine ⟨fun a b hab => ?_, fun a => (X.formsAtZero.2 a).2, fun i a => ?_, fun i j hij => ?_⟩
  · have h := (X.gramIntegral b a).2.2
    rw [if_neg (Ne.symm hab), sub_zero] at h
    rw [hA_symm X.B.I (X.e0 b)]; exact Z_sig _ _ h
  · rw [hA_symm X.B.I (X.e0 a)]; exact Z_sig _ _ ((X.weightVectorsIntegral i).2.2 a).2.2.1
  · have h := X.bw_dual i j
    rwa [if_neg hij, sub_zero] at h
end Formalism.L2.SG.Pf
