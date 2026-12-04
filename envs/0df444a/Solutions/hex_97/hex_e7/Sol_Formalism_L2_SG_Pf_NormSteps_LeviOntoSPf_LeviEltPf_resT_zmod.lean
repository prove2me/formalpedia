-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.resT_zmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:45:22.919157+00:00
-- url     : https://prove2.me/submissions/f490bab0-5e1b-4150-a379-19ed79318bd4

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt
import Theorems.hex_2a.hex_77.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_of_mem
import Theorems.hex_43.hex_13.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_sub
import Theorems.hex_d8.hex_16.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_zero
import Theorems.hex_28.hex_64.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_ew

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
namespace Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
theorem _root_.solution (v : TR.Pl) {x : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} (hx : x ∈ IntAf X.B.I.F X.B.I.E)
    (c : Prop) [Decidable c] (h : ZMod' X.B.I X.B.g (x - if c then X.ew else 0)) :
    resT TR v x = if c then 1 else 0 := by
  have hc : (if c then X.ew else 0) ∈ IntAf X.B.I.F X.B.I.E := by
    split_ifs
    · exact X.ew_int
    · exact zero_mem _
  have hz : resT TR v (x - if c then X.ew else 0) = 0 := by
    rw [resT_of_mem TR v (sub_mem hx hc)]
    obtain ⟨t, ht, e⟩ := h
    refine (TR.res_ker ⟨_, sub_mem hx hc⟩).2 ⟨X.ew * t, mul_mem X.ew_int ht, ?_⟩ v
    show X.ew * (x - if c then X.ew else 0) = _
    rw [e]; ring
  rw [resT_sub TR v hx hc] at hz
  rw [sub_eq_zero.1 hz]
  split_ifs
  · exact resT_ew TR v
  · exact resT_zero TR v
end Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
