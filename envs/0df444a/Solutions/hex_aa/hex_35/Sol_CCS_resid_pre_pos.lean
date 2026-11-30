-- Prove2me | solution 1 for CCS.resid_pre_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T20:58:15.748432+00:00
-- url     : https://prove2.me/submissions/af55236c-6afb-4e64-b7f6-e7875bb52a78

import Definitions.hex_97.hex_67.Def_EventStructures_LTS_Basic
import Definitions.hex_b1.hex_cd.Def_EventStructures_CCS_Semantics
import Definitions.hex_c1.hex_8d.Def_EventStructures_CCS_Bisimulation
import Theorems.hex_0b.hex_dd.Thm_CCS_resid_nil
import Theorems.hex_be.hex_9b.Thm_CCS_Action_strip_map
import Theorems.hex_62.hex_30.Thm_CCS_Label_co_co
import Theorems.hex_7d.hex_43.Thm_CCS_Label_strip_map
import Theorems.hex_7c.hex_09.Thm_GES_toFamily_Config
import Theorems.hex_df.hex_a2.Thm_GES_toFamily_Event
import Theorems.hex_53.hex_e0.Thm_PES_enables_iff
import Theorems.hex_df.hex_02.Thm_PES_toFamily_Config
import Theorems.hex_3c.hex_fd.Thm_PES_toFamily_Event
import Theorems.hex_3e.hex_fd.Thm_SES_toFamily_Config
attribute [local simp] CCS.Action.strip_map
attribute [local simp] CCS.Label.co_co
attribute [local simp] CCS.Label.strip_map
attribute [local simp] GES.toFamily_Config
attribute [local simp] GES.toFamily_Event
attribute [local simp] PES.enables_iff
attribute [local simp] PES.toFamily_Config
attribute [local simp] PES.toFamily_Event
attribute [local simp] SES.toFamily_Config


attribute [local simp] CCS.resid_nil

set_option autoImplicit true
open CCS ConfFamily
open CCS
universe u
variable {Name : Type u}
namespace CCS
theorem _root_.solution {α : Action Name} {P : Process Name}
    {c : Set (semantics (.pre α P)).Event} (h : none ∈ c) :
    resid (.pre α P) c = resid P {e | some e ∈ c} := by
  rw [resid]; simp [h]
end CCS
