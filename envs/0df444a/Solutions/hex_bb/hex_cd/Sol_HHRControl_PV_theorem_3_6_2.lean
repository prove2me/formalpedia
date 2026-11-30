-- Prove2me | solution 2 for HHRControl.PV.theorem_3_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-10-31T13:14:49.400415+00:00
-- url     : https://prove2.me/submissions/ca4b6218-445b-4c9b-b054-329e54ae2f10
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_2f.hex_84.Def_ProjSchedTW_Complexity_Encoding
import Definitions.hex_84.hex_77.Def_HHRControl_PV_Elections
import Definitions.hex_88.hex_41.Def_HHRControl_PV_Languages
import Theorems.hex_de.hex_a1.Thm_HHRControl_PV_theorem_4_18
import Theorems.hex_76.hex_4b.Thm_HHRControl_PV_theorem_4_19
import Theorems.hex_75.hex_a2.Thm_HHRControl_PV_theorem_4_20
import Theorems.hex_f1.hex_31.Thm_HHRControl_PV_theorem_4_21
import Theorems.hex_1e.hex_50.Thm_HHRControl_PV_corollary_4_42
import Theorems.hex_94.hex_50.Thm_HHRControl_PV_theorem_4_45
import Theorems.hex_47.hex_38.Thm_HHRControl_PV_theorem_4_46

open HHRControl.PV CookPvsNP

theorem solution (hHS : NPComplete hittingSetLang) (hX3C : NPComplete x3cLang) :
    ResistantCC .TE approval ∧ ResistantCC .TP approval ∧
    (VulnerableDC .TE approval ∧ CertVulnerableDC .TE approval) ∧
    (VulnerableDC .TP approval ∧ CertVulnerableDC .TP approval) ∧
    (VulnerableCC .TE plurality ∧ CertVulnerableCC .TE plurality) ∧
    (VulnerableDC .TE plurality ∧ CertVulnerableDC .TE plurality) ∧
    ResistantCC .TP plurality ∧ ResistantDC .TP plurality ∧
    ∀ rule : TieRule, VulnerableDC rule condorcet ∧ CertVulnerableDC rule condorcet :=
  ⟨theorem_4_46 hX3C, theorem_4_45 hX3C, theorem_4_21.1, theorem_4_21.2,
   theorem_4_18, theorem_4_19, (corollary_4_42 hHS).1, (corollary_4_42 hHS).2,
   theorem_4_20⟩
