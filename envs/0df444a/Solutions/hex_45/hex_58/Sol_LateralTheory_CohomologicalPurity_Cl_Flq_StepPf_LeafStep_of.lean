-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.LeafStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:09:43.382542+00:00
-- url     : https://prove2.me/submissions/b1bfa376-231c-479b-807c-14190961b243

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_2a.hex_69.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_LeafStep_of_parts
import Theorems.hex_37.hex_7b.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_LeafSep_of
import Theorems.hex_20.hex_35.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_LeafSNloc_of
import Theorems.hex_de.hex_2a.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_LeafSNext_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution : LateralTheory.CohomologicalPurity.Cl.Flq.LeafStep := LeafStep_of_parts LeafSep_of LeafSNloc_of LeafSNext_of
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
