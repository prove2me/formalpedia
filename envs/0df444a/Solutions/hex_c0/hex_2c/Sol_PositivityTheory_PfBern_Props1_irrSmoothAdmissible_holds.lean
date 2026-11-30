-- Prove2me | solution 1 for PositivityTheory.PfBern.Props1.irrSmoothAdmissible_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:14:14.014884+00:00
-- url     : https://prove2.me/submissions/5258cf22-0aa1-40b5-968a-eebafe54faae

import Mathlib
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Theorems.hex_e7.hex_01.Thm_PositivityTheory_PfBern_Props1_isSmooth_found_iff
import Theorems.hex_56.hex_b7.Thm_PositivityTheory_PfBern_Props1_isAdmissible_of_found
import Theorems.hex_16.hex_04.Thm_GroundTheory_Automorphic_Parabolic_isAdmissible_of_isIrreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props1
open PositivityTheory.PfBern.Assembly
namespace PositivityTheory.PfBern.Props1
theorem _root_.solution : IrrSmoothAdmissible := by
  intro k _ _ _ _ N X _ _ π hs hi
  have : π.IsIrreducible := hi
  exact isAdmissible_of_found
    (GroundTheory.Automorphic.Parabolic.isAdmissible_of_isIrreducible ((isSmooth_found_iff π).2 hs))
end PositivityTheory.PfBern.Props1
