-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_E1_cutBox_of__af6847a027cd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:35:13.368715+00:00
-- url     : https://prove2.me/submissions/aec8ba31-3d91-4194-bc0d-7826914ee89d

import Definitions.hex_ca.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ContinuousPA
import Definitions.hex_77.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_Mahler
import Theorems.hex_16.hex_2d.Thm_PositivityTheory_Rg_BcB_E1_cutBox_of
import Theorems.hex_2a.hex_d1.Thm_PositivityTheory_Rg_BcB_E1_degCell_of
import Theorems.hex_c9.hex_cf.Thm_PositivityTheory_Rg_BcB_E1_torNorm_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
theorem solution (h1 : DegBasis) (h2 : DegAdelic) (h3 : DegBdd) : CutBox := by
  exact cutBox_of (degCell_of h1 h2 h3 torNorm_holds)
