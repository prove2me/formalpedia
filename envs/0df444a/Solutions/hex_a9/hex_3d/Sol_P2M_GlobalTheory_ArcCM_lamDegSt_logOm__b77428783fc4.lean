-- Prove2me | solution 1 for P2M_GlobalTheory_ArcCM_lamDegSt_logOm__b77428783fc4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:35:40.013231+00:00
-- url     : https://prove2.me/submissions/c80bb20a-013b-4568-b23a-7fc17c1fa136

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_16.hex_69.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmLieStatementsIffLibrary
import Definitions.hex_cd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamIndLenDeg
import Definitions.hex_89.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LamDegreeParameters
import Theorems.hex_ba.hex_ea.Thm_GlobalTheory_LamF_lam_ind_len_deg
import Theorems.hex_4a.hex_80.Thm_GlobalTheory_LamF_lambdaBundle_conditions_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
theorem solution : Known → ∀ (D : D7) (T : Core D) (large₂ : SizeData₂ D), T.Q.Pins → GlobalTheory.LamF.LamDegSt T.Q.H large₂.logOm := by
  exact fun _ D T large₂ h => (GlobalTheory.LamF.lambdaBundle_conditions_iff.1 _ _ _).2 (GlobalTheory.LamF.lam_ind_len_deg.2.2 D T.Q h.1 large₂)
