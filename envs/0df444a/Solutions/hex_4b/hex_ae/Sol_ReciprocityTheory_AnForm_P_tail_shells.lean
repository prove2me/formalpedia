-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.tail_shells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:59:40.851208+00:00
-- url     : https://prove2.me/submissions/aba75be4-d66f-42a4-bc33-5462feaf9ccf

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_88.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundB
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Theorems.hex_38.hex_c1.Thm_ReciprocityTheory_AnForm_P_lintegral_log_tail_shells_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : TailShellsStatement :=
  fun μ ρ K hρ hK h R hR => lintegral_log_tail_shells_le μ ρ K hρ hK h R hR
end ReciprocityTheory.AnForm.P
