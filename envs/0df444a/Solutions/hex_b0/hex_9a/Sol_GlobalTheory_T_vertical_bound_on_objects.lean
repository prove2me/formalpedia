-- Prove2me | solution 1 for GlobalTheory.T.vertical_bound_on_objects
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T07:42:53.473973+00:00
-- url     : https://prove2.me/submissions/e25dd0d3-18a3-4bf3-b460-8018f023054e

import Mathlib
import Definitions.hex_a3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalBoundOnObjects
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalBoundOnObjectsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_66.hex_e9.Thm_GlobalTheory_VertObj_vertBd_onObj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ _ _ T _ _ => VertBd T := by
  first | exact @GlobalTheory.VertObj.vertBd_onObj | exact GlobalTheory.VertObj.vertBd_onObj | (intros; apply GlobalTheory.VertObj.vertBd_onObj <;> assumption)
end _root_.GlobalTheory.T
