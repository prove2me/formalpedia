-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.pcRadical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T15:51:15.297117+00:00
-- url     : https://prove2.me/submissions/fccce809-b890-4078-91f2-83db39af2d80

import Definitions.hex_19.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPC
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_a8.hex_f2.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExtCContract
import Definitions.hex_83.hex_0b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_GenSmooth
import Definitions.hex_f2.hex_f4.Def_Lemmata_GeneralBFactThirdLast_Imports
import Definitions.hex_03.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPCProof
import Theorems.hex_a2.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pC_eq_extC_extQ
import Theorems.hex_5b.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_horizontal_spec
import Theorems.hex_7d.hex_ad.Thm_ReciprocityTheory_AnForm_R_extC_isRadical
import Theorems.hex_aa.hex_5f.Thm_ReciprocityTheory_AnForm_R_extQ_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial ReciprocityTheory.AnForm.R
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution : PCRadicalStatement := by
  intro K _ ι _ P e hP
  obtain ⟨_, hMP, hH, _⟩ := hP
  haveI : P.IsPrime := hMP.1
  obtain ⟨hpr, _, _⟩ := extQ_spec P (horizontal_spec hH)
  haveI := hpr
  rw [pC_eq_extC_extQ]
  exact extC_isRadical (extQ P)
end ReciprocityTheory.ChartRestriction.G.Geo
