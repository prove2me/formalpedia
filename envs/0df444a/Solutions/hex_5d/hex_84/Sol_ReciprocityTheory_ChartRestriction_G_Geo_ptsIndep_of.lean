-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.ptsIndep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:41:40.08805+00:00
-- url     : https://prove2.me/submissions/228cb41b-fde4-45f8-bf3a-85b0635524b1

import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Theorems.hex_8f.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_anLogRes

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
open MvPolynomial ReciprocityTheory.AnForm.M
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hE : ResExistsStatement) (hB : ResBridgeStatement) : PtsIndepStatement := by
  intro K _ ι _ P e Ψ Ψ' L A s hP hΨ hΨ' hL hA hs
  obtain ⟨J, ⟨R⟩⟩ := exists_anLogRes hE hP
  rw [hB K ι P J e R Ψ L A s hP hΨ hL hA hs, hB K ι P J e R Ψ' L A s hP hΨ' hL hA hs]
end ReciprocityTheory.ChartRestriction.G.Geo
