-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.greenDdcOrigin_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:56.147322+00:00
-- url     : https://prove2.me/submissions/31e29773-380b-4d02-bc46-3381fd0fd692

import Definitions.hex_47.hex_a7.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenPolar
import Definitions.hex_e3.hex_c2.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LeviOneEqLaplacianThm
import Theorems.hex_4c.hex_a9.Thm_ReciprocityTheory_AnForm_A_greenOrigin_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open GreenFunction
noncomputable section
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution : GreenDdcOriginStatement := by
  intro u hu hc
  obtain ⟨h1, h2⟩ := greenOrigin_main u hu hc
  have e : (fun z : ℂ => Real.log ‖z‖ * ddcDens u z) =
      fun z => (1 / (2 * Real.pi)) * (Real.log ‖z‖ * Δ u z) := by
    funext z; simp only [ddcDens]; ring
  rw [e]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2]
  field_simp
end ReciprocityTheory.AnForm.A
