-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.latOfDiscr_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:17:17.006989+00:00
-- url     : https://prove2.me/submissions/d4bfb6d9-539b-478a-9af7-cef0acb3e3ac

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_95.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Jacobi
import Definitions.hex_4e.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_LatOfDiscrHolds
import Theorems.hex_01.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_dg_sep
import Theorems.hex_c2.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_dg_discrete
import Theorems.hex_d7.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_dg_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive)
open Formalism.MainNotions.TaylorLogMetric (lamOf)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
theorem _root_.solution : LatOfDiscr := by
  intro Λ h
  obtain ⟨r, hr, H⟩ := dg_sep Λ h
  exact ⟨dg_discrete Λ hr H, dg_span Λ h hr H⟩
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
