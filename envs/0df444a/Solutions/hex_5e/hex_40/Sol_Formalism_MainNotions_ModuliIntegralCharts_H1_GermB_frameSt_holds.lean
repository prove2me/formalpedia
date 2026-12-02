-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.GermB.frameSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:40.381468+00:00
-- url     : https://prove2.me/submissions/5a45dd57-d5c1-4719-b15b-70afc2b17261

import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Theorems.hex_9b.hex_8a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_first_face_unit
import Theorems.hex_97.hex_77.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_second_face_unit
import Theorems.hex_23.hex_e1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_ex_sy
import Theorems.hex_a6.hex_19.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_ex_ad
import Theorems.hex_24.hex_c4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_ex_rig
import Theorems.hex_eb.hex_55.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_cgen_isGen
import Theorems.hex_25.hex_9f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_chart_covering_index
import Theorems.hex_16.hex_cb.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_wL
import Theorems.hex_97.hex_4e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_wP
import Theorems.hex_08.hex_f4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_fr_axes
import Theorems.hex_9a.hex_f0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_fr_trunc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
theorem _root_.solution : FrameSt := by
  intro E _ _ _ H X0 t S _ _ x0 d G A κ _ tg uvec x hch
  obtain ⟨i0, hi0⟩ := exists_chart_covering_index t x0
  obtain ⟨wP, hwP⟩ := exists_wP t
  choose wL hwLg hwL0 using fun a => exists_wL t a
  obtain ⟨ph1, hph1⟩ := exists_first_face_unit hch i0 hi0
  obtain ⟨ph2, hph2⟩ := exists_second_face_unit hch i0 hi0
  obtain ⟨sy, hsy⟩ := ex_sy hch i0 hi0
  choose ad hadc had using fun a => ex_ad hch i0 hi0 a (wL a) (hwLg a) (hwL0 a)
  exact ⟨fr hch i0 hi0, wP, ph1, ph2, sy, ad,
    ⟨fun m => cgen_isGen t.PP.L t.PP.isLB _ _ _ _, hph1, hph2, hsy, fun a => ⟨wL a, hwLg a, had a⟩⟩, hwP,
    fr_trunc hch i0 hi0, fr_axes hch i0 hi0, hadc, ex_rig hch i0 hi0 wP hwP⟩
end Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
