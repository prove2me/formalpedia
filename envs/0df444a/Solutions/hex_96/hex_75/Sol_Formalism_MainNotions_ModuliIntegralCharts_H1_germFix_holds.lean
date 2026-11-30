-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.germFix_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:51.103455+00:00
-- url     : https://prove2.me/submissions/0db546d3-7493-464e-975f-a10a8a67f6ad

import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_8c.hex_94.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTiePf
import Definitions.hex_80.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSTrunc
import Definitions.hex_a5.hex_3a.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_EvalSinglePointId
import Theorems.hex_c5.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix3_germ_order
import Theorems.hex_0e.hex_7e.Thm_Formalism_L2_Pj_isChart_iff
import Theorems.hex_95.hex_7d.Thm_Formalism_L2_Pj_isFrame_iff
import Theorems.hex_c4.hex_bc.Thm_Formalism_L2_Pj_isGerm_iff
import Theorems.hex_3e.hex_ed.Thm_Formalism_L2_Pj_isPrim_iff
import Theorems.hex_c9.hex_11.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_gen_eq_of_corr
import Theorems.hex_2e.hex_1c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_pull_unique
import Theorems.hex_ec.hex_1c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_value_unique
import Theorems.hex_49.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_germSt_holds
import Theorems.hex_99.hex_cb.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_to__injective_2d1b9ff55e5a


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution : GermFixSt := by
  intro E _ _ _ H Dw l Xo c _ _ S _ _ _ y C e' hfr hrig cc hT he k F f hf
  have hL := Xo.univ.t.PP.isLB
  obtain ⟨f', hf'⟩ := germSt_holds E H Xo.X Xo.univ.t S y.x C.d C.B.G.F C.B.A.act (Lt1 Dw)
    (fun ℓ => y.u ℓ.1 ℓ.2) C.uvec C.x C.B.ph1 C.B.ph2 C.B.sy C.B.ad e' C.wP
    ((isChart_iff y C.d _ _ _ _).1 C.chart) ((isFrame_iff y C.d _ _ _ _ _ _ _ _).1 hfr) ((isPrim_iff _).1 C.prim)
    (fun m => hT m) k F
  have hg : IsGerm y C.d C.x C.B.A.act e' C.wP k F f' := (isGerm_iff y C.d _ _ _ _ _ _ _).2 hf'
  refine ⟨f', hg, fun D => ?_⟩
  obtain ⟨F₁, τ₁, hP₁, hC₁, hV₁⟩ := hg D
  obtain ⟨F₂, τ₂, hP₂, hC₂, hV₂⟩ := CIndFrFix3.germ_order y C e' cc he k F f hf D
  have hF := GermFun.pull_unique _ _ _ _ _ _ _ _ hP₁ hP₂
  subst hF
  have hτ := GermFun.gen_eq_of_corr _ hL _ _ _ _ _ _ _ hC₁ hC₂
  subst hτ
  exact GermFun.toΓ_injective _ (GermFun.value_unique _ _ hL _ _ _ _ _ _ hV₁ hV₂)
end Formalism.MainNotions.ModuliIntegralCharts.H1
