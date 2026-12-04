-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restTSOp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:59.593348+00:00
-- url     : https://prove2.me/submissions/bc7d520b-72be-4dfe-a979-bd7a160ef15a

import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_d9.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
import Theorems.hex_c6.hex_22.Thm_Formalism_MainNotions_TestSideCounting_tsOpAt_of
import Theorems.hex_dd.hex_4a.Thm_Formalism_MainNotions_TestSideCounting_topW_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model.TS (fockR)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (hX : RestTSX) (hOp : RestOpF) (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) :
    RestTSOp D CLa Ck Crk Cdeg := by
  intro _
  obtain ⟨C₁, hC1, h⟩ := hOp
  refine ⟨C₁, hC1, fun C hC => ?_⟩
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de hh x lam0 aT bT a Y cpp c0 Dp cStar hSet H φ hφ
    e he htgt hm g hhm hg hbasis Θ hΘ
  have hdom : IsDominant lam0 := H.2.2.2.2.1.2.1
  exact tsOpAt_of hSet.1 hX r TT (dT TT lam0) _ _ (topW_dom TT hdom) c0 Θ
    (h C hC p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de hh x lam0 aT bT a Y cpp c0 Dp cStar hSet H hm hhm Θ hΘ)
end Formalism.MainNotions.TestSideCounting
