-- Prove2me | solution 1 for Formalism.L2.G.Model.lpBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:29:21.957909+00:00
-- url     : https://prove2.me/submissions/ab828da0-9ccf-4f3b-981a-5c0668247c46

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Theorems.hex_a1.hex_6a.Thm_Formalism_L2_G_Model_lpAt_nondom
import Theorems.hex_8a.hex_20.Thm_Formalism_L2_G_Model_lpAt_dom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution : Formalism.MainNotions.G.LPBaseChange := by
  intro p n' W Qq O Kf O' Kf' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι σ j w φ φK hφ _ hS hS' m r lam0 t D κ cStar h
  refine ⟨h.1, fun L hL => ?_⟩
  by_cases hd : IsDominant lam0
  · exact lpAt_dom hφ hS hS' m r lam0 hd t D κ cStar L hL (h.2 L hL)
  · exact lpAt_nondom m r lam0 hd t D κ cStar L
end Formalism.L2.G.Model
