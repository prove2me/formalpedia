-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LPdCut.cast_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:35.451132+00:00
-- url     : https://prove2.me/submissions/d67f26bd-b83c-488a-a083-42120ec870ee

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LPdCut
namespace LateralTheory.EtaleTrace.LPdCut
theorem _root_.solution {q : ℕ} {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i') : Ht.cast hn hi (0 : Ht q E n i) = 0 := by
  subst hn; subst hi; rfl
end LateralTheory.EtaleTrace.LPdCut
