-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.kHom_mem_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:27:37.174246+00:00
-- url     : https://prove2.me/submissions/def33b6c-ba14-4a6a-b68e-aed6e83bf503

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (x : X) (c : k) :
    kHom p c ∈ loc X x := by
  refine ⟨X.presheaf.germ ⊤ x trivial (p.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)), ?_⟩
  exact X.presheaf.germ_stalkSpecializes_apply _ _ _
end LateralTheory.EtaleTrace.Cov
