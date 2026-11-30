-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.S_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:35.743128+00:00
-- url     : https://prove2.me/submissions/e550fb5a-b46f-4311-8ef2-322309c35dca

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
theorem _root_.solution (q : ℕ) (i : ℤ) (W : Scheme.{0}) (ζ ξ : Prim q Γ(W, ⊤)) (e : (ZMod q)ˣ) (he : ξ.1 = ζ.1 ^ (e : ZMod q).val) :
    S q i W (Finsupp.single ξ 1) = S q i W (Finsupp.single ζ (ULift.up ((e ^ i : (ZMod q)ˣ) : ZMod q))) := by
  unfold S
  congr 1
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨ζ, ξ, e, he, rfl⟩)
end LateralTheory.E.LocFormPf
