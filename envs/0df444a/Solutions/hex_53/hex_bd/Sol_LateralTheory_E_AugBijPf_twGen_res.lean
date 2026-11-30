-- Prove2me | solution 1 for LateralTheory.E.AugBijPf.twGen_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:07:37.066916+00:00
-- url     : https://prove2.me/submissions/ef52f064-0eb1-4495-8936-cb713ff327a9

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf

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
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf
namespace LateralTheory.E.AugBijPf
theorem _root_.solution {q : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)) :
    Sec.res g (twGen 0 ζ) = twGen 0 (ζ.map g.appTop.hom) := by
  have h := congrArg (fun k => (ModuleCat.Hom.hom k) (Submodule.Quotient.mk (Finsupp.single ζ (1 : ULift.{1} (ZMod q)))))
    ((toSheafify Scheme.etaleTopology.{0} (Scheme.Γ ⋙ twF q 0)).naturality g.op)
  refine h.symm.trans ?_
  change ((toSheafify Scheme.etaleTopology.{0} (Scheme.Γ ⋙ twF q 0)).app (Opposite.op V)).hom
    (Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map g.appTop.hom) (Finsupp.single ζ 1))) = _
  rw [Finsupp.mapDomain_single]
  rfl
end LateralTheory.E.AugBijPf
