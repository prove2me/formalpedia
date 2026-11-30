-- Prove2me | solution 1 for LateralTheory.E.HalfDegreeVanishing.cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:54:12.15917+00:00
-- url     : https://prove2.me/submissions/ae37de44-3ab8-4a51-ab60-fa723b4a44d0

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.HalfDegreeVanishing
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))
namespace LateralTheory.E.HalfDegreeVanishing
theorem _root_.solution {n : ℕ} {X : Scheme.{0}} (x : Sx (PB (bsumOf V W)) n X) {i j : Fin (n + 1)} (f : i ⟶ j) :
    ((pv V W x).map f).1.1 = blockGL a b _ ((pV V (pe V W x)).map f) ((pw W (pe V W x)).map f) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := bsumOf V W) (g := PGL.pr (a + b)))
    (op (SimplexCategory.mk n)) |> fun h => NatTrans.congr_app h (op X)) x
  have h2 := Functor.hcongr_hom h f
  exact (eq_of_heq h2).symm
end LateralTheory.E.HalfDegreeVanishing
