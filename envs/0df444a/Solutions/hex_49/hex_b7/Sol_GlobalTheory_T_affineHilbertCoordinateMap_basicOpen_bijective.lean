-- Prove2me | solution 1 for GlobalTheory.T.affineHilbertCoordinateMap_basicOpen_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:21:46.410696+00:00
-- url     : https://prove2.me/submissions/3320d9a8-ae6b-4b82-abf0-31c35c910690

import Mathlib
import Definitions.hex_b2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapBasicOpenBijective
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_07.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapBasicOpenBijectiveStatement
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_HilbAff_coord_basicOpen_bijective_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ) (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (W : Z.affineOpens) (f : Γ(Z, W)), Function.Bijective (GlobalTheory.HilbAff.coord A B e σ y (Z.basicOpen f)) ↔ Function.Bijective (LocalizedModule.map (Submonoid.powers f) (GlobalTheory.HilbAff.coord A B e σ y W)) := by
  first | (exact @GlobalTheory.HilbAff.coord_basicOpen_bijective_iff) | (exact GlobalTheory.HilbAff.coord_basicOpen_bijective_iff) | (intros; apply GlobalTheory.HilbAff.coord_basicOpen_bijective_iff  <;> assumption)
end _root_.GlobalTheory.T
