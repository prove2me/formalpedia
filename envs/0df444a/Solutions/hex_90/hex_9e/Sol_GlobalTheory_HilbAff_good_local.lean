-- Prove2me | solution 1 for GlobalTheory.HilbAff.good_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:19:13.596966+00:00
-- url     : https://prove2.me/submissions/506cfaff-e4a5-429b-9545-c61859ab13f2

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafComapEqOfOpenCoverStatement
import Definitions.hex_a6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataExtOfOpenCoverStatement
import Definitions.hex_8a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatRankClosedSubschemeOfOpenCoverStatement
import Definitions.hex_ea.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeFunctorIsSheafZariski
import Theorems.hex_eb.hex_bb.Thm_GlobalTheory_T_isFiniteFlatRankClosedSubscheme_of_openCover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
open GlobalTheory GlobalTheory.HilbAff
namespace GlobalTheory.HilbAff
theorem _root_.solution (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (r : ℕ)
    {T : Scheme.{0}} {ι : Type u} (V : ι → Scheme.{0}) (f : ∀ i, V i ⟶ T)
    (hf : ∀ i, IsOpenImmersion (f i)) (hcov : ∀ x : T, ∃ i y, f i y = x)
    (g : T ⟶ Spec (CommRingCat.of A)) (I : (pullback (GlobalTheory.HilbAff.str A B) g).IdealSheafData)
    (h : ∀ i, GlobalTheory.HilbAff.Good A B r (f i ≫ g) (I.comap (GlobalTheory.HilbAff.bc A B g (f i)))) :
    GlobalTheory.HilbAff.Good A B r g I :=
  GlobalTheory.T.isFiniteFlatRankClosedSubscheme_of_openCover A B r V f hf hcov g I h
end GlobalTheory.HilbAff
