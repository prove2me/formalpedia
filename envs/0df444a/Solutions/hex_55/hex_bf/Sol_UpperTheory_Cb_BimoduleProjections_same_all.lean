-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.same_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:00.108661+00:00
-- url     : https://prove2.me/submissions/488c6244-e299-4917-afff-156acbe0924c

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_c4.hex_1a.Thm_UpperTheory_Cb_BimoduleProjections_Same_symm
import Theorems.hex_6f.hex_f3.Thm_UpperTheory_Cb_BimoduleProjections_Same_trans
import Theorems.hex_c5.hex_48.Thm_UpperTheory_Cb_BimoduleProjections_unit_of
import Theorems.hex_be.hex_02.Thm_UpperTheory_Cb_BimoduleProjections_same_img
import Theorems.hex_53.hex_bb.Thm_UpperTheory_Cb_BimoduleProjections_gen_pt
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution (h2 : E2) (h3 : E3) {q : ℕ} [NeZero q] {i : ℤ} {k : Type} [Field k] (hq : IsUnit (q : k))
    {B Y0 Y1 : Scheme.{0}} [IsIntegral B] (b : B ⟶ Sp k) (p : Y0 ⟶ B) (g : Y1 ⟶ Y0) (V : B.Opens) (hp : SmP p V)
    (hg : SmP (g ≫ p) V) {L L' : Type} [Field L] [IsAlgClosed L] [Field L'] [IsAlgClosed L'] (x : Sp L ⟶ B)
    (x' : Sp L' ⟶ B) (hx : Set.range x ⊆ V) (hx' : Set.range x' ⊆ V) : Same q i p g x x' := by
  obtain ⟨F, _, _, y, hy, hyg, s⟩ := gen_pt h2 h3 hq b p g V hp hg (i := i) x hx
  obtain ⟨F', _, _, y', hy', hyg', s'⟩ := gen_pt h2 h3 hq b p g V hp hg (i := i) x' hx'
  exact s.trans ((same_img h2 h3 p g V hp hg (unit_of hq b y) (unit_of hq b y') y y' hy hy'
    (IsLocalRing.closedPoint F) (IsLocalRing.closedPoint F') ((hyg _).trans (hyg' _).symm)).trans s'.symm)
end UpperTheory.Cb.BimoduleProjections
