-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.LeafHalf1_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:11:10.287219+00:00
-- url     : https://prove2.me/submissions/aec8401c-13f4-44d2-93fb-598837875c04

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
import Theorems.hex_2f.hex_96.Thm_LateralTheory_E_LeafHalf1Pf_pb_ext
import Theorems.hex_3d.hex_57.Thm_LateralTheory_E_LeafHalf1Pf_pb_exists
import Theorems.hex_6f.hex_3d.Thm_LateralTheory_E_LeafHalf1Pf_Um_comp_eqToHom
import Theorems.hex_b0.hex_44.Thm_LateralTheory_E_LeafHalf1Pf_Um_eqToHom_comp
import Theorems.hex_f2.hex_ca.Thm_LateralTheory_E_LeafHalf1Pf_liftCat_fst
import Theorems.hex_28.hex_f5.Thm_LateralTheory_E_LeafHalf1Pf_first_transfer
import Theorems.hex_1c.hex_d0.Thm_LateralTheory_E_LeafHalf1Pf_JM
import Theorems.hex_76.hex_0d.Thm_LateralTheory_E_LeafHalf1Pf_singleObj_eqToHom_eq_monoid_one
import Theorems.hex_56.hex_1b.Thm_LateralTheory_E_LeafHalf1Pf_sigP_pr
import Theorems.hex_4c.hex_87.Thm_LateralTheory_E_LeafHalf1Pf_rhoP_pr
import Theorems.hex_42.hex_de.Thm_LateralTheory_E_LeafHalf1Pf_rhoP_line
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf
namespace LateralTheory.E.LeafHalf1Pf
theorem _root_.solution : LeafHalf1 := by
  intro E a b V W
  have hp : pullback.fst (liftCat V W) (ofCatMap (pr1 a b)) ≫ V =
      (pullback.snd (liftCat V W) (ofCatMap (pr1 a b)) ≫ rhoP a b) ≫ PGL.pr a := by
    rw [Category.assoc, rhoP_pr, ← Category.assoc, ← pullback.condition, Category.assoc, liftCat_fst]
  have hf : pullback.fst (liftCat V W) (ofCatMap (pr1 a b)) ≫ bsumOf V W =
      (pullback.snd (liftCat V W) (ofCatMap (pr1 a b)) ≫ sigP a b) ≫ PGL.pr (a + b) := by
    rw [Category.assoc, sigP_pr, ← Category.assoc, ← pullback.condition, Category.assoc]
    rfl
  refine ⟨pullback (liftCat V W) (ofCatMap (pr1 a b)), pullback.lift _ _ hf, pullback.lift _ _ hp, ⟨fun {T} g1 g2 h => ?_⟩, ?_, ?_, ?_⟩
  · have ef := pullback.lift_fst (f := bsumOf V W) (g := PGL.pr (a + b)) _ _ hf
    have es := pullback.lift_snd (f := bsumOf V W) (g := PGL.pr (a + b)) _ _ hf
    have h1 : g1 ≫ pullback.fst _ _ = g2 ≫ pullback.fst _ _ :=
      (congrArg (g1 ≫ ·) ef.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst (bsumOf V W) (PGL.pr (a + b))) h).trans ((Category.assoc _ _ _).trans (congrArg (g2 ≫ ·) ef))))
    have h2 : (g1 ≫ pullback.snd _ _) ≫ sigP a b = (g2 ≫ pullback.snd _ _) ≫ sigP a b :=
      (Category.assoc _ _ _).trans ((congrArg (g1 ≫ ·) es.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd (bsumOf V W) (PGL.pr (a + b))) h).trans ((Category.assoc _ _ _).trans
          ((congrArg (g2 ≫ ·) es).trans (Category.assoc _ _ _).symm)))))
    have h3 : (g1 ≫ pullback.snd _ _) ≫ ofCatMap (pr1 a b) = (g2 ≫ pullback.snd _ _) ≫ ofCatMap (pr1 a b) := by
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, ← Category.assoc, h1]
    exact pullback.hom_ext h1 (JM _ _ h2 h3)
  · exact (pullback.lift_fst _ _ hp).trans (pullback.lift_fst _ _ hf).symm
  · dsimp only [PB.line]
    rw [← Category.assoc, ← Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc, Category.assoc, rhoP_line]
  · intro n X x hF
    let e := ((pullback.fst (bsumOf V W) (PGL.pr (a + b))).app (op (SimplexCategory.mk n))).app (op X) x
    let F : Fin (n + 1) ⥤ Um (a + b) (Scheme.Γ.obj (op X)) :=
      ((pullback.snd (bsumOf V W) (PGL.pr (a + b))).app (op (SimplexCategory.mk n))).app (op X) x
    let Ve : Fin (n + 1) ⥤ SingleObj (GL (Fin a) (Scheme.Γ.obj (op X))) := (V.app (op (SimplexCategory.mk n))).app (op X) e
    let We : Fin (n + 1) ⥤ SingleObj (GL (Fin b) (Scheme.Γ.obj (op X))) := (W.app (op (SimplexCategory.mk n))).app (op X) e
    have cond : Functor.prod' Ve We ⋙ blockFun a b _ = F ⋙ Um.toGL (a + b) _ :=
      congrArg (fun φ : PB (bsumOf V W) ⟶ ofCat (glCat (a + b)) => (φ.app (op (SimplexCategory.mk n))).app (op X) x)
        (pullback.condition (f := bsumOf V W) (g := PGL.pr (a + b)))
    have hb : ∀ {i j : Fin (n + 1)} (f : i ⟶ j), bl a b _ (Ve.map f, We.map f) = (F.map f).1.1 := by
      intro i j f
      have := CategoryTheory.Functor.congr_hom cond f
      simp only [singleObj_eqToHom_eq_monoid_one] at this
      have t : blockGL a b _ (Ve.map f) (We.map f) = (1 * (F.map f).1.1) * 1 := this
      rw [blockDiagonal_apply₂]
      first
      | exact t.trans (by simp only [mul_one, one_mul])
      | exact t.trans (by rw [mul_one, one_mul])
      | exact t.trans ((congrArg (· * 1) (one_mul _)).trans (mul_one _))
    have hfirst : ∀ i, Ideal.span (Set.range fun k : Fin a => (F.obj i).1 (Fin.castAdd b k)) = ⊤ := by
      intro i
      let f0 : (0 : Fin (n + 1)) ⟶ i := homOfLE (Fin.zero_le i)
      have h0 : Ideal.span (Set.range fun k : Fin a => (F.obj 0).1 (Fin.castAdd b k)) = ⊤ := hF
      refine first_transfer (show GL (Fin a) _ from Ve.map f0) (F.map f0).1.2 _ _ ?_ h0
      funext k
      have h := congrFun (F.map f0).2 (Fin.castAdd b k)
      rw [← hb f0, blockDiagonal_mulVec_castAdd] at h
      exact h
    let G : Fin (n + 1) ⥤ U1 a b (Scheme.Γ.obj (op X)) :=
      { obj := fun i => ⟨F.obj i, hfirst i⟩
        map := fun {i j} f => ⟨((Ve.map f, We.map f), (F.map f).1.2), by
          show Matrix.mulVec ((bl a b _ (Ve.map f, We.map f) : GL _ _) : Matrix _ _ _) (F.obj i).1 = ((F.map f).1.2 : _) • (F.obj j).1
          rw [hb f]
          exact (F.map f).2⟩
        map_id := fun i => Subtype.ext (Prod.ext (Prod.ext (Ve.map_id i) (We.map_id i)) (congrArg (fun q => q.1.2) (F.map_id i)))
        map_comp := fun f g => Subtype.ext (Prod.ext (Prod.ext (Ve.map_comp f g) (We.map_comp f g)) (congrArg (fun q => q.1.2) (F.map_comp f g))) }
    have hG : ((liftCat V W).app (op (SimplexCategory.mk n))).app (op X) e =
        ((ofCatMap (pr1 a b)).app (op (SimplexCategory.mk n))).app (op X) (show Sx (ofCat (cat1 a b)) n X from G) := by
      first
      | rfl
      | exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by simp [G, toProd])
    obtain ⟨y, hy1, hy2⟩ := pb_exists (liftCat V W) (ofCatMap (pr1 a b)) e (show Sx (ofCat (cat1 a b)) n X from G) hG
    refine ⟨y, pb_ext ?_ ?_⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (pullback.lift_fst _ _ hf) _) _) y).trans hy1
    · have k := ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (pullback.lift_snd _ _ hf) (op (SimplexCategory.mk n))) (op X)) y
      refine k.trans ?_
      change ((sigP a b).app _).app _ (((pullback.snd (liftCat V W) (ofCatMap (pr1 a b))).app _).app _ y) = _
      rw [hy2]
      show (G ⋙ toUm a b _ : Fin (n + 1) ⥤ Um (a + b) _) = F
      refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
      apply Subtype.ext
      first
      | (rw [Um_eqToHom_comp, Um_comp_eqToHom]; exact Prod.ext (hb f) rfl)
      | (simp only [Um_eqToHom_comp, Um_comp_eqToHom]; exact Prod.ext (hb f) rfl)
      | (erw [Um_eqToHom_comp, Um_comp_eqToHom]; exact Prod.ext (hb f) rfl)
end LateralTheory.E.LeafHalf1Pf
