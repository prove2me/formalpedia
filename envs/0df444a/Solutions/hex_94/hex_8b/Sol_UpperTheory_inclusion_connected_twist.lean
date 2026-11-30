-- Prove2me | solution 1 for UpperTheory.inclusion_connected_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:36:31.716885+00:00
-- url     : https://prove2.me/submissions/abe6c64f-d174-4999-b75b-8af6b056c982

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_a4.hex_d2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_InclusionConnectedTwist
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_c7.hex_71.Thm_UpperTheory_Aff_conn_sq
import Theorems.hex_57.hex_8a.Thm_UpperTheory_Aff_eqv_section
import Theorems.hex_c3.hex_87.Thm_UpperTheory_Aff_incl_rel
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


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
noncomputable section
namespace UpperTheory.SimplicialRelationHom
variable (D : Type) [CommRing D]
variable {D}
private theorem singleObj_map_eq {C : Type} [Category C] {M : Type} [Monoid M] {F G : C ⥤ SingleObj M} (h : F = G)
    {i j : C} (p : i ⟶ j) : (show M from F.map p) = (show M from G.map p) := by
  subst h
  rfl
variable (D) in

private theorem sq (N : ℕ) :
    IsPullback (CN.map (forget D N) (forget_rel D N)) (tMap D N) (triv (CN (Rg D)) N) (PGL.pr N) := by
  refine IsPullback.of_forall_isPullback_app fun n => IsPullback.of_forall_isPullback_app fun U =>
    (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext x
    refine (CategoryTheory.Functor.hext (fun _ => rfl) fun i j p => heq_of_eq rfl :
      (trivF _ N _ : Fin (n.unop.len + 1) ⥤ SingleObj (GL (Fin N) Γ(U.unop, ⊤))) = tFun x.1 x.2 ⋙ Um.toGL N _)
  · rintro x y ⟨h1, h2⟩
    refine Subtype.ext (funext fun i => Subtype.ext (Prod.ext ?_ ?_))
    · exact congrFun (congrArg Subtype.val h1) i
    · have h3 : tFun x.1 x.2 = tFun y.1 y.2 := h2
      exact congrArg Subtype.val (congrArg (fun F => F.obj i) h3)
  · intro r F h
    have h' : (trivF _ N _ : Fin (n.unop.len + 1) ⥤ SingleObj (GL (Fin N) Γ(U.unop, ⊤))) =
      (show Fin (n.unop.len + 1) ⥤ Um N Γ(U.unop, ⊤) from F) ⋙ Um.toGL N _ := h
    obtain ⟨F', rfl⟩ : ∃ F' : Fin (n.unop.len + 1) ⥤ Um N Γ(U.unop, ⊤), F' = F := ⟨F, rfl⟩
    have ha : ∀ {i j : Fin (n.unop.len + 1)} (p : i ⟶ j), (F'.map p).1.1 = 1 := fun p =>
      (singleObj_map_eq h' p).symm
    have hle : ∀ {i j : Fin (n.unop.len + 1)}, i ≤ j → ∃ u : Γ(U.unop, ⊤)ˣ, (F'.obj i).1 = fun k => (u : Γ(U.unop, ⊤)) * (F'.obj j).1 k := by
      intro i j hij
      refine ⟨(F'.map (homOfLE hij)).1.2, funext fun k => ?_⟩
      have h2 := congrFun (F'.map (homOfLE hij)).2 k
      rw [ha] at h2
      simpa using h2
    let x : Fin (n.unop.len + 1) → (Vec D N).obj Γ(U.unop, ⊤) := fun i => ⟨((r.1 i : D →+* Γ(U.unop, ⊤)), (F'.obj i).1), (F'.obj i).2⟩
    have hx : ∀ i j, (Vec D N).rel (x i) (x j) := by
      intro i j
      refine rel_iff.2 ⟨r.2 i j, ?_⟩
      rcases le_total i j with hij | hij
      · exact hle hij
      · obtain ⟨u, hu⟩ := hle hij
        refine ⟨u⁻¹, funext fun k => ?_⟩
        change (F'.obj i).1 k = ((u⁻¹ : Γ(U.unop, ⊤)ˣ) : Γ(U.unop, ⊤)) * (F'.obj j).1 k
        rw [hu]
        simp
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j p => heq_of_eq (um_hom_ext _ _ (ha p).symm)
private theorem pr_incl (d : ℕ) : CN.map (incl D d) (incl_rel D d) ≫ CN.map (forget D (d + 1)) (forget_rel D (d + 1)) =
    CN.map (forget D d) (forget_rel D d) := rfl
private theorem eqv_iso {R : Type} [CommRing R] (F : Shv R) {E E' : Spc} (e : E ≅ E') : Eqv R e.hom F :=
  eqv_section F e.hom e.inv e.hom_inv_id fun n => by
    refine (Function.bijective_iff_has_inverse).2 ⟨pull R e.hom F n, fun x => ?_, fun x => ?_⟩
    · rw [← pull_comp, e.hom_inv_id, pull_id]
    · rw [← pull_comp, e.inv_hom_id, pull_id]
private theorem invertible_nerve (q : ℕ) (hq : IsUnit (q : D)) : Inv q (CN (Rg D)) := by
  rintro U ⟨x⟩
  have h1 := hq.map (show D →+* Γ(U, ⊤) from x.1 0)
  rwa [map_natCast] at h1
private theorem line_incl (d : ℕ) : CN.map (incl D d) (incl_rel D d) ≫ tMap D (d + 1) ≫ PGL.line (d + 1) =
    tMap D d ≫ PGL.line d := by
  ext n U x
  refine (CategoryTheory.Functor.hext (fun _ => rfl) fun i j p => heq_of_eq ?_ :
    (tFun (fun i => (incl D d).app _ (x.1 i)) (fun i j => incl_rel D d (x.2 i j)) ⋙ Um.toLine (d + 1) _ :
      Fin (n.unop.len + 1) ⥤ SingleObj (GL (Fin 1) Γ(U.unop, ⊤))) = tFun x.1 x.2 ⋙ Um.toLine d _)
  refine congrArg (Matrix.GeneralLinearGroup.scalar (Fin 1)) (Units.ext (unit_unique (x.1 j).2 fun k => ?_))
  have h1 := congrFun (rel_iff.1 (incl_rel D d (x.2 i j))).2.choose_spec k.castSucc
  have h2 := congrFun (rel_iff.1 (x.2 i j)).2.choose_spec k
  have e : ∀ y : (Vec D d).obj Γ(U.unop, ⊤), ((incl D d).app _ y).1.2 k.castSucc = y.1.2 k := fun y => by
    change Fin.snoc (α := fun _ => Γ(U.unop, ⊤)) y.1.2 0 k.castSucc = _
    simp
  simp only [e] at h1
  exact h1.symm.trans h2
end UpperTheory.SimplicialRelationHom
end
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
noncomputable section
open UpperTheory.SimplicialRelationHom
namespace UpperTheory
theorem _root_.solution :
    LeafProj → A1 → A5 → A7 → A9 → A10 → D1 → ∀ (q : ℕ) [NeZero q] (i : ℤ) (d : ℕ) (D : Type) [CommRing D], IsUnit (q : D) → Conn _ (tw q i) (2 * d) (CN.map (incl D d) (incl_rel D d)) := by
  intro hP a1 a5 a7 a9 a10 d1 q _ i d D _ hq
  let e0 := (sq D d).isoPullback
  let e1 := (sq D (d + 1)).isoPullback
  have hs := hP a1 a5 a7 a9 a10 d1 q i (E := CN (Rg D)) (N := d) (triv _ d) (triv _ (d + 1)) (invertible_nerve q hq)
    (e0.inv ≫ CN.map (incl D d) (incl_rel D d) ≫ e1.hom) ?_ ?_
  · refine (conn_sq _ _ _ _ e0.hom e1.hom ?_ (eqv_iso _ e0) (eqv_iso _ e1)).2 hs
    simp
  · simp only [Category.assoc]
    rw [(sq D (d + 1)).isoPullback_hom_fst, pr_incl]
    exact (sq D d).isoPullback_inv_fst
  · simp only [Category.assoc]
    rw [IsPullback.isoPullback_hom_snd_assoc, line_incl]
    rw [← Category.assoc, (sq D d).isoPullback_inv_snd]
end UpperTheory
