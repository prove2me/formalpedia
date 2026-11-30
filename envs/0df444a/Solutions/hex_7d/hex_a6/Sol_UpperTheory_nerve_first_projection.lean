-- Prove2me | solution 1 for UpperTheory.nerve_first_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:35:19.286842+00:00
-- url     : https://prove2.me/submissions/3b7b07b1-2e4c-4bd7-9872-1f8e9591d18b

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_ab.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NerveFirstProjection
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_37.hex_4c.Thm_UpperTheory_Aff_fstV_rel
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
private theorem unit_unique {A : Type} [CommRing A] {N : ℕ} (v : Fin N → A)
    (h : Ideal.span (Set.range v) = ⊤) (a b : A) (hab : ∀ j, a * v j = b * v j) : a = b := by
  have h1 : (1 : A) ∈ Ideal.span (Set.range v) := by rw [h]; trivial
  have key : ∀ c ∈ Ideal.span (Set.range v), (a - b) * c = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [sub_mul, hab, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  have h2 := key 1 h1
  rw [mul_one] at h2
  exact sub_eq_zero.1 h2
private theorem fam_inj (D : Type) [CommRing D] (d m : ℕ) {A : Type} [CommRing A]
    (x y : Fin (m + 1) → (L2 D d).obj A)
    (hx : ∀ i j, (L2 D d).rel (x i) (x j)) (hy : ∀ i j, (L2 D d).rel (y i) (y j))
    (h1 : ∀ i, (fstV D d).app A (x i) = (fstV D d).app A (y i))
    (h2 : (x 0).1.1.2 (Fin.last d) = (y 0).1.1.2 (Fin.last d)) : x = y := by
  have hv : ∀ i (j : Fin d), (x i).1.1.2 j.castSucc = (y i).1.1.2 j.castSucc :=
    fun i j => congrFun (congrArg (fun z => z.1.2) (h1 i)) j
  have hr : ∀ i, (x i).1.1.1 = (y i).1.1.1 := fun i => congrArg (fun z => z.1.1) (h1 i)
  refine funext fun i => Subtype.ext (Subtype.ext (Prod.ext (hr i) (funext fun j => ?_)))
  obtain ⟨-, u, hu⟩ := hx i 0
  obtain ⟨-, u', hu'⟩ := hy i 0
  have huu : (u : A) = u' := by
    refine unit_unique (fun j : Fin d => (x 0).1.1.2 j.castSucc) (x 0).2 _ _ fun j => ?_
    have e1 : (x i).1.1.2 j.castSucc = (u : A) * (x 0).1.1.2 j.castSucc := congrFun hu _
    have e2 : (y i).1.1.2 j.castSucc = (u' : A) * (y 0).1.1.2 j.castSucc := congrFun hu' _
    change (u : A) * (x 0).1.1.2 j.castSucc = (u' : A) * (x 0).1.1.2 j.castSucc
    rw [← e1, hv i j, e2, hv 0 j]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have e1 : (x i).1.1.2 (Fin.last d) = (u : A) * (x 0).1.1.2 (Fin.last d) := congrFun hu _
    have e2 : (y i).1.1.2 (Fin.last d) = (u' : A) * (y 0).1.1.2 (Fin.last d) := congrFun hu' _
    change (x i).1.1.2 (Fin.last d) = (y i).1.1.2 (Fin.last d)
    rw [e1, e2, huu, h2]
  · exact hv i j
private theorem fam_surj (D : Type) [CommRing D] (d m : ℕ) {A : Type} [CommRing A]
    (c : Fin (m + 1) → (Vec D d).obj A) (hc : ∀ i j, (Vec D d).rel (c i) (c j)) (t : A) :
    ∃ x : Fin (m + 1) → (L2 D d).obj A, (∀ i j, (L2 D d).rel (x i) (x j)) ∧
      (∀ i, (fstV D d).app A (x i) = c i) ∧ (x 0).1.1.2 (Fin.last d) = t := by
  have hex : ∀ i, ∃ u : Aˣ, (c i).1.2 = fun j => (u : A) * (c 0).1.2 j := fun i => (hc i 0).2
  choose u hu using hex
  have hu0 : (u 0 : A) = 1 := by
    refine unit_unique (c 0).1.2 (c 0).2 _ _ fun j => ?_
    have e : (c 0).1.2 j = (u 0 : A) * (c 0).1.2 j := congrFun (hu 0) j
    rw [← e, one_mul]
  refine ⟨fun i => ⟨⟨((c i).1.1, Fin.snoc (α := fun _ => A) (c i).1.2 ((u i : A) * t)),
      span_snoc _ _ (c i).2⟩, ?_⟩, fun i j => ⟨(hc i j).1, u i * (u j)⁻¹, funext fun k => ?_⟩,
      fun i => Subtype.ext (Prod.ext rfl (funext fun k => ?_)), ?_⟩
  · change Ideal.span (Set.range fun j : Fin d =>
      Fin.snoc (α := fun _ => A) (c i).1.2 ((u i : A) * t) j.castSucc) = ⊤
    simpa using (c i).2
  · have hinv : ((u j : A)) * (((u j)⁻¹ : Aˣ) : A) = 1 := Units.mul_inv _
    refine Fin.lastCases ?_ (fun k => ?_) k
    · change Fin.snoc (α := fun _ => A) (c i).1.2 ((u i : A) * t) (Fin.last d) =
        ((u i * (u j)⁻¹ : Aˣ) : A) * Fin.snoc (α := fun _ => A) (c j).1.2 ((u j : A) * t) (Fin.last d)
      simp only [Fin.snoc_last, Units.val_mul]
      linear_combination (-(u i : A) * t) * hinv
    · change Fin.snoc (α := fun _ => A) (c i).1.2 ((u i : A) * t) k.castSucc =
        ((u i * (u j)⁻¹ : Aˣ) : A) * Fin.snoc (α := fun _ => A) (c j).1.2 ((u j : A) * t) k.castSucc
      simp only [Fin.snoc_castSucc, Units.val_mul]
      have e1 : (c i).1.2 k = (u i : A) * (c 0).1.2 k := congrFun (hu i) k
      have e2 : (c j).1.2 k = (u j : A) * (c 0).1.2 k := congrFun (hu j) k
      rw [e1, e2]
      linear_combination (-(u i : A) * (c 0).1.2 k) * hinv
  · change Fin.snoc (α := fun _ => A) (c i).1.2 ((u i : A) * t) k.castSucc = (c i).1.2 k
    simp
  · change Fin.snoc (α := fun _ => A) (c 0).1.2 ((u 0 : A) * t) (Fin.last d) = t
    simp [hu0]
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory
theorem _root_.solution :
    ∀ (D : Type) [CommRing D] (d : ℕ) (n : SimplexCategoryᵒᵖ) (T : Scheme.{0}), Function.Bijective fun x : ((CN (L2 D d)).obj n).obj (op T) => (((CN.map (fstV D d) (fstV_rel D d)).app n).app (op T) x, (x.1 0).1.1.2 (Fin.last d)) := by
  intro D _ d n T
  constructor
  · intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 : (x.1 0).1.1.2 (Fin.last d) = (y.1 0).1.1.2 (Fin.last d) := congrArg Prod.snd hxy
    refine Subtype.ext (fam_inj D d _ x.1 y.1 x.2 y.2 (fun i => ?_) h2)
    exact congrFun (congrArg Subtype.val h1) i
  · rintro ⟨c, t⟩
    obtain ⟨x, hx, hc, ht⟩ := fam_surj D d _ c.1 c.2 t
    refine ⟨⟨x, hx⟩, Prod.ext (Subtype.ext (funext hc)) ht⟩
end UpperTheory
