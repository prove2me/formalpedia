-- Prove2me | solution 1 for GirthBethe.Sharp.auxiliary_flow_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:23:50.856521+00:00
-- url     : https://prove2.me/submissions/6b2807bb-d378-415d-9fe2-a3e9576bb0b6

import Mathlib
import Definitions.hex_bd.hex_4c.Def_GirthBethe_Sharp_FlowNetwork

open Finset GirthBethe.Sharp

namespace GBx_FLOW

variable {L R : Type*}

lemma sum_side {M : Type*} [AddCommMonoid M] (f : Side → M) : ∑ s, f s = f .left + f .right := by
  rw [show (Finset.univ : Finset Side) = {.left, .right} from by ext s; cases s <;> simp]
  rw [Finset.sum_pair (by decide)]

lemma sum_sgn {M : Type*} [AddCommMonoid M] (f : Sgn → M) : ∑ s, f s = f .plus + f .minus := by
  rw [show (Finset.univ : Finset Sgn) = {.plus, .minus} from by ext s; cases s <;> simp]
  rw [Finset.sum_pair (by decide)]

def auxEquiv (E : Finset (L × R)) : Option (Option (Edge E × Side × Sgn)) ≃ AuxNode E where
  toFun := fun x => match x with
    | none => .src
    | some none => .snk
    | some (some (e, s, σ)) => .inc e s σ
  invFun := fun n => match n with
    | .src => none
    | .snk => some none
    | .inc e s σ => some (some (e, s, σ))
  left_inv := fun x => by rcases x with _ | _ | ⟨e, s, σ⟩ <;> rfl
  right_inv := fun n => by cases n <;> rfl

lemma sum_auxNode {E : Finset (L × R)} {M : Type*} [AddCommMonoid M] (F : AuxNode E → M) :
    ∑ x, F x = F .src + F .snk + ∑ e, (F (.inc e .left .plus) + F (.inc e .left .minus) +
      (F (.inc e .right .plus) + F (.inc e .right .minus))) := by
  rw [← Fintype.sum_equiv (auxEquiv E) (fun o => F (auxEquiv E o)) F (fun _ => rfl)]
  simp only [Fintype.sum_option, Fintype.sum_prod_type, sum_side, sum_sgn]
  simp [auxEquiv, add_assoc]


open scoped Classical

variable [Fintype L] [Fintype R] {E : Finset (L × R)}

lemma inc_inl (u : L) (e : Edge E) : Inc (Sum.inl u : L ⊕ R) e.1 ↔ e.1.1 = u := Iff.rfl
lemma inc_inr (w : R) (e : Edge E) : Inc (Sum.inr w : L ⊕ R) e.1 ↔ e.1.2 = w := Iff.rfl

/-- rewrite a filtered sum of the type appearing in (4.2) at a left vertex. -/
lemma sumL (u : L) (g : Edge E → ℝ) (e : Edge E) :
    ∑ f with Inc (Sum.inl u : L ⊕ R) f.1 ∧ f ≠ e, g f =
      ∑ f : Edge E, if ¬ f = e ∧ f.1.1 = u then g f else 0 := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h1 : f.1.1 = u <;> by_cases h2 : f = e <;> simp [inc_inl, h1, h2]

lemma sumR (w : R) (g : Edge E → ℝ) (e : Edge E) :
    ∑ f with Inc (Sum.inr w : L ⊕ R) f.1 ∧ f ≠ e, g f =
      ∑ f : Edge E, if ¬ f = e ∧ f.1.2 = w then g f else 0 := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h1 : f.1.2 = w <;> by_cases h2 : f = e <;> simp [inc_inr, h1, h2]

lemma attach_eq (g : Edge E → ℝ) : ∑ f ∈ E.attach, g f = ∑ f : Edge E, g f := rfl

lemma vw_filter (J : Edge E → ℝ) (v : L ⊕ R) :
    vertexWeight J v = ∑ e with Inc v e.1, J e := by
  unfold vertexWeight
  exact (Finset.sum_subtype _ (fun e => by simp) J).symm

lemma vw_sum (J : Edge E → ℝ) : ∑ v : L ⊕ R, vertexWeight J v = 2 * ∑ e : Edge E, J e := by
  simp only [vw_filter, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [inc_inl, inc_inr, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem flow45 (Jp Jm : Edge E → ℝ)
    (hp : ∀ e, 0 ≤ Jp e) (hm : ∀ e, 0 ≤ Jm e)
    (α : L ⊕ R → Edge E → Edge E → ℝ)
    (hα : ∀ v, SatisfiesCoeffCond Jp Jm v (α v)) :
    IsSTFlow (auxNetwork E) (auxFlow Jp Jm α) ∧
      flowValue (auxNetwork E) (auxFlow Jp Jm α) =
        (∑ e : Edge E, (Jp e - Jm e)) ∧
      (∑ e : Edge E, (Jp e - Jm e)) =
        (1 / 2 : ℝ) * ∑ v : L ⊕ R, (vertexWeight Jp v - vertexWeight Jm v) := by
  -- slack identities
  have slL : ∀ e : Edge E, slack Jp α (Sum.inl e.1.1) e +
      (∑ f : Edge E, if ¬ f = e ∧ f.1.1 = e.1.1 then α (Sum.inl f.1.1) f e else 0) = Jp e := by
    intro e; unfold slack; rw [sumL]
    have : (∑ f : Edge E, if ¬ f = e ∧ f.1.1 = e.1.1 then α (Sum.inl f.1.1) f e else 0) =
        ∑ f : Edge E, if ¬ f = e ∧ f.1.1 = e.1.1 then α (Sum.inl e.1.1) f e else 0 :=
      Finset.sum_congr rfl fun f _ => by split_ifs with h <;> first | rfl | rw [h.2]
    rw [this]; ring
  have slR : ∀ e : Edge E, slack Jp α (Sum.inr e.1.2) e +
      (∑ f : Edge E, if ¬ f = e ∧ f.1.2 = e.1.2 then α (Sum.inr f.1.2) f e else 0) = Jp e := by
    intro e; unfold slack; rw [sumR]
    have : (∑ f : Edge E, if ¬ f = e ∧ f.1.2 = e.1.2 then α (Sum.inr f.1.2) f e else 0) =
        ∑ f : Edge E, if ¬ f = e ∧ f.1.2 = e.1.2 then α (Sum.inr e.1.2) f e else 0 :=
      Finset.sum_congr rfl fun f _ => by split_ifs with h <;> first | rfl | rw [h.2]
    rw [this]; ring
  have mL : ∀ e : Edge E,
      (∑ f : Edge E, if ¬ e = f ∧ e.1.1 = f.1.1 then α (Sum.inl e.1.1) e f else 0) = Jm e := by
    intro e; rw [← (hα (Sum.inl e.1.1)).2.1 e rfl, sumL]
    refine Finset.sum_congr rfl fun f _ => if_congr ⟨fun h => ⟨fun h' => h.1 h'.symm, h.2.symm⟩,
      fun h => ⟨fun h' => h.1 h'.symm, h.2.symm⟩⟩ rfl rfl
  have mR : ∀ e : Edge E,
      (∑ f : Edge E, if ¬ e = f ∧ e.1.2 = f.1.2 then α (Sum.inr e.1.2) e f else 0) = Jm e := by
    intro e; rw [← (hα (Sum.inr e.1.2)).2.1 e rfl, sumR]
    refine Finset.sum_congr rfl fun f _ => if_congr ⟨fun h => ⟨fun h' => h.1 h'.symm, h.2.symm⟩,
      fun h => ⟨fun h' => h.1 h'.symm, h.2.symm⟩⟩ rfl rfl
  have slack_nn : ∀ (v : L ⊕ R) (e : Edge E), Inc v e.1 → 0 ≤ slack Jp α v e := by
    intro v e hv; unfold slack; linarith [(hα v).2.2 e hv]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    change ¬ auxArc x y at hxy
    rcases x with _ | _ | ⟨e, _ | _, _ | _⟩ <;> rcases y with _ | _ | ⟨f, _ | _, _ | _⟩ <;>
      simp only [auxArc, auxFlow] at hxy ⊢
    all_goals first | rfl | exact absurd trivial hxy | exact if_neg hxy
  · intro x y hxy
    rcases x with _ | _ | ⟨e, _ | _, _ | _⟩ <;> rcases y with _ | _ | ⟨f, _ | _, _ | _⟩ <;>
      simp only [auxArc, auxFlow, auxNetwork] at hxy ⊢
    all_goals first
      | exact absurd hxy id
      | exact le_rfl
      | exact slack_nn _ _ rfl
      | (subst hxy; simp [hp, hm])
      | (rw [if_pos hxy]; exact (hα _).1 _ _ rfl (by simp [inc_inl, inc_inr, hxy.2]) hxy.1)
      | (rw [if_pos hxy]; exact (hα _).1 _ _ rfl (by simp [inc_inl, inc_inr, hxy.2]) hxy.1)
  · intro x hs ht
    rcases x with _ | _ | ⟨e, _ | _, _ | _⟩
    · exact absurd rfl hs
    · exact absurd rfl ht
    all_goals rw [sum_auxNode, sum_auxNode]; simp [auxFlow, attach_eq]
    all_goals first
      | exact slL e
      | exact (mL e).symm
      | exact (slR e).symm
      | exact mR e
  · unfold flowValue
    rw [sum_auxNode, sum_auxNode]; simp [auxFlow, attach_eq, auxNetwork]
    have h1 : ∀ e : Edge E, slack Jp α (Sum.inl e.1.1) e = Jp e -
        ∑ f : Edge E, if ¬ f = e ∧ f.1.1 = e.1.1 then α (Sum.inl f.1.1) f e else 0 :=
      fun e => by linarith [slL e]
    simp only [h1, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [mL]
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, vw_sum, vw_sum]; ring

end GBx_FLOW

open GirthBethe.Sharp in
theorem solution {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R)) (Jp Jm : Edge E → ℝ)
    (hp : ∀ e, 0 ≤ Jp e) (hm : ∀ e, 0 ≤ Jm e)
    (α : L ⊕ R → Edge E → Edge E → ℝ)
    (hα : ∀ v, SatisfiesCoeffCond Jp Jm v (α v)) :
    IsSTFlow (auxNetwork E) (auxFlow Jp Jm α) ∧
      flowValue (auxNetwork E) (auxFlow Jp Jm α) =
        (∑ e : Edge E, (Jp e - Jm e)) ∧
      (∑ e : Edge E, (Jp e - Jm e)) =
        (1 / 2 : ℝ) * ∑ v : L ⊕ R, (vertexWeight Jp v - vertexWeight Jm v) :=
  GBx_FLOW.flow45 Jp Jm hp hm α hα

