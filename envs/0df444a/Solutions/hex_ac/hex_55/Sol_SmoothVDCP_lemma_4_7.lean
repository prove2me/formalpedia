-- Prove2me | solution 1 for SmoothVDCP.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T07:14:05.909296+00:00
-- url     : https://prove2.me/submissions/df516f0c-3a4c-483e-b2ed-0f46b5567f03

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

open SmoothVDCP

namespace Sol47

/-- shifted combination `t ↦ w t + combine f u z t` -/
def shiftComb {p ℓ : ℕ} {L : Type*} [AddCommGroup L] (u z : Fin ℓ → ZMod p)
    (w : ZMod p → L) (hw : w 0 = 0) (f : Fin ℓ → Vanishing p L) : Vanishing p L :=
  ⟨fun t => w t + (combine (fun i => (f i).1) u z).1 t, by
    simp [hw, (combine (fun i => (f i).1) u z).2]⟩

def tShift {p ℓ : ℕ} [Fact p.Prime] {L : Type*} [AddCommGroup L] (j : Fin ℓ) (u z : Fin ℓ → ZMod p)
    (a : ZMod p → L) : ZMod p → L :=
  fun x => a ((x - z j) / u j) - a (-(z j) / u j)

def act {p ℓ : ℕ} [Fact p.Prime] {L : Type*} [AddCommGroup L] (j : Fin ℓ) (u z : Fin ℓ → ZMod p)
    (a : ZMod p → L) (f : Fin ℓ → Vanishing p L) : Fin ℓ → Vanishing p L :=
  fun i => ⟨fun x => (f i).1 x + if i = j then tShift j u z a x else 0, by
    split_ifs <;> simp [(f i).2, tShift]⟩

lemma shiftComb_act {p ℓ : ℕ} [Fact p.Prime] {L : Type*} [AddCommGroup L] (j : Fin ℓ)
    (u z : Fin ℓ → ZMod p) (huj : u j ≠ 0) (w : ZMod p → L) (hw : w 0 = 0)
    (a : ZMod p → L) (ha : a 0 = 0) (f : Fin ℓ → Vanishing p L) :
    (shiftComb u z w hw (act j u z a f)).1 = (shiftComb u z w hw f).1 + a := by
  funext t
  simp only [shiftComb, combine, act, Pi.add_apply]
  have key : ∀ i, ((f i).1 (z i + t * u i) + (if i = j then tShift j u z a (z i + t * u i) else 0) -
      ((f i).1 (z i) + if i = j then tShift j u z a (z i) else 0)) =
      ((f i).1 (z i + t * u i) - (f i).1 (z i)) +
        (if i = j then tShift j u z a (z i + t * u i) - tShift j u z a (z i) else 0) := by
    intro i; split_ifs <;> abel
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, tShift]
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ huj, sub_self, zero_div, ha]
  abel

lemma helper (p : ℕ) [Fact p.Prime] (L : Type*) [AddCommGroup L] [Fintype L] [DecidableEq L]
    (ℓ : ℕ) (u : Fin ℓ → ZMod p) (hu : u ≠ 0) (z : Fin ℓ → ZMod p)
    (w : ZMod p → L) (hw : w 0 = 0) :
    PMF.map (shiftComb u z w hw) (PMF.uniformOfFintype (Fin ℓ → Vanishing p L)) =
      PMF.uniformOfFintype (Vanishing p L) := by
  obtain ⟨j, huj⟩ : ∃ j, u j ≠ 0 := Function.ne_iff.mp hu
  set F := shiftComb (L := L) u z w hw
  -- all fibres have the same cardinality
  have hfib : ∀ g g' : Vanishing p L,
      (Finset.univ.filter (fun f => g = F f)).card = (Finset.univ.filter (fun f => g' = F f)).card := by
    intro g g'
    have hg : (g'.1 - g.1) 0 = 0 := by simp [g.2, g'.2]
    have hg' : (g.1 - g'.1) 0 = 0 := by simp [g.2, g'.2]
    apply Finset.card_nbij' (act j u z (g'.1 - g.1)) (act j u z (g.1 - g'.1))
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      apply Subtype.ext
      rw [shiftComb_act j u z huj w hw _ hg, show shiftComb u z w hw f = g from hf.symm]
      abel
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      apply Subtype.ext
      rw [shiftComb_act j u z huj w hw _ hg', show shiftComb u z w hw f = g' from hf.symm]
      abel
    · intro f _
      funext i
      apply Subtype.ext
      funext x
      simp only [act, tShift, Pi.sub_apply]
      split_ifs <;> abel
    · intro f _
      funext i
      apply Subtype.ext
      funext x
      simp only [act, tShift, Pi.sub_apply]
      split_ifs <;> abel
  obtain ⟨c, hc⟩ : ∃ c, ∀ g, (Finset.univ.filter (fun f => g = F f)).card = c :=
    ⟨_, fun g => hfib g ⟨0, rfl⟩⟩
  have htot : Fintype.card (Fin ℓ → Vanishing p L) = Fintype.card (Vanishing p L) * c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := F) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    rw [Finset.sum_congr rfl (fun g _ => (show (Finset.univ.filter (fun f => F f = g)).card = c by
      rw [← hc g, Finset.filter_congr (fun _ _ => eq_comm)]))]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpos : 0 < Fintype.card (Fin ℓ → Vanishing p L) := Fintype.card_pos
  have hc0 : c ≠ 0 := by
    intro h; rw [h, mul_zero] at htot; omega
  ext g
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc g, htot]
  push_cast
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hc0) (ENNReal.natCast_ne_top _),
    mul_one]

end Sol47

theorem solution (p : ℕ) [Fact p.Prime] (L : Type*) [AddCommGroup L] [Fintype L] [DecidableEq L]
    (A : AddSubgroup L) [DecidablePred (· ∈ A)]
    (rep : L → L) (hrep_mem : ∀ a, a - rep a ∈ A) (hrep_eq : ∀ a b, a - b ∈ A → rep a = rep b)
    (hrep_zero : rep 0 = 0)
    (ℓ : ℕ) (R : Fin ℓ → ZMod p → L) (hR : ∀ i x, rep (R i x) = R i x) (hR0 : ∀ i, R i 0 = 0)
    (u : Fin ℓ → ZMod p) (hu : u ≠ 0) (z : Fin ℓ → ZMod p) :
    let g : (Fin ℓ → Vanishing p A) → ZMod p → L := fun e =>
      (combine (fun i x => R i x + ((e i).1 x : L)) u z).1
    (∀ e e' : Fin ℓ → Vanishing p A, (fun t => rep (g e t)) = (fun t => rep (g e' t))) ∧
      PMF.map (fun e => fun t => g e t - rep (g e t))
          (PMF.uniformOfFintype (Fin ℓ → Vanishing p A)) =
        PMF.map (fun h : Vanishing p A => fun t => (h.1 t : L))
          (PMF.uniformOfFintype (Vanishing p A)) := by
  intro g
  have hg : ∀ e t, g e t = (combine R u z).1 t + ((combine (fun i => (e i).1) u z).1 t : L) := by
    intro e t
    simp only [g, combine]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    abel
  have hrepg : ∀ e t, rep (g e t) = rep ((combine R u z).1 t) := by
    intro e t
    apply hrep_eq
    rw [hg, add_sub_cancel_left]
    exact SetLike.coe_mem _
  refine ⟨fun e e' => funext fun t => by rw [hrepg, hrepg], ?_⟩
  let w' : ZMod p → A := fun t => ⟨(combine R u z).1 t - rep ((combine R u z).1 t), hrep_mem _⟩
  have hw' : w' 0 = 0 := Subtype.ext (by simp [w', (combine R u z).2, hrep_zero])
  have hfun : (fun e => fun t => g e t - rep (g e t)) =
      (fun h : Vanishing p A => fun t => (h.1 t : L)) ∘ Sol47.shiftComb u z w' hw' := by
    funext e t
    simp only [Function.comp, Sol47.shiftComb, hrepg]
    rw [hg]
    push_cast
    simp only [w']
    abel
  rw [hfun, ← PMF.map_comp, Sol47.helper p A ℓ u hu z w' hw']
