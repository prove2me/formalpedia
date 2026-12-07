-- Prove2me | solution 1 for CityHBS2.tcr_sign
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T17:04:57.486656+00:00
-- url     : https://prove2.me/submissions/ccc1a5f8-e14a-45fb-a45e-5c946b5afcb2

import Definitions.hex_58.hex_65.Def_CityHBS2

namespace CityHBS2
open CityHBS Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 2; congr 1; ext; simp

lemma prob_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (E : α → Prop)
    (F : β → Prop) (h : ∀ a, E a ↔ F (e a)) : prob E = prob F := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact (h a).1 ha
  · intro a _ b _ hab; exact e.injective hab
  · intro b hb; refine ⟨e.symm b, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hb ⊢; rw [h]; simpa using hb

lemma prob_mono {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  rw [prob_eq_card, prob_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w hw => by simp at hw ⊢; exact h w hw)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F G : Ω → Prop) (h : ∀ w, E w → F w ∨ G w) :
    prob E ≤ prob F + prob G := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : univ.filter E ⊆ univ.filter F ∪ univ.filter G := by
    intro w hw; simp at hw ⊢; exact h w hw
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical rw [prob_eq_card]; positivity

end CityHBS2


namespace CityHBS2
open CityHBS Finset

lemma tcr_key (S : OTS) {K M Y : Type} (H : K → M → Y) (e : K × Y → S.Msg)
    (he : Function.Injective e) (κ : K) (q : Option M) (F : Option (K × S.Sig) → M × (K × S.Sig))
    {pk : S.PK} {sg : S.Msg → S.Sig}
    (hw : (∀ m, q = some m → (F (q.map (fun m => (κ, sg (e (κ, H κ m)))))).1 ≠ m) ∧
      S.vrfy pk (e ((F (q.map (fun m => (κ, sg (e (κ, H κ m)))))).2.1,
        H (F (q.map (fun m => (κ, sg (e (κ, H κ m)))))).2.1
          (F (q.map (fun m => (κ, sg (e (κ, H κ m)))))).1))
        (F (q.map (fun m => (κ, sg (e (κ, H κ m)))))).2.2) :
    ((∀ m', (q.map (fun m => e (κ, H κ m))) = some m' →
        e ((F (((q.map (fun m => e (κ, H κ m))).map sg).map (fun s => (κ, s)))).2.1,
          H (F (((q.map (fun m => e (κ, H κ m))).map sg).map (fun s => (κ, s)))).2.1
            (F (((q.map (fun m => e (κ, H κ m))).map sg).map (fun s => (κ, s)))).1) ≠ m') ∧
      S.vrfy pk (e ((F (((q.map (fun m => e (κ, H κ m))).map sg).map (fun s => (κ, s)))).2.1,
          H (F (((q.map (fun m => e (κ, H κ m))).map sg).map (fun s => (κ, s)))).2.1
            (F (((q.map (fun m => e (κ, H κ m))).map sg).map (fun s => (κ, s)))).1))
        (F (((q.map (fun m => e (κ, H κ m))).map sg).map (fun s => (κ, s)))).2.2) ∨
    (∃ x, q = some x ∧
      (F (q.map (fun m => (κ, sg (e (κ, H κ m)))))).1 ≠ x ∧
      H κ (F (q.map (fun m => (κ, sg (e (κ, H κ m)))))).1 = H κ x) := by
  obtain ⟨hne, hv⟩ := hw
  cases q with
  | none =>
    left
    simp only [Option.map_none] at hv ⊢
    exact ⟨fun m hm => (by cases hm), hv⟩
  | some m =>
    simp only [Option.map_some] at hne hv ⊢
    generalize F (some (κ, sg (e (κ, H κ m)))) = o at *
    by_cases hc : e (o.2.1, H o.2.1 o.1) = e (κ, H κ m)
    · right
      have := he hc
      simp only [Prod.mk.injEq] at this
      obtain ⟨h1, h2⟩ := this
      refine ⟨m, rfl, hne m rfl, ?_⟩
      rw [← h2, h1]
    · left
      refine ⟨?_, hv⟩
      intro m' hm'
      simp only [Option.some.injEq] at hm'
      subst hm'
      exact hc

theorem tcr_sign' (S : OTS) {K M Y : Type} [Fintype K] [Nonempty K] (H : K → M → Y)
    (e : K × Y → S.Msg) (he : Function.Injective e) (A : OTForger (tcrSign S H e)) :
    advOTS (tcrSign S H e) A ≤ advOTS S (tcrOtsRed S H e A) + advTCR H (tcrRed S H e A) := by
  classical
  unfold advOTS advTCR
  -- re-index everything over A.Ω × (S.Rk × K)
  have e1 : prob (otsWins S (tcrOtsRed S H e A)) =
      prob (fun w : A.Ω × (S.Rk × K) => otsWins S (tcrOtsRed S H e A) ((w.1, w.2.2), w.2.1)) :=
    (prob_equiv (Equiv.mk (fun p : (A.Ω × K) × S.Rk => (p.1.1, (p.2, p.1.2)))
      (fun w => ((w.1, w.2.2), w.2.1)) (fun _ => rfl) (fun _ => rfl)) _ _ (fun _ => Iff.rfl))
  have e2 : prob (fun w : (tcrRed S H e A).Ω × K => ∃ x, (tcrRed S H e A).target w.1 = some x ∧
        (tcrRed S H e A).find w.1 w.2 ≠ x ∧
        H w.2 ((tcrRed S H e A).find w.1 w.2) = H w.2 x) =
      prob (fun w : A.Ω × (S.Rk × K) => ∃ x, (tcrRed S H e A).target (w.1, w.2.1) = some x ∧
        (tcrRed S H e A).find (w.1, w.2.1) w.2.2 ≠ x ∧
        H w.2.2 ((tcrRed S H e A).find (w.1, w.2.1) w.2.2) = H w.2.2 x) :=
    (prob_equiv (Equiv.mk (fun p : (A.Ω × S.Rk) × K => (p.1.1, (p.1.2, p.2)))
      (fun w => ((w.1, w.2.1), w.2.2)) (fun _ => rfl) (fun _ => rfl)) _ _ (fun _ => Iff.rfl))
  rw [e1, e2]
  apply prob_or_le
  rintro ⟨ω, r, κ⟩ hw
  dsimp only [otsWins, tcrOtsRed, tcrRed] at hw ⊢
  exact tcr_key S H e he κ (A.query ω (S.pk r)) (A.forge ω (S.pk r)) hw

end CityHBS2

open CityHBS CityHBS2 in
theorem solution (S : OTS) {K M Y : Type} [Fintype K] [Nonempty K] (H : K → M → Y)
    (e : K × Y → S.Msg) (he : Function.Injective e) (A : OTForger (tcrSign S H e)) :
    advOTS (tcrSign S H e) A ≤ advOTS S (tcrOtsRed S H e A) + advTCR H (tcrRed S H e A) :=
  CityHBS2.tcr_sign' S H e he A

