-- Prove2me | solution 1 for MildHamilton.Main.long_path_cutdense
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:10:38.21306+00:00
-- url     : https://prove2.me/submissions/56990ee1-65d9-433c-af72-370c7254fb3d

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

open MildHamilton.Main

namespace MHx_GR

variable {V : Type*} [Fintype V] [DecidableEq V]

def Valid (F : SimpleGraph V) (Q : Finset V) (x : V) (S : Finset V) (u : List V) : Prop :=
  u.head? = some x ∧ u.Nodup ∧ u.IsChain F.Adj ∧ (∀ v ∈ u, v ∈ Q) ∧ S ⊆ Q ∧
  (∀ v ∈ S, v ∉ u) ∧ ∀ a ∈ S, ∀ b ∈ Q, b ∉ S → b ∉ u → ¬ F.Adj a b

open Classical in
lemma edge_bound (F : SimpleGraph V) (Q S : Finset V) (u : List V) (Δ : ℝ) (hS : S ⊆ Q)
    (hu : ∀ v ∈ u, v ∈ Q) (hnd : u.Nodup)
    (hno : ∀ a ∈ S, ∀ b ∈ Q, b ∉ S → b ∉ u → ¬ F.Adj a b)
    (hdeg : ∀ v ∈ Q, (nbrCount F v Q : ℝ) ≤ Δ) :
    ((((S ×ˢ (Q \ S)).filter fun e => F.Adj e.1 e.2).card : ℝ)) ≤ u.length * Δ := by
  have hsub : ((S ×ˢ (Q \ S)).filter fun e => F.Adj e.1 e.2) ⊆
      ((S ×ˢ u.toFinset).filter fun e => F.Adj e.1 e.2) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at he ⊢
    refine ⟨⟨he.1.1, ?_⟩, he.2⟩
    rw [List.mem_toFinset]
    by_contra hb
    exact hno e.1 he.1.1 e.2 he.1.2.1 he.1.2.2 hb he.2
  have hcard : (((S ×ˢ u.toFinset).filter fun e => F.Adj e.1 e.2).card) =
      ∑ b ∈ u.toFinset, (S.filter fun a => F.Adj a b).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter]
  have hle : ∀ b ∈ u.toFinset, ((S.filter fun a => F.Adj a b).card : ℝ) ≤ Δ := by
    intro b hb
    have hbQ : b ∈ Q := hu b (List.mem_toFinset.mp hb)
    refine le_trans ?_ (hdeg b hbQ)
    unfold nbrCount
    norm_cast
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨hS ha.1, ha.2.symm⟩
  calc ((((S ×ˢ (Q \ S)).filter fun e => F.Adj e.1 e.2).card : ℝ))
      ≤ (((S ×ˢ u.toFinset).filter fun e => F.Adj e.1 e.2).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = ∑ b ∈ u.toFinset, ((S.filter fun a => F.Adj a b).card : ℝ) := by
        rw [hcard]; push_cast; rfl
    _ ≤ ∑ b ∈ u.toFinset, Δ := Finset.sum_le_sum hle
    _ = u.length * Δ := by
        rw [Finset.sum_const, List.toFinset_card_of_nodup hnd, nsmul_eq_mul]

lemma mem_iff_dropLast {u : List V} (hne : u ≠ []) (b : V) :
    b ∈ u ↔ b ∈ u.dropLast ∨ b = u.getLast hne := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  simp

open Classical in
lemma step (F : SimpleGraph V) (Q : Finset V) (x : V) (p : ℝ) (hp : 0 < p)
    (hcut : CutDenseOn F Q p) (S : Finset V) (u : List V) (hv : Valid F Q x S u) (hne : u ≠ [])
    (hj : 2 * S.card + u.length + 1 ≤ Q.card) :
    ∃ S' u', Valid F Q x S' u' ∧ u' ≠ [] ∧ 2 * S'.card + u'.length = 2 * S.card + u.length + 1 := by
  obtain ⟨hhd, hnd, hch, huQ, hSQ, hSu, hno⟩ := hv
  set t := u.getLast hne with ht
  have htu : t ∈ u := List.getLast_mem hne
  by_cases h : ∃ y ∈ Q, y ∉ S ∧ y ∉ u ∧ F.Adj t y
  · obtain ⟨y, hyQ, hyS, hyu, hty⟩ := h
    refine ⟨S, u ++ [y], ⟨?_, ?_, ?_, ?_, hSQ, ?_, ?_⟩, by simp, by simp; omega⟩
    · rw [List.head?_append, hhd]; rfl
    · rw [List.nodup_append]; simp [hnd]; intro a ha hay; exact hyu (hay ▸ ha)
    · rw [List.isChain_append]
      refine ⟨hch, List.isChain_singleton _, ?_⟩
      intro a ha b hb
      rw [List.getLast?_eq_some_getLast hne] at ha
      simp at ha hb; subst ha; subst hb; exact hty
    · intro v hv; simp at hv; rcases hv with hv | hv
      · exact huQ v hv
      · exact hv ▸ hyQ
    · intro v hvS hvu; simp at hvu; rcases hvu with hvu | hvu
      · exact hSu v hvS hvu
      · exact hyS (hvu ▸ hvS)
    · intro a ha b hb hbS hbu; simp at hbu
      exact hno a ha b hb hbS hbu.1
  · push Not at h
    have htS : t ∉ S := fun hts => hSu t hts htu
    have hmem := mem_iff_dropLast hne
    by_cases hd : u.dropLast = []
    · exfalso
      have hcut' := hcut (insert t S) (Finset.insert_subset (huQ t htu) hSQ)
      have hzero : ((insert t S ×ˢ (Q \ insert t S)).filter fun e => F.Adj e.1 e.2) = ∅ := by
        apply Finset.filter_false_of_mem
        intro e he hadj
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_sdiff, not_or] at he
        obtain ⟨ha, hbQ, hbt, hbS⟩ := he
        have hbu : e.2 ∉ u := by
          rw [hmem, hd]; simp; exact hbt
        rcases ha with ha | ha
        · exact h e.2 hbQ hbS hbu (ha ▸ hadj)
        · exact hno e.1 ha e.2 hbQ hbS hbu hadj
      have hcut'' : p * ((insert t S).card : ℝ) * ((Q \ insert t S).card : ℝ) ≤
          (((insert t S ×ˢ (Q \ insert t S)).filter fun e => F.Adj e.1 e.2).card : ℝ) := by
        convert hcut'
      rw [hzero, Finset.card_empty, Nat.cast_zero] at hcut''
      have hpos : (0 : ℝ) < (insert t S).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨t, Finset.mem_insert_self _ _⟩
      have hsd : ((Q \ insert t S).card : ℝ) = 0 := by
        by_contra hne0
        have : (0 : ℝ) < (Q \ insert t S).card := lt_of_le_of_ne (by positivity) (Ne.symm hne0)
        have := mul_pos (mul_pos hp hpos) this
        linarith [hcut'']
      have hsd' : (Q \ insert t S).card = 0 := by exact_mod_cast hsd
      have hQsub : Q ⊆ insert t S := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hsd'; exact hsd'
      have := Finset.card_le_card hQsub
      rw [Finset.card_insert_of_notMem htS] at this
      have hlen : 1 ≤ u.length := List.length_pos_iff.mpr hne
      omega
    · refine ⟨insert t S, u.dropLast, ⟨?_, hnd.sublist (List.dropLast_sublist _), hch.dropLast,
        fun v hv => huQ v (List.dropLast_subset _ hv), Finset.insert_subset (huQ t htu) hSQ, ?_, ?_⟩,
        hd, ?_⟩
      · rw [← hhd]
        conv_rhs => rw [← List.dropLast_append_getLast hne]
        rw [List.head?_append]
        obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hd
        rw [hal]; rfl
      · intro v hv hvd
        rw [Finset.mem_insert] at hv
        rcases hv with hv | hv
        · subst hv
          have hnd' := hnd
          rw [← List.dropLast_append_getLast hne, List.nodup_append] at hnd'
          exact hnd'.2.2 _ hvd _ (List.mem_singleton_self _) rfl
        · exact hSu v hv (List.dropLast_subset _ hvd)
      · intro a ha b hb hbS hbd
        rw [Finset.mem_insert, not_or] at hbS
        have hbu : b ∉ u := by rw [hmem]; rw [← ht]; simp [hbd, hbS.1]
        rw [Finset.mem_insert] at ha
        rcases ha with ha | ha
        · subst ha; exact h b hb hbS.2 hbu
        · exact hno a ha b hb hbS.2 hbu
      · rw [Finset.card_insert_of_notMem htS, List.length_dropLast]
        have hlen : 1 ≤ u.length := List.length_pos_iff.mpr hne
        omega

lemma reach (F : SimpleGraph V) (Q : Finset V) (x : V) (hx : x ∈ Q) (p : ℝ) (hp : 0 < p)
    (hcut : CutDenseOn F Q p) :
    ∀ j, 1 ≤ j → j ≤ Q.card → ∃ S u, Valid F Q x S u ∧ u ≠ [] ∧ 2 * S.card + u.length = j := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      refine ⟨∅, [x], ⟨rfl, List.nodup_singleton _, List.isChain_singleton _, by simp [hx],
        Finset.empty_subset _, by simp, by simp⟩, by simp, by simp⟩
    · obtain ⟨S, u, hv, hne, hsum⟩ := ih h0 (by omega)
      obtain ⟨S', u', hv', hne', hsum'⟩ := step F Q x p hp hcut S u hv hne (by omega)
      exact ⟨S', u', hv', hne', by omega⟩

end MHx_GR

open MHx_GR in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (Q : Finset V)
    (p Δ : ℝ) (hp : 0 < p) (hcut : CutDenseOn F Q p) (hdeg : ∀ v ∈ Q, (nbrCount F v Q : ℝ) ≤ Δ)
    (x : V) (hx : x ∈ Q) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓQ : 2 * ℓ ≤ Q.card)
    (hℓ : 8 * Δ * ℓ ≤ p * (Q.card : ℝ) ^ 2) :
    ∃ l : List V, l.head? = some x ∧ l.length = ℓ ∧ l.Nodup ∧ l.IsChain F.Adj ∧ ∀ v ∈ l, v ∈ Q := by
  classical
  by_contra hcon
  obtain ⟨S, u, hv, hne, hsum⟩ := reach F Q x hx p hp hcut Q.card (by omega) le_rfl
  obtain ⟨hhd, hnd, hch, huQ, hSQ, hSu, hno⟩ := hv
  have hlen : u.length < ℓ := by
    by_contra hge
    push Not at hge
    apply hcon
    refine ⟨u.take ℓ, ?_, ?_, hnd.sublist (List.take_sublist _ _), hch.take ℓ,
      fun v hv => huQ v (List.mem_of_mem_take hv)⟩
    · rw [List.head?_take]; simp [show ℓ ≠ 0 by omega, hhd]
    · simp [hge]
  have hΔ : 0 ≤ Δ := le_trans (by positivity) (hdeg x hx)
  have he := edge_bound F Q S u Δ hSQ huQ hnd hno hdeg
  have hc : p * (S.card : ℝ) * ((Q \ S).card : ℝ) ≤
      ((((S ×ˢ (Q \ S)).filter fun e => F.Adj e.1 e.2).card : ℝ)) := by
    convert hcut S hSQ
  have hsd : ((Q \ S).card : ℝ) = Q.card - S.card := by
    rw [Finset.card_sdiff_of_subset hSQ]; push_cast [Finset.card_le_card hSQ]; ring
  rw [hsd] at hc
  have hc2 := le_trans hc he
  have h1 : (2 : ℝ) * S.card + u.length = Q.card := by exact_mod_cast hsum
  have hL : (u.length : ℝ) + 1 ≤ ℓ := by exact_mod_cast hlen
  have h2 : (2 : ℝ) * ℓ ≤ Q.card := by exact_mod_cast hℓQ
  have hq2 : (2 : ℝ) ≤ Q.card := by
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
    linarith
  have hs : (Q.card : ℝ) / 4 + 1 / 2 ≤ S.card := by linarith
  have hqs : (Q.card : ℝ) / 2 ≤ Q.card - S.card := by linarith
  have hprod : p * ((Q.card : ℝ) / 4 + 1 / 2) * ((Q.card : ℝ) / 2) ≤ p * S.card * (Q.card - S.card) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hs hp.le) hqs (by positivity)
    exact mul_nonneg hp.le (by positivity)
  have hLΔ : (u.length : ℝ) * Δ ≤ ℓ * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ
  nlinarith
