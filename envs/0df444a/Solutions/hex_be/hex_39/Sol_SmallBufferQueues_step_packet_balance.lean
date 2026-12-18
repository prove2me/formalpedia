-- Prove2me | solution 1 for SmallBufferQueues.step_packet_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:51:48.978289+00:00
-- url     : https://prove2.me/submissions/e81e237a-090d-461c-817e-a04fcca3c001

import Definitions.hex_69.hex_41.Def_SmallBufferQueues_step

open SmallBufferQueues Classical

theorem solution {n m : ℕ} (S : System n m) (x : State n m) (ξ : Noise n m)
    (a : Fin n → Fin m) :
    (step S x ξ a).packets +
      (∑ j, if (x.buf j = true ∨ ∃ i, accepted S x ξ a i ∧ a i = j) ∧ served S ξ j then 1 else 0)
    = x.packets + (∑ i, if arrives S ξ i then 1 else 0) := by
  classical
  let A := Finset.univ.filter (accepted S x ξ a)
  let F := fun j => A.filter (fun i => a i = j)
  have unique (i l : Fin n) (hi : accepted S x ξ a i) (hl : accepted S x ξ a l)
      (ha : a i = a l) : i = l := by
    by_contra hn
    have h₁ := hi.2.2 l (Ne.symm hn) hl.1 ha.symm
    have h₂ := hl.2.2 i hn hi.1 ha
    rw [← ha] at h₂
    unfold beats at h₁ h₂
    rcases h₁ with h₁ | ⟨h₁, hlt⟩ <;> rcases h₂ with h₂ | ⟨h₂, hgt⟩ <;> first | linarith | omega
  have count (j : Fin m) : (F j).card = if ∃ i, accepted S x ξ a i ∧ a i = j then 1 else 0 := by
    split
    next h =>
      obtain ⟨i, hi, hai⟩ := h
      have hs : F j = {i} := by
        ext l
        simp only [F,A,Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun h => unique l i h.1 hi (h.2.trans hai.symm), fun h => h ▸ ⟨hi,hai⟩⟩
      simp [hs]
    next h =>
      have : F j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact h ⟨i, by simpa [F,A] using hi⟩
      simp [this]
  have qc (i : Fin n) : (step S x ξ a).queue i + (if accepted S x ξ a i then 1 else 0) =
      x.queue i + (if arrives S ξ i then 1 else 0) := by
    change afterArrival S x ξ i - _ + _ = afterArrival S x ξ i
    by_cases h : accepted S x ξ a i
    · have hp : 0 < afterArrival S x ξ i := h.1
      simp [h]; omega
    · simp [h]
  have bc (j : Fin m) : (if (step S x ξ a).buf j then 1 else 0 : ℕ) +
      (if (x.buf j = true ∨ ∃ i, accepted S x ξ a i ∧ a i = j) ∧ served S ξ j then 1 else 0) =
      (if x.buf j then 1 else 0) + (F j).card := by
    rw [count]
    by_cases h : ∃ i, accepted S x ξ a i ∧ a i = j
    · obtain ⟨i,hi,hai⟩ := h
      have hb : x.buf j = false := hai ▸ hi.2.1
      have hex : ∃ i, accepted S x ξ a i ∧ a i = j := ⟨i,hi,hai⟩
      by_cases hs : served S ξ j <;> simp [step,hex,hs,hb]
    · cases hb : x.buf j <;> by_cases hs : served S ξ j <;> simp [step,h,hs,hb]
  have hq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => qc i)
  have hb := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => bc j)
  simp only [Finset.sum_add_distrib] at hq hb
  have hf : ∑ j, (F j).card = A.card := by
    simpa [F] using Finset.sum_card_fiberwise_eq_card_filter A Finset.univ a
  have ha : (∑ i, if accepted S x ξ a i then 1 else 0 : ℕ) = A.card := by simp [A]
  unfold State.packets
  omega
