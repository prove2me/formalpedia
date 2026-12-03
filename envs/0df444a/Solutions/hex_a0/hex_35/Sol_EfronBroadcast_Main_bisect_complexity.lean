-- Prove2me | solution 1 for EfronBroadcast.Main.bisect_complexity
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T19:51:39.37726+00:00
-- url     : https://prove2.me/submissions/58faf573-b10a-483e-8d69-be0055dfcd6f

import Mathlib
import Definitions.hex_0c.hex_c5.Def_EfronBroadcast_Main_Bisect
set_option autoImplicit false

namespace EfronBroadcast.Main

lemma digits_two_length_le (v : ℕ) : (Nat.digits 2 v).length ≤ Nat.log 2 v + 1 := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · rw [Nat.length_digits 2 v (by norm_num) hv.ne']

lemma encodeNat_length (v : ℕ) : (encodeNat v).length = 2 * (Nat.digits 2 v).length + 1 := by
  simp [encodeNat]; ring

lemma encodeNat_length_le_self (v : ℕ) : (encodeNat v).length ≤ 2 * v + 3 := by
  rw [encodeNat_length]
  have := digits_two_length_le v
  have := Nat.log_le_self 2 v
  omega

lemma encodeNat_length_le_pow (k v : ℕ) (hv : v ≤ 2 ^ k) : (encodeNat v).length ≤ 2 * k + 3 := by
  rw [encodeNat_length]
  have h1 := digits_two_length_le v
  have h2 : Nat.log 2 v ≤ k := by
    calc Nat.log 2 v ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right hv
      _ = k := Nat.log_pow (by norm_num) k
  omega

lemma not_corruptAt_of_correct {n : ℕ} {a : Corruptions n} {p : Party n} (h : IsCorrect a p)
    (r : ℕ) : ¬ IsCorruptAt a r p := by
  rintro ⟨s, hs, -⟩
  simp [IsCorrect] at h
  simp [h] at hs

lemma foldl_inv {α β : Type} (Inv : α → Prop) (f : α → β → α) :
    ∀ (l : List β) (init : α), Inv init → (∀ st x, Inv st → Inv (f st x)) → Inv (l.foldl f init)
  | [], _, h, _ => h
  | x :: l, init, h, hf => foldl_inv Inv f l (f init x) (hf _ _ h) hf

lemma receiverMove_node_length {N : ℕ} {X : Type} [DecidableEq X] (h : ℕ) (A : Finset (Fin N))
    (P : List X) (S : BisectReceiver X) (messages : X → List BisectMessage) (m : ℕ)
    (hS : ∀ x, (S.node x).length ≤ m) :
    ∀ x, ((receiverMove h A P S messages).node x).length ≤ m + 1 := by
  unfold receiverMove
  apply foldl_inv (fun st : BisectReceiver X × (List Bool → ℕ) => ∀ x, (st.1.node x).length ≤ m + 1)
  · intro x; simp only; exact (hS x).trans (Nat.le_succ m)
  · intro st x hst y
    simp only
    by_cases hy : y = x
    · subst hy; simp [hS y]
    · simp [Function.update_of_ne hy, hst y]

lemma bisectHistory_length {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n) (h : ℕ) :
    (bisectHistory k q A P W adv h).length = h := by
  induction h with
  | zero => simp [bisectHistory]
  | succ h ih => simp [bisectHistory, ih]

lemma bisectHistory_mem {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n) (h : ℕ) :
    ∀ l ∈ bisectHistory k q A P W adv h, ∃ h' past before,
      l = bisectLayer k h' q A P W adv past before := by
  induction h with
  | zero => simp [bisectHistory]
  | succ h ih =>
    intro l hl
    simp only [bisectHistory, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | hl
    · exact ih l hl
    · exact ⟨_, _, _, hl⟩

lemma bisectHistory_node_length {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∀ l ∈ bisectHistory k q A P W adv h, ∀ x, (l.after.receiver.node x).length ≤ h := by
  induction h with
  | zero => simp [bisectHistory]
  | succ h ih =>
    intro l hl
    simp only [bisectHistory, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | hl
    · intro x; exact (ih l hl x).trans (Nat.le_succ h)
    · subst hl
      set past := bisectHistory k q A P W adv h with hpast
      set before : BisectSnapshot n :=
        (past.getLast?.map BisectLayer.after).getD
          ⟨initialReceiver A P, fun _ => [], fun _ => []⟩ with hbefore
      have hb : ∀ x, (before.receiver.node x).length ≤ h := by
        intro x
        rcases hlast : past.getLast? with _ | l'
        · simp [hbefore, hlast, initialReceiver]
        · simp only [hbefore, hlast, Option.map_some, Option.getD_some]
          exact ih l' (List.mem_of_getLast? hlast) x
      intro x
      simp only [bisectLayer, if_neg (not_corruptAt_of_correct hq _)]
      exact receiverMove_node_length _ _ _ _ _ _ hb x

lemma packetBits_singleton (m : BisectMessage) : packetBits [m] = m.encode.length := by
  simp [packetBits]

lemma count_bits_le (k : ℕ) (W : Finset (Fin (2 ^ k))) (σ : List Bool) :
    packetBits [honestCount W σ] ≤ 4 * k + 8 := by
  rw [packetBits_singleton]
  simp only [honestCount, BisectMessage.encode, List.length_append]
  have h1 := encodeNat_length_le_pow k (((interval (σ ++ [false])) ∩ W).card)
    ((Finset.card_le_univ _).trans (by simp))
  have h2 := encodeNat_length_le_pow k (((interval (σ ++ [true])) ∩ W).card)
    ((Finset.card_le_univ _).trans (by simp))
  simp only [List.length_cons, List.length_nil] at *
  omega

lemma node_bits_le (k : ℕ) (σ : List Bool) (hσ : σ.length ≤ k) :
    packetBits [BisectMessage.node σ] ≤ 3 * k + 5 := by
  rw [packetBits_singleton]
  simp only [BisectMessage.encode, List.length_append, List.length_cons, List.length_nil]
  have := encodeNat_length_le_self σ.length
  omega

theorem bisect_complexity_proof :
    ∃ C : ℕ, 0 < C ∧ ∀ k t : ℕ, t < 2 ^ k → ∀ q : Party (2 ^ k),
      ∀ A : Finset (Fin (2 ^ k)), ∀ P : List (Party (2 ^ k)),
      ∀ W : Party (2 ^ k) → Finset (Fin (2 ^ k)), ∀ adv : BisectAdversary (2 ^ k),
      IsTBounded adv.corruptions t → SplitInput adv.corruptions A P W →
      let history := bisectHistory k q A P W adv k
      bisectRounds history = 2 * k ∧
      (IsCorrect adv.corruptions q → bisectReceiverBits history ≤ C * P.length * k ^ 2) ∧
      (∀ p ∈ P, IsCorrect adv.corruptions p → bisectSenderBits history p ≤ C * k ^ 2) := by
  refine ⟨12, by norm_num, ?_⟩
  intro k t _ q A P W adv _ _ history
  have hlen : history.length = k := bisectHistory_length k q A P W adv k
  refine ⟨?_, ?_, ?_⟩
  · simp [bisectRounds, hlen]
  · intro hq
    have hlayer : ∀ l ∈ history, ∑ p : Party (2 ^ k), packetBits (l.nodes p) ≤
        P.length * (3 * k + 5) := by
      intro l hl
      have hnode := bisectHistory_node_length k q A P W adv hq k l hl
      obtain ⟨h', past, before, rfl⟩ := bisectHistory_mem k q A P W adv k _ hl
      have hp : ∀ p : Party (2 ^ k),
          packetBits ((bisectLayer k h' q A P W adv past before).nodes p) ≤
            if p ∈ P.toFinset then 3 * k + 5 else 0 := by
        intro p
        have e := hnode p
        simp only [bisectLayer, if_neg (not_corruptAt_of_correct hq _)] at e ⊢
        split_ifs with h1 h2
        · exact node_bits_le k _ e
        · exact absurd (List.mem_toFinset.mpr h1.2.1) h2
        · simp [packetBits]
        · simp [packetBits]
      calc ∑ p : Party (2 ^ k), packetBits ((bisectLayer k h' q A P W adv past before).nodes p)
          ≤ ∑ p : Party (2 ^ k), (if p ∈ P.toFinset then 3 * k + 5 else 0) :=
            Finset.sum_le_sum (fun p _ => hp p)
        _ = P.toFinset.card * (3 * k + 5) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
        _ ≤ P.length * (3 * k + 5) :=
            Nat.mul_le_mul_right _ (List.toFinset_card_le P)
    have hsum := List.sum_le_card_nsmul
      (history.map (fun l => ∑ p : Party (2 ^ k), packetBits (l.nodes p)))
      (P.length * (3 * k + 5)) (by
        intro x hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        exact hlayer l hl)
    simp only [List.length_map, hlen, smul_eq_mul] at hsum
    unfold bisectReceiverBits
    refine hsum.trans ?_
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have : 3 * k + 5 ≤ 8 * k := by omega
      calc k * (P.length * (3 * k + 5)) ≤ k * (P.length * (8 * k)) := by gcongr
        _ ≤ 12 * P.length * k ^ 2 := by ring_nf; nlinarith [Nat.zero_le (P.length * k ^ 2)]
  · intro p _ hp
    have hlayer : ∀ l ∈ history, packetBits (l.counts p) ≤ 4 * k + 8 := by
      intro l hl
      obtain ⟨h', past, before, rfl⟩ := bisectHistory_mem k q A P W adv k _ hl
      simp only [bisectLayer, if_neg (not_corruptAt_of_correct hp _)]
      have hc := count_bits_le k (W p) (senderNode (before.sender p) (before.inbox p))
      rw [packetBits_singleton] at hc
      split_ifs
      all_goals simp_all [packetBits]
    have hsum := List.sum_le_card_nsmul
      (history.map (fun l => packetBits (l.counts p))) (4 * k + 8) (by
        intro x hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        exact hlayer l hl)
    simp only [List.length_map, hlen, smul_eq_mul] at hsum
    unfold bisectSenderBits
    refine hsum.trans ?_
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · nlinarith

end EfronBroadcast.Main

open EfronBroadcast.Main in
/-- Claim 19, p. 13 (PDF p. 14). Bounds use actual serialized sends. -/
theorem solution :
    ∃ C : ℕ, 0 < C ∧ ∀ k t : ℕ, t < 2 ^ k → ∀ q : Party (2 ^ k),
      ∀ A : Finset (Fin (2 ^ k)), ∀ P : List (Party (2 ^ k)),
      ∀ W : Party (2 ^ k) → Finset (Fin (2 ^ k)), ∀ adv : BisectAdversary (2 ^ k),
      IsTBounded adv.corruptions t → SplitInput adv.corruptions A P W →
      let history := bisectHistory k q A P W adv k
      bisectRounds history = 2 * k ∧
      (IsCorrect adv.corruptions q → bisectReceiverBits history ≤ C * P.length * k ^ 2) ∧
      (∀ p ∈ P, IsCorrect adv.corruptions p → bisectSenderBits history p ≤ C * k ^ 2) :=
  bisect_complexity_proof
