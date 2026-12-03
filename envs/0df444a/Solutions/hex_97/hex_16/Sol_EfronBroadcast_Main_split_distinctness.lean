-- Prove2me | solution 1 for EfronBroadcast.Main.split_distinctness
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T19:56:51.978101+00:00
-- url     : https://prove2.me/submissions/cdf498b0-6ac7-482d-8da6-d8bde9813534

import Mathlib
import Definitions.hex_0c.hex_c5.Def_EfronBroadcast_Main_Bisect
import Theorems.hex_09.hex_9f.Thm_EfronBroadcast_Main_interval_count_invariant
set_option autoImplicit false
namespace EfronBroadcast.Main

def rmStep {X : Type} [DecidableEq X] (S : BisectReceiver X) (F : Finset X)
    (counts : X → ℕ × ℕ) (st : BisectReceiver X × (List Bool → ℕ)) (x : X) :
    BisectReceiver X × (List Bool → ℕ) :=
  let σ := S.node x
  let l := (counts x).1
  let r := (counts x).2
  let goLeft := decide (st.2 σ < l)
  let node' := σ ++ [!goLeft]
  let w' := if goLeft then l else r
  let z' := if goLeft then Function.update st.2 σ (st.2 σ + 1) else st.2
  (⟨F, Function.update st.1.node x node', Function.update st.1.weight x w'⟩, z')

def rmOrder {X : Type} [DecidableEq X] (P : List X) (F : Finset X) (cnt : X → ℕ × ℕ) : List X :=
  (P.filter (fun x => x ∉ F)).mergeSort (fun x y =>
    (cnt x).1 > (cnt y).1 ∨ ((cnt x).1 = (cnt y).1 ∧ P.idxOf x ≤ P.idxOf y))

lemma receiverMove_eq {N : ℕ} {X : Type} [DecidableEq X] (h : ℕ) (A : Finset (Fin N))
    (P : List X) (S : BisectReceiver X) (messages : X → List BisectMessage) :
    receiverMove h A P S messages =
      ((rmOrder P (rejectCounts N h P S messages) (fun x => (firstCount (messages x)).getD (0, 0))).foldl
        (rmStep S (rejectCounts N h P S messages) (fun x => (firstCount (messages x)).getD (0, 0)))
        (⟨rejectCounts N h P S messages, S.node, S.weight⟩,
          fun σ => ((interval (σ ++ [false])) ∩ A).card)).1 := by
  unfold receiverMove
  rfl

lemma fold_rmStep {X : Type} [DecidableEq X] (S : BisectReceiver X) (F : Finset X)
    (cnt : X → ℕ × ℕ) :
    ∀ (L : List X) (start : BisectReceiver X × (List Bool → ℕ)) (done : List X),
      start.1.F = F →
      (∀ z ∈ done, ∃ b, start.1.node z = S.node z ++ [b] ∧
        (start.1.weight z = (cnt z).1 ∨ start.1.weight z = (cnt z).2)) →
      (L.foldl (rmStep S F cnt) start).1.F = F ∧
      ∀ z ∈ done ++ L, ∃ b, (L.foldl (rmStep S F cnt) start).1.node z = S.node z ++ [b] ∧
        ((L.foldl (rmStep S F cnt) start).1.weight z = (cnt z).1 ∨
          (L.foldl (rmStep S F cnt) start).1.weight z = (cnt z).2)
  | [], start, done, hF, hd => by
    simp only [List.foldl_nil, List.append_nil]; exact ⟨hF, hd⟩
  | x :: L, start, done, hF, hd => by
    have := fold_rmStep S F cnt L (rmStep S F cnt start x) (done ++ [x]) (by simp [rmStep]) (by
      intro z hz
      by_cases hzx : z = x
      · subst hzx
        refine ⟨!decide (start.2 (S.node z) < (cnt z).1), by simp [rmStep], ?_⟩
        simp only [rmStep, Function.update_self]
        split_ifs <;> simp
      · have hz' : z ∈ done := by simpa [hzx] using hz
        obtain ⟨b, h1, h2⟩ := hd z hz'
        refine ⟨b, ?_, ?_⟩
        · simp [rmStep, Function.update_of_ne hzx, h1]
        · simpa [rmStep, Function.update_of_ne hzx] using h2)
    simpa [List.foldl_cons, List.append_assoc] using this

lemma receiverMove_spec {N : ℕ} {X : Type} [DecidableEq X] (h : ℕ) (A : Finset (Fin N))
    (P : List X) (S : BisectReceiver X) (messages : X → List BisectMessage) :
    (receiverMove h A P S messages).F = rejectCounts N h P S messages ∧
    ∀ x ∈ P, x ∉ (receiverMove h A P S messages).F → ∃ b l r,
      (receiverMove h A P S messages).node x = S.node x ++ [b] ∧
      firstCount (messages x) = some (l, r) ∧ l ≤ N / 2 ^ h ∧ r ≤ N / 2 ^ h ∧
      ((receiverMove h A P S messages).weight x = l ∨
        (receiverMove h A P S messages).weight x = r) := by
  rw [receiverMove_eq]
  obtain ⟨hF, hall⟩ := fold_rmStep S (rejectCounts N h P S messages)
    (fun x => (firstCount (messages x)).getD (0, 0))
    (rmOrder P (rejectCounts N h P S messages) (fun x => (firstCount (messages x)).getD (0, 0)))
    (⟨rejectCounts N h P S messages, S.node, S.weight⟩,
      fun σ => ((interval (σ ++ [false])) ∩ A).card) [] rfl (by simp)
  refine ⟨hF, ?_⟩
  intro x hx hxF
  rw [hF] at hxF
  have hmem : x ∈ rmOrder P (rejectCounts N h P S messages)
      (fun x => (firstCount (messages x)).getD (0, 0)) := by
    unfold rmOrder
    rw [List.mem_mergeSort]
    simp [hx, hxF]
  obtain ⟨b, hb1, hb2⟩ := hall x (by simpa using hmem)
  have hrej := hxF
  simp only [rejectCounts, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or,
    not_and] at hrej
  have hc := hrej.2 hx
  rcases hfc : firstCount (messages x) with _ | ⟨l, r⟩
  · simp [hfc] at hc
  · simp only [hfc, not_or, not_lt] at hc
    simp only [hfc, Option.getD_some] at hb2
    exact ⟨b, l, r, hb1, rfl, hc.1, hc.2.1, hb2⟩

lemma bisectState_zero {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n) :
    bisectState k q A P W adv 0 = initialReceiver A P := by
  simp [bisectState, bisectHistory]

lemma not_corruptAt_of_correct' {n : ℕ} {a : Corruptions n} {p : Party n} (h : IsCorrect a p)
    (r : ℕ) : ¬ IsCorruptAt a r p := by
  rintro ⟨s, hs, -⟩
  simp [IsCorrect] at h
  simp [h] at hs

lemma bisectState_succ {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∃ msgs, bisectState k q A P W adv (h + 1) =
      receiverMove (h + 1) A P (bisectState k q A P W adv h) msgs := by
  have hb : (((bisectHistory k q A P W adv h).getLast?.map BisectLayer.after).getD
      ⟨initialReceiver A P, fun _ => [], fun _ => []⟩).receiver = bisectState k q A P W adv h := by
    unfold bisectState
    rcases (bisectHistory k q A P W adv h).getLast? with _ | l <;> simp
  have e : bisectState k q A P W adv (h + 1) = (bisectLayer k h q A P W adv
      (bisectHistory k q A P W adv h) (((bisectHistory k q A P W adv h).getLast?.map
        BisectLayer.after).getD ⟨initialReceiver A P, fun _ => [], fun _ => []⟩)).after.receiver := by
    simp [bisectState, bisectHistory]
  rw [e]
  simp only [bisectLayer, if_neg (not_corruptAt_of_correct' hq _), hb]
  exact ⟨_, rfl⟩

lemma survivor_spec {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∀ x ∈ P, x ∉ (bisectState k q A P W adv h).F →
      ((bisectState k q A P W adv h).node x).length = h := by
  induction h with
  | zero => intro x _ _; simp [bisectState_zero, initialReceiver]
  | succ h ih =>
    intro x hx hxF
    obtain ⟨msgs, he⟩ := bisectState_succ k q A P W adv hq h
    rw [he] at hxF ⊢
    obtain ⟨hF, hs⟩ := receiverMove_spec (h + 1) A P (bisectState k q A P W adv h) msgs
    obtain ⟨b, l, r, hn, -⟩ := hs x hx hxF
    have : x ∉ (bisectState k q A P W adv h).F := by
      intro hc; apply hxF; rw [hF]; unfold rejectCounts; exact Finset.mem_union_left _ hc
    rw [hn, List.length_append, ih x hx this]; rfl

lemma survivor_weight {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∀ x ∈ P, x ∉ (bisectState k q A P W adv (h + 1)).F →
      (bisectState k q A P W adv (h + 1)).weight x ≤ n / 2 ^ (h + 1) := by
  intro x hx hxF
  obtain ⟨msgs, he⟩ := bisectState_succ k q A P W adv hq h
  rw [he] at hxF ⊢
  obtain ⟨-, hs⟩ := receiverMove_spec (h + 1) A P (bisectState k q A P W adv h) msgs
  obtain ⟨b, l, r, -, -, hl, hr, hw⟩ := hs x hx hxF
  rcases hw with hw | hw <;> rw [hw] <;> assumption

/-! Interval tree facts. -/

lemma foldl_sub {α : Type} (g : Finset α → Bool → Finset α) (hg : ∀ I b, g I b ⊆ I) :
    ∀ (σ : List Bool) (I : Finset α), σ.foldl g I ⊆ I
  | [], I => by simp
  | b :: σ, I => by
    simp only [List.foldl_cons]
    exact (foldl_sub g hg σ (g I b)).trans (hg I b)

lemma foldl_disj {α : Type} (g : Finset α → Bool → Finset α) (hg : ∀ I b, g I b ⊆ I)
    (hd : ∀ I, Disjoint (g I false) (g I true)) :
    ∀ (σ τ : List Bool) (I : Finset α), σ.length = τ.length → σ ≠ τ →
      Disjoint (σ.foldl g I) (τ.foldl g I)
  | [], [], _, _, h => absurd rfl h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: σ, b :: τ, I, hl, hne => by
    simp only [List.foldl_cons]
    by_cases hab : a = b
    · subst hab
      exact foldl_disj g hg hd σ τ (g I a) (by simpa using hl) (by simpa using hne)
    · refine Disjoint.mono (foldl_sub g hg σ _) (foldl_sub g hg τ _) ?_
      cases a <;> cases b <;> simp at hab
      · exact hd I
      · exact (hd I).symm

lemma interval_disjoint {n : ℕ} (σ τ : List Bool) (hl : σ.length = τ.length) (hne : σ ≠ τ) :
    Disjoint (interval (n := n) σ) (interval τ) := by
  unfold interval
  apply foldl_disj
  · intro I b
    simp only
    split_ifs
    · exact Finset.sdiff_subset
    · intro x hx
      rw [List.mem_toFinset] at hx
      have := List.mem_of_mem_take hx
      rw [List.mem_mergeSort] at this
      exact Finset.mem_toList.mp this
  · intro I
    simp only [Bool.false_eq_true, if_false, if_true]
    exact Finset.disjoint_sdiff
  · exact hl
  · exact hne

end EfronBroadcast.Main

open EfronBroadcast.Main in
/-- Claim 17, p. 12 (PDF p. 13). -/
theorem solution (k t : ℕ) (ht : t < 2 ^ k) (q : Party (2 ^ k))
    (A : Finset (Fin (2 ^ k))) (P : List (Party (2 ^ k)))
    (W : Party (2 ^ k) → Finset (Fin (2 ^ k))) (adv : BisectAdversary (2 ^ k))
    (ha : IsTBounded adv.corruptions t) (hi : SplitInput adv.corruptions A P W)
    (hq : IsCorrect adv.corruptions q) :
    let j := bisectOutput k q A P W adv
    (∀ p ∈ P, ∀ v, j p = some v → v ∉ A) ∧
    (∀ p ∈ P, ∀ p' ∈ P, ∀ v, j p = some v → j p' = some v → p = p') := by
  intro j
  have hjdef : j = bisectOutput k q A P W adv := rfl
  have hj : ∀ p v, j p = some v → p ∈ P ∧ p ∉ (bisectState k q A P W adv k).F ∧
      v ∈ interval ((bisectState k q A P W adv k).node p) := by
    intro p v hv
    simp only [hjdef, bisectOutput, leafOutput] at hv
    split_ifs at hv with hc
    exact ⟨hc.1, hc.2, Finset.mem_toList.mp (List.mem_of_mem_head? hv)⟩
  rcases k with _ | m
  · have hall : ∀ x y : Party (2 ^ 0), x = y := by
      intro x y
      apply Fin.ext
      have hx := x.isLt
      have hy := y.isLt
      simp only [pow_zero] at hx hy
      omega
    refine ⟨?_, ?_⟩
    · intro p hp v _ hvA
      have hpc : IsCorrect adv.corruptions p := by rw [hall p q]; exact hq
      have h1 := hi.2 p hp hpc
      have hP : 1 ≤ P.length := List.length_pos_of_mem hp
      have hW : (W p).card ≤ 1 := (Finset.card_le_univ _).trans (by simp)
      have hA : 1 ≤ A.card := Finset.card_pos.mpr ⟨v, hvA⟩
      omega
    · intro p _ p' _ _ _ _
      exact hall p p'
  · set S := bisectState (m + 1) q A P W adv (m + 1) with hS
    have hinv : ∀ x ∈ P, x ∉ S.F →
        ((P.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card : ℤ) ≤
          (S.weight x : ℤ) - (((interval (S.node x)) ∩ A).card : ℤ) :=
      interval_count_invariant (m + 1) t ht q A P W adv ha hi hq (m + 1) (by omega) le_rfl
    have hw : ∀ x ∈ P, x ∉ S.F → S.weight x ≤ 1 := by
      intro x hx hxF
      have := survivor_weight (m + 1) q A P W adv hq m x hx hxF
      rwa [Nat.div_self (by positivity)] at this
    have hlen := survivor_spec (m + 1) q A P W adv hq (m + 1)
    have hkey : ∀ x ∈ P, x ∉ S.F → ((interval (S.node x)) ∩ A).card = 0 ∧
        (P.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card ≤ 1 := by
      intro x hx hxF
      have h1 := hinv x hx hxF
      have h2 := hw x hx hxF
      have h3 : 1 ≤ (P.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card :=
        Finset.card_pos.mpr ⟨x, by simp [hx, hxF]⟩
      omega
    refine ⟨?_, ?_⟩
    · intro p _ v hv hvA
      obtain ⟨hp, hpF, hvI⟩ := hj p v hv
      have h0 := (hkey p hp hpF).1
      rw [Finset.card_eq_zero] at h0
      have : v ∈ (interval (S.node p)) ∩ A := Finset.mem_inter.mpr ⟨hvI, hvA⟩
      rw [h0] at this
      simp at this
    · intro p _ p' _ v hv hv'
      obtain ⟨hp, hpF, hvI⟩ := hj p v hv
      obtain ⟨hp', hpF', hvI'⟩ := hj p' v hv'
      by_contra hne
      by_cases hn : S.node p = S.node p'
      · have h1 := (hkey p hp hpF).2
        have h2 : 1 < (P.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node p)).card :=
          Finset.one_lt_card.mpr ⟨p, by simp [hp, hpF], p', by simp [hp', hpF', hn], hne⟩
        omega
      · have hd := interval_disjoint (n := 2 ^ (m + 1)) (S.node p) (S.node p')
          (by rw [hlen p hp hpF, hlen p' hp' hpF']) hn
        exact Finset.disjoint_left.mp hd hvI hvI'
