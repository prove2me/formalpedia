-- Prove2me | solution 1 for TriFreeEst247.Aux.compression
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:16.425945+00:00
-- url     : https://prove2.me/submissions/62045ed3-72a7-4ed9-abe0-d4c214db4a86

import Mathlib
import Definitions.hex_e3.hex_d9.Def_TriFreeEst247_Main_BlockUpdates

open TriFreeEst247.Main

namespace FCComp

variable {n : ℕ}

lemma rep_iff {P : Fin n → Fin n → Prop} (hP : ∀ x y, P x y → P y x) (x y : Fin n) :
    (∃ x' y', s(x, y) = s(x', y') ∧ P x' y') ↔ P x y := by
  constructor
  · rintro ⟨x', y', h, hp⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · exact hP _ _ hp
  · intro h; exact ⟨x, y, rfl, h⟩

lemma mem_mono {L : ℕ} (G : Graph n) (c : Fin n → Fin L) (x y : Fin n) :
    s(x, y) ∈ monochromatic G c ↔ s(x, y) ∈ edges G ∧ c x = c y := by
  unfold monochromatic
  rw [Finset.mem_filter, rep_iff (P := fun a b => c a = c b) (fun a b h => h.symm)]

lemma mem_colored {L : ℕ} (G : Graph n) (c : Fin n → Fin L) (x y : Fin n) :
    s(x, y) ∈ coloredEdges G c ↔ s(x, y) ∈ edges G ∧ c x ≠ c y := by
  unfold coloredEdges
  rw [Finset.mem_sdiff, mem_mono]; tauto

lemma mem_block {L : ℕ} (G : Graph n) (c : Fin n → Fin L) (i : Fin L) (x y : Fin n) :
    s(x, y) ∈ edgeBlock G c i ↔ s(x, y) ∈ coloredEdges G c ∧ blockIndex (c x) (c y) = i := by
  unfold edgeBlock
  rw [Finset.mem_filter, rep_iff (P := fun a b => blockIndex (c a) (c b) = i)]
  intro a b h; simpa [blockIndex, add_comm] using h

lemma sd_symm {t : ℕ} (H : EdgeSet n) (u : Fin t → Fin n) (x y : Fin n) :
    sampledDensity H u x y = sampledDensity H u y x := by
  unfold sampledDensity
  congr 1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases h1 : s(x, u q) ∈ H <;> by_cases h2 : s(y, u q) ∈ H <;> simp [h1, h2]

lemma mem_update {L t : ℕ} (G : Graph n) (lam : ℝ) (c : Fin n → Fin L) (i : Fin L)
    (H : EdgeSet n) (u : Fin t → Fin n) (x y : Fin n) :
    s(x, y) ∈ update G lam c i H u ↔
      (s(x, y) ∈ H ∧ s(x, y) ∉ edgeBlock G c i) ∨
      (s(x, y) ∈ edgeBlock G c i ∧ lam * sampledDensity H u x y ≤ 1) := by
  unfold update
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
    rep_iff (P := fun a b => lam * sampledDensity H u a b ≤ 1)]
  intro a b h; rwa [sd_symm]

lemma update_sub {L t : ℕ} (G : Graph n) (lam : ℝ) (c : Fin n → Fin L) (i : Fin L)
    (H : EdgeSet n) (u : Fin t → Fin n) (hH : H ⊆ coloredEdges G c) :
    update G lam c i H u ⊆ coloredEdges G c := by
  intro e he
  unfold update at he
  rcases Finset.mem_union.1 he with h | h
  · exact hH (Finset.mem_sdiff.1 h).1
  · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1 |> fun h' => by
      unfold edgeBlock at h; exact (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1

lemma retained_sub (G : Graph n) (lam η : ℝ)
    (c : Fin n → Fin (colorCount η)) (Dstar : EdgeSet n)
    (u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) (k : ℕ) :
    retainedAfter G lam η c Dstar u k ⊆ coloredEdges G c := by
  induction k with
  | zero =>
    intro e he
    simp only [retainedAfter] at he
    unfold coloredEdges
    rw [Finset.mem_sdiff] at he ⊢
    exact ⟨he.1, fun h => he.2 (Finset.mem_union_right _ h)⟩
  | succ k ih =>
    simp only [retainedAfter]
    split_ifs with h
    · exact update_sub _ _ _ _ _ _ ih
    · exact ih

lemma later (G : Graph n) (lam η : ℝ)
    (c : Fin n → Fin (colorCount η)) (Dstar : EdgeSet n)
    (u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) (x y : Fin n)
    (i : Fin (colorCount η)) (hb : s(x, y) ∈ edgeBlock G c i) :
    ∀ k, i.val + 1 ≤ k →
      (s(x, y) ∈ retainedAfter G lam η c Dstar u k ↔
        s(x, y) ∈ retainedAfter G lam η c Dstar u (i.val + 1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    simp only [retainedAfter]
    split_ifs with h
    · rw [mem_update]
      have hne : s(x, y) ∉ edgeBlock G c ⟨k, h⟩ := by
        intro h2
        rw [mem_block] at hb h2
        have : i = ⟨k, h⟩ := hb.2.symm.trans h2.2
        have := congrArg Fin.val this
        simp at this; omega
      tauto
    · rfl

lemma at_stage (G : Graph n) (lam η : ℝ)
    (c : Fin n → Fin (colorCount η)) (Dstar : EdgeSet n)
    (u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) (x y : Fin n)
    (i : Fin (colorCount η)) (hb : s(x, y) ∈ edgeBlock G c i) :
    s(x, y) ∈ retainedAfter G lam η c Dstar u (i.val + 1) ↔
      lam * sampledDensity (retainedAfter G lam η c Dstar u i.val) (u i) x y ≤ 1 := by
  simp only [retainedAfter, dif_pos i.isLt]
  rw [mem_update]
  simp only [Fin.eta]
  tauto

lemma decode_symm (lam η : ℝ) (e : Bool) (a b : Label lam η) :
    decode lam η e b a = decode lam η e a b := by
  unfold decode blockIndex
  rw [add_comm b.1 a.1]
  have hs : (∑ q, if (b.2 (a.1 + b.1) q && a.2 (a.1 + b.1) q) = true then (1:ℝ) else 0) =
      ∑ q, if (a.2 (a.1 + b.1) q && b.2 (a.1 + b.1) q) = true then (1:ℝ) else 0 :=
    Finset.sum_congr rfl (fun q _ => by rw [Bool.and_comm])
  rw [hs]; congr 1; rw [decide_eq_decide, eq_comm]

end FCComp

open FCComp in
theorem solution {n : ℕ} (G : Graph n) (lam η : ℝ)
    (c : Fin n → Fin (colorCount η)) (Dstar : EdgeSet n)
    (u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) :
    finalDeletion G lam η c Dstar u =
      decodedDeletion G lam η (fun x => (c x, fun j q =>
        decide (s(x, u j q) ∈ retainedAfter G lam η c Dstar u j.val))) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
  unfold finalDeletion decodedDeletion
  rw [Finset.mem_sdiff, Finset.mem_filter]
  rw [rep_iff (P := fun a b => decode lam η true
      (c a, fun j q => decide (s(a, u j q) ∈ retainedAfter G lam η c Dstar u j.val))
      (c b, fun j q => decide (s(b, u j q) ∈ retainedAfter G lam η c Dstar u j.val)) = true)]
  · constructor
    · rintro ⟨he, hr⟩
      refine ⟨he, ?_⟩
      by_cases hc : c x = c y
      · simp [decode, hc]
      · have hcol : s(x, y) ∈ coloredEdges G c := (mem_colored G c x y).2 ⟨he, hc⟩
        have hb : s(x, y) ∈ edgeBlock G c (blockIndex (c x) (c y)) := (mem_block G c _ x y).2 ⟨hcol, rfl⟩
        have hL : (blockIndex (c x) (c y)).val + 1 ≤ colorCount η := (blockIndex (c x) (c y)).isLt
        rw [later G lam η c Dstar u x y _ hb _ hL, at_stage G lam η c Dstar u x y _ hb] at hr
        push Not at hr
        simp only [decode, Bool.true_and, decide_eq_true_eq, hc, false_or]
        unfold sampledDensity at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [gt_iff_lt, div_mul_eq_mul_div, mul_div_assoc]
        exact hr
    · rintro ⟨he, hd⟩
      refine ⟨he, fun hr => ?_⟩
      by_cases hc : c x = c y
      · have := retained_sub G lam η c Dstar u _ hr
        rw [mem_colored] at this; exact this.2 hc
      · have hcol : s(x, y) ∈ coloredEdges G c := (mem_colored G c x y).2 ⟨he, hc⟩
        have hb : s(x, y) ∈ edgeBlock G c (blockIndex (c x) (c y)) := (mem_block G c _ x y).2 ⟨hcol, rfl⟩
        have hL : (blockIndex (c x) (c y)).val + 1 ≤ colorCount η := (blockIndex (c x) (c y)).isLt
        rw [later G lam η c Dstar u x y _ hb _ hL, at_stage G lam η c Dstar u x y _ hb] at hr
        simp only [decode, Bool.true_and, decide_eq_true_eq, hc, false_or] at hd
        unfold sampledDensity at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        rw [gt_iff_lt, div_mul_eq_mul_div, mul_div_assoc] at hd
        linarith
  · intro a b h
    rw [decode_symm]; exact h
