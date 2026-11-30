-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.greedy_nested
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:49.961546+00:00
-- url     : https://prove2.me/submissions/97acae6f-f4d8-440e-a76d-71fc9c29534a

import Theorems.hex_cd.hex_c3.Thm_MLAMaxDelay_RandomizedTimer_connected_cut_inequalities
import Theorems.hex_6d.hex_75.Thm_MLAMaxDelay_RandomizedTimer_coverage_properties

open MLAMaxDelay.RandomizedTimer

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace RC_CUT6

variable {V : Type} [Fintype V] [DecidableEq V]

lemma tw_range' (p : ℕ → Bool) (N : ℕ) : ∀ s : ℕ,
    ((List.range' s N).takeWhile p).length ≤ N ∧
    (∀ q < ((List.range' s N).takeWhile p).length, p (s+q) = true) ∧
    (((List.range' s N).takeWhile p).length < N →
      p (s + ((List.range' s N).takeWhile p).length) = false) := by
  induction N with
  | zero => intro s; simp
  | succ N ih =>
    intro s
    rw [List.range'_succ]
    by_cases hp : p s = true
    · rw [List.takeWhile_cons_of_pos hp]
      obtain ⟨h1, h2, h3⟩ := ih (s+1)
      simp only [List.length_cons]
      refine ⟨by omega, ?_, ?_⟩
      · intro q hq
        rcases q with _ | q
        · simpa using hp
        · have := h2 q (by omega)
          rw [show s + (q+1) = s + 1 + q by omega]; exact this
      · intro hlt
        have := h3 (by omega)
        rw [show s + (((List.range' (s + 1) N).takeWhile p).length + 1) =
          s + 1 + ((List.range' (s + 1) N).takeWhile p).length by omega]
        exact this
    · rw [List.takeWhile_cons_of_neg hp]
      simp only [List.length_nil]
      refine ⟨by omega, by intro q hq; omega, ?_⟩
      intro _
      simpa using hp

noncomputable def nxt (T : WeightedTree V) (I : Input V) (θ : ℝ) (n i : ℕ) : ℕ := by
  classical
  exact i + ((List.range (n-i)).takeWhile
        (fun q => decide (Connected T I θ i (i+q+1)))).length

lemma greedy_succ (T : WeightedTree V) (I : Input V) (θ : ℝ) (n f i : ℕ) :
    greedyFrom T I θ n (f+1) i =
      if i < n then (i, nxt T I θ n i) :: greedyFrom T I θ n f (nxt T I θ n i) else [] := by
  rfl

lemma greedy_ge (T : WeightedTree V) (I : Input V) (θ : ℝ) (n f i : ℕ) (h : n ≤ i) :
    greedyFrom T I θ n f i = [] := by
  cases f with
  | zero => rfl
  | succ f => rw [greedy_succ, if_neg (by omega)]

lemma conn_down {T : WeightedTree V} {I : Input V} {θ : ℝ} {i m m' : ℕ}
    (h : Connected T I θ i m) (hm : m' ≤ m) : Connected T I θ i m' := by
  intro r hr
  rw [Finset.mem_Ioo] at hr
  exact h r (Finset.mem_Ioo.2 ⟨hr.1, by omega⟩)

lemma conn_succ (T : WeightedTree V) (I : Input V) (θ : ℝ) (i : ℕ) :
    Connected T I θ i (i+1) := by
  intro r hr
  rw [Finset.mem_Ioo] at hr
  omega

lemma H_mono (T : WeightedTree V) (I : Input V) {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) (i j : ℕ) :
    intervalH T I θ₁ i j ≤ intervalH T I θ₂ i j := by
  unfold intervalH
  have hC : 0 ≤ intervalC T I i j := (coverage_properties T I).2.1 _
  nlinarith

lemma conn_mono {T : WeightedTree V} {I : Input V} {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) {i m : ℕ}
    (h : Connected T I θ₁ i m) : Connected T I θ₂ i m := by
  intro r hr
  exact (h r hr).trans (H_mono T I h12 i r)

lemma nxt_props (T : WeightedTree V) (I : Input V) (θ : ℝ) {n i : ℕ} (hi : i < n) :
    i < nxt T I θ n i ∧ nxt T I θ n i ≤ n ∧ Connected T I θ i (nxt T I θ n i) ∧
      ∀ m, nxt T I θ n i < m → m ≤ n → ¬ Connected T I θ i m := by
  classical
  have key := tw_range' (fun q => decide (Connected T I θ i (i+q+1))) (n-i) 0
  rw [← List.range_eq_range'] at key
  have hnx : nxt T I θ n i = i + ((List.range (n-i)).takeWhile
        (fun q => decide (Connected T I θ i (i+q+1)))).length := by
    unfold nxt; congr
  rw [hnx]
  generalize ((List.range (n-i)).takeWhile
        (fun q => decide (Connected T I θ i (i+q+1)))).length = L at key ⊢
  obtain ⟨h1, h2, h3⟩ := key
  have hL : 1 ≤ L := by
    by_contra h0
    have := h3 (by omega)
    simp only [Nat.zero_add, decide_eq_false_iff_not] at this
    have h0' : L = 0 := by omega
    subst h0'
    exact this (conn_succ T I θ i)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have := h2 (L-1) (by omega)
    simp only [Nat.zero_add, decide_eq_true_eq] at this
    rwa [show i + (L-1) + 1 = i + L by omega] at this
  · intro m hm1 hm2 hc
    have := h3 (by omega)
    simp only [Nat.zero_add, decide_eq_false_iff_not] at this
    exact this (conn_down hc (by omega))

/-- Lemma A: a θ₁-block starting inside the θ₂-block `[i,v)` ends no later than `v`. -/
lemma lemA (T : WeightedTree V) (I : Input V) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂)
    (h1 : θ₂ ≤ 1) {n i m : ℕ} (hn : n = (epochs I).length) (hi : i < n) (him : i ≤ m)
    (hmv : m < nxt T I θ₂ n i) : nxt T I θ₁ n m ≤ nxt T I θ₂ n i := by
  obtain ⟨hv1, hv2, hv3, hv4⟩ := nxt_props T I θ₂ hi
  have hm : m < n := by omega
  obtain ⟨hu1, hu2, hu3, -⟩ := nxt_props T I θ₁ hm
  by_contra hcon
  apply hv4 (nxt T I θ₁ n m) (by omega) hu2
  intro r hr
  rw [Finset.mem_Ioo] at hr
  by_cases hrm : r ≤ m
  · exact hv3 r (Finset.mem_Ioo.2 ⟨hr.1, by omega⟩)
  · have hA := hu3 r (Finset.mem_Ioo.2 ⟨by omega, hr.2⟩)
    have hB := H_mono T I h12 m r
    have hC := (connected_cut_inequalities T I θ₂ (by linarith) h1 i r hr.1 (by omega)).1 m him
      (by omega) (conn_down hv3 (by omega))
    linarith

lemma lemB (T : WeightedTree V) (I : Input V) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂)
    (h1 : θ₂ ≤ 1) {n i : ℕ} (hn : n = (epochs I).length) (hi : i < n) :
    ∀ d m f, nxt T I θ₂ n i - m = d → i ≤ m → m ≤ nxt T I θ₂ n i → n - m ≤ f →
      ∃ A f', greedyFrom T I θ₁ n f m = A ++ greedyFrom T I θ₁ n f' (nxt T I θ₂ n i) ∧
        PartitionsInterval m (nxt T I θ₂ n i) A ∧ n - nxt T I θ₂ n i ≤ f' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m f hd him hmv hf
    rcases Nat.eq_or_lt_of_le hmv with heq | hlt
    · refine ⟨[], f, by simp [heq], ?_, by rw [← heq]; exact hf⟩
      simp only [PartitionsInterval]; exact heq
    · have hv2 := (nxt_props T I θ₂ hi).2.1
      have hm : m < n := by omega
      obtain ⟨hu1, hu2, -, -⟩ := nxt_props T I θ₁ hm
      have hA := lemA T I h0 h12 h1 hn hi him hlt
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [greedy_succ, if_pos hm]
      obtain ⟨A', f', hA', hP, hf'⟩ := ih (nxt T I θ₂ n i - nxt T I θ₁ n m) (by omega)
        (nxt T I θ₁ n m) g rfl (by omega) hA (by omega)
      refine ⟨(m, nxt T I θ₁ n m) :: A', f', by rw [hA']; rfl, ?_, hf'⟩
      exact ⟨rfl, hu1, hA, hP⟩

lemma coarse (T : WeightedTree V) (I : Input V) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂)
    (h1 : θ₂ ≤ 1) {n : ℕ} (hn : n = (epochs I).length) :
    ∀ d i f₁ f₂, n - i = d → n - i ≤ f₁ → n - i ≤ f₂ →
      ConsecutiveCoarsening (greedyFrom T I θ₁ n f₁ i) (greedyFrom T I θ₂ n f₂ i) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i f₁ f₂ hd hf₁ hf₂
    by_cases hi : i < n
    · obtain ⟨hv1, hv2, -, -⟩ := nxt_props T I θ₂ hi
      obtain ⟨A, f', hA, hP, hf'⟩ := lemB T I h0 h12 h1 hn hi (nxt T I θ₂ n i - i) i f₁ rfl
        le_rfl hv1.le hf₁
      obtain ⟨g₂, rfl⟩ : ∃ g, f₂ = g + 1 := ⟨f₂ - 1, by omega⟩
      rw [hA, greedy_succ, if_pos hi]
      obtain ⟨gs, hflat, hlen, hgs⟩ := ih (n - nxt T I θ₂ n i) (by omega) (nxt T I θ₂ n i) f' g₂
        rfl hf' (by omega)
      have hAne : A ≠ [] := by
        rintro rfl
        simp only [PartitionsInterval] at hP
        omega
      refine ⟨A :: gs, by simp [hflat], by simp [hlen], ?_⟩
      intro k
      rcases k with ⟨k, hk⟩
      rcases k with _ | k
      · exact ⟨hAne, hP⟩
      · have := hgs ⟨k, by simpa using hk⟩
        simpa using this
    · rw [greedy_ge T I θ₁ n f₁ i (by omega), greedy_ge T I θ₂ n f₂ i (by omega)]
      exact ⟨[], rfl, rfl, fun k => k.elim0⟩

end RC_CUT6

open RC_CUT6 in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ₁ θ₂ : ℝ)
    (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h1 : θ₂ ≤ 1) :
    ConsecutiveCoarsening (greedyPartition T I θ₁) (greedyPartition T I θ₂) := by
  unfold greedyPartition
  exact coarse T I h0 h12 h1 rfl _ 0 _ _ rfl (by omega) (by omega)
