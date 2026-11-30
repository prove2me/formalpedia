-- Prove2me | solution 1 for ProcessingNetworks.DTMCFoster.theorem_C_27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:03:27.815049+00:00
-- url     : https://prove2.me/submissions/4bfef6e2-6483-482d-a193-af1eee60aff4

import Definitions.hex_d0.hex_f6.Def_KellyStochasticNetworks_MaxWeight_Chain
import Theorems.hex_2b.hex_76.Thm_KellyStochasticNetworks_MaxWeight_foster_lyapunov

open scoped ENNReal NNReal
open Classical

namespace DTMCF27
open KellyStochasticNetworks.MaxWeight

variable {S : Type*} (P : Chain S)

/-- Truncated expected hitting time of `K` (counted from time `0`). -/
noncomputable def Gs (K : Set S) (n : ℕ) (j : S) : ℝ≥0∞ :=
  if j ∈ K then 0 else ∑ m ∈ Finset.range n, avoidProbability P K m j

lemma range_succ_eq (K : Set S) (n : ℕ) (j : S) :
    ∑ m ∈ Finset.range (n + 1), avoidProbability P K m j =
      1 + ∑' k, P j k * Gs P K n k := by
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  simp only [avoidProbability]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr (fun k => ?_)
  unfold Gs
  split_ifs with hk
  · simp
  · rw [Finset.mul_sum]

lemma Gs_succ (K : Set S) (n : ℕ) (j : S) :
    Gs P K (n + 1) j = if j ∈ K then 0 else 1 + ∑' k, P j k * Gs P K n k := by
  have h := range_succ_eq P K n j
  unfold Gs at h ⊢
  split_ifs with hj
  · rfl
  · exact h

lemma Gs_zero (K : Set S) (j : S) : Gs P K 0 j = 0 := by
  unfold Gs; split_ifs <;> simp

lemma Gs_mem (K : Set S) (n : ℕ) {j : S} (hj : j ∈ K) : Gs P K n j = 0 := by
  unfold Gs; rw [if_pos hj]

lemma meanReturn_eq (K : Set S) (i : S) :
    meanReturn P K i = 1 + ∑' k, P i k * ⨆ n, Gs P K n k := by
  unfold meanReturn
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [avoidProbability]
  congr 1
  rw [ENNReal.tsum_comm]
  refine tsum_congr (fun k => ?_)
  by_cases hk : k ∈ K
  · simp [hk, Gs]
  · simp only [hk, if_false, Gs, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_eq_iSup_nat]

lemma iSup_Gs_of_not_mem (K : Set S) {i : S} (hi : i ∉ K) :
    (⨆ n, Gs P K n i) = meanReturn P K i := by
  unfold meanReturn Gs
  simp only [hi, if_false]
  rw [ENNReal.tsum_eq_iSup_nat]

lemma Gs_mono (K : Set S) : ∀ n j, Gs P K n j ≤ Gs P K (n + 1) j := by
  intro n
  induction n with
  | zero => intro j; rw [Gs_zero]; exact zero_le
  | succ n ih =>
    intro j
    rw [Gs_succ P K n j, Gs_succ P K (n + 1) j]
    split_ifs
    · exact le_rfl
    · gcongr with k
      exact ih k

lemma Gs_mono' (K : Set S) {m n : ℕ} (h : m ≤ n) (j : S) : Gs P K m j ≤ Gs P K n j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Gs_mono P K _ j)

lemma Gs_le (K : Set S) : ∀ n j, Gs P K n j ≤ n := by
  intro n
  induction n with
  | zero => intro j; rw [Gs_zero]; simp
  | succ n ih =>
    intro j
    rw [Gs_succ]
    split_ifs
    · exact zero_le
    · calc 1 + ∑' k, P j k * Gs P K n k ≤ 1 + ∑' k, P j k * (n : ℝ≥0∞) := by
            gcongr with k; exact ih k
        _ = 1 + n := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ = ((n + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

lemma tsum_delta (j : S) (f : S → ℝ≥0∞) :
    ∑' k, (if j = k then (1:ℝ≥0∞) else 0) * f k = f j := by
  have : ∀ k, (if j = k then (1:ℝ≥0∞) else 0) * f k = if k = j then f k else 0 := by
    intro k; by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [this]; exact tsum_ite_eq j f

lemma tp_succ_mul (N : ℕ) (j : S) (f : S → ℝ≥0∞) :
    ∑' k, transitionPower P (N + 1) j k * f k =
      ∑' l, P j l * ∑' k, transitionPower P N l k * f k := by
  simp only [transitionPower, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

/-- `N`-step expansion of the truncated hitting times: `T⁰ ∧ (m+N) ≤ N + (T⁰ ∧ m) ∘ θ_N`. -/
lemma expand (K : Set S) : ∀ N m j,
    Gs P K (m + N) j ≤ N + ∑' k, transitionPower P N j k * Gs P K m k := by
  intro N
  induction N with
  | zero =>
    intro m j
    simp only [transitionPower, add_zero, Nat.cast_zero, zero_add]
    rw [tsum_delta]
  | succ N ih =>
    intro m j
    rw [← add_assoc, Gs_succ, tp_succ_mul]
    split_ifs with hj
    · exact zero_le
    · calc 1 + ∑' k, P j k * Gs P K (m + N) k
          ≤ 1 + ∑' k, P j k * (N + ∑' l, transitionPower P N k l * Gs P K m l) := by
            gcongr with k; exact ih m k
        _ = 1 + N + ∑' k, P j k * ∑' l, transitionPower P N k l * Gs P K m l := by
            simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            ring
        _ = ((N + 1 : ℕ) : ℝ≥0∞) +
              ∑' k, P j k * ∑' l, transitionPower P N k l * Gs P K m l := by
            push_cast; ring

section drift_condition

variable (b : ℝ≥0) (C : Set S) (n : S → ℕ) (hn : ∀ x, 1 ≤ n x) (V : S → ℝ≥0)
    (hdrift : ∀ x, (∑' y, transitionPower P (n x) x y * (V y : ℝ≥0∞)) + (n x : ℝ≥0∞) ≤
      V x + C.indicator (fun _ => (b : ℝ≥0∞)) x)
include hn hdrift

/-- The truncated hitting times of `C` are dominated by `V`. -/
lemma Gs_le_V : ∀ N x, Gs P C N x ≤ V x := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x
    by_cases hx : x ∈ C
    · rw [Gs_mem P C N hx]; exact zero_le
    have hd := hdrift x
    rw [Set.indicator_of_notMem hx, add_zero] at hd
    by_cases hN : N ≤ n x
    · calc Gs P C N x ≤ N := Gs_le P C N x
        _ ≤ n x := by exact_mod_cast hN
        _ ≤ _ := le_trans le_add_self hd
    · push Not at hN
      have hk : N = (N - n x) + n x := by omega
      have hlt : N - n x < N := by have := hn x; omega
      calc Gs P C N x = Gs P C ((N - n x) + n x) x := by rw [← hk]
        _ ≤ n x + ∑' k, transitionPower P (n x) x k * Gs P C (N - n x) k := expand P C _ _ _
        _ ≤ n x + ∑' k, transitionPower P (n x) x k * (V k : ℝ≥0∞) := by
            gcongr with k; exact ih _ hlt k
        _ ≤ _ := by rw [add_comm]; exact hd

/-- Kernel form of Lemma C.25 with `f ≡ 1` for the sampled chain: `E_x(T_C) ≤ V(x) + b 1_C(x)`. -/
lemma meanReturn_le : ∀ x, meanReturn P C x ≤ V x + C.indicator (fun _ => (b : ℝ≥0∞)) x := by
  intro x
  obtain ⟨m, hm⟩ : ∃ m, n x = m + 1 := ⟨n x - 1, by have := hn x; omega⟩
  have key : ∀ N, ∑ i ∈ Finset.range (N + 1), avoidProbability P C i x ≤
      V x + C.indicator (fun _ => (b : ℝ≥0∞)) x := by
    intro N
    rw [range_succ_eq]
    calc 1 + ∑' k, P x k * Gs P C N k ≤ 1 + ∑' k, P x k * Gs P C (N + m) k := by
          gcongr with k; exact Gs_mono' P C (by omega) k
      _ ≤ 1 + ∑' k, P x k * (m + ∑' l, transitionPower P m k l * Gs P C N l) := by
          gcongr with k; exact expand P C m N k
      _ = ((m + 1 : ℕ) : ℝ≥0∞) + ∑' l, transitionPower P (m + 1) x l * Gs P C N l := by
          rw [tp_succ_mul]
          simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          push_cast; ring
      _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) + ∑' l, transitionPower P (m + 1) x l * (V l : ℝ≥0∞) := by
          gcongr with l; exact Gs_le_V P b C n hn V hdrift N l
      _ ≤ _ := by rw [add_comm, ← hm]; exact hdrift x
  unfold meanReturn
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le (fun N => le_trans ?_ (key N))
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ N))

end drift_condition

/-- Real drift of `toReal ∘ g` for a finite `g` with finite one-step mean. -/
lemma drift_toReal (g : S → ℝ≥0∞) (hg : ∀ k, g k ≠ ⊤) (x : S)
    (hs : ∑' k, P x k * g k ≠ ⊤) :
    DriftIntegrable P (fun k => (g k).toReal) x ∧
      drift P (fun k => (g k).toReal) x = (∑' k, P x k * g k).toReal - (g x).toReal := by
  have hne : ∀ k, P x k ≠ ⊤ := PMF.apply_ne_top (P x)
  have hs1 : Summable (fun k => (P x k).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum1 : ∑' k, (P x k).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq hne, PMF.tsum_coe, ENNReal.toReal_one]
  have hf1eq : ∀ k, (P x k).toReal * (g k).toReal = (P x k * g k).toReal := fun k =>
    (ENNReal.toReal_mul).symm
  have hf1 : Summable (fun k => (P x k).toReal * (g k).toReal) := by
    simp only [hf1eq]; exact ENNReal.summable_toReal hs
  have hsumf1 : ∑' k, (P x k).toReal * (g k).toReal = (∑' k, P x k * g k).toReal := by
    simp only [hf1eq]
    exact (ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (hne k) (hg k))).symm
  have hdiff : Summable (fun k => (P x k).toReal * ((g k).toReal - (g x).toReal)) :=
    (hf1.sub (hs1.mul_right (g x).toReal)).congr (fun k => by ring)
  refine ⟨?_, ?_⟩
  · unfold DriftIntegrable
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (fun k => ?_) (hf1.add (hs1.mul_right (g x).toReal))
    have h1 : |(g k).toReal - (g x).toReal| ≤ (g k).toReal + (g x).toReal := by
      rw [abs_le]; constructor <;> linarith [(g k).toReal_nonneg, (g x).toReal_nonneg]
    have := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := P x k))
    linarith
  · unfold drift
    rw [tsum_congr (fun k => by ring : ∀ k, (P x k).toReal * ((g k).toReal - (g x).toReal) =
      (P x k).toReal * (g k).toReal - (P x k).toReal * (g x).toReal)]
    rw [hf1.tsum_sub (hs1.mul_right _), tsum_mul_right, hsum1, hsumf1, one_mul]

theorem main {S : Type*} [Countable S] (P : Chain S) (hirr : Irreducible P)
    (b : ℝ≥0) (hb : 0 < b) (C : Set S) (hC : C.Finite)
    (n : S → ℕ) (hn : ∀ x, 1 ≤ n x) (V : S → ℝ≥0)
    (hdrift : ∀ x, (∑' y, transitionPower P (n x) x y * (V y : ℝ≥0∞)) + (n x : ℝ≥0∞) ≤
      V x + C.indicator (fun _ => (b : ℝ≥0∞)) x) :
    PositiveRecurrent P := by
  rcases isEmpty_or_nonempty S with hS | hS
  · intro i; exact (IsEmpty.false i).elim
  set g : S → ℝ≥0∞ := fun k => ⨆ N, Gs P C N k with hgdef
  have hgV : ∀ k, g k ≤ V k := fun k => iSup_le (fun N => Gs_le_V P b C n hn V hdrift N k)
  have hgfin : ∀ k, g k ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.coe_ne_top (hgV k)
  have hmr : ∀ x, 1 + ∑' k, P x k * g k ≤ V x + C.indicator (fun _ => (b : ℝ≥0∞)) x := by
    intro x
    rw [← meanReturn_eq]
    exact meanReturn_le P b C n hn V hdrift x
  have hind : ∀ x, C.indicator (fun _ => (b : ℝ≥0∞)) x ≤ b := by
    intro x; by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hsfin : ∀ x, ∑' k, P x k * g k ≠ ⊤ := by
    intro x
    have h := (le_add_self).trans ((hmr x).trans (add_le_add_right (hind x) _))
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) h
  set K := hC.toFinset
  have hK : ∀ i, i ∈ K ↔ i ∈ C := fun i => hC.mem_toFinset
  set L : S → ℝ := fun k => (g k).toReal
  set b' : ℝ := (∑ i ∈ K, (V i : ℝ)) + b
  have hfl := foster_lyapunov P hirr L (fun i => ENNReal.toReal_nonneg) 1 b' one_pos K
    (fun i => (drift_toReal P g hgfin i (hsfin i)).1) (fun i => ?_)
  · exact hfl.2
  rw [(drift_toReal P g hgfin i (hsfin i)).2]
  by_cases hi : i ∈ C
  · rw [if_pos ((hK i).2 hi)]
    have hgi : g i = 0 := by
      simp only [hgdef]; exact ENNReal.iSup_eq_zero.2 (fun N => Gs_mem P C N hi)
    rw [hgi, ENNReal.toReal_zero, sub_zero]
    have h1 := hmr i
    rw [Set.indicator_of_mem hi] at h1
    have h2 : (1 + ∑' k, P i k * g k).toReal ≤ ((V i : ℝ≥0∞) + b).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) h1
    rw [ENNReal.toReal_add ENNReal.one_ne_top (hsfin i),
      ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top] at h2
    simp only [ENNReal.toReal_one, ENNReal.coe_toReal] at h2
    have h3 : (V i : ℝ) ≤ ∑ j ∈ K, (V j : ℝ) :=
      Finset.single_le_sum (f := fun j => (V j : ℝ)) (fun j _ => NNReal.coe_nonneg _)
        ((hK i).2 hi)
    linarith
  · rw [if_neg (fun h => hi ((hK i).1 h))]
    have heq : g i = 1 + ∑' k, P i k * g k := by
      simp only [hgdef]
      rw [iSup_Gs_of_not_mem P C hi, meanReturn_eq]
    have : (g i).toReal = 1 + (∑' k, P i k * g k).toReal := by
      rw [heq, ENNReal.toReal_add ENNReal.one_ne_top (hsfin i), ENNReal.toReal_one]
    linarith

end DTMCF27

open scoped ENNReal NNReal
open KellyStochasticNetworks.MaxWeight in
theorem solution {S : Type*} [Countable S] (P : Chain S) (hirr : Irreducible P)
    (b : ℝ≥0) (hb : 0 < b) (C : Set S) (hC : C.Finite)
    (n : S → ℕ) (hn : ∀ x, 1 ≤ n x) (V : S → ℝ≥0)
    (hdrift : ∀ x, (∑' y, transitionPower P (n x) x y * (V y : ℝ≥0∞)) + (n x : ℝ≥0∞) ≤
      V x + C.indicator (fun _ => (b : ℝ≥0∞)) x) :
    PositiveRecurrent P :=
  DTMCF27.main P hirr b hb C hC n hn V hdrift
