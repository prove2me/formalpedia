-- Prove2me | solution 1 for SmallBufferQueues.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:34.485411+00:00
-- url     : https://prove2.me/submissions/df0649b8-b4ff-460d-901d-4756330970e8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d8.hex_9e.Thm_SmallBufferQueues_stable_of_period_excess_bound
import Theorems.hex_8a.hex_28.Thm_SmallBufferQueues_exists_period_drift
import Theorems.hex_ba.hex_14.Thm_SmallBufferQueues_theorem_2

open SmallBufferQueues MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem period_change {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (ω : ℕ → Noise n m) (s T : ℕ) (b : Fin n → ℕ) :
    let X := fun t => ((∑ i, ((traj S π x ω t).queue i - b i) : ℕ) : ℝ)
    |X (s+T) - X s| ≤ (n*T : ℕ) := by
  let q := fun t i => (traj S π x ω t).queue i
  have pair (i : Fin n) (u : ℕ) : q (s+u) i ≤ q s i + u ∧ q s i ≤ q (s+u) i + u := by
    induction u with
    | zero => simp
    | succ u ih =>
      have h : q (s+u+1) i ≤ q (s+u) i + 1 ∧ q (s+u) i ≤ q (s+u+1) i + 1 := by
        dsimp only [q]
        rw [traj]
        simp only [step, afterArrival]
        split <;> split <;> omega
      change q (s+u+1) i ≤ q s i + (u+1) ∧ q s i ≤ q (s+u+1) i + (u+1)
      exact ⟨by omega, by omega⟩
  have addBound (t v : ℕ) (h : ∀ i, q t i ≤ q v i + T) :
      (∑ i, (q t i - b i)) ≤ (∑ i, (q v i - b i)) + n*T := by
    have hh (i : Fin n) : q t i - b i ≤ (q v i - b i) + T := by have := h i; omega
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  have hu := addBound (s+T) s fun i => (pair i T).1
  have hl := addBound s (s+T) fun i => (pair i T).2
  dsimp only
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast hl
  · rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : (∑ i, (q (s+T) i - b i)) ≤ n*T + ∑ i, (q s i - b i))

theorem solution {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable)
    (x₀ : State n m) (hcap : ∑ i, S.lam i < (1 / 3) * ∑ j, S.mu j)
    (hlam : ∀ i, S.lam i < 1 / 2) (hreg : ∀ i, HasLowRegretWHP S π x₀ i) :
    IsStable S π x₀ := by
  obtain ⟨T,b,α,β,ℱ,hT,hα,hβ,had,hdr⟩ := exists_period_drift S π hπ x₀ hcap hlam hreg
  let X := fun (k : ℕ) (ω : ℕ → Noise n m) =>
    ((∑ i, ((traj S π x₀ ω (k*T)).queue i - b i) : ℕ) : ℝ)
  change StronglyAdapted ℱ X at had
  let μ := pathLaw n m
  have : IsProbabilityMeasure μ := by dsimp [μ,pathLaw]; infer_instance
  let D : ℝ := (n*T : ℕ)
  let A : ℝ := ((∑ i, (x₀.queue i - b i) : ℕ) : ℝ)
  have h0 ω : X 0 ω = A := by simp [X,A,traj]
  have hinc k ω : |X (k+1) ω - X k ω| ≤ D := by
    simpa [X,D,Nat.add_mul] using period_change S π x₀ ω (k*T) T b
  have hnn k ω : 0 ≤ X k ω := Nat.cast_nonneg _
  have hm k : StronglyMeasurable (X k) := (had k).mono (ℱ.le k)
  have hx k : Integrable (X k) μ := by
    apply Integrable.of_bound (hm k).aestronglyMeasurable (A + ↑(n*(k*T)))
    filter_upwards with ω
    have hh := period_change S π x₀ ω 0 (k*T) b
    simp only [zero_add,traj] at hh
    change |X k ω - A| ≤ _ at hh
    rw [Real.norm_eq_abs,abs_of_nonneg (hnn k ω)]
    linarith [(abs_le.mp hh).2]
  let θ := D^4+1
  have hpow k ω : |X (k+1) ω - X k ω| ^ (4 : ℝ) ≤ θ := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hinc k ω) 4).trans (by dsimp [θ]; linarith)
  have hi k : Integrable (fun ω => |X (k+1) ω - X k ω| ^ (4 : ℝ)) μ := by
    apply Integrable.of_bound ((((hm (k+1)).sub (hm k)).measurable.abs.pow_const (4 : ℝ)).aestronglyMeasurable) θ
    · filter_upwards with ω
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hpow k ω
  obtain ⟨M,hM⟩ := theorem_2 α β θ 4 1 A hα hβ (by dsimp [θ]; positivity) (by norm_num)
    (by norm_num) (by norm_num)
  have hmoment := hM _ μ ℱ X had hnn (.of_forall fun ω => (h0 ω).le) hi hdr (fun k => by
    have h := condExp_mono (m := ℱ k) (hi k) (integrable_const θ (μ := μ)) (Filter.Eventually.of_forall (hpow k))
    rw [condExp_const (ℱ.le k)] at h
    exact h)
  apply stable_of_period_excess_bound S π x₀ T hT b M.toNNReal
  intro k
  have h := ENNReal.ofReal_le_ofReal (show ∫ ω, X k ω ∂μ ≤ M by simpa using hmoment k)
  rw [ofReal_integral_eq_lintegral_ofReal (hx k) (.of_forall (hnn k))] at h
  change _ ≤ ENNReal.ofReal M
  simpa only [X, μ, ENNReal.ofReal_natCast] using h
