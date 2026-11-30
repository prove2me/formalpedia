-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec4_upper_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:44:04.330462+00:00
-- url     : https://prove2.me/submissions/2d3a78c8-c243-4a07-8707-be86f0a956d5

import Theorems.hex_31.hex_8d.Thm_IdentityTesting39_ExactRadius_up_poisson_stats
import Theorems.hex_e4.hex_8f.Thm_IdentityTesting39_ExactRadius_up_gradient_bounds
import Theorems.hex_10.hex_61.Thm_IdentityTesting39_ExactRadius_up_fixed_block
import Theorems.hex_db.hex_59.Thm_IdentityTesting39_ExactRadius_eq_5_6_separation
import Theorems.hex_86.hex_ac.Thm_IdentityTesting39_ExactRadius_eq_7_tv_branches


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open IdentityTesting39.ExactRadius

namespace UPSketch

lemma w_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℝ} {ε : ℝ} {B : Branch ι}
    {x : MomentFamily ι} (hx : x ∈ feasibleMoments q ε B) (i : ι) : 0 ≤ x i 1 := by
  by_cases hi : i ∈ quadraticCoords B
  · obtain ⟨μ, _, _, _, hw, _⟩ := hx.1 i hi
    rw [hw]; exact integral_nonneg (fun u => sq_nonneg _)
  · rw [(hx.2.2.2.1 i hi).1]

lemma b_zero {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (B : Branch ι)
    (x : MomentFamily ι) (i : ι) (hi : i ∉ quadraticCoords B) : bVector q B x i = 0 := by
  simp [bVector, hi]

lemma b_eq {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (B : Branch ι)
    (x : MomentFamily ι) (i : ι) (hi : i ∈ quadraticCoords B) :
    bVector q B x i = quadraticGradient (q i) (x i 1) := by
  simp [bVector, hi]

/-- Consequences of a separating optimizer: coefficient bounds and the two signals (6). -/
lemma sep_facts {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (B : Branch ι)
    (x : MomentFamily ι) (θ : ℝ) (hq : ProbabilityVector q) (hn : 0 < n)
    (hS : SeparatingOptimizer q ε n B x θ) :
    (∀ i, -3 ≤ aVector q x i ∧ aVector q x i ≤ 1 ∧ 0 ≤ bVector q B x i ∧ bVector q B x i ≤ 1) ∧
    n * (∑ i, q i * (aVector q x i)^2) ≤ 9 * programValue q ε n B ∧
    n^2 * (∑ i, (q i)^2 * (bVector q B x i)^2) ≤ 4 * programValue q ε n B ∧
    ∀ p, ProbabilityVector p → deterministicTuple q p B ∈ feasibleMoments q ε B →
      (programValue q ε n B ≤ n*(∑ i, aVector q x i*(p i-q i)) ∨
        programValue q ε n B ≤ n^2*(∑ i, bVector q B x i*(p i-q i)^2)) := by
  obtain ⟨hx, hobj, hθ, hθ0, hθ1, hVI⟩ := hS
  set J := programValue q ε n B
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hr0 : ∀ i, 0 ≤ x i 0 := hx.2.1
  have hw0 : ∀ i, 0 ≤ x i 1 := w_nonneg hx
  have G := fun i => up_gradient_bounds (q i) (x i 0) (x i 1) (hq0 i) (hr0 i) (hw0 i)
  have hJ : J = max (n * meanCost q x) (n^2 * quadraticCost q B x) := by
    rw [← hobj]; rfl
  have hM : n * meanCost q x ≤ J := hJ ▸ le_max_left _ _
  have hC : n^2 * quadraticCost q B x ≤ J := hJ ▸ le_max_right _ _
  -- coefficient bounds
  have hab : ∀ i, -3 ≤ aVector q x i ∧ aVector q x i ≤ 1 ∧ 0 ≤ bVector q B x i ∧
      bVector q B x i ≤ 1 := by
    intro i
    refine ⟨(G i).1, (G i).2.1, ?_, ?_⟩
    · by_cases hi : i ∈ quadraticCoords B
      · rw [b_eq q B x i hi]; exact (G i).2.2.2.2.1
      · rw [b_zero q B x i hi]
    · by_cases hi : i ∈ quadraticCoords B
      · rw [b_eq q B x i hi]; exact (G i).2.2.2.2.2.1
      · rw [b_zero q B x i hi]; norm_num
  -- sum over I equals sum over univ for b-weighted terms
  have hsumI : ∀ f : ι → ℝ, (∀ i, i ∉ quadraticCoords B → f i = 0) →
      ∑ i, f i = ∑ i ∈ quadraticCoords B, f i := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hf i hi)]
  have hA9 : n * (∑ i, q i * (aVector q x i)^2) ≤ 9 * J := by
    have : ∑ i, q i * (aVector q x i)^2 ≤ 9 * meanCost q x := by
      unfold meanCost; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (G i).2.2.1
    nlinarith
  have hB4 : n^2 * (∑ i, (q i)^2 * (bVector q B x i)^2) ≤ 4 * J := by
    have : ∑ i, (q i)^2 * (bVector q B x i)^2 ≤ 4 * quadraticCost q B x := by
      rw [hsumI _ (fun i hi => by rw [b_zero q B x i hi]; ring)]
      unfold quadraticCost; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [b_eq q B x i hi]; exact (G i).2.2.2.2.2.2.1
    nlinarith
  refine ⟨hab, hA9, hB4, ?_⟩
  intro p hp hfeas
  have hV := hVI _ hfeas
  simp only [deterministicTuple] at hV
  have hy0 : ∀ i, (deterministicTuple q p B) i 0 = p i := fun i => by simp [deterministicTuple]
  -- linear part
  have hlin : ∑ i, aVector q x i * (p i - q i) ≥
      (∑ i, aVector q x i * (p i - x i 0)) + meanCost q x := by
    have h1 : meanCost q x ≤ ∑ i, aVector q x i * (x i 0 - q i) := by
      unfold meanCost; exact Finset.sum_le_sum fun i _ => (G i).2.2.2.1
    have h2 : ∑ i, aVector q x i * (p i - q i) =
        (∑ i, aVector q x i * (p i - x i 0)) + ∑ i, aVector q x i * (x i 0 - q i) := by
      rw [← Finset.sum_add_distrib]; congr 1; ext i; ring
    linarith
  have hquad : ∑ i, bVector q B x i * (p i - q i)^2 ≥
      (∑ i, bVector q B x i * ((deterministicTuple q p B) i 1 - x i 1)) +
        quadraticCost q B x := by
    have h1 : quadraticCost q B x ≤ ∑ i, bVector q B x i * x i 1 := by
      rw [hsumI _ (fun i hi => by rw [b_zero q B x i hi]; ring)]
      unfold quadraticCost
      refine Finset.sum_le_sum fun i hi => ?_
      rw [b_eq q B x i hi]; exact (G i).2.2.2.2.2.2.2.1
    have h2 : ∑ i, bVector q B x i * (p i - q i)^2 =
        (∑ i, bVector q B x i * ((deterministicTuple q p B) i 1 - x i 1)) +
          ∑ i, bVector q B x i * x i 1 := by
      rw [← Finset.sum_add_distrib]; congr 1; ext i
      by_cases hi : i ∈ quadraticCoords B
      · simp [deterministicTuple, hi]; ring
      · rw [b_zero q B x i hi]; ring
    linarith
  have hV' := hVI _ hfeas
  simp only [hy0] at hV'
  -- θ n M + (1-θ) n^2 C = J
  have hcomb : θ * (n * meanCost q x) + (1 - θ) * (n^2 * quadraticCost q B x) = J := by
    by_cases h1 : n * meanCost q x = J
    · by_cases h2 : n^2 * quadraticCost q B x = J
      · rw [h1, h2]; ring
      · rw [hθ1 h2, h1]; ring
    · have h2 : n^2 * quadraticCost q B x = J := by
        rcases max_choice (n * meanCost q x) (n^2 * quadraticCost q B x) with h | h
        · exact absurd (hJ.trans h).symm h1
        · exact (hJ.trans h).symm
      rw [hθ0 h1, h2]; ring
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hθ0' : 0 ≤ θ := hθ.1
  have hθ1' : θ ≤ 1 := hθ.2
  have hn2 : 0 < n^2 := by positivity
  -- combination ≥ J
  have key : J ≤ θ * (n * ∑ i, aVector q x i * (p i - q i)) +
      (1 - θ) * (n^2 * ∑ i, bVector q B x i * (p i - q i)^2) := by
    have e1 : θ * (n * ∑ i, aVector q x i * (p i - q i)) ≥
        θ * n * (∑ i, aVector q x i * (p i - x i 0)) + θ * (n * meanCost q x) := by
      have := mul_le_mul_of_nonneg_left hlin (mul_nonneg hθ0' hn.le); nlinarith
    have e2 : (1 - θ) * (n^2 * ∑ i, bVector q B x i * (p i - q i)^2) ≥
        (1 - θ) * n^2 * (∑ i, bVector q B x i * ((deterministicTuple q p B) i 1 - x i 1)) +
          (1 - θ) * (n^2 * quadraticCost q B x) := by
      have := mul_le_mul_of_nonneg_left hquad (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - θ) hn2.le)
      nlinarith
    linarith
  rcases eq_or_lt_of_le hθ0' with h0 | h0
  · subst h0; nlinarith
  · nlinarith
end UPSketch


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open IdentityTesting39.ExactRadius

namespace UPSketch

instance instProbPE {ι : Type} [Fintype ι] (n : ℝ) (p : ι → ℝ) :
    IsProbabilityMeasure (poissonExperiment n p) := by
  unfold poissonExperiment; infer_instance

/-- Chebyshev in real form. -/
lemma cheb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ |X ω - μ[X]|} ≤ variance X μ / c^2 :=
  ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))
    (meas_ge_le_variance_div_sq hX hc)

lemma sqrt_cube_bound (n b d : ℝ) (hn : 0 ≤ n) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    n^3 * b^2 * |d|^3 ≤ (n^2 * b * d^2) * Real.sqrt (n^2 * b * d^2) := by
  have hs : Real.sqrt (n^2 * b * d^2) = n * |d| * Real.sqrt b := by
    rw [show n^2 * b * d^2 = (n * |d|)^2 * b by rw [mul_pow, sq_abs]; ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hs]
  have hbs : b ≤ Real.sqrt b := by
    have h1 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb0
    have h2 : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr hb1
    nlinarith [Real.sqrt_nonneg b]
  have hd : d^2 = |d|^2 := (sq_abs d).symm
  rw [hd]
  have : 0 ≤ n^3 * b * |d|^3 := by positivity
  have e : n ^ 2 * b * |d| ^ 2 * (n * |d| * Real.sqrt b) = (n^3 * b * |d|^3) * Real.sqrt b := by ring
  rw [e, show n ^ 3 * b ^ 2 * |d| ^ 3 = (n^3 * b * |d|^3) * b by ring]
  exact mul_le_mul_of_nonneg_left hbs this

/-- The variance bound for Q under an alternative (Appendix C.2). -/
lemma varQ_bound {ι : Type} [Fintype ι] (n J : ℝ) (p q b : ι → ℝ) (hn : 0 ≤ n)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hJ : 0 ≤ J) (hB4 : n^2 * (∑ i, (q i)^2 * (b i)^2) ≤ 4 * J) :
    let E := n^2*(∑ i, b i*(p i-q i)^2)
    (∀ i, n*b i*q i ≤ 2*Real.sqrt J) ∧
    2*n^2*(∑ i, (b i)^2*(p i)^2) + 4*n^3*(∑ i, (b i)^2*p i*(p i-q i)^2) ≤
      16*J+4*E+8*Real.sqrt J*E+4*E*Real.sqrt E := by
  intro E
  have hnbq : ∀ i, n*b i*q i ≤ 2*Real.sqrt J := by
    intro i
    have h1 : (n * b i * q i)^2 ≤ 4 * J := by
      have : n^2 * ((q i)^2 * (b i)^2) ≤ n^2 * (∑ j, (q j)^2 * (b j)^2) :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => (q j)^2 * (b j)^2)
          (fun j _ => by positivity) (Finset.mem_univ i)) (by positivity)
      nlinarith
    have h2 : n * b i * q i ≤ Real.sqrt (4 * J) := Real.le_sqrt_of_sq_le h1
    rw [show (4:ℝ) * J = 2^2 * J by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)] at h2
    exact h2
  refine ⟨hnbq, ?_⟩
  set e : ι → ℝ := fun i => n^2 * b i * (p i - q i)^2 with he
  have hE : E = ∑ i, e i := by simp only [E, he, Finset.mul_sum]; congr 1; ext i; ring
  have he0 : ∀ i, 0 ≤ e i := fun i => by simp only [he]; have := hb0 i; positivity
  have hE0 : 0 ≤ E := hE ▸ Finset.sum_nonneg fun i _ => he0 i
  -- first term
  have t1 : 2*n^2*(∑ i, (b i)^2*(p i)^2) ≤ 16*J + 4*E := by
    have : ∀ i, 2*n^2*((b i)^2*(p i)^2) ≤ 4*(n^2*((q i)^2*(b i)^2)) + 4*e i := by
      intro i
      have hb2 : (b i)^2 ≤ b i := by nlinarith [hb0 i, hb1 i]
      simp only [he]
      have h1 : (p i)^2 ≤ 2*(q i)^2 + 2*(p i - q i)^2 := by nlinarith [sq_nonneg (p i - 2 * q i)]
      have hn2 : 0 ≤ n^2 := by positivity
      have : (b i)^2 * (p i - q i)^2 ≤ b i * (p i - q i)^2 :=
        mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hn2 (sq_nonneg (b i))),
        mul_le_mul_of_nonneg_left this hn2]
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hE] at hs
    nlinarith
  -- second term
  have t2 : 4*n^3*(∑ i, (b i)^2*p i*(p i-q i)^2) ≤ 8*Real.sqrt J*E + 4*E*Real.sqrt E := by
    have hsE : ∀ i, Real.sqrt (e i) ≤ Real.sqrt E := fun i =>
      Real.sqrt_le_sqrt (hE ▸ Finset.single_le_sum (f := e) (fun j _ => he0 j) (Finset.mem_univ i))
    have : ∀ i, 4*n^3*((b i)^2*p i*(p i-q i)^2) ≤
        8*Real.sqrt J*e i + 4*(e i * Real.sqrt E) := by
      intro i
      have hpd : p i * (p i - q i)^2 ≤ q i * (p i - q i)^2 + |p i - q i|^3 := by
        have : (p i - q i) * (p i - q i)^2 ≤ |p i - q i|^3 := by
          rw [show |p i - q i|^3 = |p i - q i| * |p i - q i|^2 by ring, sq_abs]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        nlinarith
      have hc := sqrt_cube_bound n (b i) (p i - q i) hn (hb0 i) (hb1 i)
      have hc' : n^3 * (b i)^2 * |p i - q i|^3 ≤ e i * Real.sqrt E :=
        le_trans hc (mul_le_mul_of_nonneg_left (hsE i) (he0 i))
      have h1 : n^3 * (b i)^2 * (q i * (p i - q i)^2) ≤ 2 * Real.sqrt J * e i := by
        have := mul_le_mul_of_nonneg_right (hnbq i)
          (show 0 ≤ n^2 * b i * (p i - q i)^2 by have := hb0 i; positivity)
        simp only [he]; nlinarith
      have hn3b : 0 ≤ n^3 * (b i)^2 := by positivity
      have := mul_le_mul_of_nonneg_left hpd hn3b
      nlinarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, ← hE] at hs
    linarith
  linarith

end UPSketch


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open IdentityTesting39.ExactRadius

namespace UPSketch

set_option maxHeartbeats 4000000 in
lemma part1 {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ)
    (B : Branch ι) (x : MomentFamily ι) (θ : ℝ)
    (hq : ProbabilityVector q) (hn : 0 < n)
    (hS : SeparatingOptimizer q ε n B x θ) (hJup : (10:ℝ)^6 ≤ programValue q ε n B) :
      let A : ℝ := 900
      let J := programValue q ε n B
      let a := aVector q x
      let b := bVector q B x
      let L := linearStatistic q a n
      let Q := quadraticStatistic q b n
      let V := varianceStatistic a
      let reject := rejectEvent q a b n J A
      variance L (poissonExperiment n q) ≤ 9*J ∧
      variance Q (poissonExperiment n q) ≤ 8*J ∧
      (∫ X, V X ∂poissonExperiment n q) ≤ 9*J ∧
      (poissonExperiment n q reject).toReal ≤ 68/J+9/A ∧
      (poissonExperiment n q reject).toReal ≤ 1/10 ∧
      (∀ p, ProbabilityVector p →
        let E := n^2*(∑ i, b i*(p i-q i)^2)
        let v := variance L (poissonExperiment n p)
        (∫ X, Q X ∂poissonExperiment n p) = E ∧
        variance Q (poissonExperiment n p) =
          2*n^2*(∑ i, (b i)^2*(p i)^2) + 4*n^3*(∑ i, (b i)^2*p i*(p i-q i)^2) ∧
        variance Q (poissonExperiment n p) ≤
          16*J+4*E+8*Real.sqrt J*E+4*E*Real.sqrt E ∧
        (∀ i, n*b i*q i ≤ 2*Real.sqrt J) ∧
        v = ∫ X, V X ∂poissonExperiment n p ∧
        variance V (poissonExperiment n p) ≤ 9*v ∧
        (2*A*J ≤ v →
          (poissonExperiment n p {X | V X ≤ A*J}).toReal ≤ 18/(A*J)) ∧
        (v < 2*A*J → J ≤ ∫ X, L X ∂poissonExperiment n p →
          (poissonExperiment n p {X | L X ≤ J/2}).toReal ≤ 8*A/J) ∧
        (deterministicTuple q p B ∈ feasibleMoments q ε B →
          (poissonExperiment n p rejectᶜ).toReal ≤ 1/10)) := by
  intro A J a b L Q V reject
  obtain ⟨hab, hA9, hB4, hsep⟩ := sep_facts q ε n B x θ hq hn hS
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) hJup
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hb0 : ∀ i, 0 ≤ b i := fun i => (hab i).2.2.1
  have hb1 : ∀ i, b i ≤ 1 := fun i => (hab i).2.2.2
  have ha2 : ∀ i, (a i)^2 ≤ 9 := fun i => by nlinarith [(hab i).1, (hab i).2.1]
  obtain ⟨mLq, mQq, mVq, iLq, vLq, iQq, vQq, iVq, vVq⟩ :=
    up_poisson_stats n q q a b hn.le hq0
  -- null-moment bounds
  have hvLq : variance L (poissonExperiment n q) ≤ 9*J := by
    rw [vLq]
    have : ∑ i, (a i)^2 * q i = ∑ i, q i * (a i)^2 := by congr 1; ext i; ring
    rw [this]; exact hA9
  have hvQq : variance Q (poissonExperiment n q) ≤ 8*J := by
    rw [vQq]
    have h0 : ∑ i, (b i)^2 * q i * (q i - q i)^2 = 0 := by simp
    have h1 : ∑ i, (b i)^2 * (q i)^2 = ∑ i, (q i)^2 * (b i)^2 := by congr 1; ext i; ring
    rw [h0, h1]; nlinarith
  have hiVq : (∫ X, V X ∂poissonExperiment n q) ≤ 9*J := by
    rw [iVq]
    have : ∑ i, (a i)^2 * q i = ∑ i, q i * (a i)^2 := by congr 1; ext i; ring
    rw [this]; exact hA9
  -- null error
  have hmean0L : (poissonExperiment n q)[L] = 0 := by rw [iLq]; simp
  have hmean0Q : (poissonExperiment n q)[Q] = 0 := by rw [iQq]; simp
  have hnull : (poissonExperiment n q reject).toReal ≤ 68/J + 9/A := by
    have hsub : reject ⊆ {X | J/2 ≤ |L X - (poissonExperiment n q)[L]|} ∪
        ({X | J/2 ≤ |Q X - (poissonExperiment n q)[Q]|} ∪ {X | A*J ≤ V X}) := by
      intro X hX
      rcases hX with h | h | h
      · left; simp only [Set.mem_ofPred_eq, hmean0L, sub_zero]; exact le_trans h.le (le_abs_self _)
      · right; left; simp only [Set.mem_ofPred_eq, hmean0Q, sub_zero]
        exact le_trans h.le (le_abs_self _)
      · right; right; exact h.le
    have c1 := cheb (poissonExperiment n q) mLq (half_pos hJ0)
    have c2 := cheb (poissonExperiment n q) mQq (half_pos hJ0)
    have c3 := mul_meas_ge_le_integral_of_nonneg (μ := poissonExperiment n q) (f := V)
      (Filter.Eventually.of_forall fun X => Finset.sum_nonneg fun i _ =>
        mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (MemLp.integrable one_le_two mVq) (A*J)
    have hAJ : 0 < A*J := by positivity
    have c3' : (poissonExperiment n q).real {X | A*J ≤ V X} ≤ 9/A := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < A)]
      have : A * J * (poissonExperiment n q).real {X | A*J ≤ V X} ≤ 9 * J := c3.trans hiVq
      nlinarith
    have u := measureReal_mono (μ := poissonExperiment n q) hsub
    have u2 := measureReal_union_le (μ := poissonExperiment n q)
      {X | J/2 ≤ |L X - (poissonExperiment n q)[L]|}
      ({X | J/2 ≤ |Q X - (poissonExperiment n q)[Q]|} ∪ {X | A*J ≤ V X})
    have u3 := measureReal_union_le (μ := poissonExperiment n q)
      {X | J/2 ≤ |Q X - (poissonExperiment n q)[Q]|} {X | A*J ≤ V X}
    have e1 : variance L (poissonExperiment n q) / (J/2)^2 ≤ 36/J := by
      rw [div_le_div_iff₀ (by positivity) hJ0]; nlinarith
    have e2 : variance Q (poissonExperiment n q) / (J/2)^2 ≤ 32/J := by
      rw [div_le_div_iff₀ (by positivity) hJ0]; nlinarith
    show (poissonExperiment n q).real reject ≤ _
    have : 68/J = 36/J + 32/J := by ring
    linarith
  have hnull' : (poissonExperiment n q reject).toReal ≤ 1/10 := by
    refine hnull.trans ?_
    have : 68/J ≤ 68/10^6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hJup
    simp only [A]; linarith
  refine ⟨hvLq, hvQq, hiVq, hnull, hnull', ?_⟩
  intro p hp
  intro E v
  have hp0 : ∀ i, 0 ≤ p i := hp.1
  obtain ⟨mLp, mQp, mVp, iLp, vLp, iQp, vQp, iVp, vVp⟩ :=
    up_poisson_stats n p q a b hn.le hp0
  obtain ⟨hnbq, hvarQ⟩ := varQ_bound n J p q b hn.le hp0 hq0 hb0 hb1 hJ0.le
    (by have : ∑ i, (q i)^2 * (b i)^2 = ∑ i, (q i)^2 * (b i)^2 := rfl; exact hB4)
  have hv : v = ∫ X, V X ∂poissonExperiment n p := by
    show variance L _ = _; rw [vLp, iVp]
  have hv0 : 0 ≤ v := variance_nonneg _ _
  have hvV : variance V (poissonExperiment n p) ≤ 9*v := by
    show _ ≤ 9 * variance L _
    rw [vVp, vLp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := ha2 i
    have : 0 ≤ n * p i * (a i)^2 := by have := hp0 i; positivity
    nlinarith
  have hVcase : 2*A*J ≤ v → (poissonExperiment n p {X | V X ≤ A*J}).toReal ≤ 18/(A*J) := by
    intro h
    have hvpos : 0 < v := lt_of_lt_of_le (by positivity) h
    have hsub : {X | V X ≤ A*J} ⊆ {X | v/2 ≤ |V X - (poissonExperiment n p)[V]|} := by
      intro X hX
      simp only [Set.mem_ofPred_eq] at hX ⊢
      rw [← hv, abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    have c := cheb (poissonExperiment n p) mVp (half_pos hvpos)
    have hm := measureReal_mono (μ := poissonExperiment n p) hsub
    have e : variance V (poissonExperiment n p) / (v/2)^2 ≤ 18/(A*J) := by
      have hAJ : 0 < A*J := by positivity
      rw [div_le_div_iff₀ (by positivity) hAJ]
      have h1 : variance V (poissonExperiment n p) * (A*J) ≤ 9*v*(A*J) :=
        mul_le_mul_of_nonneg_right hvV hAJ.le
      have h2 : 9*v*(A*J) ≤ 9*v*(v/2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : 9*v*(v/2) = 18*(v/2)^2 := by ring
      linarith
    show (poissonExperiment n p).real _ ≤ _
    linarith
  have hLcase : v < 2*A*J → J ≤ ∫ X, L X ∂poissonExperiment n p →
      (poissonExperiment n p {X | L X ≤ J/2}).toReal ≤ 8*A/J := by
    intro h1 h2
    have hsub : {X | L X ≤ J/2} ⊆ {X | J/2 ≤ |L X - (poissonExperiment n p)[L]|} := by
      intro X hX
      simp only [Set.mem_ofPred_eq] at hX ⊢
      rw [abs_sub_comm]
      have : J/2 ≤ (poissonExperiment n p)[L] - L X := by
        have : J ≤ (poissonExperiment n p)[L] := h2
        linarith
      exact le_trans this (le_abs_self _)
    have c := cheb (poissonExperiment n p) mLp (half_pos hJ0)
    have hm := measureReal_mono (μ := poissonExperiment n p) hsub
    have e : variance L (poissonExperiment n p) / (J/2)^2 ≤ 8*A/J := by
      rw [div_le_div_iff₀ (by positivity) hJ0]
      have : variance L (poissonExperiment n p) = v := rfl
      rw [this]
      have h3 : v * J ≤ 2*A*J*J := mul_le_mul_of_nonneg_right h1.le hJ0.le
      have h4 : 2*A*J*J = 8*A*(J/2)^2 := by ring
      linarith
    show (poissonExperiment n p).real _ ≤ _
    linarith
  refine ⟨iQp, vQp, vQp ▸ hvarQ, hnbq, hv, hvV, hVcase, hLcase, ?_⟩
  intro hfeas
  rcases hsep p hp hfeas with hlin | hquad
  · -- linear signal
    have hEL : J ≤ ∫ X, L X ∂poissonExperiment n p := by rw [iLp]; exact hlin
    by_cases hc : 2*A*J ≤ v
    · have := hVcase hc
      have hsub : rejectᶜ ⊆ {X | V X ≤ A*J} := by
        intro X hX; simp only [reject, rejectEvent, Set.mem_compl_iff, Set.mem_ofPred_eq] at hX
        push Not at hX; exact hX.2.2
      have hm := measureReal_mono (μ := poissonExperiment n p) hsub
      have e : 18/(A*J) ≤ 1/10 := by
        have hAJ : (10:ℝ)^8 ≤ A*J := by
          show (10:ℝ)^8 ≤ 900 * J; nlinarith
        calc 18/(A*J) ≤ 18/10^8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hAJ
          _ ≤ 1/10 := by norm_num
      show (poissonExperiment n p).real _ ≤ _
      have : (poissonExperiment n p).real {X | V X ≤ A*J} ≤ 18/(A*J) := this
      linarith
    · have := hLcase (lt_of_not_ge hc) hEL
      have hsub : rejectᶜ ⊆ {X | L X ≤ J/2} := by
        intro X hX; simp only [reject, rejectEvent, Set.mem_compl_iff, Set.mem_ofPred_eq] at hX
        push Not at hX; exact hX.1
      have hm := measureReal_mono (μ := poissonExperiment n p) hsub
      have e : 8*A/J ≤ 1/10 := by
        rw [div_le_iff₀ hJ0]
        show 8*900 ≤ 1/10 * J
        linarith
      show (poissonExperiment n p).real _ ≤ _
      have : (poissonExperiment n p).real {X | L X ≤ J/2} ≤ 8*A/J := this
      linarith
  · -- quadratic signal: E ≥ J
    have hEJ : J ≤ E := hquad
    have hE0 : 0 < E := lt_of_lt_of_le hJ0 hEJ
    have hsub : rejectᶜ ⊆ {X | E/2 ≤ |Q X - (poissonExperiment n p)[Q]|} := by
      intro X hX; simp only [reject, rejectEvent, Set.mem_compl_iff, Set.mem_ofPred_eq] at hX
      push Not at hX
      simp only [Set.mem_ofPred_eq]
      have hm : (poissonExperiment n p)[Q] = E := iQp
      rw [hm, abs_sub_comm]
      exact le_trans (by linarith [hX.2.1]) (le_abs_self _)
    have c := cheb (poissonExperiment n p) mQp (half_pos hE0)
    have hm := measureReal_mono (μ := poissonExperiment n p) hsub
    have hsJ : 1000 ≤ Real.sqrt J := by
      rw [show (1000:ℝ) = Real.sqrt (1000^2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsE : Real.sqrt J ≤ Real.sqrt E := Real.sqrt_le_sqrt hEJ
    have hsEsq : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE0.le
    have hsJsq : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ0.le
    have e : variance Q (poissonExperiment n p) / (E/2)^2 ≤ 1/10 := by
      rw [div_le_iff₀ (by positivity)]
      rw [vQp]
      refine hvarQ.trans ?_
      have hsE1 : 1000 ≤ Real.sqrt E := le_trans hsJ hsE
      have hEE : 6400 * E ≤ E * E := mul_le_mul_of_nonneg_right (by linarith) hE0.le
      have h3a : 800 * Real.sqrt E ≤ E := by
        have := mul_le_mul_of_nonneg_right (show (800:ℝ) ≤ Real.sqrt E by linarith)
          (Real.sqrt_nonneg E)
        linarith
      have h3 : 8*Real.sqrt J*E ≤ E*E/100 := by
        have : 800 * Real.sqrt J ≤ E := by linarith
        have := mul_le_mul_of_nonneg_right this hE0.le
        linarith
      have h4 : 4*E*Real.sqrt E ≤ E*E/100 := by
        have := mul_le_mul_of_nonneg_left h3a hE0.le
        linarith
      have hsq : (E/2)^2 = E*E/4 := by ring
      rw [hsq]
      linarith
    show (poissonExperiment n p).real _ ≤ _
    linarith

end UPSketch


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open IdentityTesting39.ExactRadius

namespace UPSketch

lemma scalar_dirac (q x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ScalarMoments q x ((x - q)^2) (max (x - q) 0) (max (q - x) 0) := by
  refine ⟨Measure.dirac x, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ae_dirac_iff measurableSet_Icc).mpr hx
  all_goals simp [integral_dirac]

lemma pv_mem {ι : Type} [Fintype ι] {p : ι → ℝ} (hp : ProbabilityVector p) (i : ι) :
    p i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨hp.1 i, ?_⟩
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

lemma det_common {ι : Type} [Fintype ι] [DecidableEq ι] (q p : ι → ℝ) (B : Branch ι)
    (hp : ProbabilityVector p) :
    (∀ i ∈ quadraticCoords B, ScalarMoments (q i) (deterministicTuple q p B i 0)
      (deterministicTuple q p B i 1) (deterministicTuple q p B i 2)
      (deterministicTuple q p B i 3)) ∧
    (∀ i, 0 ≤ deterministicTuple q p B i 0) ∧ (∑ i, deterministicTuple q p B i 0) = 1 ∧
    (∀ i, i ∉ quadraticCoords B → deterministicTuple q p B i 1 = 0 ∧
      deterministicTuple q p B i 2 = 0 ∧ deterministicTuple q p B i 3 = 0) := by
  refine ⟨fun i hi => ?_, fun i => ?_, ?_, fun i hi => ?_⟩
  · simp only [deterministicTuple, hi]
    simpa using scalar_dirac (q i) (p i) (pv_mem hp i)
  · simp [deterministicTuple]; exact hp.1 i
  · simp [deterministicTuple]; exact hp.2
  · simp [deterministicTuple, hi]

lemma det_feas_excess {ι : Type} [Fintype ι] [DecidableEq ι] (q p : ι → ℝ) (ε : ℝ) (h : ι)
    (hp : ProbabilityVector p)
    (hr : ε ≤ ∑ i ∈ Finset.univ.erase h, max (p i - q i) 0) :
    deterministicTuple q p (.excess h) ∈ feasibleMoments q ε (.excess h) := by
  obtain ⟨c1, c2, c3, c4⟩ := det_common q p (.excess h) hp
  refine ⟨c1, c2, c3, c4, ?_⟩
  show ε ≤ ∑ i ∈ Finset.univ.erase h, deterministicTuple q p (.excess h) i 2
  refine hr.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
  have : i ∈ quadraticCoords (Branch.excess h) := hi
  simp [deterministicTuple, this]

lemma det_feas_deficit {ι : Type} [Fintype ι] [DecidableEq ι] (q p : ι → ℝ) (ε : ℝ) (h : ι)
    (hp : ProbabilityVector p)
    (hr : ε ≤ ∑ i ∈ Finset.univ.erase h, max (q i - p i) 0) :
    deterministicTuple q p (.deficit h) ∈ feasibleMoments q ε (.deficit h) := by
  obtain ⟨c1, c2, c3, c4⟩ := det_common q p (.deficit h) hp
  refine ⟨c1, c2, c3, c4, ?_⟩
  show ε ≤ ∑ i ∈ Finset.univ.erase h, deterministicTuple q p (.deficit h) i 3
  refine hr.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
  have : i ∈ quadraticCoords (Branch.deficit h) := hi
  simp [deterministicTuple, this]

lemma tv_eq_deficit {ι : Type} [Fintype ι] (p q : ι → ℝ) (hp : ProbabilityVector p)
    (hq : ProbabilityVector q) :
    FoundationsRL.GeneralDM.totalVariationDiscrete p q = ∑ i, max (q i - p i) 0 := by
  unfold FoundationsRL.GeneralDM.totalVariationDiscrete
  have h1 : ∀ i, |p i - q i| = max (p i - q i) 0 + max (q i - p i) 0 := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  have h2 : ∀ i, max (p i - q i) 0 = (p i - q i) + max (q i - p i) 0 := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hs : ∑ i, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, hp.2, hq.2]; ring
  simp_rw [h1, h2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs]
  ring

lemma det_feas_all {ι : Type} [Fintype ι] [DecidableEq ι] (q p : ι → ℝ) (ε : ℝ)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q)
    (hr : ε ≤ FoundationsRL.GeneralDM.totalVariationDiscrete p q) :
    deterministicTuple q p .all ∈ feasibleMoments q ε .all := by
  obtain ⟨c1, c2, c3, c4⟩ := det_common q p .all hp
  refine ⟨c1, c2, c3, c4, ?_⟩
  show ε ≤ ∑ i ∈ Finset.univ, deterministicTuple q p .all i 3
  rw [tv_eq_deficit p q hp hq] at hr
  refine hr.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  have : i ∈ quadraticCoords (Branch.all : Branch ι) := Finset.mem_univ i
  simp [deterministicTuple, this]

end UPSketch


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open IdentityTesting39.ExactRadius

namespace UPSketch

lemma strict_feas {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (B : Branch ι)
    (hq : ProbabilityVector q) (h : StrictBranch q ε B) : (feasibleMoments q ε B).Nonempty := by
  obtain ⟨p, hp, hpB⟩ := h
  cases B with
  | all => exact ⟨_, det_feas_all q p ε hp hq hpB.le⟩
  | excess i => exact ⟨_, det_feas_excess q p ε i hp hpB.le⟩
  | deficit i => exact ⟨_, det_feas_deficit q p ε i hp hpB.le⟩

lemma regime_of_relevant {ι : Type} (q : ι → ℝ) (i₀ : ι) (B : Branch ι) (hL : Largest q i₀)
    (hlt : q i₀ < 1) (h : RelevantBranch q i₀ B) : InRegime q B := by
  unfold RelevantBranch at h
  split_ifs at h with h8
  · subst h; exact fun i => lt_of_le_of_lt (hL i) h8
  · rcases h with rfl | rfl
    · exact ⟨hL, le_of_not_gt h8, hlt⟩
    · exact ⟨hL, le_of_not_gt h8, hlt⟩

lemma part2 {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (i₀ : ι)
    (hq : ProbabilityVector q) (hε : StrictRadius q ε) (hL : Largest q i₀) (hlt : q i₀ < 1)
    (hn : 0 < n)
    (hfix : ∀ B : Branch ι, RelevantBranch q i₀ B → StrictBranch q ε B →
        (10:ℝ)^6 ≤ programValue q ε n B) :
    (∃ m ∈ admissibleSizes q ε, (m : ℝ) ≤ 9*(n+1)) ∧
      (sampleComplexity q ε : ℝ) ≤ 9*(n+1) := by
  have key : ∀ B : Branch ι, RelevantBranch q i₀ B → StrictBranch q ε B →
      ∃ x : MomentFamily ι, ∃ θ : ℝ, SeparatingOptimizer q ε n B x θ := by
    intro B hR hSt
    have hJ := hfix B hR hSt
    obtain ⟨x, θ, hx, -⟩ := eq_5_6_separation q ε n B hq hε hn
      (regime_of_relevant q i₀ B hL hlt hR) (strict_feas q ε B hq hSt)
      (lt_of_lt_of_le (by norm_num) hJ)
    exact ⟨x, θ, hx⟩
  choose! xs θs hxs using key
  let RB : Branch ι → Set (ι → ℕ) := fun B => {X | RelevantBranch q i₀ B ∧ StrictBranch q ε B ∧
    X ∈ rejectEvent q (aVector q (xs B)) (bVector q B (xs B)) n (programValue q ε n B) 900}
  let R := RB .all ∪ (RB (.excess i₀) ∪ RB (.deficit i₀))
  have hRB_empty : ∀ B, ¬ (RelevantBranch q i₀ B ∧ StrictBranch q ε B) → RB B = ∅ := by
    intro B h
    ext X
    simp only [RB, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hX => h ⟨hX.1, hX.2.1⟩
  have hRB_null : ∀ B, (poissonExperiment n q (RB B)).toReal ≤ 1/10 := by
    intro B
    by_cases h : RelevantBranch q i₀ B ∧ StrictBranch q ε B
    · have hsub : RB B ⊆ rejectEvent q (aVector q (xs B)) (bVector q B (xs B)) n
          (programValue q ε n B) 900 := fun X hX => hX.2.2
      have := (part1 q ε n B (xs B) (θs B) hq hn (hxs B h.1 h.2) (hfix B h.1 h.2)).2.2.2.2.1
      exact (measureReal_mono (μ := poissonExperiment n q) hsub).trans this
    · rw [hRB_empty B h]; simp
  have hnull : (poissonExperiment n q R).toReal ≤ 1/5 := by
    have u1 := measureReal_union_le (μ := poissonExperiment n q) (RB .all)
      (RB (.excess i₀) ∪ RB (.deficit i₀))
    have u2 := measureReal_union_le (μ := poissonExperiment n q) (RB (.excess i₀))
      (RB (.deficit i₀))
    have n1 := hRB_null .all
    have n2 := hRB_null (.excess i₀)
    have n3 := hRB_null (.deficit i₀)
    show (poissonExperiment n q).real R ≤ 1/5
    by_cases h8 : q i₀ < 1/8
    · have e2 : RB (.excess i₀) = ∅ := hRB_empty _ (fun h => by
        have := h.1; unfold RelevantBranch at this; rw [if_pos h8] at this; cases this)
      have e3 : RB (.deficit i₀) = ∅ := hRB_empty _ (fun h => by
        have := h.1; unfold RelevantBranch at this; rw [if_pos h8] at this; cases this)
      have : (poissonExperiment n q).real (RB (.excess i₀)) = 0 := by rw [e2]; simp
      have : (poissonExperiment n q).real (RB (.deficit i₀)) = 0 := by rw [e3]; simp
      change (poissonExperiment n q).real (RB .all) ≤ 1/10 at n1
      linarith
    · have e1 : RB .all = ∅ := hRB_empty _ (fun h => by
        have := h.1; unfold RelevantBranch at this; rw [if_neg h8] at this
        rcases this with h | h <;> cases h)
      have : (poissonExperiment n q).real (RB .all) = 0 := by rw [e1]; simp
      change (poissonExperiment n q).real (RB (.excess i₀)) ≤ 1/10 at n2
      change (poissonExperiment n q).real (RB (.deficit i₀)) ≤ 1/10 at n3
      linarith
  have halt : ∀ p, ProbabilityVector p →
      ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q →
      (poissonExperiment n p Rᶜ).toReal ≤ 1/10 := by
    intro p hp hpε
    have hex : ∃ B, RelevantBranch q i₀ B ∧ StrictBranch q ε B ∧
        deterministicTuple q p B ∈ feasibleMoments q ε B ∧ RB B ⊆ R := by
      by_cases h8 : q i₀ < 1/8
      · refine ⟨.all, by unfold RelevantBranch; rw [if_pos h8], ⟨p, hp, hpε⟩,
          det_feas_all q p ε hp hq hpε.le, fun X hX => Or.inl hX⟩
      · have hrel : ∀ B, RelevantBranch q i₀ B ↔ (B = .excess i₀ ∨ B = .deficit i₀) := by
          intro B; unfold RelevantBranch; rw [if_neg h8]
        rcases (eq_7_tv_branches p q i₀ hp hq).2.2 ε hpε with h | h
        · exact ⟨.excess i₀, (hrel _).2 (Or.inl rfl), ⟨p, hp, h⟩,
            det_feas_excess q p ε i₀ hp h.le, fun X hX => Or.inr (Or.inl hX)⟩
        · exact ⟨.deficit i₀, (hrel _).2 (Or.inr rfl), ⟨p, hp, h⟩,
            det_feas_deficit q p ε i₀ hp h.le, fun X hX => Or.inr (Or.inr hX)⟩
    obtain ⟨B, hR, hSt, hdf, hBR⟩ := hex
    have P1 := part1 q ε n B (xs B) (θs B) hq hn (hxs B hR hSt) (hfix B hR hSt)
    have := (P1.2.2.2.2.2 p hp).2.2.2.2.2.2.2.2 hdf
    have hsub : Rᶜ ⊆ (rejectEvent q (aVector q (xs B)) (bVector q B (xs B)) n
        (programValue q ε n B) 900)ᶜ := by
      intro X hX hX'
      exact hX (hBR ⟨hR, hSt, hX'⟩)
    exact (measureReal_mono (μ := poissonExperiment n p) hsub).trans this
  obtain ⟨m, hm, hmle⟩ := up_fixed_block q ε n R hq hn hnull halt
  refine ⟨⟨m, hm, hmle⟩, ?_⟩
  have := Nat.sInf_le hm
  calc (sampleComplexity q ε : ℝ) ≤ m := by exact_mod_cast this
    _ ≤ 9*(n+1) := hmle

end UPSketch

theorem solution :
    ∃ A Jup Jfixed C : ℝ, 0 < A ∧ 0 < Jup ∧ 0 < Jfixed ∧ 0 < C ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ)
      (B : Branch ι) (x : MomentFamily ι) (θ : ℝ),
      ProbabilityVector q → StrictRadius q ε → 0 < n →
      InRegime q B → SeparatingOptimizer q ε n B x θ → Jup ≤ programValue q ε n B →
      let J := programValue q ε n B
      let a := aVector q x
      let b := bVector q B x
      let L := linearStatistic q a n
      let Q := quadraticStatistic q b n
      let V := varianceStatistic a
      let reject := rejectEvent q a b n J A
      variance L (poissonExperiment n q) ≤ 9*J ∧
      variance Q (poissonExperiment n q) ≤ 8*J ∧
      (∫ X, V X ∂poissonExperiment n q) ≤ 9*J ∧
      (poissonExperiment n q reject).toReal ≤ 68/J+9/A ∧
      (poissonExperiment n q reject).toReal ≤ 1/10 ∧
      (∀ p, ProbabilityVector p →
        let E := n^2*(∑ i, b i*(p i-q i)^2)
        let v := variance L (poissonExperiment n p)
        (∫ X, Q X ∂poissonExperiment n p) = E ∧
        variance Q (poissonExperiment n p) =
          2*n^2*(∑ i, (b i)^2*(p i)^2) + 4*n^3*(∑ i, (b i)^2*p i*(p i-q i)^2) ∧
        variance Q (poissonExperiment n p) ≤
          16*J+4*E+8*Real.sqrt J*E+4*E*Real.sqrt E ∧
        (∀ i, n*b i*q i ≤ 2*Real.sqrt J) ∧
        v = ∫ X, V X ∂poissonExperiment n p ∧
        variance V (poissonExperiment n p) ≤ 9*v ∧
        (2*A*J ≤ v →
          (poissonExperiment n p {X | V X ≤ A*J}).toReal ≤ 18/(A*J)) ∧
        (v < 2*A*J → J ≤ ∫ X, L X ∂poissonExperiment n p →
          (poissonExperiment n p {X | L X ≤ J/2}).toReal ≤ 8*A/J) ∧
        (deterministicTuple q p B ∈ feasibleMoments q ε B →
          (poissonExperiment n p rejectᶜ).toReal ≤ 1/10))) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ → q i₀ < 1 → 0 < n →
      (∀ B : Branch ι, RelevantBranch q i₀ B → StrictBranch q ε B →
        Jfixed ≤ programValue q ε n B) →
      (∃ m ∈ admissibleSizes q ε, (m : ℝ) ≤ C*(n+1)) ∧
      (sampleComplexity q ε : ℝ) ≤ C*(n+1)) := by
  refine ⟨900, 10^6, 10^6, 9, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro ι _ _ q ε n B x θ hq _ hn _ hS hJ
    exact UPSketch.part1 q ε n B x θ hq hn hS hJ
  · intro ι _ _ q ε n i₀ hq hε hL hlt hn hfix
    exact UPSketch.part2 q ε n i₀ hq hε hL hlt hn hfix
