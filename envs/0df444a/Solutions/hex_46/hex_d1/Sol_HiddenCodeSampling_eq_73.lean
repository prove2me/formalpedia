-- Prove2me | solution 1 for HiddenCodeSampling.eq_73
-- status  : ACCEPTED   (prove)
-- author  : @Soumik Ghosh
-- created : 2026-12-12T07:52:19.994894+00:00
-- url     : https://prove2.me/submissions/b398b764-2b48-446c-b996-79a289a1afef

import Mathlib
import Definitions.hex_60.hex_33.Def_HiddenCodeSampling_StructuredOracles

-- Source module: PeakedCircuits.OffPeak
section

open scoped BigOperators

namespace PeakedCircuits.OffPeak

noncomputable section

/-- One joint-probability row for a syndrome, indexed by the block failure bit. -/
structure Row where
  pass : ℝ
  fail : ℝ
  pass_nonneg : 0 ≤ pass
  fail_nonneg : 0 ≤ fail

def Row.mass (p : Row) : ℝ := p.pass + p.fail

def Row.condFail (p : Row) : ℝ := p.fail / p.mass

theorem Row.mass_nonneg (p : Row) : 0 ≤ p.mass :=
  add_nonneg p.pass_nonneg p.fail_nonneg

def determinant (p q : Row) : ℝ := p.fail * q.pass - p.pass * q.fail

def sign (a : ℝ) : ℝ := if a > 0 then 1 else if a < 0 then -1 else 0

theorem sign_mul (a : ℝ) : sign a * a = |a| := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · simp [sign, not_lt_of_ge (le_of_lt hn), hn, abs_of_neg hn]
  · simp [sign, hz]
  · simp [sign, hp, abs_of_pos hp]

theorem abs_sign_le_one (a : ℝ) : |sign a| ≤ 1 := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · simp [sign, not_lt_of_ge (le_of_lt hn), hn]
  · simp [sign, hz]
  · simp [sign, hp]

/-- The conditional TVD is the absolute difference of the Bernoulli parameters. -/
def conditionalTVD (p q : Row) : ℝ := |p.condFail - q.condFail|

theorem conditionalTVD_eq (p q : Row) (hp : 0 < p.mass) (hq : 0 < q.mass) :
    conditionalTVD p q = |determinant p q| / (p.mass * q.mass) := by
  have h : p.condFail - q.condFail = determinant p q / (p.mass * q.mass) := by
    unfold Row.condFail determinant
    field_simp [ne_of_gt hp, ne_of_gt hq]
    unfold Row.mass
    ring
  rw [conditionalTVD, h, abs_div, abs_of_pos (mul_pos hp hq)]

theorem positive_masses (p q : Row) (hd : determinant p q ≠ 0) :
    0 < p.mass ∧ 0 < q.mass := by
  constructor
  · by_contra! hn
    have h₀ : p.pass = 0 := by unfold Row.mass at hn; linarith [p.pass_nonneg, p.fail_nonneg]
    have h₁ : p.fail = 0 := by unfold Row.mass at hn; linarith [p.pass_nonneg, p.fail_nonneg]
    exact hd (by simp [determinant, h₀, h₁])
  · by_contra! hn
    have h₀ : q.pass = 0 := by unfold Row.mass at hn; linarith [q.pass_nonneg, q.fail_nonneg]
    have h₁ : q.fail = 0 := by unfold Row.mass at hn; linarith [q.pass_nonneg, q.fail_nonneg]
    exact hd (by simp [determinant, h₀, h₁])

/-- Score in Eq. (main-offpeak-score), with the centered term evaluated in each branch. -/
def score (p q : Row) (failure : Bool) : ℝ :=
  sign (determinant p q) * (if failure then p.pass else -p.fail)

theorem abs_score_le_one (p q : Row) (hp : p.mass ≤ 1) (f : Bool) :
    |score p q f| ≤ 1 := by
  have h₀ : p.pass ≤ 1 := by unfold Row.mass at hp; linarith [p.fail_nonneg]
  have h₁ : p.fail ≤ 1 := by unfold Row.mass at hp; linarith [p.pass_nonneg]
  cases f
  · simpa [score, abs_mul, abs_of_nonneg p.fail_nonneg] using
      (mul_le_one₀ (abs_sign_le_one (determinant p q)) p.fail_nonneg h₁)
  · simpa [score, abs_mul, abs_of_nonneg p.pass_nonneg] using
      (mul_le_one₀ (abs_sign_le_one (determinant p q)) p.pass_nonneg h₀)

def rowMean (p q r : Row) : ℝ :=
  (r.pass * score p q false + r.fail * score p q true) / r.mass

theorem honest_row_mean (p q : Row) : rowMean p q p = 0 := by
  unfold rowMean score
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h : p.pass * (sign (determinant p q) * -p.fail) +
      p.fail * (sign (determinant p q) * p.pass) = 0 := by ring
  rw [h, zero_div]

theorem pauli_row_mean (p q : Row) : rowMean p q q = -|determinant p q| / q.mass := by
  unfold rowMean score
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  rw [← sign_mul (determinant p q)]
  unfold determinant
  ring

theorem conditional_gap (p q : Row) (g : ℝ) (hg : 0 < g)
    (hdet : g ≤ |determinant p q|) (hq : q.mass ≤ 1) :
    rowMean p q q ≤ -g := by
  have hne : determinant p q ≠ 0 := by
    intro he
    rw [he, abs_zero] at hdet
    linarith
  rw [pauli_row_mean, div_le_iff₀ (positive_masses p q hne).2]
  have h := mul_le_mul_of_nonneg_left hq hg.le
  linarith

/-- A syndrome marginal can change arbitrarily if the Pauli conditional is preserved. -/
theorem marginal_robust_gap {S : Type*} [Fintype S] (p q : S → Row) (r : S → ℝ)
    (hr : ∀ s, 0 ≤ r s) (hnorm : ∑ s, r s = 1) (g : ℝ) (hg : 0 < g)
    (hdet : ∀ s, g ≤ |determinant (p s) (q s)|) (hq : ∀ s, (q s).mass ≤ 1) :
    (∑ s, r s * rowMean (p s) (q s) (q s)) ≤ -g := by
  calc
    (∑ s, r s * rowMean (p s) (q s) (q s)) ≤ ∑ s, r s * (-g) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (conditional_gap (p s) (q s) g hg (hdet s) (hq s)) (hr s)
    _ = -g := by rw [← Finset.sum_mul, hnorm, one_mul]

theorem honest_marginal_mean {S : Type*} [Fintype S] (p q : S → Row) (r : S → ℝ) :
    (∑ s, r s * rowMean (p s) (q s) (p s)) = 0 := by simp [honest_row_mean]

private theorem product_error (a b c d η : ℝ) (ha : |a| ≤ 1) (hd : |d| ≤ 1)
    (h₁ : |a - b| ≤ η) (h₂ : |c - d| ≤ η) : |a * c - b * d| ≤ 2 * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans h₁
  have hsplit : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₃ : |a| * |c - d| ≤ η := by
    exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans (by
      simpa using mul_le_mul_of_nonneg_right ha hη)
  have h₄ : |a - b| * |d| ≤ η := by
    exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans (by
      simpa using mul_le_mul_of_nonneg_left hd hη)
  linarith

private theorem row_entry_bounds (p : Row) (hp : p.mass ≤ 1) :
    |p.pass| ≤ 1 ∧ |p.fail| ≤ 1 := by
  unfold Row.mass at hp
  rw [abs_of_nonneg p.pass_nonneg, abs_of_nonneg p.fail_nonneg]
  constructor <;> linarith [p.pass_nonneg, p.fail_nonneg]

/-- Absolute entrywise calibration errors preserve the determinant sign and
change each score by at most the calibration error. Approximate entries can
be clipped to [0,1] before use. -/
theorem calibration_stable (p q p' q' : Row) (η : ℝ)
    (hp : p.mass ≤ 1) (hq'₀ : |q'.pass| ≤ 1) (hq'₁ : |q'.fail| ≤ 1)
    (hp₀ : |p.pass - p'.pass| ≤ η) (hp₁ : |p.fail - p'.fail| ≤ η)
    (hq₀ : |q.pass - q'.pass| ≤ η) (hq₁ : |q.fail - q'.fail| ≤ η)
    (hgap : 4 * η < |determinant p q|) :
    sign (determinant p' q') = sign (determinant p q) ∧
      ∀ f : Bool, |score p q f - score p' q' f| ≤ η := by
  have hpabs := row_entry_bounds p hp
  have hη : 0 ≤ η := (abs_nonneg _).trans hp₀
  have hdet : |determinant p q - determinant p' q'| ≤ 4 * η := by
    have h₁ := product_error p.fail p'.fail q.pass q'.pass η hpabs.2 hq'₀ hp₁ hq₀
    have h₂ := product_error p.pass p'.pass q.fail q'.fail η hpabs.1 hq'₁ hp₀ hq₁
    unfold determinant
    have h : p.fail * q.pass - p.pass * q.fail - (p'.fail * q'.pass - p'.pass * q'.fail) =
        (p.fail * q.pass - p'.fail * q'.pass) - (p.pass * q.fail - p'.pass * q'.fail) := by ring
    rw [h]
    exact (abs_sub _ _).trans (by linarith)
  have hsign : sign (determinant p' q') = sign (determinant p q) := by
    have h₁ := (abs_le.mp hdet).1
    have h₂ := (abs_le.mp hdet).2
    rcases lt_trichotomy (determinant p q) 0 with hn | hz | hh
    · rw [abs_of_neg hn] at hgap
      have hh' : determinant p' q' < 0 := by linarith
      simp [sign, hn, hh', not_lt_of_ge hn.le, not_lt_of_ge hh'.le]
    · rw [hz, abs_zero] at hgap
      linarith
    · rw [abs_of_pos hh] at hgap
      have hh' : 0 < determinant p' q' := by linarith
      simp [sign, hh, hh']
  refine ⟨hsign, fun f => ?_⟩
  unfold score
  rw [hsign, ← mul_sub, abs_mul]
  calc
    _ ≤ 1 * η := by
      apply mul_le_mul (abs_sign_le_one _) _ (abs_nonneg _) (by norm_num)
      cases f
      · change |-p.fail - -p'.fail| ≤ η
        rwa [neg_sub_neg, abs_sub_comm]
      · simpa using hp₀
    _ = _ := one_mul _

/-- If the Pauli syndrome marginal dominates the coherent one up to a factor,
the averaged conditional TVD is controlled by the two failure rates. -/
theorem average_conditionalTVD_bound {S : Type*} [Fintype S] (p q : S → Row) (C : ℝ)
    (hC : 0 ≤ C) (hdom : ∀ s, (p s).mass ≤ C * (q s).mass) :
    (∑ s, (p s).mass * conditionalTVD (p s) (q s)) ≤
      (∑ s, (p s).fail) + C * (∑ s, (q s).fail) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rcases eq_or_lt_of_le (p s).mass_nonneg with hp | hp
  · have hz : (p s).fail = 0 := by
      have hn := (p s).pass_nonneg
      unfold Row.mass at hp
      linarith [(p s).fail_nonneg]
    simpa [← hp, hz] using mul_nonneg hC (q s).fail_nonneg
  · have hq : 0 < (q s).mass := by
      rcases eq_or_lt_of_le (q s).mass_nonneg with hz | hh
      · have h := hdom s
        rw [← hz, mul_zero] at h
        linarith
      · exact hh
    have hpf : 0 ≤ (p s).condFail := div_nonneg (p s).fail_nonneg hp.le
    have hqf : 0 ≤ (q s).condFail := div_nonneg (q s).fail_nonneg hq.le
    have hp' : (p s).mass * (p s).condFail = (p s).fail := by
      unfold Row.condFail
      field_simp [hp.ne']
    have hq' : (q s).mass * (q s).condFail = (q s).fail := by
      unfold Row.condFail
      field_simp [hq.ne']
    calc
      _ ≤ (p s).mass * ((p s).condFail + (q s).condFail) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        unfold conditionalTVD
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hpf, abs_of_nonneg hqf])
      _ = (p s).fail + (p s).mass * (q s).condFail := by rw [mul_add, hp']
      _ ≤ _ := by
        apply add_le_add_right
        rw [← hq', ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hdom s) hqf

/-- The witness of Appendix G: the two masses are split 3:1 and 1:1, respectively. -/
theorem witness_determinant (p q : Row) (m : ℝ)
    (h₀ : p.pass = 3 * m / 4) (h₁ : p.fail = m / 4)
    (hq₀ : q.pass = m / 2) (hq₁ : q.fail = m / 2) :
    |determinant p q| = m ^ 2 / 4 := by
  rw [determinant, h₀, h₁, hq₀, hq₁]
  have he : m / 4 * (m / 2) - 3 * m / 4 * (m / 2) = -(m ^ 2 / 4) := by ring
  rw [he, abs_neg, abs_of_nonneg (by positivity)]

/-- Reversing the decoder's labelling changes only the sign of the determinant. -/
theorem swap_determinant (p q : Row) :
    determinant ⟨p.fail, p.pass, p.fail_nonneg, p.pass_nonneg⟩
      ⟨q.fail, q.pass, q.fail_nonneg, q.pass_nonneg⟩ = -determinant p q := by
  unfold determinant
  ring

/-- Turning a uniform pointwise determinant gap into a lower bound on the TVD. -/
theorem conditionalTVD_ge_determinant (p q : Row) (hp : 0 < p.mass) (hq : 0 < q.mass)
    (hp₁ : p.mass ≤ 1) (hq₁ : q.mass ≤ 1) :
    |determinant p q| ≤ conditionalTVD p q := by
  rw [conditionalTVD_eq p q hp hq, le_div_iff₀ (mul_pos hp hq)]
  have hmul : p.mass * q.mass ≤ 1 := mul_le_one₀ hp₁ hq.le hq₁
  simpa using mul_le_mul_of_nonneg_left hmul (abs_nonneg (determinant p q))

/-- Finite Markov inequality, used for conditioning on typical syndromes. -/
theorem finite_markov {S : Type*} (ss : Finset S) (r v : S → ℝ)
    (hr : ∀ s ∈ ss, 0 ≤ r s) (hv : ∀ s ∈ ss, 0 ≤ v s) (u : ℝ) (hu : 0 < u) :
    (∑ s ∈ ss with u < v s, r s) ≤ (∑ s ∈ ss, r s * v s) / u := by
  classical
  rw [le_div_iff₀ hu, Finset.sum_mul]
  calc
    (∑ s ∈ ss with u < v s, r s * u) ≤ ∑ s ∈ ss with u < v s, r s * v s := by
      apply Finset.sum_le_sum
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      exact mul_le_mul_of_nonneg_left (le_of_lt hs'.2) (hr s hs'.1)
    _ ≤ ∑ s ∈ ss, r s * v s := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun s hs _ => mul_nonneg (hr s hs) (hv s hs))

end

end PeakedCircuits.OffPeak
end

-- Source module: PeakedCircuits.Oracle
section

open scoped BigOperators

namespace PeakedCircuits.Oracle

noncomputable section

def syndromeTarget (θ : ℝ) : ℝ := Real.cos (2 * θ) ^ 4 + Real.sin (2 * θ) ^ 4

def failureTarget (θ : ℝ) : ℝ := (1 - syndromeTarget θ) / 2

def incoherentMean (θ : ℝ) : ℝ := Real.cos (2 * θ) ^ 4

def incoherentFailure (θ : ℝ) : ℝ := (1 - incoherentMean θ) / 2

theorem syndrome_gap (θ : ℝ) :
    syndromeTarget θ - incoherentMean θ = Real.sin (2 * θ) ^ 4 := by
  unfold syndromeTarget incoherentMean
  ring

theorem failure_gap (θ : ℝ) :
    incoherentFailure θ - failureTarget θ = Real.sin (2 * θ) ^ 4 / 2 := by
  unfold incoherentFailure failureTarget syndromeTarget incoherentMean
  ring

theorem failureTarget_eq (θ : ℝ) : failureTarget θ = Real.sin (4 * θ) ^ 2 / 4 := by
  have h := Real.sin_sq_add_cos_sq (2 * θ)
  have hsin : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
    convert Real.sin_two_mul (2 * θ) using 2
    ring
  unfold failureTarget syndromeTarget
  rw [hsin]
  linear_combination -(Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 + 1) / 2 * h

theorem syndromeTarget_ge_half (θ : ℝ) : 1 / 2 ≤ syndromeTarget θ := by
  have h := Real.sin_sq_add_cos_sq (2 * θ)
  unfold syndromeTarget
  nlinarith [sq_nonneg (Real.cos (2 * θ) ^ 2 - Real.sin (2 * θ) ^ 2),
    congrArg (fun x : ℝ => x ^ 2) h]

/-- Passing the calibrated tests forces both empirical parities above 1/4,
as used in the final containment argument of Appendix D. -/
theorem calibrated_tests_force_parities (θ μ failure δ : ℝ)
    (hδ : δ ≤ 1 / 32) (hμ : |μ - syndromeTarget θ| ≤ δ)
    (hf : |failure - failureTarget θ| ≤ δ) :
    1 / 4 < μ ∧ 1 / 4 < 1 - 2 * failure := by
  have ht := syndromeTarget_ge_half θ
  have hm := (abs_le.mp hμ).1
  have hfail := (abs_le.mp hf).2
  unfold failureTarget at hfail
  constructor <;> linarith

/-- For any finite frequency experiment, the probability that either
parity magnitude exceeds 1/4 is bounded by 16 times each second moment. -/
theorem two_parities_tail {S : Type*} (ss : Finset S) (r a b : S → ℝ)
    (hr : ∀ s ∈ ss, 0 ≤ r s) (κ : ℝ)
    (ha : ∑ s ∈ ss, r s * a s ^ 2 ≤ κ) (hb : ∑ s ∈ ss, r s * b s ^ 2 ≤ κ) :
    (∑ s ∈ ss with |a s| > 1 / 4 ∨ |b s| > 1 / 4, r s) ≤ 32 * κ := by
  classical
  have bound (v : S → ℝ) (hv : ∑ s ∈ ss, r s * v s ^ 2 ≤ κ) :
      (∑ s ∈ ss with |v s| > 1 / 4, r s) ≤ 16 * κ := by
    have hf : (ss.filter fun s => |v s| > 1 / 4) ⊆
        (ss.filter fun s => (1 : ℝ) / 16 < v s ^ 2) := by
      intro s hs
      obtain ⟨hs, hv⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_filter.mpr
      refine ⟨hs, ?_⟩
      have h := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (abs_nonneg (v s))).2 hv
      simpa [sq_abs] using (show (1 : ℝ) / 16 < |v s| ^ 2 by nlinarith only [h])
    have hm := OffPeak.finite_markov ss r (fun s => v s ^ 2) hr
      (fun s _ => sq_nonneg (v s)) (1 / 16) (by norm_num)
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hf
      (fun s hs _ => hr s (Finset.mem_filter.mp hs).1)
    linarith
  have hsplit :
      (∑ s ∈ ss with |a s| > 1 / 4 ∨ |b s| > 1 / 4, r s) ≤
        (∑ s ∈ ss with |a s| > 1 / 4, r s) + ∑ s ∈ ss with |b s| > 1 / 4, r s := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    by_cases h₁ : |a s| > 1 / 4 <;> by_cases h₂ : |b s| > 1 / 4
    all_goals
      simp only [h₁, h₂, true_or, or_true, false_or, or_false, if_true, if_false,
        add_zero, zero_add]
      first | exact le_rfl | linarith [hr s hs]
  linarith [bound a ha, bound b hb]

/-- Transferring the decoy acceptance bound through a collision coupling.
The decoy and collision bounds in the assumptions are proved separately in the paper. -/
theorem query_bound_from_decoy (actual decoy collision κ N : ℝ) (q : ℕ)
    (htransfer : actual ≤ decoy + collision) (hdecoy : decoy ≤ 32 * κ)
    (hcollision : collision ≤ 3 * (q.choose 2 : ℝ) / (N - 1)) :
    actual ≤ 32 * κ + 3 * (q.choose 2 : ℝ) / (N - 1) := by
  linarith

end

end PeakedCircuits.Oracle
end

-- Source module: PeakedCircuits.Fourier
section

open scoped BigOperators Matrix

namespace PeakedCircuits.Fourier

noncomputable section

def parity (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

def marginal {X S : Type*} [Fintype X] [DecidableEq S]
    (label : X → S) (p : X → ℝ) (s : S) : ℝ :=
  ∑ x, if label x = s then p x else 0

theorem marginal_mean {X S : Type*} [Fintype X] [Fintype S] [DecidableEq S]
    (label : X → S) (p : X → ℝ) (f : S → ℝ) :
    (∑ s, marginal label p s * f s) = ∑ x, p x * f (label x) := by
  unfold marginal
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The Fourier coefficient of the syndrome law is the physical parity
mean at the support given by the transpose of the check matrix. -/
theorem syndrome_fourier_mean {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (H : Matrix I J (ZMod 2)) (u : I → ZMod 2) (p : (J → ZMod 2) → ℝ) :
    (∑ s : I → ZMod 2, marginal (fun x => H *ᵥ x) p s * parity (u ⬝ᵥ s)) =
      ∑ x : J → ZMod 2, p x * parity ((Hᵀ *ᵥ u) ⬝ᵥ x) := by
  rw [marginal_mean]
  have h := Matrix.vecMul_transpose Hᵀ u
  rw [Matrix.transpose_transpose] at h
  simp_rw [Matrix.dotProduct_mulVec, h]

def transform {X D : Type*} [Fintype X] (a : D → X → ℝ) (p : X → ℝ) (z : D) :
    ℝ := ∑ x, p x * a z x

/-- Unnormalized Parseval for a finite character table with column
orthogonality. The premise records the normalization of the table. -/
theorem parseval {X D : Type*} [Fintype X] [Fintype D] [DecidableEq X]
    (a : D → X → ℝ) (p : X → ℝ) (N : ℝ)
    (horth : ∀ x y, (∑ z, a z x * a z y) = if x = y then N else 0) :
    (∑ z, transform a p z ^ 2) = N * ∑ x, (p x) ^ 2 := by
  unfold transform
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, ∑ y, ∑ z, (p x * p y) * (a z x * a z y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = ∑ x, ∑ y, (p x * p y) * (if x = y then N else 0) := by
      simp_rw [← Finset.mul_sum, horth]
    _ = _ := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl
      intro x _
      ring

end

end PeakedCircuits.Fourier
end

-- Source module: PeakedCircuits.MeanTest
section

open scoped BigOperators

namespace PeakedCircuits.MeanTest

/-- The result of one independent Pauli coin on two public checks. -/
structure Fault where
  probability : ℝ
  flipsFirst : Bool
  flipsSecond : Bool
  probability_nonneg : 0 ≤ probability
  probability_le_one : probability ≤ 1

def parityFactor (p : ℝ) (flip : Bool) : ℝ := if flip then 1 - 2 * p else 1

/-- Sum over the two outcomes of each independent coin. The ideal parity is +1. -/
def parityMean (flips : Fault → Bool) : List Fault → ℝ
  | [] => 1
  | e :: es =>
    (1 - e.probability) * parityMean flips es +
      e.probability * (if flips e then -parityMean flips es else parityMean flips es)

theorem parityMean_cons (flips : Fault → Bool) (e : Fault) (es : List Fault) :
    parityMean flips (e :: es) =
      parityFactor e.probability (flips e) * parityMean flips es := by
  simp only [parityMean, parityFactor]
  split <;> ring

theorem parityMean_product (flips : Fault → Bool) (es : List Fault) :
    parityMean flips es = (es.map (fun e => parityFactor e.probability (flips e))).prod := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [parityMean_cons, ih, List.map_cons, List.prod_cons]

theorem coin_parity_inequality (e : Fault) :
    |parityFactor e.probability e.flipsFirst| * |parityFactor e.probability e.flipsSecond| ≤
      |parityFactor e.probability (xor e.flipsFirst e.flipsSecond)| := by
  have h : |1 - 2 * e.probability| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [e.probability_nonneg, e.probability_le_one]
  cases e.flipsFirst <;> cases e.flipsSecond <;> simp [parityFactor]
  simpa using mul_le_one₀ h (abs_nonneg (1 - 2 * e.probability)) h

/-- The independent-error constraint from Lemma (pauli-no-anticorrelation). -/
theorem independent_parity_inequality (es : List Fault) :
    |parityMean Fault.flipsFirst es| * |parityMean Fault.flipsSecond es| ≤
      |parityMean (fun e => xor e.flipsFirst e.flipsSecond) es| := by
  induction es with
  | nil => simp [parityMean]
  | cons e es ih =>
    simp only [parityMean_cons, abs_mul]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (coin_parity_inequality e) ih
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

/-- If the coherent means violate the parity constraint by Δ, a spoofer's
three means cannot all be closer than Δ/3. The statement uses absolute means. -/
theorem three_mean_gap (p₁ p₂ p₁₂ q₁ q₂ q₁₂ d : ℝ)
    (hp₁ : |p₁| ≤ 1) (hq₂ : |q₂| ≤ 1)
    (hineq : |q₁| * |q₂| ≤ |q₁₂|)
    (h₁ : |p₁ - q₁| ≤ d) (h₂ : |p₂ - q₂| ≤ d) (h₁₂ : |p₁₂ - q₁₂| ≤ d) :
    |p₁| * |p₂| - |p₁₂| ≤ 3 * d := by
  have diff_of_diff {a b : ℝ} (h : |a - b| ≤ d) : |a| - |b| ≤ d := by
    have hv := abs_add_le (a - b) b
    rw [sub_add_cancel] at hv
    linarith
  have hq₁₂p := diff_of_diff (a := q₁₂) (b := p₁₂) (by rwa [abs_sub_comm])
  have hd : 0 ≤ d := (abs_nonneg _).trans h₁
  have ha : |p₁| * (|p₂| - |q₂|) ≤ d := by
    calc
      _ ≤ |p₁| * d := mul_le_mul_of_nonneg_left (diff_of_diff h₂) (abs_nonneg _)
      _ ≤ d := by simpa using mul_le_mul_of_nonneg_right hp₁ hd
  have hb : (|p₁| - |q₁|) * |q₂| ≤ d := by
    calc
      _ ≤ d * |q₂| := mul_le_mul_of_nonneg_right (diff_of_diff h₁) (abs_nonneg _)
      _ ≤ d := by simpa using mul_le_mul_of_nonneg_left hq₂ hd
  linarith

/-- The two local stabilizer witnesses and a uniform remainder imply the
numeric constant in Eq. (main-uniform-mean-gap). -/
theorem two_witness_mean_gap (ε a b c d gap err : ℝ)
    (hε : 0 ≤ ε) (ha : ε / 4 ≤ a) (hb : ε / 4 ≤ b)
    (hc : ε / 4 ≤ c) (hd : ε / 4 ≤ d)
    (hexpand : 4 * (a * b + c * d) - err ≤ gap) (herr : err ≤ ε^2 / 4) :
    ε ^ 2 / 4 ≤ gap := by
  have he : 0 ≤ ε / 4 := by positivity
  have h₀ := mul_le_mul ha hb he (le_trans he ha)
  have h₁ := mul_le_mul hc hd he (le_trans he hc)
  nlinarith

/-- Any nonnegative normalized weighting of an accepted pool must give
positive weight to at least one proposal at or below the target score. -/
theorem pool_contains_low_score {Ω : Type*} (pool : Finset Ω) (w score : Ω → ℝ)
    (hw : ∀ x ∈ pool, 0 ≤ w x) (hsum : ∑ x ∈ pool, w x = 1)
    (c : ℝ) (hpass : ∑ x ∈ pool, w x * score x ≤ c) :
    ∃ x ∈ pool, 0 < w x ∧ score x ≤ c := by
  classical
  by_contra! hnone
  have hterm (x : Ω) (hx : x ∈ pool) : w x * c ≤ w x * score x := by
    rcases eq_or_lt_of_le (hw x hx) with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hnone x hx hp).le hp.le
  have hwitness : ∃ x ∈ pool, 0 < w x := by
    by_contra! h
    have hz : ∑ x ∈ pool, w x = 0 :=
      Finset.sum_eq_zero (fun x hx => le_antisymm (h x hx) (hw x hx))
    linarith
  obtain ⟨y, hy, hyw⟩ := hwitness
  have hstrict : ∑ x ∈ pool, w x * c < ∑ x ∈ pool, w x * score x :=
    Finset.sum_lt_sum hterm ⟨y, hy, mul_lt_mul_of_pos_left (hnone y hy hyw) hyw⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hstrict
  linarith

/-- Exact normalized importance weighting on the finite support of the experiment. -/
theorem exact_reweighting {Ω : Type*} (s : Finset Ω) (P Q f : Ω → ℝ)
    (hnorm : ∑ x ∈ s, P x = 1) (habs : ∀ x ∈ s, Q x = 0 → P x = 0) :
    (∑ x ∈ s, Q x * (P x / Q x) * f x) / (∑ x ∈ s, Q x * (P x / Q x)) =
      ∑ x ∈ s, P x * f x := by
  have he (x : Ω) (hx : x ∈ s) : Q x * (P x / Q x) = P x := by
    by_cases hz : Q x = 0
    · simp [hz, habs x hx hz]
    · field_simp
  have hd : ∑ x ∈ s, Q x * (P x / Q x) = 1 :=
    (Finset.sum_congr rfl he).trans hnorm
  rw [hd, div_one]
  exact Finset.sum_congr rfl (fun x hx => by rw [he x hx])

end PeakedCircuits.MeanTest
end

-- Source module: PeakedCircuits.FiniteProbability
section

open scoped BigOperators

namespace PeakedCircuits.FiniteProbability

noncomputable section

def eventMass {Ω : Type*} [Fintype Ω] (law : Ω → ℝ) (event : Ω → Prop)
    [DecidablePred event] : ℝ := ∑ ω, if event ω then law ω else 0

/-- Finite union bound in the form needed for adversarial acceptance events. -/
theorem union_bound {Ω I : Type*} [Fintype Ω] [Fintype I]
    (law : Ω → ℝ) (hn : ∀ ω, 0 ≤ law ω)
    (accept : Ω → Prop) [DecidablePred accept]
    (bad : I → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (hcover : ∀ ω, accept ω → ∃ i, bad i ω) :
    eventMass law accept ≤ ∑ i, eventMass law (bad i) := by
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : accept ω
  · obtain ⟨i, hi⟩ := hcover ω ha
    rw [if_pos ha]
    calc
      law ω = (if bad i ω then law ω else 0) := (if_pos hi).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j : I => if bad j ω then law ω else 0)
        (fun j _ => by
          change 0 ≤ (if bad j ω then law ω else 0)
          split <;> simp [hn ω]) (Finset.mem_univ i)
  · rw [if_neg ha]
    exact Finset.sum_nonneg (fun j _ => by split <;> simp [hn ω])

/-- Proposition (reweighted-pauli-exponential-cost), after the
single-proposal Hoeffding bound is supplied. The weights and the acceptance
event may both depend on the entire proposal pool. -/
theorem reweighting_proposal_bound {Ω X : Type*} [Fintype Ω]
    (T m : ℕ) (ε : ℝ) (law : Ω → ℝ) (hn : ∀ ω, 0 ≤ law ω)
    (proposal : Ω → Fin T → X) (score : X → ℝ) (w : Ω → Fin T → ℝ)
    (accept : Ω → Prop) [DecidablePred accept]
    (hw : ∀ ω i, 0 ≤ w ω i) (hnorm : ∀ ω, ∑ i, w ω i = 1)
    (hpass : ∀ ω, accept ω → ∑ i, w ω i * score (proposal ω i) ≤ -(ε^2 / 8))
    (hrare : ∀ i : Fin T, eventMass law (fun ω => score (proposal ω i) ≤ -(ε^2 / 8)) ≤
       Real.exp (-(m : ℝ) * ε^4 / 128)) :
    eventMass law accept ≤ (T : ℝ) * Real.exp (-(m : ℝ) * ε^4 / 128) := by
  have hcover (ω : Ω) (ha : accept ω) :
      ∃ i : Fin T, score (proposal ω i) ≤ -(ε^2 / 8) := by
    obtain ⟨i, _, _, hi⟩ := MeanTest.pool_contains_low_score Finset.univ (w ω)
      (fun j => score (proposal ω j)) (fun i _ => hw ω i) (hnorm ω) _ (hpass ω ha)
    exact ⟨i, hi⟩
  calc
    _ ≤ ∑ i : Fin T, eventMass law (fun ω => score (proposal ω i) ≤ -(ε^2 / 8)) :=
      union_bound law hn accept _ hcover
    _ ≤ ∑ _i : Fin T, Real.exp (-(m : ℝ) * ε^4 / 128) :=
      Finset.sum_le_sum (fun i _ => hrare i)
    _ = _ := by simp

/-- Union step of the OffPeak random-angle argument. The small-ball
estimate for each syndrome enters as an explicit hypothesis. -/
theorem uniform_determinant_tail {Ω S : Type*} [Fintype Ω] [Fintype S]
    (law : Ω → ℝ) (hn : ∀ ω, 0 ≤ law ω) (det : Ω → S → ℝ)
    (u v : ℝ) (hsmall : ∀ s, eventMass law (fun ω => |det ω s| < u) ≤ v) :
    eventMass law (fun ω => ¬∀ s, u ≤ |det ω s|) ≤ Fintype.card S * v := by
  classical
  calc
    _ ≤ ∑ s, eventMass law (fun ω => |det ω s| < u) := by
      apply union_bound law hn
      intro ω h
      push_neg at h
      exact h
    _ ≤ ∑ _s : S, v := Finset.sum_le_sum (fun s _ => hsmall s)
    _ = _ := by simp

end

end PeakedCircuits.FiniteProbability
end

-- Source module: PeakedCircuits.OracleReduction
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators
namespace PeakedCircuits.OracleReduction

/-- A deterministic adaptive strategy. Fixing the prover's random coins fixes this tree. -/
inductive Tree (X Y : Type*) : ℕ → Type _
  | stop : Tree X Y 0
  | ask {q} (site : X) (next : Y → Tree X Y q) : Tree X Y (q + 1)

namespace Tree
variable {X Y : Type*}

/-- Answers actually obtained from the fixed oracle table. -/
def run {q : ℕ} (t : Tree X Y q) (f : X → Y) : Fin q → Y :=
  match t with
  | .stop => Fin.elim0
  | .ask x nxt => Fin.cons (f x) ((nxt (f x)).run f)

/-- Inputs selected along a proposed answer transcript. Repeated queries are allowed. -/
def sites {q : ℕ} (t : Tree X Y q) (y : Fin q → Y) : Fin q → X :=
  match t with
  | .stop => Fin.elim0
  | .ask x nxt => Fin.cons x ((nxt (y 0)).sites (Fin.tail y))

theorem run_eq_iff {q : ℕ} (t : Tree X Y q) (f : X → Y) (y : Fin q → Y) :
    t.run f = y ↔ ∀ i, f (t.sites y i) = y i := by
  induction t with
  | stop => simp [funext_iff]
  | ask x nxt ih =>
    constructor
    · intro h
      have h0 : f x = y 0 := congrFun h 0
      have ht : (nxt (f x)).run f = Fin.tail y := by
        funext i
        exact congrFun h i.succ
      rw [h0] at ht
      exact Fin.cases h0 ((ih (y 0) (Fin.tail y)).mp ht)
    · intro h
      have h0 : f x = y 0 := h 0
      have ht := (ih (y 0) (Fin.tail y)).mpr (fun i => h i.succ)
      funext i
      refine Fin.cases h0 ?_ i
      intro j
      change (nxt (f x)).run f j = y j.succ
      rw [h0]
      exact congrFun ht j
end Tree

noncomputable section
open Classical
attribute [local instance] propDecidable

def avg {Ω : Type*} [Fintype Ω] (v : Ω → ℝ) : ℝ :=
  (∑ ω, v ω) / Fintype.card Ω

def ind (p : Prop) : ℝ := if p then 1 else 0

theorem avg_congr {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ ω, f ω = g ω) :
    avg f = avg g := by rw [funext h]

theorem avg_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

theorem avg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    avg (fun _ : Ω => c) = c := by
  simp [avg, nsmul_eq_mul, Fintype.card_ne_zero]

theorem avg_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by simp [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_comm {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] (v : Ω → Λ → ℝ) :
    avg (fun i => avg (v i)) = avg (fun j => avg (fun i => v i j)) := by
  unfold avg
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem avg_sum {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] (v : Ω → Λ → ℝ) :
    avg (fun i => ∑ j, v i j) = ∑ j, avg (fun i => v i j) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

theorem avg_perm {Ω : Type*} [Fintype Ω] (p : Equiv.Perm Ω) (v : Ω → ℝ) :
    avg (fun i => v (p i)) = avg v := by unfold avg; rw [Equiv.sum_comp p]

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The structured oracle uses one independent table cell per coset.
The permutation at each input implements its local relabeling. -/
def actual (key : X → X) (mask : X → Equiv.Perm Y) (f : X → Y) (x : X) : Y :=
  mask x (f (key x))

def good {q} (t : Tree X Y q) (key : X → X) (y : Fin q → Y) : Prop :=
  Set.InjOn key (Set.range (t.sites y))

/-- Every collision-free leaf has exactly its decoy probability. This counts full
oracle tables and covers adaptive strategies, repeated queries, and arbitrary labels. -/
theorem good_leaf {q} (t : Tree X Y q) (key : X → X) (mask : X → Equiv.Perm Y)
    (y : Fin q → Y) (hg : good t key y) :
    avg (fun f : X → Y => ind (t.run (actual key mask f) = y)) =
    avg (fun f : X → Y => ind (t.run f = y)) := by
  classical
  have hmap : Set.MapsTo key (Set.range (t.sites y)) (↑(Finset.univ : Finset X) : Set X) :=
    fun _ _ => Finset.mem_univ _
  obtain ⟨ext, hext⟩ := hmap.exists_equiv_extend_of_card_eq (by simp) hg
  let p : Equiv.Perm X := ext.trans (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _))
  have hp i : p (t.sites y i) = key (t.sites y i) := hext _ ⟨i,rfl⟩
  let e : Equiv.Perm (X → Y) :=
    { toFun := fun f x => mask x (f (p x))
      invFun := fun f x => (mask (p.symm x)).symm (f (p.symm x))
      left_inv := by intro f; funext x; simp
      right_inv := by intro f; funext x; simp }
  calc
    _ = avg (fun f : X → Y => ind (t.run (e f) = y)) := by
      apply avg_congr
      intro f
      congr 1
      simp only [t.run_eq_iff]
      apply propext
      change (∀ i, mask _ (f (key (t.sites y i))) = y i) ↔
        (∀ i, mask _ (f (p (t.sites y i))) = y i)
      simp_rw [hp]
    _ = _ := avg_perm e (fun f => ind (t.run f = y))

/-- Expectation as a sum over all answer transcripts. -/
theorem sum_leaves {Ω T : Type*} [Fintype Ω] [Fintype T] (z : Ω → T) (v : T → ℝ) :
    avg (fun f => v (z f)) = ∑ y, v y * avg (fun f => ind (z f = y)) := by
  classical
  unfold avg
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  simp [ind, mul_ite]

theorem good_event {q} (t : Tree X Y q) (key : X → X) (mask : X → Equiv.Perm Y)
    (test : (Fin q → Y) → Prop) :
    avg (fun f : X → Y => ind (test (t.run (actual key mask f)) ∧ good t key (t.run (actual key mask f)))) =
    avg (fun f : X → Y => ind (test (t.run f) ∧ good t key (t.run f))) := by
  rw [sum_leaves (fun f => t.run (actual key mask f)) (fun y => ind (test y ∧ good t key y)),
      sum_leaves (fun f => t.run f) (fun y => ind (test y ∧ good t key y))]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : good t key y
  · rw [good_leaf t key mask y h]
  · simp [ind, h]

/-- Adaptive real/decoy transfer, proved from the full uniform oracle table. -/
theorem real_decoy {q} (t : Tree X Y q) (key : X → X) (mask : X → Equiv.Perm Y)
    (test : (Fin q → Y) → Prop) :
    avg (fun f : X → Y => ind (test (t.run (actual key mask f)))) ≤
    avg (fun f : X → Y => ind (test (t.run f))) +
      avg (fun f : X → Y => ind (¬ good t key (t.run f))) := by
  have hg := good_event t key mask (fun y => ¬test y)
  let F := fun f => t.run (actual key mask f)
  have h₁ := avg_mono (f := fun f => ind (test (F f)))
    (g := fun f => 1 - ind (¬test (F f) ∧ good t key (F f)))
    (fun f => by by_cases h : test (F f) <;> simp [ind,h] <;> split <;> norm_num)
  have h₂ := avg_mono (f := fun f => 1 - ind (¬test (t.run f) ∧ good t key (t.run f)))
    (g := fun f => ind (test (t.run f)) + ind (¬good t key (t.run f)))
    (fun f => by by_cases h : test (t.run f) <;> by_cases h' : good t key (t.run f) <;> simp [ind,h,h'])
  rw [avg_sub] at h₁ h₂
  rw [avg_add] at h₂
  exact h₁.trans (by simpa only [F, hg] using h₂)

abbrev QueryPair (q : ℕ) := (j : Fin q) × Fin j.val

theorem card_queryPair (q : ℕ) : Fintype.card (QueryPair q) = q.choose 2 := by
  simp only [QueryPair, Fintype.card_sigma, Fintype.card_fin]
  induction q with
  | zero => simp
  | succ n h => simp [Fin.sum_univ_castSucc, Nat.choose_succ_succ, h, Nat.add_comm]

theorem avg_union {Ω I : Type*} [Fintype Ω] [Fintype I]
    (A : Ω → Prop) (B : I → Ω → Prop) (hc : ∀ ω, A ω → ∃ i, B i ω) :
    avg (fun ω => ind (A ω)) ≤ ∑ i, avg (fun ω => ind (B i ω)) := by
  rw [← avg_sum]
  apply avg_mono
  intro ω
  by_cases h : A ω
  · obtain ⟨i,hi⟩ := hc ω h
    calc
      ind (A ω) = ind (B i ω) := by simp [ind,h,hi]
      _ ≤ _ := Finset.single_le_sum (f := fun j => ind (B j ω))
        (fun j _ => by simp [ind]; split <;> norm_num) (Finset.mem_univ i)
  · simp only [ind, if_neg h]
    exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

variable {H : Type*} [Fintype H]

theorem birthday {q} (t : Tree X Y q) (key : H → X → X)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hpair : ∀ x x', x ≠ x' → avg (fun h => ind (key h x = key h x')) ≤ δ)
    (y : Fin q → Y) :
    avg (fun h => ind (¬good t (key h) y)) ≤ (q.choose 2 : ℝ) * δ := by
  let site := t.sites y
  let coll := fun (p : QueryPair q) (h : H) =>
    let i : Fin q := ⟨p.2.val,lt_trans p.2.isLt p.1.isLt⟩
    site i ≠ site p.1 ∧ key h (site i) = key h (site p.1)
  have cover h (hc : ¬good t (key h) y) : ∃ i, coll i h := by
    change ¬ Set.InjOn _ _ at hc
    simp only [Set.InjOn, Set.mem_range, forall_exists_index] at hc
    push_neg at hc
    obtain ⟨_,i,rfl,_,j,rfl,he,hn⟩ := hc
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ⟨⟨j, ⟨i.val, lt⟩⟩, hn, he⟩
    · exact False.elim (hn (eq ▸ rfl))
    · exact ⟨⟨i, ⟨j.val, gt⟩⟩, Ne.symm hn, he.symm⟩
  calc
    _ ≤ ∑ p, avg (fun h => ind (coll p h)) := avg_union _ _ cover
    _ ≤ ∑ _p : QueryPair q, δ := by
      apply Finset.sum_le_sum
      intro p _
      dsimp [coll]
      by_cases he : site ⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩ = site p.1
      · simpa [he,ind,avg] using hδ
      · simpa [he] using (hpair _ _ he)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_queryPair, nsmul_eq_mul]

/-- Bound the adaptive structured experiment using a bound on the decoy test
for every fixed transcript and on the probability that a fixed distinct
pair of inputs has the same hidden key. Neither a transcript coupling nor
a birthday bound is assumed. -/
theorem adaptive_query_bound [Nonempty X] [Nonempty Y] [Nonempty H]
    {q} (t : Tree X Y q) (key : H → X → X) (mask : H → X → Equiv.Perm Y)
    (test : H → (Fin q → Y) → Prop) (δ κ : ℝ) (hδ : 0 ≤ δ)
    (hpair : ∀ x x', x ≠ x' → avg (fun h => ind (key h x = key h x')) ≤ δ)
    (htest : ∀ y, avg (fun h => ind (test h y)) ≤ κ) :
    avg (fun h => avg (fun f : X → Y => ind (test h (t.run (actual (key h) (mask h) f))))) ≤
      κ + (q.choose 2 : ℝ) * δ := by
  calc
    _ ≤ avg (fun h =>
      avg (fun f : X → Y => ind (test h (t.run f))) +
      avg (fun f : X → Y => ind (¬good t (key h) (t.run f)))) :=
      avg_mono (fun h => real_decoy t (key h) (mask h) (test h))
    _ = _ := avg_add _ _
    _ ≤ _ := by
      apply add_le_add
      · rw [avg_comm]
        exact (avg_mono (fun f => htest (t.run f))).trans_eq (avg_const _)
      · rw [avg_comm]
        exact (avg_mono (fun f => birthday t key δ hδ hpair (t.run f))).trans_eq (avg_const _)

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionHidden
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance 10000] propDecidable

abbrev Pair (I : Type*) := {u : I × I // u.1 ≠ u.2}

def pairPerm {I : Type*} (e : Equiv.Perm I) : Equiv.Perm (Pair I) :=
  { toFun := fun x => ⟨(e x.val.1, e x.val.2), e.injective.ne x.2⟩
    invFun := fun x => ⟨(e.symm x.val.1, e.symm x.val.2), e.symm.injective.ne x.2⟩
    left_inv := by intro x; ext <;> simp
    right_inv := by intro x; ext <;> simp }

def flipPair {I : Type*} : Equiv.Perm (Pair I) :=
  { toFun := fun x => ⟨(x.val.2, x.val.1), x.2.symm⟩
    invFun := fun x => ⟨(x.val.2, x.val.1), x.2.symm⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl }

/-- Each entry in a uniformly random ordered pair of distinct elements is uniform. -/
theorem first_uniform {I : Type*} [Fintype I] [Nonempty (Pair I)]
    (v : I → ℝ) : avg (fun h : Pair I => v h.val.1) = avg v := by
  have hf (i j : I) :
      avg (fun h : Pair I => ind (h.val.1 = i)) =
      avg (fun h : Pair I => ind (h.val.1 = j)) := by
    have hp := avg_perm (pairPerm (Equiv.swap i j)) (fun h : Pair I => ind (h.val.1 = j))
    convert hp using 2
    ext h
    change ind (h.val.1 = i) = ind (Equiv.swap i j h.val.1 = j)
    rw [Equiv.apply_eq_iff_eq_symm_apply]
    simp
  let i₀ : I := (Classical.choice (inferInstance : Nonempty (Pair I))).val.1
  have hmass := sum_leaves (fun h : Pair I => h.val.1) (fun _ => (1 : ℝ))
  simp only [avg_const, one_mul] at hmass
  have heach (i : I) : avg (fun h : Pair I => ind (h.val.1 = i)) =
      1 / (Fintype.card I : ℝ) := by
    rw [eq_div_iff]
    · calc
        _ = ∑ _ : I, avg (fun h : Pair I => ind (h.val.1 = i)) := by simp [mul_comm]
        _ = ∑ j : I, avg (fun h : Pair I => ind (h.val.1 = j)) :=
          Finset.sum_congr rfl (fun j _ => hf i j)
        _ = 1 := hmass.symm
    · letI : Nonempty I := ⟨i₀⟩
      positivity
  rw [sum_leaves (fun h : Pair I => h.val.1) v]
  simp_rw [heach, mul_one_div]
  exact (Finset.sum_div ..).symm

theorem second_uniform {I : Type*} [Fintype I] [Nonempty (Pair I)] (v : I → ℝ) :
    avg (fun h : Pair I => v h.val.2) = avg v := by
  exact (avg_perm flipPair (fun h : Pair I => v h.val.1)).trans (first_uniform v)

abbrev NZ (G : Type*) [Zero G] := {x : G // x ≠ 0}

variable {G : Type*} [AddCommGroup G]

private theorem sum_nz (two : ∀ x : G, x+x=0) (h : Pair (NZ G)) :
    h.val.1.val + h.val.2.val ≠ 0 := by
  intro e
  have h' := congrArg (fun v => h.val.1.val + v) e
  simp only [← add_assoc,two, zero_add,add_zero] at h'
  exact h.2 (Subtype.ext h'.symm)

def third (two : ∀ x : G, x+x=0) (h : Pair (NZ G)) : NZ G :=
  ⟨h.val.1.val + h.val.2.val, sum_nz two h⟩

def shearPair (two : ∀ x : G, x+x=0) : Equiv.Perm (Pair (NZ G)) := by
  let e (h : Pair (NZ G)) : Pair (NZ G) :=
    ⟨(h.val.1, third two h), by
      intro eq
      have he : h.val.1.val = h.val.1.val + h.val.2.val := congrArg Subtype.val eq
      exact h.val.2.2 (by simpa using he.symm)⟩
  have he (h : Pair (NZ G)) : e (e h) = h := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change h.val.1.val + (h.val.1.val + h.val.2.val) = h.val.2.val
      rw [← add_assoc, two, zero_add]
  exact ⟨e,e,he,he⟩

theorem third_uniform [Fintype G] [Nonempty (Pair (NZ G))] (two : ∀ x : G, x+x=0)
    (v : NZ G → ℝ) : avg (fun h : Pair (NZ G) => v (third two h)) = avg v :=
  (avg_perm (shearPair two) (fun h : Pair (NZ G) => v h.val.2)).trans (second_uniform v)

theorem avg_singleton {I : Type*} [Fintype I] (u : I) :
    avg (fun x : I => ind (x=u)) = 1 / (Fintype.card I : ℝ) := by
  simp [avg,ind]

def inPeriod (h : Pair (NZ G)) (d : G) : Prop :=
  d = 0 ∨ d = h.val.1.val ∨ d = h.val.2.val ∨ d = h.val.1.val + h.val.2.val

/-- The three nonzero elements of the hidden rank-two subspace each have uniform
marginal law. This gives the per-query-pair bound in the actual hidden-vector model. -/
theorem hidden_collision [Fintype G] [Nonempty (Pair (NZ G))]
    (two : ∀ x : G, x+x=0) (d : G) (hd : d ≠ 0) :
    avg (fun h : Pair (NZ G) => ind (inPeriod h d)) ≤ 3 / Fintype.card (NZ G) := by
  let z : NZ G := ⟨d,hd⟩
  let bit (x : NZ G) := ind (x = z)
  have major (h : Pair (NZ G)) : ind (inPeriod h d) ≤
      bit h.val.1 + bit h.val.2 + bit (third two h) := by
    unfold inPeriod ind bit
    change (if d=0 ∨ d=h.val.1.val ∨ d=h.val.2.val ∨ d=(third two h).val then (1 : ℝ) else 0) ≤
      (if h.val.1=z then 1 else 0) + (if h.val.2=z then 1 else 0) + (if third two h=z then 1 else 0)
    simp only [hd,false_or,Subtype.ext_iff,eq_comm (b:=z.val)]
    split_ifs <;> simp_all [z] <;> norm_num
  have bound := avg_mono major
  rw [avg_add, avg_add, first_uniform bit, second_uniform bit, third_uniform two bit] at bound
  have hbit : avg bit = 1 / Fintype.card (NZ G) := avg_singleton z
  rw [hbit] at bound
  exact bound.trans_eq (by ring)

/-- The counting bound is independent of the chosen enumeration of the finite spaces. -/
theorem hidden_collision_explicit [Fintype G] [Nonempty (Pair (NZ G))]
    (two : ∀ x : G, x+x=0) (d : G) (hd : d≠0)
    (iH : Fintype (Pair (NZ G))) (iZ : Fintype (NZ G)) :
    @avg _ iH (fun h : Pair (NZ G) => ind (inPeriod h d)) ≤ 3 / (@Fintype.card _ iZ : ℝ) := by
  convert hidden_collision two d hd using 2
  exact congrArg (fun e : Fintype (NZ G) => (@Fintype.card _ e : ℝ)) (Subsingleton.elim _ _)

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionWalsh
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def sbit (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

def walsh {n} (z x : Bits n) : ℝ :=
  ∏ i, sbit (z i * x i)

theorem walsh_orth {n} (x y : Bits n) :
    (∑ z, walsh z x * walsh z y) = if x=y then (2:ℝ)^n else 0 := by
  classical
  have bit (a b : ZMod 2) : (∑ t : ZMod 2, sbit (t*a) * sbit (t*b)) =
      if a=b then 2 else 0 := by
    have hu : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
    rw [hu]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl <;> rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;> norm_num [sbit]
  unfold walsh
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (t : ZMod 2) => sbit (t*x i)*sbit (t*y i))]
  simp_rw [bit]
  split_ifs with h
  · subst y; simp
  · have e : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := e
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem bits_two {n} (x : Bits n) : x+x=0 := by
  funext i
  change x i + x i = 0
  generalize x i = v
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) v with rfl | rfl <;> decide

theorem card_bits (n) : Fintype.card (Bits n) = 2^n := by simp [Bits, ZMod.card]

theorem card_nz_bits (n) : Fintype.card (NZ (Bits n)) = 2^n-1 := by
  classical
  have e := Fintype.card_subtype_compl (α := Bits n) (fun v => v=0)
  simpa [card_bits] using e

theorem nz_second_moment {n} [Nonempty (Pair (NZ (Bits n)))]
    (w : Bits n → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) :
    avg (fun z : NZ (Bits n) => Fourier.transform walsh w z.val ^2) ≤ ∑ x, w x^2 := by
  classical
  let κ := ∑ x, w x^2
  let N : ℝ := 2^n
  have hκ : κ ≤ 1 := by
    rw [← ht]
    apply Finset.sum_le_sum
    intro x _
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=w) (fun i _ => hw i) (Finset.mem_univ x)
    rw [ht] at h
    nlinarith [mul_nonneg (hw x) (sub_nonneg.mpr h)]
  have hzero : Fourier.transform walsh w 0 = 1 := by simpa [Fourier.transform,walsh,sbit] using ht
  have hall := Fourier.parseval walsh w N walsh_orth
  have hsum : (∑ z : NZ (Bits n), Fourier.transform walsh w z.val ^2) = N * κ - 1 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Bits n))
      (fun z => Fourier.transform walsh w z ^ 2) (Finset.mem_univ 0)
    rw [Finset.sum_subtype _ (show ∀ x : Bits n, x ∈ Finset.univ.erase 0 ↔ x ≠ 0 from fun x => by simp)] at h
    try dsimp only at h
    rw [hzero, hall] at h
    change _ = N * (∑ x, w x ^ 2) - 1
    linarith
  obtain ⟨h⟩ := (inferInstance : Nonempty (Pair (NZ (Bits n))))
  letI : Nonempty (NZ (Bits n)) := ⟨h.val.1⟩
  have hN : 0 < 2^n := pow_pos (by decide : 0<2) n
  have hcard : (Fintype.card (NZ (Bits n)) : ℝ) = N-1 := by
    rw [card_nz_bits, Nat.cast_sub (by omega)]
    norm_num [N]
  unfold avg
  rw [hsum]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [hcard]
  change _ ≤ κ * (N-1)
  linarith

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionSpread
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

/-- The square of the signed Gram kernel summed against two independent draws. -/
theorem gram_identity (w : X → ℝ) (a : I → X → ℝ) :
    (∑ x, ∑ y, (w x * w y) * (∑ i, a i x * a i y)^2) =
    ∑ i, ∑ j, (∑ x, w x * (a i x * a j x))^2 := by
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  -- Reorder the four sums so both sides enumerate (i,j,x,y).
  conv_lhs =>
    enter [2,y]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Weight-one and weight-two spread checks are the off-diagonal entries of the
Gram matrix of the constant feature and the n single-bit signs. -/
theorem spread_collision (w : X → ℝ) (a : I → X → ℝ) (τ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) (ha : ∀ i x, a i x * a i x = 1)
    (hs : ∀ i j, i ≠ j → |∑ x, w x * (a i x * a j x)| ≤ τ)
    [Nonempty I] :
    (∑ x, w x ^ 2) ≤ (1 + ((Fintype.card I : ℝ) - 1) * τ^2) / Fintype.card I := by
  classical
  let m : ℝ := Fintype.card I
  have hm : 0 < m := by dsimp [m]; positivity
  have hdiag (i : I) : (∑ x, w x * (a i x * a i x)) = 1 := by simpa only [ha,mul_one] using ht
  have hlo : (∑ x, w x ^ 2) * m^2 ≤ ∑ x, ∑ y, (w x * w y) * (∑ i, a i x * a i y)^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    have hl := Finset.single_le_sum (s := Finset.univ)
      (f := fun y => (w x * w y) * (∑ i, a i x * a i y)^2)
      (fun y _ => mul_nonneg (mul_nonneg (hw x) (hw y)) (sq_nonneg _)) (Finset.mem_univ x)
    simpa [m,ha,pow_two] using hl
  rw [gram_identity] at hlo
  have hle : (∑ i, ∑ j, (∑ x, w x * (a i x * a j x))^2) ≤
      ∑ i : I, ∑ j : I, ((if i=j then 1 else 0) + (if i=j then 0 else τ^2)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i=j
    · subst j; simp [hdiag]
    · simp only [h,if_false,zero_add]
      exact sq_le_sq' (abs_le.mp (hs i j h)).1 (abs_le.mp (hs i j h)).2
  have hsum (i : I) : (∑ j : I, ((if i=j then (1:ℝ) else 0) + (if i=j then 0 else τ^2))) =
      1 + (m - 1) * τ^2 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    congr 1
    calc
      _ = ∑ j : I, (τ^2 - (if i=j then τ^2 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp_all
      _ = _ := by simp [m,Finset.sum_sub_distrib]; ring
  simp_rw [hsum] at hle
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hle
  change _ ≤ m * _ at hle
  apply (le_div_iff₀ hm).mpr
  apply le_of_mul_le_mul_right (a := m) _ hm
  nlinarith only [hlo,hle]

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionTwoGap
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

abbrev Hidden (n : ℕ) := Pair (NZ (Bits n))

def periodMap {n} (h : Hidden n) : (ZMod 2 × ZMod 2) →+ Bits n :=
  { toFun := fun u => u.1 • h.val.1.val + u.2 • h.val.2.val
    map_zero' := by simp
    map_add' := by intro p q; simp [add_smul,add_add_add_comm] }

/-- A fixed representative of each coset of span(a,b). -/
def cosetKey {n} (h : Hidden n) (x : Bits n) : Bits n :=
  (QuotientAddGroup.mk (s := (periodMap h).range) x).out

theorem same_coset {n} (h : Hidden n) (x y : Bits n) :
    cosetKey h x = cosetKey h y ↔ inPeriod h (x-y) := by
  unfold cosetKey
  rw [Quotient.out_injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem,AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨u,v⟩,e⟩
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) u with rfl | rfl <;> rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) v with rfl | rfl <;> simp_all [periodMap,inPeriod]
  · rintro (e|e|e|e)
    · exact ⟨0,by simpa using e.symm⟩
    · exact ⟨(1,0),by simpa [periodMap] using e.symm⟩
    · exact ⟨(0,1),by simpa [periodMap] using e.symm⟩
    · exact ⟨(1,1),by simpa [periodMap] using e.symm⟩

def feature {n} : Option (Fin n) → Bits n → ℝ
  | none, _ => 1
  | some i, x => sbit (x i)

def Spread {n} (w : Bits n → ℝ) (τ : ℝ) : Prop :=
  ∀ i j : Option (Fin n), i ≠ j →
    |∑ x, w x * (feature i x * feature j x)| ≤ τ

theorem spread_bound {n} (w : Bits n → ℝ) (τ : ℝ)
    (hn : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) (hs : Spread w τ) :
    (∑ x, w x^2) ≤ (1 + n * τ^2) / (n+1) := by
  have h (i : Option (Fin n)) (x : Bits n) : feature i x * feature i x = 1 := by
    cases i with
    | none => simp [feature]
    | some j => by_cases h : x j = 0 <;> simp [feature,sbit,h]
  simpa using spread_collision w feature τ hn ht h hs

def hits {n} (h : Hidden n) (w : Bits n → ℝ) (θ τ : ℝ) : Prop :=
  let μ := Fourier.transform walsh w
  let tol := Real.sin (2*θ)^4 / 8
  Spread w τ ∧ |μ h.val.2.val - Oracle.syndromeTarget θ| ≤ tol ∧
    |(1 - μ h.val.1.val)/2 - Oracle.failureTarget θ| ≤ tol

theorem fixed_batch_bound {n} [Nonempty (Hidden n)] (w : Bits n → ℝ) (θ τ : ℝ)
    (hn : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) :
    avg (fun h : Hidden n => ind (hits h w θ τ)) ≤ 16 * ((1+n*τ^2)/(n+1)) := by
  by_cases hs : Spread w τ
  · let μ : Bits n → ℝ := Fourier.transform walsh w
    have htol : Real.sin (2*θ)^4 / 8 ≤ 1/8 := by
      have e : Real.sin (2*θ)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (2*θ),sq_nonneg (Real.cos (2*θ))]
      have e' := mul_self_le_mul_self (sq_nonneg (Real.sin (2*θ))) e
      nlinarith
    have hd (h : Hidden n) (hh : hits h w θ τ) : 1/4 < μ h.val.2.val := by
      have hb := (abs_le.mp hh.2.1).1
      change _ ≤ μ h.val.2.val - _ at hb
      linarith [Oracle.syndromeTarget_ge_half θ]
    have maj (h : Hidden n) : ind (hits h w θ τ) ≤ 16 * μ h.val.2.val ^2 := by
      by_cases h' : hits h w θ τ
      · rw [ind,if_pos h']
        nlinarith [hd h h', sq_nonneg (μ h.val.2.val - 1/4)]
      · rw [ind,if_neg h']; positivity
    have hp := avg_mono maj
    have hu : avg (fun h : Hidden n => 16 * μ h.val.2.val^2) =
        avg (fun z : NZ (Bits n) => 16 * μ z.val^2) := by
      convert second_uniform (fun z : NZ (Bits n) => 16 * μ z.val^2) using 2
    rw [hu] at hp
    have hm := nz_second_moment w hn ht
    have mult : avg (fun z : NZ (Bits n) => 16 * μ z.val^2) =
        16 * avg (fun z : NZ (Bits n) => μ z.val^2) := by unfold avg; rw [← Finset.mul_sum]; ring
    rw [mult] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (hm.trans (spread_bound w τ hn ht hs)) (by norm_num))
  · have zero (h : Hidden n) : ind (hits h w θ τ) = 0 := by simp [ind,hits,hs]
    simp_rw [zero]
    rw [avg_const]
    positivity

theorem coset_collision_bound {n} [Nonempty (Hidden n)] (x y : Bits n) (ne : x ≠ y) :
    avg (fun h : Hidden n => ind (cosetKey h x = cosetKey h y)) ≤ 3 / Fintype.card (NZ (Bits n)) := by
  calc
    _ = avg (fun h : Hidden n => ind (inPeriod h (x-y))) :=
      avg_congr _ _ (fun h => congrArg ind (propext (same_coset h x y)))
    _ ≤ _ := hidden_collision_explicit bits_two (x-y) (sub_ne_zero.mpr ne) _ _

/-- The acceptance probability in the classical query experiment, with independent
uniform draws of a secret and of the oracle table. -/
def acceptance {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H]
    {q} (t : Tree X Y q) (key : H → X → X) (mask : H → X → Equiv.Perm Y)
    (test : H → (Fin q → Y) → Prop) : ℝ :=
  avg (fun h => avg (fun f : X → Y => ind (test h (t.run (actual (key h) (mask h) f)))))

theorem acceptance_bound {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H]
    [Nonempty X] [Nonempty Y] [Nonempty H]
    {q} (t : Tree X Y q) (key : H → X → X) (mask : H → X → Equiv.Perm Y)
    (test : H → (Fin q → Y) → Prop) (δ κ : ℝ) (hδ : 0 ≤ δ)
    (hpair : ∀ x x', x ≠ x' → avg (fun h => ind (key h x = key h x')) ≤ δ)
    (htest : ∀ y, avg (fun h => ind (test h y)) ≤ κ) :
    acceptance t key mask test ≤ κ + (q.choose 2 : ℝ) * δ :=
  adaptive_query_bound t key mask test δ κ hδ hpair htest

/-- The classical adaptive two-gap oracle query bound. A prover may compute
any normalized output histogram from the answers and may query repeated inputs.
The mask is arbitrary; the result covers the two sign triples and the two phase
bits, with the prescribed in-coset bit flips. The coefficient 16 improves the
published 32 for joint acceptance, as acceptance already requires a biased
syndrome parity. -/
theorem two_gap_classical_bound {n q : ℕ} [Nonempty (Hidden n)]
    {Y : Type*} [Fintype Y] [Nonempty Y]
    (t : Tree (Bits n) Y q) (mask : Hidden n → Bits n → Equiv.Perm Y)
    (w : (Fin q → Y) → Bits n → ℝ) (hn : ∀ y x, 0 ≤ w y x)
    (ht : ∀ y, ∑ x, w y x = 1) (θ τ : ℝ) :
    acceptance t cosetKey mask (fun h y => hits h (w y) θ τ) ≤
    16 * ((1+n*τ^2)/(n+1)) + 3 * (q.choose 2 : ℝ) / (2^n - 1) := by
  let δ : ℝ := 3 / Fintype.card (NZ (Bits n))
  have dnonneg : 0 ≤ δ := by unfold δ; positivity
  have result := acceptance_bound t cosetKey mask (fun h y => hits h (w y) θ τ) δ
    (16 * ((1+n*τ^2)/(n+1))) dnonneg (coset_collision_bound)
    (fun y => fixed_batch_bound (w y) θ τ (hn y) (ht y))
  apply result.trans_eq
  unfold δ
  have cardz : Fintype.card (NZ (Bits n)) = 2^n-1 := by
    convert card_nz_bits n using 2
  rw [cardz, Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num))]
  push_cast
  ring

theorem hidden_nonempty {n : ℕ} (hn : 2 ≤ n) : Nonempty (Hidden n) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i,j] at this
  let a : Bits n := fun l => if l=i then 1 else 0
  let b : Bits n := fun l => if l=j then 1 else 0
  have ha : a ≠ 0 := by intro e; have t := congrFun e i; simpa [a] using t
  have hb : b ≠ 0 := by intro e; have t := congrFun e j; simpa [b] using t
  refine ⟨⟨(⟨a,ha⟩,⟨b,hb⟩),?_⟩⟩
  intro e
  have he : a = b := congrArg Subtype.val e
  have t := congrFun he i
  simpa [a,b,hij] using t

/-- Arbitrary private random coins, independent of the hidden vectors and oracle.
Each realization may use a different query tree and return a different histogram. -/
theorem randomized_classical_bound {n q : ℕ} (hsize : 2 ≤ n)
    {Y C : Type*} [Fintype Y] [Nonempty Y] [Fintype C]
    (ρ : C → ℝ) (coins : ∀ c, 0 ≤ ρ c) (total : ∑ c, ρ c = 1)
    (tree : C → Tree (Bits n) Y q) (mask : Hidden n → Bits n → Equiv.Perm Y)
    (w : C → (Fin q → Y) → Bits n → ℝ) (hn : ∀ c y x, 0 ≤ w c y x)
    (ht : ∀ c y, ∑ x, w c y x = 1) (θ τ : ℝ) :
    (∑ c, ρ c * acceptance (tree c) cosetKey mask (fun h y => hits h (w c y) θ τ)) ≤
      16 * ((1+n*τ^2)/(n+1)) + 3 * (q.choose 2 : ℝ) / (2^n - 1) := by
  letI : Nonempty (Hidden n) := hidden_nonempty hsize
  calc
    _ ≤ ∑ c, ρ c * (16 * ((1+n*τ^2)/(n+1)) + 3 * (q.choose 2 : ℝ) / (2^n - 1)) :=
      Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left
        (two_gap_classical_bound (tree c) mask (w c) (hn c) (ht c) θ τ) (coins c))
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]

/-- Inverting the finite bound gives the square-root query lower bound once
the spread term is smaller than the target success probability. -/
theorem query_lower (q : ℕ) (p spread N : ℝ) (hN : 1< N)
    (h : p ≤ spread + 3 * (q.choose 2 : ℝ) / (N-1)) :
    Real.sqrt ((2/3) * (p-spread) * (N-1)) ≤ q := by
  have hc : (q.choose 2 : ℝ) ≤ (q:ℝ)^2 / 2 := by
    simpa using (Nat.choose_le_pow_div 2 q : (q.choose 2 : ℝ) ≤ (q:ℝ)^2 / (2 : ℕ).factorial)
  have he : (p - spread)*(N-1) ≤ 3*(q.choose 2 : ℝ) :=
    (le_div_iff₀ (by linarith)).mp (by linarith)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith only [he,hc]⟩

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionFourier
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section

theorem sbit_add (a b : ZMod 2) : sbit (a+b) = sbit a * sbit b := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl <;> rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;> norm_num [sbit] <;> decide

theorem walsh_shift {n} (v k x : Bits n) : walsh (v+k) x = walsh v x * walsh k x := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.add_apply,add_mul,sbit_add]

/-- Unnormalized signed Fourier amplitude. -/
def amplitude {n} (f : Bits n → ℝ) (x : Bits n) : ℝ := ∑ v, f v * walsh v x

/-- Honest Fourier sampling from an oracle constant on the cosets of a
period space has support in the annihilator. The natural acceptance rule of
both efficient-decoder models therefore has perfect ideal completeness. -/
theorem periodic_support {n} (f : Bits n → ℝ) (k x : Bits n)
    (period : ∀ v, f (v+k) = f v) (nonzero : amplitude f x ≠ 0) :
    walsh k x = 1 := by
  have t := Equiv.sum_comp (Equiv.addRight k) (fun v => f v * walsh v x)
  change (∑ v, f (v+k) * walsh (v+k) x) = amplitude f x at t
  simp_rw [period,walsh_shift, ← mul_assoc] at t
  rw [← Finset.sum_mul] at t
  change amplitude f x * walsh k x = amplitude f x at t
  exact (mul_right_eq_self₀.mp t).resolve_right nonzero

theorem walsh_abs {n} (v x : Bits n) : |walsh v x| = 1 := by
  have hs (b : ZMod 2) : |sbit b| = 1 := by unfold sbit; split <;> norm_num
  simp [walsh,Finset.abs_prod,hs]

/-- Replacing q oracle values changes every normalized Fourier amplitude by
at most 2q/N, including a set of sites chosen from an adaptive transcript. -/
theorem query_perturbation {n} (f g : Bits n → ℝ) (changed : Finset (Bits n))
    (off : ∀ x, x ∉ changed → f x = g x)
    (signf : ∀ x, |f x| ≤ 1) (signg : ∀ x, |g x| ≤ 1) (u : Bits n) :
    |amplitude f u/(2:ℝ)^n - amplitude g u/(2:ℝ)^n| ≤ 2 * changed.card / (2:ℝ)^n := by
  rw [← sub_div, abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold amplitude
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v : Bits n, |f v * walsh v u - g v * walsh v u| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ v : Bits n, if v ∈ changed then (2:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro v _
      by_cases e : v ∈ changed
      · rw [if_pos e,← sub_mul,abs_mul,walsh_abs,mul_one]
        exact (abs_sub _ _).trans (by linarith [signf v,signg v])
      · simp [e,off v e]
    _ = _ := by simp [Finset.sum_ite, mul_comm]

/-- When the maximizing label changes under a uniform additive perturbation,
the two original coefficient magnitudes were separated by at most twice its size. -/
theorem decoder_switch {I : Type*} (f g : I → ℝ) (a b : I) (ε : ℝ)
    (change : ∀ i, |f i - g i| ≤ ε)
    (ha : ∀ i, |f i| ≤ |f a|) (hb : ∀ i, |g i| ≤ |g b|) :
    0 ≤ |f a| - |f b| ∧ |f a| - |f b| ≤ 2 * ε := by
  constructor
  · linarith [ha b]
  · have e₁ := (abs_sub_abs_le_abs_sub (f a) (g a)).trans (change a)
    have e₂ := (abs_sub_abs_le_abs_sub (g b) (f b)).trans (by simpa only [abs_sub_comm] using change b)
    linarith [hb a]

/-- The first three signs are independent on each coset; the fourth is their product. -/
abbrev SignTriple := Bool × Bool × Bool

def sign (v : Bool) : ℝ := if v then -1 else 1

def fourSum (u : SignTriple) : ℝ :=
  sign u.1 + sign u.2.1 + sign u.2.2 + sign u.1 * sign u.2.1 * sign u.2.2

def allAgree (u : SignTriple) : Prop := u.1 = u.2.1 ∧ u.1 = u.2.2

theorem one_coset_mean (θ : ℝ) (u : SignTriple) :
    Real.cos (2*θ*fourSum u) = 1 - 2*ind (allAgree u)*Real.sin (4*θ)^2 := by
  have hcos : Real.cos (8*θ) = 1-2*Real.sin (4*θ)^2 := by
    rw [show (8:ℝ)*θ=2*(4*θ) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (4*θ)]
  rcases u with ⟨b,c,d⟩
  cases b <;> cases c <;> cases d <;> norm_num [fourSum,sign,ind,allAgree,Real.cos_neg]
    <;> simpa [show 2*θ*4 = 8*θ by ring,show 2*θ*(-4) = -(8*θ) by ring] using hcos

theorem all_agree_rate : avg (fun u : SignTriple => ind (allAgree u)) = 1/4 := by
  simp [avg,Fintype.sum_prod_type, Fintype.sum_bool, allAgree,ind]
  norm_num

theorem coset_target (θ : ℝ) :
    avg (fun u : SignTriple => Real.cos (2*θ*fourSum u)) = Oracle.syndromeTarget θ := by
  simp_rw [one_coset_mean, avg_sub, avg_const]
  have h (u : SignTriple) : 2 * ind (allAgree u) * Real.sin (4*θ)^2 =
      (2 * Real.sin (4*θ)^2) * ind (allAgree u) := by ring
  simp_rw [h]
  have hm (c : ℝ) (v : SignTriple → ℝ) : avg (fun u => c * v u) = c * avg v := by
    unfold avg
    rw [← Finset.mul_sum]
    ring
  rw [hm,all_agree_rate]
  have hf := Oracle.failureTarget_eq θ
  unfold Oracle.failureTarget at hf
  linarith

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionPeriods
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

/-- Fourier characterization of membership in the annihilator of an arbitrary
parameterized hidden space. -/
theorem annihilator_sum {n k} (P : Bits k →+ Bits n) (x : Bits n) :
    (∑ d : Bits k, walsh (P d) x) =
      (2:ℝ)^k * ind (∀ d, walsh (P d) x = 1) := by
  by_cases h : ∀ d, walsh (P d) x = 1
  · simp [h,ind,card_bits]
  · obtain ⟨b,hb⟩ := not_forall.mp h
    have flip : walsh (P b) x = -1 := by
      have ha := walsh_abs (P b) x
      rcases abs_cases (walsh (P b) x) with hc|hc
      · exact False.elim (hb (hc.1.symm.trans ha))
      · linarith [hc.1]
    have hperm := Equiv.sum_comp (Equiv.addRight b) (fun d => walsh (P d) x)
    change (∑ d, walsh (P (d+b)) x) = _ at hperm
    simp_rw [map_add,walsh_shift,flip,mul_neg_one,Finset.sum_neg_distrib] at hperm
    simp [ind,h]; linarith

def peakMass {n k} (P : Bits k →+ Bits n) (w : Bits n → ℝ) : ℝ :=
  ∑ x, w x * ind (∀ d, walsh (P d) x = 1)

theorem peakMass_spectrum {n k} (P : Bits k →+ Bits n) (w : Bits n → ℝ)
    (ht : ∑ x, w x = 1) :
    (2:ℝ)^k * peakMass P w - 1 =
    ∑ d : Bits k, if d=0 then 0 else Fourier.transform walsh w (P d) := by
  classical
  have hsum : (2:ℝ)^k * peakMass P w = ∑ d : Bits k, Fourier.transform walsh w (P d) := by
    unfold peakMass Fourier.transform
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum, annihilator_sum]
    ring
  rw [hsum]
  have hzero : Fourier.transform walsh w (P 0) = 1 := by
    simpa [Fourier.transform,walsh,sbit] using ht
  calc
    _ = ∑ d : Bits k, (Fourier.transform walsh w (P d) -
       (if d=0 then Fourier.transform walsh w (P 0) else 0)) := by simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,if_true,hzero]
    _ = _ := by apply Finset.sum_congr rfl; intro d _; by_cases h : d=0 <;> simp [h]

def periodKey {n k} (P : Bits k →+ Bits n) (x : Bits n) : Bits n :=
  (QuotientAddGroup.mk (s := P.range) x).out

theorem periodKey_iff {n k} (P : Bits k →+ Bits n) (x y : Bits n) :
    periodKey P x = periodKey P y ↔ ∃ d, P d = x-y := by
  unfold periodKey
  rw [Quotient.out_injective.eq_iff,QuotientAddGroup.eq_iff_sub_mem,AddMonoidHom.mem_range]

/-- The exponential query bound reduces to first moments of the individual
nonzero period images. The images may be correlated. -/
theorem period_fixed_batch {n k} {H : Type*} [Fintype H] [Nonempty H]
    (P : H → Bits k →+ Bits n) (w : Bits n → ℝ) (τ C : ℝ) (hn : ∀ x, 0 ≤ w x)
    (ht : ∑ x, w x = 1) (hC : 0 ≤ C)
    (mom : ∀ d : Bits k, d≠0 → avg (fun h => Fourier.transform walsh w (P h d)^2) ≤ C * ∑ x, w x^2) :
    avg (fun h => ind (Spread w τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (P h) w)) ≤
      9 * ((2:ℝ)^k)^2 * C * ((1+n*τ^2)/(n+1)) := by
  classical
  let r : ℝ := 2^k
  have hr : 0 < r := by unfold r; positivity
  let u (h : H) (d : Bits k) := if d=0 then 0 else Fourier.transform walsh w (P h d)
  let κ := ∑ x, w x^2
  have hκ : 0 ≤ κ := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases hs : Spread w τ
  · have hh (h : H) : ind (Spread w τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (P h) w) ≤
        9*r*∑ d, u h d ^2 := by
      have cs : (∑ d, u h d)^2 ≤ r * ∑ d, u h d^2 := by simpa [card_bits,r] using
        (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=u h))
      by_cases succeed : 4/(3*r) ≤ peakMass (P h) w
      · have e := (div_le_iff₀ (by positivity)).mp succeed
        have spec := peakMass_spectrum (P h) w ht
        change r * peakMass (P h) w - 1 = ∑ d, u h d at spec
        have lower : 1/3 ≤ ∑ d, u h d := by nlinarith only [e,spec]
        rw [ind,if_pos ⟨hs,succeed⟩]
        nlinarith [sq_nonneg (∑ d, u h d - 1/3)]
      · rw [ind,if_neg (fun h => succeed h.2)]
        positivity
    have hu (d : Bits k) : avg (fun h => u h d ^2) ≤ C*κ := by
      by_cases h : d=0
      · simp [u,h,avg_const,mul_nonneg hC hκ]
      · simpa [u,h,κ] using mom d h
    have havg (f : H → ℝ) (a : ℝ) : avg (fun h => a * f h) = a * avg f := by
      unfold avg; rw [← Finset.mul_sum]; ring
    have b := avg_mono hh
    rw [havg,avg_sum] at b
    have bs := Finset.sum_le_sum (s:=Finset.univ) (fun d _ => hu d)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_bits,Nat.cast_pow,Nat.cast_ofNat] at bs
    have bc := mul_le_mul_of_nonneg_left (spread_bound w τ hn ht hs) hC
    change C*κ ≤ _ at bc
    change _ ≤ 9 * r^2 * C * _
    calc
      _ ≤ _ := b
      _ ≤ 9*r*(r*(C*κ)) := mul_le_mul_of_nonneg_left bs (by positivity)
      _ ≤ 9*r*(r*(C*((1+n*τ^2)/(n+1)))) := by gcongr
      _ = _ := by ring
  · have zero (h:H) : ind (Spread w τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (P h) w) = 0 := by simp [ind,hs]
    simp_rw [zero]; rw [avg_const]; positivity

/-- A uniform upper bound on the atoms of every nonzero random period image
implies both a Fourier second-moment bound and a query-collision bound. -/
theorem period_query_bound {n k q : ℕ} {H Y : Type*} [Fintype H] [Nonempty H]
    [Fintype Y] [Nonempty Y] (P : H → Bits k →+ Bits n) (η : ℝ) (hη : 0 ≤ η)
    (hatom : ∀ d : Bits k, d≠0 → ∀ z, avg (fun h => ind (P h d = z)) ≤ η)
    (t : Tree (Bits n) Y q) (mask : H → Bits n → Equiv.Perm Y)
    (w : (Fin q → Y) → Bits n → ℝ) (hn : ∀ y x, 0 ≤ w y x) (ht : ∀ y, ∑ x, w y x=1)
    (τ : ℝ) :
    acceptance t (fun h => periodKey (P h)) mask
      (fun h y => Spread (w y) τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (P h) (w y)) ≤
      9*((2:ℝ)^k)^2 * (η*(2:ℝ)^n) * ((1+n*τ^2)/(n+1)) + (q.choose 2 : ℝ)*((2:ℝ)^k*η) := by
  apply acceptance_bound _ _ _ _ _ _ (by positivity)
  · intro x y ne
    let bad (d : Bits k) (h : H) := d≠0 ∧ P h d = x-y
    have cover h (he : periodKey (P h) x = periodKey (P h) y) : ∃ d, bad d h := by
      obtain ⟨d,hd⟩ := (periodKey_iff (P h) x y).mp he
      exact ⟨d,fun e => (sub_ne_zero.mpr ne) (by simpa [e] using hd.symm),hd⟩
    have he := avg_union _ _ cover
    have bound (d : Bits k) : avg (fun h => ind (bad d h)) ≤ η := by
      by_cases e : d=0
      · simpa [bad,e,ind,avg_const] using hη
      · simpa [bad,e] using hatom d e (x-y)
    exact he.trans ((Finset.sum_le_sum (fun d _ => bound d)).trans_eq (by simp [card_bits]))
  · intro y
    apply period_fixed_batch P (w y) τ _ (hn y) (ht y) (by positivity)
    intro d hd
    let g := fun x => Fourier.transform walsh (w y) x ^2
    calc
      _ = ∑ x, g x * avg (fun h => ind (P h d=x)) := sum_leaves (fun h => P h d) g
      _ ≤ ∑ x, g x * η := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (hatom d hd x) (sq_nonneg _))
      _ = _ := by
        rw [← Finset.sum_mul]
        unfold g
        rw [Fourier.parseval walsh (w y) ((2:ℝ)^n) walsh_orth]
        ring

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionPrivate
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

/-- A statistic whose fibers are permuted transitively has the uniform distribution. -/
theorem uniform_by_symmetry {H U : Type*} [Fintype H] [Nonempty H] [Fintype U]
    (f : H → U)
    (symmetry : ∀ i j, ∃ e : Equiv.Perm H, ∀ h, f (e h) = j ↔ f h = i) (i : U) :
    avg (fun h => ind (f h = i)) = 1 / Fintype.card U := by
  have equal (j : U) : avg (fun h => ind (f h = i)) = avg (fun h => ind (f h = j)) := by
    obtain ⟨e,he⟩ := symmetry i j
    rw [← avg_perm e (fun h => ind (f h = j))]
    exact avg_congr _ _ (fun h => congrArg ind (propext (he h).symm))
  have total := sum_leaves f (fun _ => (1:ℝ))
  simp only [avg_const,one_mul] at total
  letI : Nonempty U := ⟨i⟩
  rw [eq_div_iff (by positivity)]
  calc
    _ = ∑ _j : U, avg (fun h => ind (f h = i)) := by simp [mul_comm]
    _ = _ := (Finset.sum_congr rfl (fun j _ => equal j)).trans total.symm

def matrixAction {k m} (H : Fin k → Bits m) : Bits k →+ Bits m :=
  { toFun := fun d => ∑ i, d i • H i
    map_zero' := by simp
    map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib] }

private theorem pick_pivot {k} (d : Bits k) (hd : d≠0) :
    ∃ i, d i = 1 := by
  have ex : ∃ i, d i ≠ 0 := by
    by_contra! e
    exact hd (funext e)
  obtain ⟨i,hi⟩ := ex
  have bit_one (z : ZMod 2) (hne : z≠0) : z=1 := by rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;> simp_all
  exact ⟨i,bit_one _ hi⟩

private theorem matrix_sum {k m} (d : Bits k) (H H' : Fin k → Bits m) :
    matrixAction (H+H') d = matrixAction H d + matrixAction H' d := by
  change (∑ i, d i • (H i+H' i)) = (∑ i, d i • H i) + ∑ i, d i • H' i
  simp_rw [smul_add,Finset.sum_add_distrib]

private def singletonColumn {k m} (i : Fin k) (v : Bits m) (j : Fin k) : Bits m :=
  if i=j then v else 0

private theorem matrix_single {k m} (d : Bits k) (i : Fin k) (hi : d i=1) (v : Bits m) :
    matrixAction (singletonColumn i v) d = v := by
  change (∑ j, d j • (if i=j then v else 0)) = v
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji; simp [Ne.symm hji]
  · simp

private theorem matrix_translation {k m} (d : Bits k) (hd : d ≠ 0) (u v : Bits m) :
    ∃ e : Equiv.Perm (Fin k → Bits m), ∀ H, matrixAction (e H) d = v ↔ matrixAction H d = u := by
  obtain ⟨i,hi⟩ := pick_pivot d hd
  refine ⟨Equiv.addRight (singletonColumn i (v-u)),?_⟩
  intro H
  change matrixAction (H+singletonColumn i (v-u)) d = v ↔ _
  rw [matrix_sum,matrix_single d i hi]
  constructor <;> intro he
  · calc
      matrixAction H d = (matrixAction H d + (v-u)) - (v-u) := (add_sub_cancel_right _ _).symm
      _ = u := by rw [he]; abel
  · rw [he]; abel

theorem matrix_uniform {k m} (d : Bits k) (hd : d ≠ 0) (z : Bits m) :
    avg (fun H : Fin k → Bits m => ind (matrixAction H d = z)) = 1/(2:ℝ)^m := by
  have h := uniform_by_symmetry (fun H : Fin k → Bits m => matrixAction H d) (matrix_translation d hd) z
  simpa [card_bits] using h

def privatePeriod {k m n} (join : Bits k × Bits m ≃+ Bits n) (H : Fin k → Bits m) :
    Bits k →+ Bits n :=
  join.toAddMonoidHom.comp ((AddMonoidHom.id _).prod (matrixAction H))

def unitBit {k} (j : Fin k) : Bits k := fun i => if i=j then 1 else 0

theorem unit_expansion {k} (d : Bits k) : ∑ i, d i • unitBit i = d := by
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [unitBit]
  · intro i _ hij
    simp [unitBit,Ne.symm hij]
  · simp

theorem matrix_unit {k m} (H : Fin k → Bits m) (j : Fin k) : matrixAction H (unitBit j) = H j := by
  change (∑ i, (if i=j then (1:ZMod 2) else 0) • H i) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

private theorem char_product {k n} (s : Finset (Fin k)) (P : Bits k →+ Bits n) (x : Bits n)
    (d : Bits k) : walsh (P (∑ i ∈ s, d i • unitBit i)) x =
      ∏ i ∈ s, walsh (P (d i • unitBit i)) x := by
  induction s using Finset.induction with
  | empty => simp [walsh,sbit]
  | insert i s hi ih => rw [Finset.sum_insert hi, map_add, walsh_shift, ih, Finset.prod_insert hi]

/-- Only k generator parities need be checked to decide annihilator membership. -/
theorem generator_decoder {k n} (P : Bits k →+ Bits n) (x : Bits n) :
    (∀ d, walsh (P d) x=1) ↔ ∀ i, walsh (P (unitBit i)) x=1 := by
  refine ⟨fun h i => h _,fun h d => ?_⟩
  rw [show walsh (P d) x = walsh (P (∑ i, d i • unitBit i)) x by rw [unit_expansion],char_product]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : d i=0
  · simp [hi,walsh,sbit]
  · have hone : d i=1 := by
      have aux (b : ZMod 2) (hb : b≠0) : b=1 := by rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;> simp_all
      exact aux _ hi
    simpa [hone] using h i

/-- Under the public coordinate change, the logical parity on generator i must
equal the syndrome parity specified by column H_i. In binary notation these
k equalities are exactly ℓ = Hᵀs. -/
theorem coordinate_decoder {k m n} (join : Bits k × Bits m ≃+ Bits n)
    (H : Fin k → Bits m) (x : Bits n) :
    (∀ d, walsh (privatePeriod join H d) x=1) ↔
    ∀ i, walsh (join (unitBit i,0)) x = walsh (join (0,H i)) x := by
  rw [generator_decoder]
  apply forall_congr'
  intro i
  have e : privatePeriod join H (unitBit i) = join (unitBit i,0) + join (0,H i) := by
    rw [← map_add]
    simp [privatePeriod,matrix_unit]
  rw [e,walsh_shift]
  have absb := walsh_abs (join (0,H i)) x
  have bs : walsh (join (0,H i)) x = 1 ∨ walsh (join (0,H i)) x = -1 := by
    rcases abs_cases (walsh (join (0,H i)) x) with h|h
    · exact Or.inl (h.1.symm.trans absb)
    · right; linarith [h.1]
  rcases bs with h|h <;> rw [h] <;> constructor <;> intro e <;> linarith

/-- Exact zero failure for coherent Fourier sampling in both efficient-decoder
models, for every choice of the signs on the cosets. -/
theorem structured_quantum_decodes {k n} (P : Bits k →+ Bits n) (g : Bits n → ℝ)
    (x : Bits n) (hx : amplitude (fun v => g (periodKey P v)) x ≠ 0) :
    ∀ d, walsh (P d) x=1 := by
  intro d
  apply periodic_support _ _ _ _ hx
  intro v
  congr 1
  apply (periodKey_iff P _ _).mpr
  exact ⟨d,by abel⟩

theorem private_atom {k m n} (join : Bits k × Bits m ≃+ Bits n)
    (d : Bits k) (hd : d≠0) (z : Bits n) :
    avg (fun H : Fin k → Bits m => ind (privatePeriod join H d = z)) ≤ 1/(2:ℝ)^m := by
  have maj H : ind (privatePeriod join H d = z) ≤ ind (matrixAction H d = (join.symm z).2) := by
    by_cases he : privatePeriod join H d = z
    · have e := congrArg (fun x => (join.symm x).2) he
      have he' : matrixAction H d = (join.symm z).2 := by simpa [privatePeriod] using e
      simp [ind,he,he']
    · simp [ind,he]; split <;> norm_num
  exact (avg_mono maj).trans_eq (matrix_uniform d hd _)

/-- Classical query bound for all k in the private linear-decoder model. The public
coordinate change can be any additive isomorphism, and the random m-by-k key is
sampled column by column. For n=m+k this is O_k(1/n+τ²+q²/2ⁿ). -/
theorem private_decoder_bound {k m n q : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (join : Bits k × Bits m ≃+ Bits n) (t : Tree (Bits n) Y q)
    (w : (Fin q → Y) → Bits n → ℝ) (hn : ∀ y x, 0 ≤ w y x) (ht : ∀ y, ∑ x, w y x=1)
    (τ : ℝ) :
    acceptance t (fun H => periodKey (privatePeriod join H)) (fun _ _ => Equiv.refl Y)
      (fun H y => Spread (w y) τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (privatePeriod join H) (w y)) ≤
      9*((2:ℝ)^k)^2 * ((1/(2:ℝ)^m)*(2:ℝ)^n) * ((1+n*τ^2)/(n+1)) +
      (q.choose 2 : ℝ)*((2:ℝ)^k*(1/(2:ℝ)^m)) := by
  exact period_query_bound _ _ (by positivity) (private_atom join) _ _ w hn ht τ

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionPublic
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

abbrev LinearChange (n : ℕ) := Bits n ≃+ Bits n

noncomputable instance glEnum (n : ℕ) : Fintype (LinearChange n) :=
  Fintype.ofInjective (fun T : LinearChange n => (T : Bits n → Bits n)) DFunLike.coe_injective

private def coordinate {n} (i : Fin n) : Bits n →+ ZMod 2 := { toFun := fun x => x i, map_zero' := rfl, map_add' := fun _ _ => rfl }

private theorem binary_one {z : ZMod 2} (h : z≠0) : z=1 := by rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;> simp_all
private theorem binary_zero {z : ZMod 2} (h : z≠1) : z=0 := by rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;> simp_all

private theorem has_one {n} (x : NZ (Bits n)) : ∃ i, x.val i = 1 := by
  by_contra! hx
  exact x.2 (funext fun i => binary_zero (hx i))

private theorem common_functional {n} (x y : NZ (Bits n)) :
    ∃ p : Bits n →+ ZMod 2, p x.val = 1 ∧ p y.val=1 := by
  obtain ⟨i,hi⟩ := has_one x
  obtain ⟨j,hj⟩ := has_one y
  by_cases hy : y.val i = 1
  · exact ⟨coordinate i,hi,hy⟩
  by_cases hx : x.val j = 1
  · exact ⟨coordinate j,hx,hj⟩
  exact ⟨coordinate i + coordinate j, by simp [coordinate,hi,binary_zero hx],
    by simp [coordinate,hj,binary_zero hy]⟩

/-- A binary transvection taking one prescribed nonzero vector to another one. -/
theorem gl_transitive {n} (x y : NZ (Bits n)) : ∃ T : LinearChange n, T x.val = y.val := by
  obtain ⟨p, hx, hy⟩ := common_functional x y
  let c := y.val-x.val
  have hc : p c = 0 := by simp [c,hx,hy]
  let L (v : Bits n) := v + p v • c
  have pl v : p (L v) = p v := by
    change p (v + p v • c) = p v
    rw [map_add]
    by_cases h : p v = 0
    · simp [h]
    · simp [binary_one h,hc]
  have invol (v : Bits n) : L (L v) = v := by
    change (v + p v • c) + p (L v) • c = v
    rw [pl, add_assoc,bits_two,add_zero]
  refine ⟨⟨⟨L,L,invol,invol⟩,?_⟩,?_⟩
  · intro a b
    change a+b + p (a+b) • c = (a+p a • c) + (b+p b • c)
    rw [map_add,add_smul]
    abel
  · change x.val + p x.val • c = y.val
    rw [hx,one_smul]
    unfold c
    abel

def glPost {n} (E : LinearChange n) : Equiv.Perm (LinearChange n) :=
  { toFun := fun T => T.trans E
    invFun := fun T => T.trans E.symm
    left_inv := by intro T; ext x i; simp
    right_inv := by intro T; ext x i; simp }

private theorem gl_nonzero {n} (T : LinearChange n) (x : NZ (Bits n)) : T x.val ≠ 0 :=
  fun h => x.2 (T.injective (h.trans (map_zero T).symm))

theorem gl_atom {n} (x : NZ (Bits n)) (z : Bits n) :
    avg (fun T : LinearChange n => ind (T x.val=z)) ≤ 1/Fintype.card (NZ (Bits n)) := by
  by_cases hz : z=0
  · subst z
    have loc (T : LinearChange n) : ind (T x.val=0) = 0 := by simp [ind,gl_nonzero T x]
    simp_rw [loc]; rw [avg_const]; positivity
  let image (T : LinearChange n) : NZ (Bits n) := ⟨T x.val, gl_nonzero T x⟩
  have symm (i j : NZ (Bits n)) : ∃ e : Equiv.Perm (LinearChange n), ∀ T, image (e T)=j ↔ image T=i := by
    obtain ⟨L,hl⟩ := gl_transitive i j
    refine ⟨glPost L,fun T => ?_⟩
    simp only [Subtype.ext_iff]
    change L (T x.val) = j.val ↔ T x.val = i.val
    rw [← hl,L.injective.eq_iff]
  have hu := uniform_by_symmetry image symm (⟨z,hz⟩ : NZ (Bits n))
  apply le_of_eq
  simpa only [Subtype.ext_iff,image] using hu

/-- The decoder and the graph of the public matrix H are fixed. Conjugation by
a uniform invertible coordinate change makes every nonzero period uniform in
the set of all nonzero vectors. -/
theorem public_decoder_bound {n k q : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (P₀ : Bits k →+ Bits n) (hi : Function.Injective P₀)
    (t : Tree (Bits n) Y q) (w : (Fin q → Y) → Bits n → ℝ) (hn : ∀ y x, 0 ≤ w y x)
    (ht : ∀ y, ∑ x, w y x=1) (τ : ℝ) :
    let P := fun T : LinearChange n => T.toAddMonoidHom.comp P₀
    let η : ℝ := 1/Fintype.card (NZ (Bits n))
    acceptance t (fun T => periodKey (P T)) (fun _ _ => Equiv.refl Y)
      (fun T y => Spread (w y) τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (P T) (w y)) ≤
      9*((2:ℝ)^k)^2 * (η*(2:ℝ)^n) * ((1+n*τ^2)/(n+1)) + (q.choose 2 : ℝ)*((2:ℝ)^k*η) := by
  dsimp only
  apply period_query_bound _ _ (by positivity) _ _ _ _ hn ht τ
  intro d hd z
  have hne : P₀ d ≠ 0 := fun e => hd (hi (e.trans P₀.map_zero.symm))
  exact gl_atom ⟨P₀ d,hne⟩ z

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionGaussian
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

theorem avg_scale {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    avg (fun h => c*f h) = c*avg f := by unfold avg; rw [← Finset.mul_sum]; ring

def batchHit {X Ω : Type*} [Fintype X] (w : X → ℝ) (E : Ω → X → Prop) (h : Ω) : ℝ :=
  ∑ x, w x * ind (E h x)

/-- After any fixed classical transcript, the marginal/joint label estimates
from Berry--Esseen and the spread collision mass give an explicit soundness
bound. The same-syndrome pairs may be arbitrarily correlated. -/
theorem maximum_decoder_tail {X Ω S : Type*} [Fintype X] [Fintype Ω] [Nonempty Ω]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    (E : Ω → X → Prop) (syn : X → S) (p e₁ e₂ t : ℝ)
    (hp : 0 ≤ p) (he₂ : 0 ≤ e₂) (htpos : 0< t)
    (marg : ∀ x, p-e₁ ≤ avg (fun h => ind (E h x)))
    (joint : ∀ x y, syn x ≠ syn y →
      avg (fun h => ind (E h x ∧ E h y)) ≤ p^2 + e₂) :
    avg (fun h => ind (p+t ≤ batchHit w E h)) ≤
    ((∑ x, ∑ y, (w x * w y) * ind (syn x=syn y)) + e₂ + 2*p*e₁) / t^2 := by
  let hit := batchHit w E
  let col := (∑ x, ∑ y, (w x*w y)*ind (syn x=syn y))
  have hm : p-e₁ ≤ avg hit := by
    unfold hit batchHit
    rw [avg_sum]
    simp_rw [avg_scale]
    calc
      _ = ∑ x, w x * (p-e₁) := by rw [← Finset.sum_mul,ht,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (marg x) (hw x))
  have squared (h : Ω) : hit h^2 = ∑ x, ∑ y, (w x*w y)*ind (E h x ∧ E h y) := by
    unfold hit batchHit
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases ex : E h x <;> by_cases ey : E h y <;> simp [ind,ex,ey]
  have hpair (x y : X) : avg (fun h => ind (E h x ∧ E h y)) ≤
      ind (syn x=syn y) + (p^2+e₂) := by
    by_cases h : syn x=syn y
    · have u := avg_mono (f := fun h => ind (E h x ∧ E h y)) (g := fun _ => (1:ℝ))
        (fun ω => by by_cases hc : E ω x ∧ E ω y <;> simp [ind,hc])
      rw [avg_const] at u
      rw [show ind (syn x=syn y)=1 from by simp [ind,h]]; linarith [sq_nonneg p]
    · simpa [ind,h] using joint x y h
  have hm₂ : avg (fun h => hit h^2) ≤ col + (p^2+e₂) := by
    simp_rw [squared,avg_sum,avg_scale]
    calc
      _ ≤ ∑ x, ∑ y, (w x*w y)*(ind (syn x=syn y)+(p^2+e₂)) := Finset.sum_le_sum
        (fun x _ => Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hpair x y) (mul_nonneg (hw x) (hw y))))
      _ = _ := by
        simp_rw [mul_add,Finset.sum_add_distrib]
        unfold col
        congr 1
        simp_rw [mul_assoc,← Finset.mul_sum, ← Finset.sum_mul,ht,one_mul]
  have point (h : Ω) : t^2 * ind (p+t ≤ hit h) ≤ (hit h)^2 - (2*p)*hit h + p^2 := by
    by_cases e : p+t ≤ hit h
    · simp [ind,e]
      nlinarith [mul_nonneg (by linarith : 0 ≤ hit h-p-t) (by linarith : 0 ≤ hit h-p+t)]
    · simp [ind,e]
      nlinarith [sq_nonneg (hit h-p)]
  have bound := avg_mono point
  rw [avg_scale,avg_add,avg_sub,avg_scale,avg_const] at bound
  apply (le_div_iff₀ (sq_pos_of_pos htpos)).mpr
  change avg (fun h => ind (p+t ≤ hit h))*t^2 ≤ col + e₂ + 2*p*e₁
  nlinarith only [bound,hm₂,mul_nonneg hp (sub_nonneg.mpr hm)]

/-- A syndrome map with at most r raw strings per fiber enlarges the collision
mass by at most r. The bound follows by symmetrizing 2w(x)w(y) ≤ w(x)^2+w(y)^2. -/
theorem fiber_collision {X S : Type*} [Fintype X] [DecidableEq S]
    (w : X → ℝ) (syn : X → S) (r : ℕ)
    (hf : ∀ x, (Finset.univ.filter fun y => syn x=syn y).card ≤ r) :
    (∑ x, ∑ y, (w x * w y) * ind (syn x=syn y)) ≤ (r:ℝ) * ∑ x, w x^2 := by
  classical
  let a := ∑ x, ∑ y, w x^2 * ind (syn x=syn y)
  have symmetric : (∑ x, ∑ y, w y^2 * ind (syn x=syn y)) = a := by
    unfold a
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    rw [eq_comm (a := syn x) (b := syn y)]
  have norm : a ≤ (r:ℝ) * ∑ x, w x^2 := by
    unfold a
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.mul_sum,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ = ∑ j ∈ Finset.univ.filter (fun y => syn x=syn y), (1:ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : syn x=syn j <;> simp [ind,h]
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hf x
  have major : 2 * (∑ x, ∑ y, (w x * w y) * ind (syn x=syn y)) ≤ a+a := by
    conv_rhs => rhs; rw [← symmetric]
    unfold a
    simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    by_cases eqs : syn x=syn y <;> simp [ind,eqs] <;> nlinarith [sq_nonneg (w x-w y)]
  linarith

/-- A strict numerical reserve in the Gaussian peak comparison, valid already for
two logical labels. The identity E[max(G₁²,G₂²)] = 1+2/π is a separate input. -/
theorem gaussian_reserve : (3:ℝ)/2 < 1 + 2/Real.pi := by
  have h : (1:ℝ)/2 < 2/Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  linarith

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionCosets
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
abbrev Cosets {n} (h : Hidden n) := Bits n ⧸ (periodMap h).range
abbrev Place := ZMod 2 × ZMod 2

theorem periodMap_inj {n} (h : Hidden n) : Function.Injective (periodMap h) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  rw [eq_bot_iff]
  intro p hp
  change periodMap h p=0 at hp
  have ha := h.val.1.2
  have hb := h.val.2.2
  have hab := sum_ne_zero h
  rcases p with ⟨u,v⟩
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) u with rfl | rfl <;> rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) v with rfl | rfl <;> simp_all [periodMap]
where
  sum_ne_zero {n} (h : Hidden n) : h.val.1.val+h.val.2.val ≠ 0 := by
    intro e
    have he := congrArg (fun v => h.val.1.val+v) e
    simp only [← add_assoc,bits_two,zero_add,add_zero] at he
    exact h.2 (Subtype.ext he.symm)

def inCoset {n} (h : Hidden n) (c : Cosets h) (u : Place) : Bits n :=
  c.out + periodMap h u

theorem coset_of_inCoset {n} (h : Hidden n) (c : Cosets h) (u : Place) :
    QuotientAddGroup.mk (s:=(periodMap h).range) (inCoset h c u) = c := by
  change (QuotientAddGroup.mk' _ ) (c.out+periodMap h u) = c
  rw [map_add]
  have zero : QuotientAddGroup.mk' (periodMap h).range (periodMap h u)=0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨u,rfl⟩
  rw [zero,add_zero]
  exact Quotient.out_eq _

def cosetEquiv {n} (h : Hidden n) : (Cosets h × Place) ≃ Bits n :=
  Equiv.ofBijective (fun a => inCoset h a.1 a.2) (by
    constructor
    · rintro ⟨c,u⟩ ⟨d,v⟩ e
      have cde := congrArg (QuotientAddGroup.mk (s := (periodMap h).range)) e
      try dsimp only at cde e
      simp only [coset_of_inCoset] at cde
      subst d
      exact Prod.ext rfl (periodMap_inj h (add_left_cancel e))
    · intro x
      let c : Cosets h := QuotientAddGroup.mk x
      have hdiff : x-c.out ∈ (periodMap h).range := QuotientAddGroup.eq_iff_sub_mem.mp
        (show (x:Cosets h) = (c.out : Cosets h) from (Quotient.out_eq c).symm)
      obtain ⟨p,hp⟩ := AddMonoidHom.mem_range.mp hdiff
      exact ⟨(c,p),by dsimp only [inCoset]; rw [hp]; abel⟩)

theorem cosets_four {n} (h : Hidden n) [Fintype (Cosets h)] :
    Fintype.card (Cosets h) * 4 = 2^n := by
  have he := Fintype.card_congr (cosetEquiv h)
  simpa [Place,card_bits,ZMod.card] using he

theorem inCoset_translate {n} (h : Hidden n) (c : Cosets h) (p t : Place) :
    inCoset h c p + periodMap h t = inCoset h c (p+t) := by simp [inCoset,add_assoc]

/-- The quotient translation induced by a nonperiod shift is a fixed-point-free involution. -/
def cosetShift {n} (h : Hidden n) (z : Bits n) : Equiv.Perm (Cosets h) :=
  Equiv.addRight (QuotientAddGroup.mk z)

theorem shift_invol {n} (h : Hidden n) (z : Bits n) : Function.Involutive (cosetShift h z) := by
  intro c
  change c+ (QuotientAddGroup.mk z : Cosets h) + QuotientAddGroup.mk z = c
  have e := (QuotientAddGroup.mk' (periodMap h).range).map_add z z
  rw [bits_two,map_zero] at e
  exact (add_assoc _ _ _).trans ((congrArg (c+·) e.symm).trans (add_zero _))

theorem shift_free {n} (h : Hidden n) (z : Bits n) (nonperiod : ¬inPeriod h z) (c : Cosets h) :
    cosetShift h z c ≠ c := by
  intro e
  have hz : (z : Cosets h)=0 := by
    change c+(z:Cosets h)=c at e
    exact add_eq_left.mp e
  have hk : cosetKey h z = cosetKey h 0 := congrArg Quotient.out (hz.trans (map_zero (QuotientAddGroup.mk' _)).symm)
  exact nonperiod (by simpa using (same_coset h z 0).mp hk)

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionPhase
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators ComplexConjugate
namespace PeakedCircuits.OracleReduction
noncomputable section

theorem walsh_swap {n} (z x : Bits n) : walsh z x = walsh x z := by simp [walsh,mul_comm]

/-- The correlation theorem for the real binary Walsh transform. -/
theorem correlation {n} (f g : Bits n → ℝ) (z : Bits n) :
    (∑ x, walsh z x * (amplitude f x * amplitude g x)) =
      (2:ℝ)^n * ∑ v, f v * g (z+v) := by
  classical
  unfold amplitude
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ v, ∑ t, ∑ x, (f v*g t)*(walsh x (z+v)*walsh x t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro x _
      rw [walsh_swap x (z+v),walsh_shift,walsh_swap x t]
      ring
    _ = ∑ v, ∑ t, (f v*g t)*(if z+v=t then (2:ℝ)^n else 0) := by
      simp_rw [← Finset.mul_sum,walsh_orth]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      simp [mul_ite]; ring

/-- Born law of the balanced phase state after the binary Fourier transform. -/
def phaseLaw {n} (f : Bits n → ℂ) (x : Bits n) : ℝ :=
  (amplitude (fun v => (f v).re) x ^ 2 + amplitude (fun v => (f v).im) x ^ 2) / (2^(2*n):ℝ)

theorem phaseLaw_nonneg {n} (f : Bits n → ℂ) (x : Bits n) : 0≤ phaseLaw f x := by
  unfold phaseLaw
  positivity

theorem phase_parity {n} (f : Bits n → ℂ) (z : Bits n) :
    Fourier.transform walsh (phaseLaw f) z =
      (∑ v, ((conj (f v)) * f (z+v)).re) / (2:ℝ)^n := by
  unfold Fourier.transform phaseLaw
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div,add_mul,Finset.sum_add_distrib]
  let a := fun v => (f v).re
  let b := fun v => (f v).im
  have realCorr (v : Bits n → ℝ) : (∑ x, amplitude v x^2 * walsh z x) =
      (2:ℝ)^n * ∑ t, v t * v (z+t) := by simpa only [pow_two,mul_comm (walsh z _)] using correlation v v z
  change ((∑ x, amplitude a x^2*walsh z x) + ∑ x, amplitude b x^2*walsh z x) / _ = _
  rw [realCorr,realCorr,← mul_add,← Finset.sum_add_distrib]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  change _ / (2:ℝ)^(2*n) = (∑ v, (a v * a (z+v) + b v * b (z+v))) / (2:ℝ)^n
  rw [two_mul,pow_add]
  field_simp <;> ring

theorem phaseLaw_total {n} (f : Bits n → ℂ) (unit : ∀ v, Complex.normSq (f v)=1) :
    ∑ x,phaseLaw f x = 1 := by
  have h := phase_parity f 0
  simp only [zero_add,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,unit] at h
  simpa [Fourier.transform,walsh,sbit,card_bits] using h

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionConcentration
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section

/-- Product law of independent samples. -/
def iid {I X : Type*} [Fintype I] (p : X → ℝ) (s : I → X) : ℝ := ∏ i, p (s i)

theorem iid_product {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (p : X → ℝ) (g : I → X → ℝ) :
    (∑ s : I → X, iid p s * ∏ i, g i (s i)) = ∏ i, ∑ x, p x*g i x := by
  unfold iid
  simp_rw [← Finset.prod_mul_distrib, Fintype.prod_sum]
theorem iid_total {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (p : X → ℝ) (ht : ∑ x,p x=1) : (∑ s : I → X,iid p s)=1 := by
  simpa [ht] using iid_product p (fun (_:I) _ => (1:ℝ))

theorem iid_one {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (p u : X → ℝ) (ht : ∑ x,p x=1) (i : I) :
    (∑ s : I → X,iid p s * u (s i)) = ∑ x,p x * u x := by
  let g := fun (j:I) (x:X) => if j=i then u x else 1
  have a (s:I→X) : (∏ j,g j (s j))=u (s i) := by simp [g]
  have b j : (∑ x,p x*g j x) = (if j=i then ∑ x,p x*u x else 1) := by
    by_cases e : j=i <;> simp [g,e,ht]
  simpa only [a,b,Finset.prod_ite_eq',Finset.mem_univ,if_true] using iid_product p g

theorem iid_two {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (p u : X → ℝ) (ht : ∑ x,p x=1) (i j : I) (ne : i≠j) :
    (∑ s : I → X,iid p s * (u (s i)*u (s j))) = (∑ x,p x*u x)^2 := by
  let g := fun (l:I) (x:X) => (if l=i then u x else 1) * (if l=j then u x else 1)
  have a (s:I→X) : (∏ l,g l (s l))=u (s i)*u (s j) := by unfold g; rw [Finset.prod_mul_distrib]; simp only [Finset.prod_ite_eq', Finset.mem_univ,if_true]
  have b l : (∑ x,p x*g l x) = (if l=i then ∑ x,p x*u x else 1) * (if l=j then ∑ x,p x*u x else 1) := by
    by_cases ei : l=i <;> by_cases ej : l=j <;> simp_all [g]
  simpa only [a,b,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true,pow_two] using iid_product p g

/-- A variance bound for m independent bounded observations. A polynomial
sample bound follows without invoking an external concentration theorem. -/
theorem sample_mean_tail {I X : Type*} [Fintype I] [Fintype X] [Nonempty I] [DecidableEq I]
    (p v : X → ℝ) (hn : ∀ x, 0≤ p x) (ht : ∑ x,p x=1) (hv : ∀ x, |v x|≤1)
    (ε : ℝ) (he : 0<ε) :
    (∑ s : I → X, iid p s * ind (ε ≤ |avg (fun i => v (s i)) - ∑ x,p x*v x|)) ≤
      1/((Fintype.card I : ℝ)*ε^2) := by
  let m : ℝ := Fintype.card I
  have hm : 0< m := by unfold m; positivity
  let μ := ∑ x,p x*v x
  let u := fun x => v x-μ
  have centered : (∑ x,p x*u x)=0 := by simp [u,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht,μ]
  have second : (∑ x,p x*u x^2) ≤ 1 := by
    have sq x : p x*u x^2 = p x*v x^2 - (2*μ)*(p x*v x) + μ^2*p x := by dsimp [u]; ring
    simp_rw [sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ht,mul_one]
    have hle : (∑ x,p x*v x^2) ≤ 1 := by
      rw [← ht]
      exact Finset.sum_le_sum (fun x _ => by
        have hh := sq_le_sq' (abs_le.mp (hv x)).1 (abs_le.mp (hv x)).2
        exact (mul_le_mul_of_nonneg_left hh (hn x)).trans_eq (by ring))
    change _ - (2*μ)*μ + μ^2 ≤ 1
    nlinarith [sq_nonneg μ]
  have e (i j : I) : (∑ s : I → X,iid p s * (u (s i)*u (s j))) ≤ if i=j then 1 else 0 := by
    by_cases eq : i=j
    · subst j
      simpa only [if_true,← pow_two] using
        (iid_one (I:=I) p (fun x => u x^2) ht i).le.trans second
    · rw [if_neg eq,iid_two p u ht i j eq,centered]; norm_num
  have sum2 : (∑ s : I → X,iid p s * (∑ i,u (s i))^2) ≤ m := by
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : I, ∑ j : I, ∑ s : I → X, iid p s*(u (s i)*u (s j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ ≤ ∑ i : I, ∑ j : I, if i=j then (1:ℝ) else 0 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => e i j))
      _ = _ := by simp [m]
  have diff (s:I→X) : m * (avg (fun i => v (s i))-μ) = ∑ i, u (s i) := by
    simp [avg,u,mul_sub,Finset.sum_sub_distrib,m,nsmul_eq_mul,Fintype.card_ne_zero]
    field_simp
  have point (s:I→X) : (m*ε)^2 * ind (ε ≤ |avg (fun i => v (s i))-μ|) ≤ (∑ i,u (s i))^2 := by
    by_cases h : ε ≤ |avg (fun i => v (s i))-μ|
    · rw [ind,if_pos h,mul_one,← diff,mul_pow,mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg m)
      simpa using (sq_le_sq₀ he.le (abs_nonneg _)).mpr h
    · rw [ind,if_neg h,mul_zero]; positivity
  have maj := Finset.sum_le_sum (s:=Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (point s) (Finset.prod_nonneg (fun i _ => hn (s i)) : 0 ≤ iid p s))
  have A : (m*ε)^2 * (∑ s : I→X,iid p s * ind (ε ≤ |avg (fun i => v (s i))-μ|)) ≤ m := by
    rw [Finset.mul_sum]
    simpa only [iid,mul_left_comm] using maj.trans sum2
  apply (le_div_iff₀ (mul_pos hm (sq_pos_of_pos he))).mpr
  apply le_of_mul_le_mul_right (a:=m) _ hm
  change (∑ s : I→X,iid p s * ind (ε ≤ |avg (fun i => v (s i))-μ|))*(m*ε^2)*m ≤ 1*m
  nlinarith only [A]

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionWitness
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators ComplexConjugate
namespace PeakedCircuits.OracleReduction
noncomputable section

theorem avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (v : B → ℝ) :
    avg (fun a => v (e a)) = avg v := by
  unfold avg; rw [Equiv.sum_comp, Fintype.card_congr e]

theorem avg_prod {A B : Type*} [Fintype A] [Fintype B] (v : A × B → ℝ) :
    avg v = avg (fun a => avg (fun b => v (a,b))) := by
  unfold avg; rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]; ring

theorem avg_abs_le_one {A : Type*} [Fintype A] [Nonempty A] (v : A → ℝ) (h : ∀ a, |v a|≤1) :
    |avg v|≤1 := by
  apply abs_le.mpr
  constructor
  · exact (avg_const (-1)).symm.le.trans (avg_mono fun a => (abs_le.mp (h a)).1)
  · exact (avg_mono fun a => (abs_le.mp (h a)).2).trans (avg_const (1:ℝ)).le

def polar (φ : ℝ) : ℂ := ⟨Real.cos φ, Real.sin φ⟩

theorem polar_unit (φ : ℝ) : Complex.normSq (polar φ)=1 := by
  simpa [polar,Complex.normSq_apply,← pow_two,add_comm] using Real.sin_sq_add_cos_sq φ

theorem polar_corr (v w : ℝ) : (conj (polar v) * polar w).re = Real.cos (w-v) := by
  simp [polar,Complex.mul_re,Real.cos_sub]; ring

def phases {n} (h : Hidden n) (ζ : Cosets h → ℝ) (ρ σ : Cosets h → SignTriple)
    (θ : ℝ) (v : Bits n) : ℝ :=
  let cu := (cosetEquiv h).symm v
  ζ cu.1 + θ*(sbit cu.2.1 * fourSum (ρ cu.1) + sbit cu.2.2 * fourSum (σ cu.1))

theorem phases_at {n} (h : Hidden n) (ζ : Cosets h → ℝ) (ρ σ : Cosets h → SignTriple)
    (θ : ℝ) (c : Cosets h) (p : Place) :
    phases h ζ ρ σ θ (inCoset h c p) =
    ζ c + θ*(sbit p.1*fourSum (ρ c) + sbit p.2*fourSum (σ c)) := by
  change phases h ζ ρ σ θ ((cosetEquiv h) (c,p)) = _
  simp [phases]

private theorem sign_shift_one (b : ZMod 2) : sbit (b+1) = -sbit b := by
  rw [sbit_add]; norm_num [sbit]

private theorem cos_sign (b : ZMod 2) (u : ℝ) : Real.cos (sbit b * u) = Real.cos u := by
  by_cases e : b=0 <;> simp [sbit,e]

theorem exact_witness {n} (h : Hidden n) [Fintype (Cosets h)]
    (ζ : Cosets h → ℝ) (ρ σ : Cosets h → SignTriple) (θ : ℝ) (first : Bool) :
    let z : Bits n := if first then h.val.1.val else h.val.2.val
    let labels := if first then ρ else σ
    Fourier.transform walsh (phaseLaw (fun v => polar (phases h ζ ρ σ θ v))) z =
      avg (fun c => Real.cos (2*θ*fourSum (labels c))) := by
  dsimp only
  rw [phase_parity]
  let direction : Place := if first then (1,0) else (0,1)
  have dir : (if first then h.val.1.val else h.val.2.val) = periodMap h direction := by
    cases first <;> simp [direction,periodMap]
  rw [dir]
  let row v := Real.cos (phases h ζ ρ σ θ (periodMap h direction+v) - phases h ζ ρ σ θ v)
  have row_at (c : Cosets h) (p : Place) :
      row ((cosetEquiv h) (c,p)) = Real.cos (2*θ*fourSum ((if first then ρ else σ) c)) := by
    change Real.cos (phases _ _ _ _ _ (periodMap h direction + inCoset h c p) -
      phases _ _ _ _ _ (inCoset h c p)) = _
    rw [add_comm (periodMap h direction),inCoset_translate,phases_at,phases_at]
    cases first
    · dsimp [direction,Prod.fst_add,Prod.snd_add]
      rw [add_zero,sign_shift_one]
      calc
        _ = Real.cos (sbit p.2 * -(2*θ*fourSum (σ c))) := by congr 1; ring
        _ = _ := by rw [cos_sign,Real.cos_neg]
    · dsimp [direction,Prod.fst_add,Prod.snd_add]
      rw [add_zero,sign_shift_one]
      calc
        _ = Real.cos (sbit p.1 * -(2*θ*fourSum (ρ c))) := by congr 1; ring
        _ = _ := by rw [cos_sign,Real.cos_neg]
  simp_rw [polar_corr]
  change (∑ v, row v)/(2:ℝ)^n = _
  have a : avg row = (∑ v,row v)/(2:ℝ)^n := by simp [avg,card_bits]
  rw [← a,← avg_equiv (cosetEquiv h) row,avg_prod]
  simp_rw [row_at, avg_const]

/-- Each witness mean is an average of independently chosen bounded triple scores.
With L cosets the oracle calibration failure is at most 1/(L ε²). -/
theorem calibration_one {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (θ ε : ℝ) (hε : 0<ε) :
    (∑ labels : C → SignTriple, iid (fun _ : SignTriple => (1:ℝ)/8) labels *
      ind (ε ≤ |avg (fun c => Real.cos (2*θ*fourSum (labels c))) - Oracle.syndromeTarget θ|)) ≤
       1/((Fintype.card C:ℝ)*ε^2) := by
  let p := fun _ : SignTriple => (1:ℝ)/8
  have ht : ∑ x, p x=1 := by norm_num [p,SignTriple]
  have target : (∑ u, p u * Real.cos (2*θ*fourSum u)) = Oracle.syndromeTarget θ := by
    rw [← coset_target]
    simp [p,avg,SignTriple,← Finset.mul_sum]; ring
  rw [← target]
  exact sample_mean_tail (I:=C) p (fun x : SignTriple => Real.cos (2*θ*fourSum x)) (fun _ => by norm_num [p]) ht (fun x => Real.abs_cos_le_one _) ε hε

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionSpreadPhase
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

def flipAt (c : C) : Equiv.Perm (C → Bool) :=
  { toFun := fun g j => if c=j then !(g j) else g j
    invFun := fun g j => if c=j then !(g j) else g j
    left_inv := by intro g; funext j; by_cases h:c=j <;> simp [h]
    right_inv := by intro g; funext j; by_cases h:c=j <;> simp [h] }

def pairTerm (e : Equiv.Perm C) (v : C → ℝ) (g : C → Bool) (c : C) : ℝ :=
  sign (g c) * sign (g (e c)) * v c

private theorem sign_neg (b : Bool) : sign (!b) = - sign b := by cases b <;> norm_num [sign]

theorem pair_unbiased (e : Equiv.Perm C) (free : ∀ c,e c≠c)
    (invol : Function.Involutive e) (v : C → ℝ) {c d : C} (hd : d≠c) (he : d≠e c) :
    avg (fun g : C→Bool => pairTerm e v g c * pairTerm e v g d)=0 := by
  have hcd : c≠e d := fun eq => he (by rw [eq,invol])
  let term := fun g : C→Bool => pairTerm e v g c * pairTerm e v g d
  have neg (g : C→Bool) : term (flipAt c g) = -(term g) := by
    simp [term,pairTerm,flipAt, sign_neg,Ne.symm (free c),Ne.symm hd,hcd]
  have perm := avg_perm (flipAt c) term
  simp_rw [neg] at perm
  unfold avg at perm ⊢
  rw [Finset.sum_neg_distrib,neg_div] at perm
  change (∑ i,term i) / _ = 0
  linarith

/-- For a fixed-point-free shift, only c and its partner can contribute to
the second moment of the empirical correlation of independent coset signs. -/
theorem random_phase_second (e : Equiv.Perm C) (free : ∀ c,e c≠c)
    (invol : Function.Involutive e) (v : C → ℝ) (hv : ∀ c,|v c|≤1) :
    avg (fun g : C → Bool => (avg (fun c => pairTerm e v g c))^2) ≤
       2/(Fintype.card C:ℝ) := by
  let m : ℝ := Fintype.card C
  have hm : 0< m := by dsimp [m]; positivity
  have norm (g : C→Bool) (c : C) : |pairTerm e v g c|≤1 := by
    have hsign (b:Bool) : |sign b|=1 := by cases b <;> norm_num [sign]
    simpa [pairTerm,abs_mul,hsign] using hv c
  have moment (c d : C) : avg (fun g : C→Bool => pairTerm e v g c * pairTerm e v g d) ≤
      (if d=c then 1 else 0)+(if d=e c then 1 else 0) := by
    have bound := avg_mono (f:=fun g : C→Bool => pairTerm e v g c * pairTerm e v g d) (g:=fun _ => (1:ℝ))
      (fun g => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one₀ (norm g c) (abs_nonneg _) (norm g d)))
    rw [avg_const] at bound
    by_cases h : d=c
    · simp [h,Ne.symm (free c)] at *; exact bound
    by_cases h' : d=e c
    · simpa [h,h',free c] using bound
    rw [pair_unbiased e free invol v h h',if_neg h,if_neg h']; norm_num
  have expansion (g : C→Bool) : (avg (fun c => pairTerm e v g c))^2 =
      (1/m^2) * ∑ c, ∑ d, pairTerm e v g c * pairTerm e v g d := by
    have sq : (∑ c, pairTerm e v g c)^2 = ∑ c, ∑ d, pairTerm e v g c * pairTerm e v g d := by
      rw [pow_two,Finset.sum_mul]; simp_rw [Finset.mul_sum]
    unfold avg
    rw [div_pow,sq]
    unfold m; ring
  simp_rw [expansion,avg_scale,avg_sum]
  have count : (∑ c, ∑ d, avg (fun g : C→Bool => pairTerm e v g c * pairTerm e v g d)) ≤
      ∑ c : C, ∑ d : C, ((if d=c then (1:ℝ) else 0)+(if d=e c then 1 else 0)) :=
    Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun d _ => moment c d))
  simp [Finset.sum_add_distrib] at count
  calc
    _ ≤ (1/m^2) * (m*2) := mul_le_mul_of_nonneg_left (by dsimp [m]; linarith [count]) (by positivity)
    _ = _ := by change _ = 2/m; field_simp <;> ring

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionHonest
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section

def addSign {C : Type*} (ζ : C → ℝ) (g : C → Bool) (c : C) : ℝ :=
  ζ c + if g c then Real.pi else 0

theorem coord_coset {n} (h : Hidden n) (v : Bits n) : ((cosetEquiv h).symm v).1 =
    QuotientAddGroup.mk (s := (periodMap h).range) v := by
  obtain ⟨⟨c,p⟩,rfl⟩ := (cosetEquiv h).surjective v
  rw [Equiv.symm_apply_apply]
  exact (coset_of_inCoset h c p).symm

theorem with_sign {n} (h : Hidden n) (ζ : Cosets h→ℝ) (ρ σ : Cosets h→SignTriple)
    (θ : ℝ) (g : Cosets h→Bool) (x : Bits n) :
    phases h (addSign ζ g) ρ σ θ x = phases h ζ ρ σ θ x +
      (if g (QuotientAddGroup.mk x) then Real.pi else 0) := by
  unfold phases addSign
  simp only [coord_coset]
  ring

private theorem cos_signed (a b : ℝ) (c d : Bool) :
    Real.cos ((a + if c then Real.pi else 0) - (b + if d then Real.pi else 0)) =
    sign d * sign c * Real.cos (a-b) := by
  cases c <;> cases d <;> simp [sign] <;>
    first | rw [show a-(b+Real.pi) = (a-b)-Real.pi by ring,Real.cos_sub_pi]
          | rw [show a+Real.pi-b = (a-b)+Real.pi by ring,Real.cos_add_pi]

abbrev phaseMean {n} (h : Hidden n) (ζ : Cosets h → ℝ) (ρ σ : Cosets h→SignTriple)
    (θ : ℝ) (z : Bits n) := Fourier.transform walsh
      (phaseLaw (fun x => polar (phases h ζ ρ σ θ x))) z

theorem honest_spread_second {n} (h : Hidden n) [Fintype (Cosets h)] [DecidableEq (Cosets h)]
    (ζ : Cosets h → ℝ) (ρ σ : Cosets h→SignTriple) (θ : ℝ) (z : Bits n)
    (nonperiod : ¬inPeriod h z) :
    avg (fun g : Cosets h → Bool => phaseMean h (addSign ζ g) ρ σ θ z ^2) ≤ 8/(2:ℝ)^n := by
  let e := cosetShift h z
  let A := phases h ζ ρ σ θ
  let b (c : Cosets h) (p : Place) := Real.cos (A (z+inCoset h c p) - A (inCoset h c p))
  let v (c : Cosets h) := avg (b c)
  have hv c : |v c|≤1 := avg_abs_le_one _ (fun _ => Real.abs_cos_le_one _)
  have row g : phaseMean h (addSign ζ g) ρ σ θ z = avg (fun c => pairTerm e v g c) := by
    unfold phaseMean
    rw [phase_parity]
    simp_rw [polar_corr,with_sign,cos_signed]
    let term (x : Bits n) := sign (g (QuotientAddGroup.mk x)) * sign (g (QuotientAddGroup.mk (z+x))) *
      Real.cos (A (z+x)-A x)
    change (∑ x, term x)/(2:ℝ)^n = _
    rw [show (∑ x, term x)/(2:ℝ)^n=avg term by simp [avg,card_bits],← avg_equiv (cosetEquiv h) term,avg_prod]
    apply avg_congr
    intro c
    have entry p : term (cosetEquiv h (c,p)) = (sign (g c)*sign (g (e c))) * b c p := by
      change sign (g (QuotientAddGroup.mk (inCoset h c p))) *
          sign (g (QuotientAddGroup.mk (z+inCoset h c p))) * b c p = _
      rw [coset_of_inCoset]
      congr 4
      change (QuotientAddGroup.mk' _) (z+inCoset h c p) = c + QuotientAddGroup.mk z
      rw [map_add]
      change (z:Cosets h) + QuotientAddGroup.mk (inCoset h c p) = _
      rw [coset_of_inCoset,add_comm]
    simp_rw [entry,avg_scale]
    rfl
  simp_rw [row]
  apply (random_phase_second e (shift_free h z nonperiod) (shift_invol h z) v hv).trans_eq
  have cc : (Fintype.card (Cosets h):ℝ)*4=(2:ℝ)^n := by exact_mod_cast cosets_four h
  rw [← cc]; ring

theorem avg_tail_square {A : Type*} [Fintype A] (f : A → ℝ) (ε : ℝ) (he : 0<ε) :
    avg (fun a => ind (ε ≤ |f a|)) ≤ avg (fun a => f a^2) / ε^2 := by
  have point a : ε^2 * ind (ε ≤ |f a|) ≤ f a^2 := by
    by_cases h : ε ≤ |f a|
    · rw [ind,if_pos h,mul_one]; simpa using (sq_le_sq₀ he.le (abs_nonneg _)).mpr h
    · rw [ind,if_neg h,mul_zero]; positivity
  have hm := avg_mono point
  rw [avg_scale] at hm
  exact (le_div_iff₀ (sq_pos_of_pos he)).mpr (by linarith)

/-- Per-check honest calibration conditional on any fixed hidden space, sign
triples and residual fourth-root phase. Averaging over the independent sign
bit of each coset phase takes care of nonperiod shifts. -/
theorem honest_spread_tail {n} (h : Hidden n) [Fintype (Cosets h)] [DecidableEq (Cosets h)]
    (ζ : Cosets h → ℝ) (ρ σ : Cosets h→SignTriple) (θ ε : ℝ) (he : 0<ε) (z : Bits n)
    (nonperiod : ¬inPeriod h z) :
    avg (fun g : Cosets h → Bool => ind (ε ≤ |phaseMean h (addSign ζ g) ρ σ θ z|)) ≤
      8/((2:ℝ)^n*ε^2) := by
  exact (avg_tail_square _ ε he).trans ((div_le_div_of_nonneg_right
    (honest_spread_second h ζ ρ σ θ z nonperiod) (sq_nonneg ε)).trans_eq (by ring))

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionCompleteness
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

def histogram {I X : Type*} [Fintype I] (s : I → X) (x : X) := avg (fun i => ind (s i = x))

theorem histogram_mean {I X : Type*} [Fintype I] [Fintype X] (s : I→X) (v : X→ℝ) :
    (∑ x, histogram s x * v x) = avg (fun i => v (s i)) := by
  unfold histogram avg
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ind,ite_mul]

def featureRow {n} : Option (Fin n) → Bits n
  | none => 0
  | some i => fun j => if j=i then 1 else 0

theorem featureRow_mean {n} (i : Option (Fin n)) (x : Bits n) : walsh (featureRow i) x = feature i x := by
  cases i with
  | none => simp [walsh,featureRow,feature,sbit]
  | some i =>
    unfold walsh
    change (∏ j, sbit ((if j=i then 1 else 0)*x j))=sbit (x i)
    have a j : sbit ((if j=i then 1 else 0)*x j) = (if j=i then sbit (x i) else 1) := by
      by_cases e : j=i <;> simp [e,sbit]
    simp_rw [a]; simp

def spreadRow {n} (ij : Pair (Option (Fin n))) := featureRow ij.val.1 + featureRow ij.val.2

theorem spreadRow_mean {n} (ij : Pair (Option (Fin n))) (x : Bits n) :
    walsh (spreadRow ij) x = feature ij.val.1 x * feature ij.val.2 x := by
  unfold spreadRow
  rw [walsh_shift,featureRow_mean,featureRow_mean]

theorem spreadRow_nz {n} (ij : Pair (Option (Fin n))) : spreadRow ij ≠ 0 := by
  rcases ij with ⟨⟨i,j⟩,ne⟩
  intro h
  cases i with
  | none =>
    cases j with
    | none => exact ne rfl
    | some j => simpa [spreadRow,featureRow] using congrFun h j
  | some i =>
    cases j with
    | none => simpa [spreadRow,featureRow] using congrFun h i
    | some j =>
      have diff : i≠j := fun e => ne (congrArg some e)
      simpa [spreadRow,featureRow,diff] using congrFun h i

theorem walsh_abs_le {n} (z x : Bits n) : |walsh z x|≤1 := by
  unfold walsh
  rw [Finset.abs_prod]
  have each (i:Fin n) : |sbit (z i*x i)|=1 := by unfold sbit; split <;> norm_num
  simp [each]

def rows {n} (h : Hidden n) : Pair (Option (Fin n)) ⊕ Bool → Bits n
  | .inl ij => spreadRow ij
  | .inr first => if first then h.val.1.val else h.val.2.val

def target {n} (θ : ℝ) : Pair (Option (Fin n)) ⊕ Bool → ℝ
  | .inl _ => 0
  | .inr _ => Oracle.syndromeTarget θ

theorem empirical_passes {n} {I : Type*} [Fintype I]
    (h : Hidden n) (s : I→Bits n) (θ τ η : ℝ) (hτ : 2*η≤τ)
    (hθ : 2*η ≤ Real.sin (2*θ)^4/8)
    (ok : ∀ j, |avg (fun i => walsh (rows h j) (s i)) - target θ j| ≤ 2*η) :
    hits h (histogram s) θ τ := by
  refine ⟨?_,?_,?_⟩
  · intro i j ne
    let ij : Pair (Option (Fin n)) := ⟨(i,j),ne⟩
    have a := ok (.inl ij)
    change |avg (fun i => walsh (spreadRow ij) (s i))-0|≤2*η at a
    rw [sub_zero] at a
    simp_rw [spreadRow_mean] at a
    rw [histogram_mean]
    exact a.trans hτ
  · simpa only [Fourier.transform,histogram_mean,rows,target,Bool.false_eq_true, ↓reduceIte] using
      (ok (.inr false)).trans hθ
  · have a := ok (.inr true)
    change |avg (fun i => walsh h.val.1.val (s i)) - Oracle.syndromeTarget θ|≤2*η at a
    unfold Fourier.transform Oracle.failureTarget
    rw [histogram_mean]
    rw [show (1 - avg (fun i => walsh h.val.1.val (s i)))/2 - (1-Oracle.syndromeTarget θ)/2 =
      -(avg (fun i => walsh h.val.1.val (s i)) - Oracle.syndromeTarget θ)/2 by ring,
      abs_div,abs_neg]
    have hnn := abs_nonneg (avg (fun i => walsh h.val.1.val (s i)) - Oracle.syndromeTarget θ)
    norm_num
    linarith

theorem iid_union {X I J : Type*} [Fintype X] [Fintype I] [Fintype J] [DecidableEq I] (p : X→ℝ)
    (hn : ∀ x,0≤ p x) (event : (I→X)→Prop) (bad : J→(I→X)→Prop)
    (cover : ∀ s, event s → ∃ j, bad j s) :
    (∑ s : I→X, iid p s * ind (event s)) ≤ ∑ j, ∑ s : I→X, iid p s * ind (bad j s) := by
  have nonneg (s:I→X) : 0 ≤ iid p s := Finset.prod_nonneg (fun i _ => hn (s i))
  simpa [FiniteProbability.eventMass,ind,mul_ite] using
    FiniteProbability.union_bound (iid p) nonneg event bad cover

theorem empirical_rejection_of_tail {n} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (h : Hidden n) (p : Bits n→ℝ) (hn : ∀ x,0≤ p x) (ht : ∑ x,p x=1)
    (θ τ η : ℝ) (he : 0<η) (hτ : 2*η≤τ) (hθ : 2*η ≤ Real.sin (2*θ)^4/8)
    (tail : ℝ) (tailNN : 0≤ tail)
    (bound : ∀ z : Bits n, (∑ s : I→Bits n, iid p s * ind (η ≤
        |avg (fun i => walsh z (s i)) - Fourier.transform walsh p z|)) ≤ tail) :
    (∑ s : I→Bits n, iid p s * ind (¬hits h (histogram s) θ τ)) ≤
      ∑ j, ind (η ≤ |Fourier.transform walsh p (rows h j)-target θ j|) +
      (Fintype.card (Pair (Option (Fin n)) ⊕ Bool):ℝ) * tail := by
  let μ j := Fourier.transform walsh p (rows h j)
  let ν (s:I→Bits n) j := avg (fun i => walsh (rows h j) (s i))
  let E j := η ≤ |μ j-target θ j|
  let B j s := E j ∨ η ≤ |ν s j-μ j|
  have c (s:I→Bits n) (reject : ¬hits h (histogram s) θ τ) : ∃ j, B j s := by
    by_contra! none
    apply reject (empirical_passes h s θ τ η hτ hθ _)
    intro j
    have a := not_or.mp (none j)
    change |ν s j-target θ j|≤2*η
    calc
      _ ≤ |ν s j-μ j|+|μ j-target θ j| := abs_sub_le .. 
      _ ≤ _ := by linarith [lt_of_not_ge a.1,lt_of_not_ge a.2]
  apply (iid_union p hn _ B c).trans
  have row (j) : (∑ s : I→Bits n, iid p s*ind (B j s)) ≤ ind (E j) +
      tail := by
    by_cases e : E j
    · simp [B,e,ind,iid_total p ht]; exact tailNN
    · simp only [B,e,false_or,ind,if_false,zero_add]
      exact bound (rows h j)
  exact (Finset.sum_le_sum (fun j _ => row j)).trans_eq (by
    rw [Finset.sum_add_distrib]; simp [E,μ])

theorem empirical_rejection {n} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (h : Hidden n) (p : Bits n→ℝ) (hn : ∀ x,0≤ p x) (ht : ∑ x,p x=1)
    (θ τ η : ℝ) (he : 0<η) (hτ : 2*η≤τ) (hθ : 2*η ≤ Real.sin (2*θ)^4/8) :
    (∑ s : I→Bits n, iid p s * ind (¬hits h (histogram s) θ τ)) ≤
      ∑ j, ind (η ≤ |Fourier.transform walsh p (rows h j)-target θ j|) +
      (Fintype.card (Pair (Option (Fin n)) ⊕ Bool):ℝ) / (Fintype.card I*η^2) := by
  simpa only [mul_one_div] using empirical_rejection_of_tail h p hn ht θ τ η he hτ hθ
    (1/((Fintype.card I:ℝ)*η^2)) (by positivity) (fun z =>
      sample_mean_tail (I:=I) p (walsh z) hn ht (walsh_abs_le _) η he)

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionSeparation
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

theorem uniform_calibration {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (θ η : ℝ) (he : 0<η) :
    avg (fun l : C→SignTriple => ind (η ≤ |avg (fun c => Real.cos (2*θ*fourSum (l c))) -
      Oracle.syndromeTarget θ|)) ≤ 1/((Fintype.card C : ℝ)*η^2) := by
  apply le_trans _ (calibration_one (C:=C) θ η he)
  unfold avg iid
  simp only [Finset.prod_const,Finset.card_univ,← Finset.mul_sum,Fintype.card_fun,
    Nat.cast_pow]
  have triple : Fintype.card SignTriple = 8 := by decide
  rw [triple]
  push_cast
  rw [one_div,inv_pow,div_eq_inv_mul]

abbrev tripleAvg {C : Type*} [Fintype C] [DecidableEq C]
    (F : (C→SignTriple) → (C→SignTriple) → (C→Bool) → ℝ) :=
  avg (fun ρ => avg (fun σ => avg (F ρ σ)))

theorem tripleAvg_mono {C : Type*} [Fintype C] [DecidableEq C]
    {F G : (C→SignTriple) → (C→SignTriple) → (C→Bool) → ℝ}
    (h : ∀ ρ σ g, F ρ σ g ≤ G ρ σ g) : tripleAvg F ≤ tripleAvg G :=
  avg_mono (fun ρ => avg_mono (fun σ => avg_mono (h ρ σ)))

def calibration {n} (h : Hidden n) (ζ : Cosets h→ℝ) (θ η : ℝ)
    (j : Pair (Option (Fin n)) ⊕ Bool) (ρ σ : Cosets h→SignTriple) (g : Cosets h→Bool) :=
  ind (η ≤ |phaseMean h (addSign ζ g) ρ σ θ (rows h j) - target θ j|)

theorem spread_calibration {n} (h : Hidden n) [Fintype (Cosets h)] [DecidableEq (Cosets h)]
    (ζ : Cosets h→ℝ) (θ η : ℝ) (he : 0<η) (ij : Pair (Option (Fin n))) :
    tripleAvg (calibration h ζ θ η (.inl ij)) ≤
      ind (inPeriod h (spreadRow ij)) + 8/((2:ℝ)^n * η^2) := by
  by_cases hp : inPeriod h (spreadRow ij)
  · rw [ind,if_pos hp]
    have small : tripleAvg (calibration h ζ θ η (.inl ij)) ≤ 1 := by
      apply le_trans (b:=tripleAvg (C:=Cosets h) (fun _ _ _ => 1))
      · apply tripleAvg_mono; intro _ _ _; unfold calibration ind; split <;> norm_num
      · simp [tripleAvg,avg_const]
    exact small.trans (le_add_of_nonneg_right (by positivity))
  · simp only [ind,if_neg hp,zero_add]
    unfold tripleAvg
    have row ρ σ : avg (calibration h ζ θ η (.inl ij) ρ σ) ≤ 8/((2:ℝ)^n*η^2) := by
      change avg (fun g => ind (η ≤ |phaseMean h (addSign ζ g) ρ σ θ (spreadRow ij)-0|)) ≤ _
      simp only [sub_zero]
      exact honest_spread_tail h ζ ρ σ θ η he (spreadRow ij) hp
    exact (avg_mono (fun ρ => (avg_mono (row ρ)).trans_eq (avg_const _))).trans_eq (avg_const _)

theorem witness_calibration {n} (h : Hidden n) [Fintype (Cosets h)] [DecidableEq (Cosets h)]
    (ζ : Cosets h→ℝ) (θ η : ℝ) (he : 0<η) (i : Bool) :
    tripleAvg (calibration h ζ θ η (.inr i)) ≤ 4/((2:ℝ)^n * η^2) := by
  have row (ρ σ : Cosets h→SignTriple) (g : Cosets h→Bool) :
      calibration h ζ θ η (.inr i) ρ σ g =
      ind (η ≤ |avg (fun c => Real.cos (2*θ*fourSum ((if i then ρ else σ) c))) -
        Oracle.syndromeTarget θ|) := by
    unfold calibration rows target phaseMean
    rw [exact_witness]
  have cc : (Fintype.card (Cosets h):ℝ)*4=(2:ℝ)^n := by exact_mod_cast cosets_four h
  rw [← cc]
  refine le_trans (b:=1/((Fintype.card (Cosets h):ℝ)*η^2)) ?_ ?_
  · unfold tripleAvg
    have F (ρ σ) : calibration h ζ θ η (.inr i) ρ σ =
        (fun _ => ind (η ≤ |avg (fun c => Real.cos (2*θ*fourSum ((if i then ρ else σ) c))) -
          Oracle.syndromeTarget θ|)) := funext (row ρ σ)
    simp_rw [F,avg_const]
    cases i <;> simp only [Bool.false_eq_true,↓reduceIte,avg_const] <;> exact uniform_calibration θ η he
  · exact le_of_eq (by ring)

/-- The law of the complete honest experiment. The omitted quarter-turn component
of the random coset phases can be fixed arbitrarily, or averaged independently.
Each shot uses the Born distribution of the same fixed oracle. -/
def honestReject {n : ℕ} [∀ h : Hidden n, Fintype (Cosets h)]
    (I : Type*) [Fintype I] [DecidableEq I]
    (ζ : (h : Hidden n) → Cosets h → ℝ) (θ τ : ℝ) :=
  avg (fun h : Hidden n => tripleAvg (C:=Cosets h) (fun ρ σ g =>
    let p := phaseLaw (fun x => polar (phases h (addSign (ζ h) g) ρ σ θ x))
    ∑ s : I→Bits n, iid p s * ind (¬ hits h (histogram s) θ τ)))

theorem hidden_spread_atom {n : ℕ} [Nonempty (Hidden n)] (ij : Pair (Option (Fin n))) :
    avg (fun h : Hidden n => ind (inPeriod h (spreadRow ij))) ≤ 3/((2:ℝ)^n-1) := by
  apply (hidden_collision_explicit bits_two (spreadRow ij) (spreadRow_nz ij) _ _).trans_eq
  have c : Fintype.card (NZ (Bits n)) = 2^n-1 := by convert card_nz_bits n using 2
  rw [c,Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num))]
  push_cast; rfl

/-- Finite honest rejection bound for the same spread and two hidden witnesses
as the adaptive classical theorem. J counts the ordered spread checks, M shots.
Any inverse-polynomial common tolerance η gives a polynomial honest shot bound. -/
theorem honest_two_gap_of_tail {n : ℕ} (hs : 2≤ n) [∀ h : Hidden n, Fintype (Cosets h)]
    (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (ζ : (h : Hidden n) → Cosets h → ℝ) (θ τ η : ℝ) (he : 0<η)
    (hτ : 2*η≤τ) (hθ : 2*η ≤ Real.sin (2*θ)^4/8)
    (tail : ℝ) (tailNN : 0≤ tail)
    (bound : ∀ (p : Bits n→ℝ), (∀ x,0≤ p x) → (∑ x,p x=1) → ∀ z,
      (∑ s : I→Bits n, iid p s * ind (η ≤ |avg (fun i => walsh z (s i)) -
        Fourier.transform walsh p z|)) ≤ tail) :
    honestReject I ζ θ τ ≤
    (Fintype.card (Pair (Option (Fin n))) : ℝ) * (3/((2:ℝ)^n-1) + 8/((2:ℝ)^n*η^2)) +
    8/((2:ℝ)^n*η^2) +
    ((Fintype.card (Pair (Option (Fin n))):ℝ)+2)*tail := by
  letI : Nonempty (Hidden n) := hidden_nonempty hs
  let J := Pair (Option (Fin n))
  let shot := ((Fintype.card J:ℝ)+2)*tail
  let N : ℝ := 2^n
  let budget (h : Hidden n) := ∑ ij : J, (ind (inPeriod h (spreadRow ij)) + 8/(N*η^2))
  let F (h : Hidden n) (ρ σ : Cosets h→SignTriple) (g : Cosets h→Bool) :=
    let p := phaseLaw (fun x => polar (phases h (addSign (ζ h) g) ρ σ θ x))
    ∑ s : I→Bits n, iid p s * ind (¬ hits h (histogram s) θ τ)
  have per (h : Hidden n) : tripleAvg (F h) ≤ budget h + 8/(N*η^2)+shot := by
    have fixed (ρ σ : Cosets h→SignTriple) (g : Cosets h→Bool) :
        F h ρ σ g ≤ (∑ j, calibration h (ζ h) θ η j ρ σ g) + shot := by
      let a := fun x => polar (phases h (addSign (ζ h) g) ρ σ θ x)
      have t := empirical_rejection_of_tail (I:=I) h (phaseLaw a) (phaseLaw_nonneg a)
        (phaseLaw_total a (fun x => polar_unit _)) θ τ η he hτ hθ tail tailNN
        (bound _ (phaseLaw_nonneg a) (phaseLaw_total a (fun x => polar_unit _)))
      simpa only [F,calibration,phaseMean,a,shot,J,Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat] using t
    apply (tripleAvg_mono fixed).trans
    unfold tripleAvg
    simp_rw [avg_add,avg_const,avg_sum]
    rw [Fintype.sum_sum_type]
    have l : (∑ i : J, tripleAvg (calibration h (ζ h) θ η (.inl i))) ≤ budget h :=
      Finset.sum_le_sum (fun ij _ => spread_calibration h (ζ h) θ η he ij)
    have r := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => witness_calibration h (ζ h) θ η he i)
    change _ ≤ ∑ _i : Bool, 4/(N*η^2) at r
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at r
    change _ + _ + shot ≤ _
    exact add_le_add_left ((add_le_add l r).trans_eq (by ring)) _
  change avg (fun h : Hidden n => tripleAvg (F h)) ≤ _
  apply (avg_mono per).trans
  rw [avg_add,avg_add,avg_const,avg_const]
  have H : avg budget ≤ (Fintype.card J:ℝ)*(3/(N-1)+8/(N*η^2)) := by
    unfold budget
    rw [avg_sum]
    simp_rw [avg_add,avg_const]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      add_le_add_left (hidden_spread_atom (n:=n) j) (8/(N*η^2)))).trans_eq
    change (∑ _ : J, (3/(N-1) + 8/(N*η^2))) = _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact add_le_add_left (add_le_add_left H _) _


theorem honest_two_gap_bound {n : ℕ} (hs : 2≤ n) [∀ h : Hidden n, Fintype (Cosets h)]
    (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (ζ : (h : Hidden n) → Cosets h → ℝ) (θ τ η : ℝ) (he : 0<η)
    (hτ : 2*η≤τ) (hθ : 2*η ≤ Real.sin (2*θ)^4/8) :
    honestReject I ζ θ τ ≤
    (Fintype.card (Pair (Option (Fin n))) : ℝ) * (3/((2:ℝ)^n-1) + 8/((2:ℝ)^n*η^2)) +
    8/((2:ℝ)^n*η^2) +
    ((Fintype.card (Pair (Option (Fin n))):ℝ)+2)/(Fintype.card I*η^2) := by
  simpa only [mul_one_div] using honest_two_gap_of_tail hs I ζ θ τ η he hτ hθ
    (1/((Fintype.card I:ℝ)*η^2)) (by positivity) (fun p hn ht z =>
      sample_mean_tail (I:=I) p (walsh z) hn ht (walsh_abs_le _) η he)

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionValue
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

abbrev Label := (Bool × Bool) × SignTriple × SignTriple

theorem label_card : Fintype.card Label = 2^8 := by norm_num [Label,SignTriple]

def twistTriple (b : ZMod 2) : Equiv.Perm SignTriple := by
  let twist (v : SignTriple) := if b=0 then v else (!v.1,!v.2.1,!v.2.2)
  have self (v : SignTriple) : twist (twist v)=v := by
    rcases v with ⟨x,y,z⟩
    by_cases e : b=0 <;> simp [twist,e]
  exact ⟨twist,twist,self,self⟩

theorem twisted_fourSum (b : ZMod 2) (r : SignTriple) :
    fourSum (twistTriple b r) = sbit b*fourSum r := by
  rcases r with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;> norm_num [twistTriple,sbit,fourSum,sign]

def valueMask {n} (h : Hidden n) (v : Bits n) : Equiv.Perm Label :=
  let p := ((cosetEquiv h).symm v).2
  (Equiv.refl _).prodCongr ((twistTriple p.1).prodCongr (twistTriple p.2))

/-- The label encodes a fourth root of unity and two triples of signs. -/
def labelPhase (θ : ℝ) (y : Label) : ℝ :=
  ((if y.1.1 then Real.pi/2 else 0) + if y.1.2 then Real.pi else 0) +
    θ*(fourSum y.2.1 + fourSum y.2.2)

def labelLaw {n} (h : Hidden n) (l : Cosets h → Label) (v : Bits n) : Label :=
  valueMask h v (l (QuotientAddGroup.mk v))

/-- A classical value query returns exactly the label whose coherent lookup
implements the diagonal phase used in the honest Born law. -/
theorem value_phase {n} (h : Hidden n) (l : Cosets h → Label) (θ : ℝ) (v : Bits n) :
    labelPhase θ (labelLaw h l v) =
    phases h (addSign (fun c => if (l c).1.1 then Real.pi/2 else 0) (fun c => (l c).1.2))
      (fun c => (l c).2.1) (fun c => (l c).2.2) θ v := by
  unfold labelPhase labelLaw valueMask phases addSign
  simp only [Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,twisted_fourSum,coord_coset]

theorem actual_is_value {n} (h : Hidden n) (f : Bits n→Label) (v : Bits n) :
    actual (cosetKey h) (valueMask h) f v = labelLaw h (fun c => f c.out) v := rfl

def addTriple (r s : SignTriple) : SignTriple := (r.1 ^^ s.1,r.2.1 ^^ s.2.1,r.2.2 ^^ s.2.2)
def addLabel (a b : Label) : Label :=
  ((a.1.1 ^^ b.1.1, a.1.2 ^^ b.1.2), addTriple a.2.1 b.2.1,addTriple a.2.2 b.2.2)
def blank : Label := ((false,false),(false,false,false),(false,false,false))

theorem blank_lookup (a : Label) : addLabel blank a = a := by
  rcases a with ⟨⟨x,y⟩,⟨b,c,d⟩,e,f,g⟩; simp [blank,addLabel,addTriple]
theorem erase_lookup (a : Label) : addLabel a a = blank := by simp [blank,addLabel,addTriple]

/-- On each basis branch the first XOR query loads the eight-bit label, Bob
applies its phase, and the second identical query returns every ancilla to zero. -/
theorem two_queries {n} (h : Hidden n) (l : Cosets h→Label) (θ : ℝ) (v : Bits n) :
    let y := labelLaw h l v
    let anc := addLabel blank y
    (polar (labelPhase θ anc), addLabel anc y) =
      (polar (phases h (addSign (fun c => if (l c).1.1 then Real.pi/2 else 0) (fun c => (l c).1.2))
       (fun c => (l c).2.1) (fun c => (l c).2.2) θ v), blank) := by
  dsimp only
  rw [blank_lookup,erase_lookup,value_phase]

theorem public_classical_same_oracle {n q : ℕ} (hs : 2≤ n)
    {C : Type*} [Fintype C] (coins : C→ℝ) (hn : ∀ c, 0≤ coins c) (ht : ∑ c,coins c=1)
    (tree : C→Tree (Bits n) Label q) (w : C→(Fin q→Label)→Bits n→ℝ)
    (prob : ∀ c y x,0≤ w c y x) (total : ∀ c y, ∑ x,w c y x=1) (θ τ : ℝ) :
    (∑ c,coins c*acceptance (tree c) cosetKey valueMask (fun h y => hits h (w c y) θ τ)) ≤
      16*((1+n*τ^2)/(n+1)) + 3*(q.choose 2:ℝ)/((2:ℝ)^n-1) :=
  randomized_classical_bound hs coins hn ht tree valueMask w prob total θ τ

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionHoeffding
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

theorem finite_mgf {X : Type*} [Fintype X] (p u : X→ℝ)
    (hn : ∀ x,0≤ p x) (ht : ∑ x,p x=1) (hc : ∑ x,p x*u x=0)
    (hu : ∀ x,|u x|≤2) (t : ℝ) (ht0 : 0≤ t) (ht1 : t≤1/2) :
    (∑ x,p x * Real.exp (t*u x)) ≤ Real.exp (4*t^2) := by
  have upper x : Real.exp (t*u x) ≤ 1+t*u x + 4*t^2 := by
    have a : |t*u x|≤ t*2 := by rw [abs_mul,abs_of_nonneg ht0]; gcongr; exact hu x
    have b := Real.abs_exp_sub_one_sub_id_le (x:=t*u x) (by linarith)
    have d : (t*u x)^2≤(t*2)^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr a
    linarith [le_abs_self (Real.exp (t*u x)-1-t*u x)]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left (upper x) (hn x))).trans
  have row x : p x*(1+t*u x+4*t^2) = p x + t*(p x*u x) + (4*t^2)*p x := by ring
  simp_rw [row,Finset.sum_add_distrib,← Finset.mul_sum,hc,ht]
  linarith [Real.add_one_le_exp (4*t^2)]

theorem upper_tail {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype X]
    (p u : X→ℝ) (hn : ∀ x,0≤ p x) (ht : ∑ x,p x=1) (hc : ∑ x,p x*u x=0)
    (hu : ∀ x,|u x|≤2) (η : ℝ) (he : 0<η) (h1 : η≤1) :
    (∑ s : I→X,iid p s * ind (η ≤ avg (fun i => u (s i)))) ≤
        Real.exp (-(Fintype.card I:ℝ)*η^2/16) := by
  let t := η/8
  let m : ℝ := Fintype.card I
  have tm : 0≤ t := by dsimp [t]; positivity
  have hm : 0< m := by dsimp [m]; positivity
  have mg := finite_mgf p u hn ht hc hu t tm (by dsimp [t]; linarith)
  have averaged (s:I→X) : Real.exp (t*m*η)*ind (η≤ avg (fun i => u (s i))) ≤
      ∏ i, Real.exp (t*u (s i)) := by
    rw [← Real.exp_sum,← Finset.mul_sum]
    by_cases e : η≤ avg (fun i => u (s i))
    · rw [ind,if_pos e,mul_one,Real.exp_le_exp]
      have em : η*m≤∑ i,u (s i) := (le_div_iff₀ hm).mp e
      nlinarith only [mul_le_mul_of_nonneg_left em tm]
    · rw [ind,if_neg e,mul_zero]; positivity
  have point := Finset.sum_le_sum (s:=Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (averaged s) (Finset.prod_nonneg (fun i _ => hn (s i)) : 0≤ iid p s))
  have indmg := iid_product p (fun (_:I) x => Real.exp (t*u x))
  have nth := pow_le_pow_left₀ (show 0 ≤ ∑ x,p x*Real.exp (t*u x) from
    Finset.sum_nonneg (fun x _ => mul_nonneg (hn x) (Real.exp_pos _).le)) mg (Fintype.card I)
  have A : Real.exp (t*m*η)*(∑ s : I→X,iid p s*ind (η≤ avg (fun i => u (s i)))) ≤
      Real.exp (m*(4*t^2)) := by
    rw [Finset.mul_sum]
    simpa only [iid,mul_left_comm,indmg,Finset.prod_const,Finset.card_univ,Real.exp_nat_mul,m] using
      point.trans (indmg.le.trans (by simpa only [Finset.prod_const,Finset.card_univ] using nth))
  have scale : Real.exp (-(Fintype.card I:ℝ)*η^2/16) = Real.exp (m*(4*t^2))/Real.exp (t*m*η) := by
    rw [← Real.exp_sub]
    congr 1; dsimp [t,m]; ring
  rw [scale]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm (Real.exp _)] using A)

/-- Elementary two-sided Hoeffding bound, up to the numerical constant 16.
The proof uses the finite product law of the actual Born samples. -/
theorem sample_hoeffding {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype X]
    (p v : X→ℝ) (hn : ∀ x,0≤ p x) (ht : ∑ x,p x=1) (hv : ∀ x,|v x|≤1)
    (η : ℝ) (he : 0<η) (h1 : η≤1) :
    (∑ s : I→X,iid p s * ind (η ≤ |avg (fun i => v (s i)) - ∑ x,p x*v x|)) ≤
        2*Real.exp (-(Fintype.card I:ℝ)*η^2/16) := by
  let μ := ∑ x,p x*v x
  let u := fun x => v x-μ
  have absMean : |μ|≤1 := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans (b:=∑ x,p x) _ ht.le
    apply Finset.sum_le_sum; intro x _
    rw [abs_mul,abs_of_nonneg (hn x)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv x) (hn x)
  have bounded x : |u x|≤2 := (abs_sub _ _).trans (by linarith [hv x])
  have centered : ∑ x,p x*u x=0 := by simp [u,μ,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht]
  have signcenter : ∑ x,p x*(-u x)=0 := by simp [Finset.sum_neg_distrib,centered]
  have plus := upper_tail (I:=I) p u hn ht centered bounded η he h1
  have minus := upper_tail (I:=I) p (fun x => -u x) hn ht signcenter
    (fun x => by simpa only [abs_neg] using bounded x) η he h1
  have point (s:I→X) : ind (η ≤ |avg (fun i => v (s i)) - μ|) ≤
      ind (η≤ avg (fun i => u (s i))) + ind (η≤ avg (fun i => -u (s i))) := by
    have A : avg (fun i => u (s i))=avg (fun i => v (s i))-μ := by
      unfold u; rw [avg_sub,avg_const]
    have B : avg (fun i => -u (s i))= -avg (fun i => u (s i)) := by simp [avg,Finset.sum_neg_distrib,neg_div]
    rw [B,← A]
    unfold ind
    split_ifs <;> try norm_num
    rename_i h k l
    exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith [lt_of_not_ge l],lt_of_not_ge k⟩)
  have maj := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => mul_le_mul_of_nonneg_left
    (point s) (Finset.prod_nonneg (fun i _ => hn (s i)) : 0 ≤ iid p s))
  simp_rw [mul_add,Finset.sum_add_distrib] at maj
  exact maj.trans ((add_le_add plus minus).trans_eq (by ring))
end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionSharp
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

theorem spread_row_count (n : ℕ) : Fintype.card (Pair (Option (Fin n))) = (n+1)*n := by
  let A := Option (Fin n)
  let e : {p : A×A // p.1=p.2} ≃ A :=
    { toFun := fun p => p.val.1
      invFun := fun a => ⟨(a,a),rfl⟩
      left_inv := by rintro ⟨⟨a,b⟩,h⟩; cases h; rfl
      right_inv := fun _ => rfl }
  have hd := Fintype.card_congr e
  have hc := Fintype.card_subtype_compl (α:=A×A) (fun p => p.1=p.2)
  change Fintype.card {p : A×A // ¬ p.1=p.2} = _
  rw [hc,hd,Fintype.card_prod]
  simp only [A,Fintype.card_option,Fintype.card_fin,mul_add,mul_one,Nat.add_sub_cancel]

/-- Honest completeness and the actual two-gap sample complexity. η can be
one half of the smaller spread and witness tolerances. For J=n(n+1), the
shot term is at most δ when M ≥ 16 η⁻² log(2(J+2)/δ). -/
theorem honest_two_gap_hoeffding {n : ℕ} (hs : 2≤ n) [∀ h : Hidden n, Fintype (Cosets h)]
    (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (ζ : (h : Hidden n) → Cosets h → ℝ) (θ τ η : ℝ) (he : 0<η) (h1 : η≤1)
    (hτ : 2*η≤τ) (hθ : 2*η ≤ Real.sin (2*θ)^4/8) :
    honestReject I ζ θ τ ≤
      ((n:ℝ)+1)*n * (3/((2:ℝ)^n-1)+8/((2:ℝ)^n*η^2)) +
      8/((2:ℝ)^n*η^2) +
      (((n:ℝ)+1)*n+2)*(2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)) := by
  simpa only [spread_row_count,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
    honest_two_gap_of_tail hs I ζ θ τ η he hτ hθ
      (2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)) (by positivity) (fun p hn ht z =>
        sample_hoeffding (I:=I) p (walsh z) hn ht (walsh_abs_le _) η he h1)

theorem samples_for_error (J M η δ : ℝ) (hJ : 0≤ J) (he : 0<η) (hd : 0<δ)
    (size : 16*Real.log (2*(J+2)/δ)/η^2 ≤ M) :
    (J+2)*(2*Real.exp (-M*η^2/16)) ≤ δ := by
  have pos : 0<2*(J+2) := by linarith
  have x := (div_le_iff₀ (sq_pos_of_pos he)).mp size
  have e : -M*η^2/16 ≤ -Real.log (2*(J+2)/δ) := by linarith
  have h := Real.exp_le_exp.mpr e
  rw [Real.exp_neg,Real.exp_log (div_pos pos hd),inv_div] at h
  calc
    _ = (2*(J+2))*Real.exp (-M*η^2/16) := by ring
    _ ≤ (2*(J+2))*(δ/(2*(J+2))) := mul_le_mul_of_nonneg_left h pos.le
    _ = _ := by field_simp

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionGaussianMoments
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

/-- Moment generating function of a Fourier coefficient of a uniformly random
sign oracle. This step is exact and independent of any Gaussian comparison. -/
theorem sign_mgf {X : Type*} [Fintype X] [DecidableEq X] (a : X→ℝ) (t : ℝ) :
    avg (fun f : X→Bool => Real.exp (t*∑ x,sign (f x)*a x)) =
      ∏ x,Real.cosh (t*a x) := by
  have row x : (∑ b : Bool, Real.exp (t*(sign b*a x)))/2 = Real.cosh (t*a x) := by
    simp [Fintype.sum_bool,sign,Real.cosh_eq,mul_neg]; ring
  simp_rw [Finset.mul_sum, Real.exp_sum]
  unfold avg
  dsimp only
  rw [← Fintype.prod_sum (fun x (b : Bool) => Real.exp (t*(sign b*a x)))]
  simp_rw [←row,Finset.prod_div_distrib]
  simp [Fintype.card_fun]

theorem normalized_mgf {X : Type*} [Fintype X] [DecidableEq X] (a : X→ℝ)
    (unit : ∑ x,a x^2=1) (t : ℝ) :
    avg (fun f : X→Bool => Real.exp (t*∑ x,sign (f x)*a x)) ≤ Real.exp (t^2/2) := by
  rw [sign_mgf]
  apply (Finset.prod_le_prod (fun x _ => (Real.cosh_pos _).le)
    (fun x _ => Real.cosh_le_exp_half_sq (t*a x))).trans_eq
  rw [← Real.exp_sum]
  congr 1
  simp_rw [mul_pow,← Finset.sum_div,← Finset.mul_sum,unit,mul_one]

theorem normalized_abs_moments {X : Type*} [Fintype X] [DecidableEq X] (a : X→ℝ)
    (unit : ∑ x,a x^2=1) (d : ℕ) :
    avg (fun f : X→Bool => |∑ x,sign (f x)*a x|^d) ≤
      (d.factorial:ℝ)*(2*Real.exp (1/2)) := by
  let Z (f:X→Bool) := ∑ x,sign (f x)*a x
  have growth (v : ℝ) : |v|^d ≤ (d.factorial:ℝ)*(Real.exp v+Real.exp (-v)) := by
    have h := (div_le_iff₀ (show 0<(d.factorial:ℝ) by positivity)).mp
      (Real.pow_div_factorial_le_exp |v| (abs_nonneg v) d)
    have e : Real.exp |v| ≤ Real.exp v + Real.exp (-v) := by
      by_cases hv : 0≤ v
      · rw [abs_of_nonneg hv]; linarith [Real.exp_pos (-v)]
      · rw [abs_of_neg (lt_of_not_ge hv)]; linarith [Real.exp_pos v]
    calc
      _ ≤ Real.exp |v| * d.factorial := h
      _ ≤ _ := by rw [mul_comm]; gcongr
  have h1 : avg (fun f => Real.exp (Z f)) ≤ Real.exp (1/2) := by
    simpa only [one_mul,one_pow] using normalized_mgf a unit 1
  have h2 : avg (fun f => Real.exp (-(Z f))) ≤ Real.exp (1/2) := by
    simpa only [neg_one_mul,even_two.neg_one_pow,one_pow] using normalized_mgf a unit (-1)
  have point (f:X→Bool) := growth (Z f)
  exact (avg_mono point).trans (by
    rw [avg_scale,avg_add]
    exact mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans_eq (by ring)) (by positivity))

/-- In particular the eighth absolute moments of all normalized Walsh coefficients
are bounded by the same finite constant at every input size. -/
theorem fourier_abs_moments {n} (z : Bits n) (d : ℕ) :
    avg (fun f : Bits n→Bool => |amplitude (fun v => sign (f v)) z / Real.sqrt ((2:ℝ)^n)|^d) ≤
    (d.factorial:ℝ)*(2*Real.exp (1/2)) := by
  let a (x:Bits n) := walsh x z/Real.sqrt ((2:ℝ)^n)
  have sq x : a x^2 = 1/(2:ℝ)^n := by
    unfold a
    rw [div_pow,Real.sq_sqrt (by positivity)]
    have w := congrArg (fun t : ℝ => t^2) (walsh_abs x z)
    simpa using congrArg (fun t : ℝ => t/(2:ℝ)^n) (by simpa using w : (walsh x z)^2=1)
  have u : ∑ x,a x^2=1 := by simp_rw [sq]; simp [card_bits,nsmul_eq_mul]
  have eq (f:Bits n→Bool) : amplitude (fun v => sign (f v)) z / Real.sqrt ((2:ℝ)^n) =
      ∑ x,sign (f x)*a x := by simp [amplitude,a,mul_div_assoc,Finset.sum_div]
  simp_rw [eq]
  exact normalized_abs_moments a u d
abbrev coefficient {n} (f : Bits n→Bool) (z : Bits n) :=
  amplitude (fun v => sign (f v)) z / Real.sqrt ((2:ℝ)^n)

/-- A maximizer may depend on the full table. Bounding by a sum controls every
such selection, including ties. -/
theorem selected_moment {n} {J : Type*} [Fintype J] (z : J→Bits n)
    (select : (Bits n→Bool)→J) (d : ℕ) :
    avg (fun f => |coefficient f (z (select f))|^d) ≤
      (Fintype.card J:ℝ) * ((d.factorial:ℝ)*(2*Real.exp (1/2))) := by
  have point (f:Bits n→Bool) : |coefficient f (z (select f))|^d ≤
      ∑ j, |coefficient f (z j)|^d := Finset.single_le_sum (f:=fun j => |coefficient f (z j)|^d) (fun j _ => by positivity) (Finset.mem_univ (select f))
  apply (avg_mono point).trans
  rw [avg_sum]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => fourier_abs_moments (z j) d)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Uniform second-moment control of the product of the two selected squared
coefficients. This proves the moment bounds needed for uniform integrability
of single-block maxima and products at fixed logical dimension. -/
theorem paired_selected_moment {n} {J : Type*} [Fintype J]
    (z z' : J→Bits n) (select select' : (Bits n→Bool)→J) :
    avg (fun f => ((coefficient f (z (select f)))^2 *
        (coefficient f (z' (select' f)))^2)^2) ≤
      (Fintype.card J:ℝ) * (((8:ℕ).factorial:ℝ)*(2*Real.exp (1/2))) := by
  let u (f : Bits n→Bool) := coefficient f (z (select f))
  let v (f : Bits n→Bool) := coefficient f (z' (select' f))
  have point (f : Bits n→Bool) : (u f^2*v f^2)^2 ≤
      (1/2:ℝ)*|u f|^8 + (1/2:ℝ)*|v f|^8 := by
    rw [show (8:ℕ)=2*4 by decide,pow_mul,pow_mul,sq_abs,sq_abs]
    nlinarith [sq_nonneg (u f^4 - v f^4)]
  apply (avg_mono point).trans
  simp_rw [avg_add,avg_scale]
  linarith [selected_moment z select 8,selected_moment z' select' 8]

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionBinomial
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

def center (m : ℕ) : ℝ := m.centralBinom / (4:ℝ)^m

theorem center_step (m : ℕ) : (2*((m:ℝ)+1))*center (m+1) = (2*(m:ℝ)+1)*center m := by
  have recur : ((m:ℝ)+1)*((m+1).centralBinom:ℝ) = 2*(2*m+1)*(m.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold center
  rw [pow_succ]
  field_simp
  nlinarith only [recur]

theorem center_upper (m : ℕ) : ((m:ℝ)+1)*(center m)^2 ≤ 1 := by
  induction m with
  | zero => norm_num [center]
  | succ m ih =>
    have r := congrArg (fun v : ℝ => v^2) (center_step m)
    try dsimp only at r
    have pos : 0<(2*((m:ℝ)+1))^2 := by positivity
    apply le_of_mul_le_mul_right (a:=(2*((m:ℝ)+1))^2) _ pos
    push_cast
    have coef : ((m:ℝ)+2)*(2*m+1)^2 ≤ ((m:ℝ)+1)*(2*(m+1))^2 := by nlinarith [show 0 ≤ (m:ℝ) by positivity]
    calc
      _ = ((m:ℝ)+2) * (((2*(m+1))*center (m+1))^2) := by ring
      _ = (((m:ℝ)+2)*(2*m+1)^2)*center m^2 := by rw [r]; ring
      _ ≤ (((m:ℝ)+1)*(2*(m+1))^2)*center m^2 := mul_le_mul_of_nonneg_right coef (sq_nonneg _)
      _ = (((m:ℝ)+1)*center m^2)*(2*(m+1))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih pos.le

theorem center_sqrt (m : ℕ) : center m ≤ 1/Real.sqrt ((m:ℝ)+1) := by
  have pos : 0< Real.sqrt ((m:ℝ)+1) := by positivity
  apply (le_div_iff₀ pos).mpr
  have sq := center_upper m
  have rt := Real.sq_sqrt (x:=(m:ℝ)+1) (by positivity)
  have hh : (center m * Real.sqrt ((m:ℝ)+1))^2 ≤ 1 := by rw [mul_pow,rt,mul_comm]; exact sq
  nlinarith

def supportEquiv {X : Type*} [Fintype X] [DecidableEq X] : (X→Bool) ≃ Finset X :=
  { toFun := fun f => Finset.univ.filter fun x => f x
    invFun := fun s x => decide (x ∈ s)
    left_inv := by intro f; funext x; cases e : f x <;> simp [e]
    right_inv := by intro s; ext x; simp }

theorem sign_sum {X : Type*} [Fintype X] [DecidableEq X] (g : X→Bool) :
    (∑ x,sign (g x)) = (Fintype.card X:ℝ) - 2*(supportEquiv g).card := by
  have each x : sign (g x) = 1-2*(if x∈ supportEquiv g then 1 else 0) := by
    cases e : g x <;> norm_num [supportEquiv,e,sign]
  simp_rw [each,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

theorem support_mass {X : Type*} [Fintype X] [DecidableEq X] (j : ℕ) :
    avg (fun g : X→Bool => ind ((supportEquiv g).card=j)) =
    ((Fintype.card X).choose j : ℝ) / (2:ℝ)^(Fintype.card X) := by
  rw [avg_equiv supportEquiv (fun s => ind (s.card=j))]
  unfold avg
  have E : (Finset.univ.filter fun s : Finset X => s.card=j) = (Finset.univ : Finset X).powersetCard j := by
    ext s; simp
  have A : (∑ s : Finset X, ind (s.card=j)) = (Fintype.card X).choose j := by
    calc
      _ = ∑ s : Finset X, if s.card=j then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : s.card=j <;> simp [ind,h]
      _ = ((Finset.univ.filter fun s : Finset X => s.card=j).card : ℝ) :=
        Finset.sum_boole (fun s : Finset X => s.card=j) Finset.univ
      _ = _ := by rw [E,Finset.card_powersetCard,Finset.card_univ]
  simp [A]

theorem support_atom {X : Type*} [Fintype X] [DecidableEq X] (m j : ℕ) (size : Fintype.card X=2*m) :
    avg (fun g : X→Bool => ind ((supportEquiv g).card=j)) ≤ 1/Real.sqrt ((m:ℝ)+1) := by
  rw [support_mass,size]
  apply le_trans _ (center_sqrt m)
  unfold center
  rw [pow_mul,show (2:ℝ)^2=4 by norm_num]
  gcongr
  exact_mod_cast Nat.choose_le_centralBinom j m

/-- A window of w integer values for the random sign count has probability
at most w/sqrt(m+1) for 2m independent signs. -/
theorem support_window {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (size : Fintype.card X=2*m)
    (window : Finset ℕ) :
    avg (fun g : X→Bool => ind ((supportEquiv g).card∈window)) ≤ window.card/Real.sqrt ((m:ℝ)+1) := by
  have e : ∀ g : X→Bool, ind ((supportEquiv g).card∈window) =
      ∑ j ∈ window, ind ((supportEquiv g).card=j) := by intro g; simp [ind,eq_comm]
  simp_rw [e]
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]
  change (∑ j ∈ window, avg (fun g : X→Bool => ind ((supportEquiv g).card=j))) ≤ _
  apply (Finset.sum_le_sum (fun j _ => support_atom m j size)).trans_eq
  simp [nsmul_eq_mul,div_eq_mul_inv]
theorem sign_window {X : Type*} [Fintype X] [DecidableEq X] (m q : ℕ) (size : Fintype.card X=2*m) :
    avg (fun g : X→Bool => ind (|(∑ x, sign (g x))| ≤ 2*q)) ≤
       (2*(q:ℝ)+1)/Real.sqrt ((m:ℝ)+1) := by
  let W := Finset.Icc (m-q) (m+q)
  have cover (g : X→Bool) : ind (|(∑ x,sign (g x))| ≤ 2*q) ≤ ind ((supportEquiv g).card∈W) := by
    by_cases h : |(∑ x,sign (g x))| ≤ 2*q
    · have bounds := abs_le.mp h
      rw [sign_sum,size] at bounds
      push_cast at bounds
      have a : (m:ℝ)-(q:ℝ)≤(supportEquiv g).card := by linarith
      have b : ((supportEquiv g).card:ℝ)≤ m+q := by linarith
      have c : m ≤ (supportEquiv g).card+q := by exact_mod_cast (by linarith : (m:ℝ) ≤ (supportEquiv g).card+q)
      have d : (supportEquiv g).card≤ m+q := by exact_mod_cast b
      have mem : (supportEquiv g).card∈W := Finset.mem_Icc.mpr ⟨by omega,d⟩
      simp [ind,h,mem]
    · simp [ind,h]; split <;> norm_num
  apply ((avg_mono cover).trans (support_window m size W)).trans
  have card : W.card ≤ 2*q+1 := by simp [W,Nat.card_Icc]; omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)

theorem avg_restriction {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (p : X→Prop)
    [DecidablePred p] [DecidableEq X] (F : (Subtype p→Y)→ℝ) :
    avg (fun g : X→Y => F (fun x => g x.val)) = avg F := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Y)
  have eq := avg_equiv e (fun g => F g.1)
  rw [avg_prod] at eq
  simp only [avg_const] at eq
  convert eq using 1 <;> rfl
end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionNearTies
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

theorem dichotomy (a : ℝ) (h : |a|=1) : a=1 ∨ a= -1 := by
  by_cases p : 0≤ a
  · exact Or.inl (by simpa [abs_of_nonneg p] using h)
  · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge p)] at h; linarith)

def active {n} (a b : Bits n) (d : ℝ) (x : Bits n) := walsh x a = d * walsh x b

theorem active_count {n m : ℕ} (a b : Bits n) (ne : a≠b) (d : ℝ) (hd : |d|=1) (size : 2^n=4*m) :
    Fintype.card (Subtype (active a b d)) = 2*m := by
  have row (x : Bits n) : (if active a b d x then (1:ℝ) else 0) =
      (1+d*(walsh x a * walsh x b))/2 := by
    unfold active
    rcases dichotomy (walsh x a) (walsh_abs ..) with ha|ha <;>
      rcases dichotomy (walsh x b) (walsh_abs ..) with hb|hb <;>
      rcases dichotomy d hd with h|h <;> norm_num [ha,hb,h]
  have card := Finset.sum_boole (R:=ℝ) (active a b d) Finset.univ
  simp_rw [row, ← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,walsh_orth a b,if_neg ne] at card
  rw [Fintype.card_subtype]
  have s : ((2^n :ℕ):ℝ)=4*m := by exact_mod_cast size
  simp [card_bits,s] at card
  exact_mod_cast (by push_cast at s; linarith : ((Finset.univ.filter (active a b d)).card:ℝ)=2*m)

def signMask {X : Type*} (w : X→ℝ) : Equiv.Perm (X→Bool) :=
  let t (f : X→Bool) x := if w x=1 then f x else !(f x)
  let h (f : X→Bool) : t (t f)=f := by funext x; by_cases e : w x=1 <;> simp [t,e]
  ⟨t,t,h,h⟩

theorem signMask_apply {X : Type*} (w : X→ℝ) (h : ∀ x, |w x|=1) (f : X→Bool) (x : X) :
    sign (signMask w f x) = sign (f x)*w x := by
  rcases dichotomy (w x) (h x) with a|a <;> cases k : f x <;> norm_num [signMask,sign,a,k]

theorem signed_pair_sum {n} (a b : Bits n) (d : ℝ) (hd : |d|=1) (f : Bits n→Bool) :
    amplitude (fun x => sign (f x)) a + d*amplitude (fun x => sign (f x)) b =
    2 * ∑ x : Subtype (active a b d), sign (signMask (fun v => walsh v a) f x.val) := by
  let p := active a b d
  let w := fun x => walsh x a
  let A (f : Bits n→Bool) z := amplitude (fun x => sign (f x)) z
  change A f a + d*A f b = 2 * ∑ x : Subtype p, sign (signMask w f x.val)
  let t (x : Bits n) := sign (f x) * (walsh x a+d*walsh x b)
  have total : A f a + d*A f b = ∑ x,t x := by
    unfold A amplitude t; rw [Finset.mul_sum,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro x _; ring
  have yes (x:Subtype p) : t x = 2 * sign (signMask w f x.val) := by
    rw [signMask_apply w (fun x => walsh_abs x a)]
    change sign (f x) * (walsh x a+d*walsh x b) = 2*(sign (f x)*walsh x a)
    rw [←x.2]; ring
  have no (x : {x // ¬p x}) : t x=0 := by
    change sign (f x.val) * (walsh x.val a + d * walsh x.val b) = 0
    have ax := x.2
    change walsh x.val a ≠ d*walsh x.val b at ax
    rcases dichotomy (walsh x.val a) (walsh_abs ..) with A|A <;>
      rcases dichotomy (walsh x.val b) (walsh_abs ..) with B|B <;>
      rcases dichotomy d hd with D|D <;> try (norm_num [A,B,D] at ax) <;> norm_num [A,B,D]
  rw [total,←Fintype.sum_subtype_add_sum_subtype p t]
  simp_rw [yes,no,← Finset.mul_sum]; simp

theorem signed_pair_window {n m : ℕ} (a b : Bits n) (ne : a≠b) (d : ℝ) (hd : |d|=1)
    (size : 2^n=4*m) (q : ℕ) :
    avg (fun f : Bits n→Bool => ind (|amplitude (fun x => sign (f x)) a +
        d*amplitude (fun x => sign (f x)) b| ≤ 4*q)) ≤
         (2*(q:ℝ)+1)/Real.sqrt ((m:ℝ)+1) := by
  let p := active a b d
  let w := fun x => walsh x a
  let A (f : Bits n→Bool) z := amplitude (fun x => sign (f x)) z
  let B (g : Subtype p→Bool) := ind (|(∑ x,sign (g x))|≤2*q)
  have eq (f : Bits n→Bool) : A f a + d*A f b =
      2 * ∑ x : Subtype p, sign (signMask w f x.val) := signed_pair_sum a b d hd f
  have one (f : Bits n→Bool) : ind (|A f a + d*A f b|≤4*q) =
      B (fun x => signMask w f x.val) := by
    rw [eq,abs_mul]
    unfold B; congr 1; apply propext; norm_num; constructor <;> intro e <;> linarith
  change avg (fun f => ind (|A f a+d*A f b|≤4*q)) ≤ _
  simp_rw [one]
  rw [avg_perm (signMask w) (fun g => B (fun x => g x.val)),avg_restriction p B]
  exact sign_window m q (active_count a b ne d hd size)

theorem walsh_near_tie {n m : ℕ} (a b : Bits n) (ne : a≠b) (size : 2^n=4*m) (q : ℕ) :
    avg (fun f : Bits n→Bool => ind (abs (|amplitude (fun x => sign (f x)) a| -
      |amplitude (fun x => sign (f x)) b|) ≤ 4*q)) ≤
       2*((2*(q:ℝ)+1)/Real.sqrt ((m:ℝ)+1)) := by
  let A (f : Bits n→Bool) z := amplitude (fun x => sign (f x)) z
  have cover (f : Bits n→Bool) : ind (abs (|A f a|-|A f b|)≤4*q) ≤
    ind (|A f a+1*A f b|≤4*q)+ind (|A f a+(-1)*A f b|≤4*q) := by
    by_cases h : abs (|A f a|-|A f b|)≤4*q
    · have e : |A f a + 1*A f b|≤4*q ∨ |A f a+(-1)*A f b|≤4*q := by
        have bd := abs_le.mp h
        by_cases x : 0≤ A f a <;> by_cases y : 0≤ A f b
        · rw [abs_of_nonneg x,abs_of_nonneg y] at bd
          right; exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw [abs_of_nonneg x,abs_of_neg (lt_of_not_ge y)] at bd
          left; exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw [abs_of_neg (lt_of_not_ge x),abs_of_nonneg y] at bd
          left; exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw [abs_of_neg (lt_of_not_ge x),abs_of_neg (lt_of_not_ge y)] at bd
          right; exact abs_le.mpr ⟨by linarith,by linarith⟩
      rcases e with e|e <;> unfold ind <;> split_ifs <;> norm_num <;> contradiction
    · unfold ind; split_ifs <;> norm_num <;> contradiction
  apply (avg_mono cover).trans
  rw [avg_add]
  exact (add_le_add (signed_pair_window a b ne 1 (by norm_num) size q)
    (signed_pair_window a b ne (-1) (by norm_num) size q)).trans_eq (by ring)
end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionIncoherent
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

/-- Each of the four relevant reflections is applied independently with
probability sin² θ in the channel replacing the coherent rotations. -/
def coinLaw (θ : ℝ) (b : Bool) : ℝ := if b then Real.sin θ^2 else Real.cos θ^2
abbrev FourCoins := Fin 4 → Bool
def coinParity (c : FourCoins) := ∏ i, sign (c i)
def failureFlag (c : FourCoins) := (1-coinParity c)/2

theorem coin_nonneg (θ : ℝ) (c : FourCoins) : 0 ≤ iid (coinLaw θ) c :=
  Finset.prod_nonneg (fun i _ => by unfold coinLaw; split <;> positivity)
theorem total_coin (θ : ℝ) : ∑ c : FourCoins,iid (coinLaw θ) c = 1 := by
  apply iid_total
  simpa [coinLaw,Fintype.sum_bool] using Real.sin_sq_add_cos_sq θ

theorem coin_mean (θ : ℝ) :
    (∑ c : FourCoins, iid (coinLaw θ) c * coinParity c) = Oracle.incoherentMean θ := by
  unfold coinParity
  rw [iid_product (coinLaw θ) (fun (_ : Fin 4) b => sign b)]
  have one : ∑ b,coinLaw θ b*sign b=Real.cos (2*θ) := by
    simp [Fintype.sum_bool,coinLaw,sign,Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]
  simp only [one,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Oracle.incoherentMean]

theorem coin_failure (θ : ℝ) :
    (∑ c : FourCoins, iid (coinLaw θ) c * failureFlag c) = Oracle.incoherentFailure θ := by
  unfold failureFlag Oracle.incoherentFailure
  simp_rw [← mul_div_assoc,mul_sub,mul_one,← Finset.sum_div,Finset.sum_sub_distrib,total_coin,coin_mean]

theorem parity_bounded (c : FourCoins) : |coinParity c|≤1 := by
  have e (b:Bool) : |sign b|=1 := by cases b <;> norm_num [sign]
  simp [coinParity,Finset.abs_prod,e]

def calibratedCoins {I : Type*} [Fintype I] (θ : ℝ) (failure : Bool) (s : I→FourCoins) : Prop :=
  if failure then |avg (fun i => failureFlag (s i)) - Oracle.failureTarget θ| ≤ Real.sin (2*θ)^4/8
  else |avg (fun i => coinParity (s i)) - Oracle.syndromeTarget θ| ≤ Real.sin (2*θ)^4/8

/-- When the independent replacement is used, each of the two calibrated checks
has exponentially small acceptance probability at the predicted gap scale. -/
theorem stochastic_replacement_acceptance {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (θ : ℝ) (pos : 0 < Real.sin (2*θ)^4) (failure : Bool) :
    (∑ s : I→FourCoins, iid (iid (coinLaw θ)) s * ind (calibratedCoins θ failure s)) ≤
      2 * Real.exp (-(Fintype.card I:ℝ)*(Real.sin (2*θ)^4/2)^2/16) := by
  let Δ := Real.sin (2*θ)^4
  have he : 0<Δ/2 := by dsimp [Δ]; positivity
  have h1 : Δ/2≤1 := by
    have h := Real.sin_le_one (2*θ)
    have l := Real.neg_one_le_sin (2*θ)
    have q : Real.sin (2*θ)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq (2*θ), sq_nonneg (Real.cos (2*θ))]
    have q' := mul_self_le_mul_self (sq_nonneg (Real.sin (2*θ))) q
    dsimp [Δ]; nlinarith
  let A (s : I→FourCoins) := avg (fun i => coinParity (s i))
  have ff (s : I→FourCoins) : avg (fun i => failureFlag (s i)) = (1-A s)/2 := by
    change avg (fun i => (1-coinParity (s i))/2)=(1-A s)/2
    unfold avg A avg
    rw [←Finset.sum_div,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    field_simp <;> ring
  have out (s : I→FourCoins) : calibratedCoins θ failure s → Δ/2 ≤ |A s-Oracle.incoherentMean θ| := by
    have gap := Oracle.syndrome_gap θ
    change Oracle.syndromeTarget θ-Oracle.incoherentMean θ=Δ at gap
    intro h
    apply le_trans _ (le_abs_self _)
    cases failure
    · change |A s-Oracle.syndromeTarget θ|≤Δ/8 at h
      linarith [(abs_le.mp h).1]
    · change |avg (fun i => failureFlag (s i)) - (1-Oracle.syndromeTarget θ)/2| ≤ Δ/8 at h
      rw [ff] at h
      linarith [(abs_le.mp h).2]
  have maj := Finset.sum_le_sum (s:=Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (show ind (calibratedCoins θ failure s) ≤ ind (Δ/2 ≤ |A s-Oracle.incoherentMean θ|) by
      have i := out s
      unfold ind; split_ifs <;> try norm_num
      exact ‹¬ _› (i ‹_›))
      (Finset.prod_nonneg (fun i _ => coin_nonneg θ (s i)) : 0 ≤ iid (iid (coinLaw θ)) s))
  have bound := sample_hoeffding (I:=I) (iid (coinLaw θ)) coinParity (coin_nonneg θ)
    (total_coin θ) parity_bounded (Δ/2) he h1
  rw [coin_mean] at bound
  exact maj.trans (by simpa only [A,iid,Δ] using bound)
end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionStructuredHonest
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

def cosetSign {n} (S : AddSubgroup (Bits n)) (f : (Bits n ⧸ S)→Bool) (v : Bits n) :=
  sign (f (QuotientAddGroup.mk v))

def structuredLaw {n} (S : AddSubgroup (Bits n)) (f : (Bits n ⧸ S)→Bool) :=
  phaseLaw (fun v => ((cosetSign S f v:ℝ):ℂ))

theorem structured_total {n} (S : AddSubgroup (Bits n)) (f : (Bits n ⧸ S)→Bool) :
    ∑ x,structuredLaw S f x = 1 := by
  apply phaseLaw_total
  intro v; unfold cosetSign sign; split <;> norm_num

theorem fixed_period_hidden_peak {n k} (P : Bits k→+Bits n) {I : Type*} [Fintype I] [Nonempty I]
    (f : (Bits n ⧸ P.range)→Bool) (s : I→Bits n) (mass : iid (structuredLaw P.range f) s ≠ 0) :
    peakMass P (histogram s) = 1 := by
  have condition (i:I) (d : Bits k) : walsh (P d) (s i)=1 := by
    have m := Finset.prod_ne_zero_iff.mp mass i (Finset.mem_univ i)
    have nonzero : amplitude (cosetSign P.range f) (s i) ≠ 0 := by
      intro e; apply m
      simp [structuredLaw,phaseLaw,amplitude] at e ⊢
      rw [e]
    apply periodic_support (cosetSign P.range f) (P d) (s i) _ nonzero
    intro v
    unfold cosetSign
    have z : ((P d : Bits n):Bits n ⧸ P.range)=0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨d,rfl⟩
    change sign (f ((QuotientAddGroup.mk' _) (v+P d))) = _
    rw [map_add]; simp only [QuotientAddGroup.mk'_apply,z,add_zero]
  unfold peakMass
  rw [histogram_mean]
  simp only [condition,implies_true,ind,if_true,avg_const]

theorem avg_quotient {n} (S : AddSubgroup (Bits n)) [Fintype (Bits n ⧸ S)]
    (w : Bits n ⧸ S → ℝ) : avg (fun x : Bits n => w (QuotientAddGroup.mk x))=avg w := by
  let e := S.addGroupEquivQuotientProdAddSubgroup
  have t := avg_equiv e (fun p => w p.1)
  rw [avg_prod] at t
  simp only [avg_const] at t
  convert t using 1 <;> rfl

theorem structured_check_tail {n} (S : AddSubgroup (Bits n)) [Fintype (Bits n ⧸ S)]
    [DecidableEq (Bits n ⧸ S)] (z : Bits n) (hz : z∉S) (η : ℝ) (he : 0<η):
    avg (fun f : (Bits n ⧸ S)→Bool => ind (η ≤ |Fourier.transform walsh (structuredLaw S f) z|)) ≤
      2/((Fintype.card (Bits n ⧸ S):ℝ)*η^2) := by
  let e := Equiv.addRight ((QuotientAddGroup.mk' S) z)
  have eq (f : (Bits n ⧸ S)→Bool) : Fourier.transform walsh (structuredLaw S f) z =
      avg (fun c => pairTerm e (fun _ => 1) f c) := by
    unfold structuredLaw
    rw [phase_parity]
    have point v : ((starRingEnd ℂ) ((cosetSign S f v:ℝ):ℂ)*((cosetSign S f (z+v):ℝ):ℂ)).re =
        pairTerm e (fun _ => 1) f (QuotientAddGroup.mk v) := by
      simp [pairTerm,cosetSign,e, add_comm z,QuotientAddGroup.mk_add]
    simp_rw [point]
    rw [← avg_quotient S (fun c => pairTerm e (fun _ => 1) f c)]
    simp [avg,card_bits]
  have invol : Function.Involutive e := by
    intro c
    change c+((QuotientAddGroup.mk' S) z)+((QuotientAddGroup.mk' S) z)=c
    rw [add_assoc,←map_add,bits_two,map_zero,add_zero]
  have free : ∀ c,e c≠c := by
    intro c eq
    change c+((QuotientAddGroup.mk' S) z)=c at eq
    have := add_eq_left.mp eq
    exact hz ((QuotientAddGroup.eq_zero_iff _).mp this)
  simp_rw [eq]
  apply (avg_tail_square _ η he).trans
  apply (div_le_div_of_nonneg_right (random_phase_second e free invol (fun _ => 1) (fun _ => by norm_num)) (sq_nonneg η)).trans_eq
  ring

theorem inverse_cosets {n k} (P : Bits k→+Bits n) [Fintype (Bits n ⧸ P.range)] :
    1/(Fintype.card (Bits n ⧸ P.range):ℝ) ≤ (2:ℝ)^k/2^n := by
  have card := Fintype.card_congr (P.range.addGroupEquivQuotientProdAddSubgroup)
  have size : (Fintype.card (Bits n ⧸ P.range):ℝ)*(Fintype.card P.range:ℝ) = (2:ℝ)^n := by
    rw [card_bits,Fintype.card_prod] at card; exact_mod_cast card.symm
  have rank : Fintype.card P.range ≤ 2^k := by
    rw [←card_bits]; exact Fintype.card_le_of_surjective P.rangeRestrict P.rangeRestrict_surjective
  have positive : (0:ℝ)< Fintype.card (Bits n ⧸ P.range) := by positivity
  apply (div_le_div_iff₀ positive (by positivity)).mpr
  rw [one_mul,←size,mul_comm ((2:ℝ)^k)]; gcongr; exact_mod_cast rank

def structuredReject {n k} {H : Type*} [Fintype H] (P : H→Bits k→+Bits n)
    [∀ h, Fintype (Bits n ⧸ (P h).range)] (I : Type*) [Fintype I] [DecidableEq I] (τ : ℝ) :=
  avg (fun h => avg (fun f : (Bits n ⧸ (P h).range)→Bool =>
    ∑ s : I→Bits n, iid (structuredLaw (P h).range f) s *
      ind (¬(Spread (histogram s) τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (P h) (histogram s)))))

theorem structured_honest_bound {n k} (hk : 1≤ k) {H : Type*} [Fintype H] [Nonempty H]
    (P : H→Bits k→+Bits n) [∀ h, Fintype (Bits n ⧸ (P h).range)]
    (atom : ℝ) (atomNN : 0≤ atom)
    (ha : ∀ d : Bits k,d≠0 → ∀ z, avg (fun h => ind (P h d=z))≤ atom)
    (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I] (η : ℝ) (he : 0<η) (h1 : η≤1) :
    structuredReject P I (2*η) ≤ ((n:ℝ)+1)*n*
      ((2:ℝ)^k*atom + 2*(2:ℝ)^k/((2:ℝ)^n*η^2) + 2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)) := by
  let J := Pair (Option (Fin n))
  let F (h:H) (f : (Bits n ⧸ (P h).range)→Bool) (s : I→Bits n) :=
    ¬(Spread (histogram s) (2*η) ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (P h) (histogram s))
  let expTail := 2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)
  let base := 2*(2:ℝ)^k/((2:ℝ)^n*η^2)
  let cal (h : H) (f : (Bits n ⧸ (P h).range)→Bool) (j:J) :=
    ind (η ≤ |Fourier.transform walsh (structuredLaw (P h).range f) (spreadRow j)|)
  have per (h:H) (f : (Bits n ⧸ (P h).range)→Bool) :
      (∑ s : I→Bits n,iid (structuredLaw (P h).range f) s * ind (F h f s)) ≤ ∑ j : J, (cal h f j+expTail) := by
    let p := structuredLaw (P h).range f
    have hn x : 0≤ p x := phaseLaw_nonneg _ _
    have ht := structured_total (P h).range f
    let ν (s:I→Bits n) (j:J) := avg (fun i => walsh (spreadRow j) (s i))
    let μ (j:J) := Fourier.transform walsh p (spreadRow j)
    let B (j:J) (s:I→Bits n) := η ≤ |μ j| ∨ η ≤ |ν s j-μ j|
    have incl (s:I→Bits n) : F h f s ∧ iid p s≠0 → ∃ j,B j s := by
      rintro ⟨rej,mass⟩
      by_contra! none
      apply rej
      refine ⟨?_,?_⟩
      · intro i j ne
        let ij : J := ⟨(i,j),ne⟩
        have a := not_or.mp (none ij)
        have bound := abs_sub_le (ν s ij) (μ ij) 0
        simp only [sub_zero] at bound
        have ok : |ν s ij|≤2*η := by linarith [lt_of_not_ge a.1,lt_of_not_ge a.2]
        change |avg (fun i => walsh (spreadRow ij) (s i))|≤_ at ok
        simp_rw [spreadRow_mean] at ok
        rw [histogram_mean]; exact ok
      · rw [fixed_period_hidden_peak (P h) f s mass]
        have size : (2:ℝ)^1≤(2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hk
        apply (div_le_iff₀ (by positivity)).mpr; linarith [size]
    have each j : (∑ s : I→Bits n,iid p s * ind (B j s)) ≤ cal h f j+expTail := by
      by_cases e : η≤|μ j|
      · have tNN : 0≤ expTail := by unfold expTail; positivity
        simp only [B,e,true_or,ind,if_true,mul_one,iid_total p ht,cal]
        change 1 ≤ (if η≤|μ j| then 1 else 0)+expTail
        rw [if_pos e]; linarith
      · change _ ≤ ind (η≤|μ j|)+expTail
        simp only [B,e,false_or,ind,if_false,zero_add]
        exact sample_hoeffding p (walsh (spreadRow j)) hn ht (walsh_abs_le _) η he h1
    have eq s : iid p s * ind (F h f s) = iid p s * ind (F h f s ∧ iid p s≠0) := by
      by_cases e : iid p s=0 <;> simp [e,ind]
    change (∑ s : I→Bits n,iid p s*ind (F h f s)) ≤ _
    simp_rw [eq]
    exact (iid_union p hn _ B incl).trans (Finset.sum_le_sum fun j _ => each j)
  have pr (j:J) : avg (fun h => ind (spreadRow j∈(P h).range)) ≤ (2:ℝ)^k*atom := by
    let E (d : Bits k) h := d≠0 ∧ P h d=spreadRow j
    have inc h (e : spreadRow j∈(P h).range) : ∃d,E d h := by
      obtain ⟨d,hd⟩ := e
      exact ⟨d,fun eq => spreadRow_nz j (by simpa [eq] using hd.symm),hd⟩
    apply (avg_union _ _ inc).trans
    have bound d : avg (fun h => ind (E d h)) ≤ atom := by
      by_cases he : d=0
      · simpa [E,he,ind,avg_const] using atomNN
      · simpa [E,he] using ha d he (spreadRow j)
    exact (Finset.sum_le_sum (fun d _ => bound d)).trans_eq (by simp [card_bits,nsmul_eq_mul])
  have cell (h : H) (j : J) : avg (fun f => cal h f j) ≤ ind (spreadRow j∈(P h).range)+base := by
    by_cases isper : spreadRow j∈(P h).range
    · rw [ind,if_pos isper]
      have leOne (f : (Bits n ⧸ (P h).range)→Bool) : cal h f j ≤ 1 := by unfold cal ind; split <;> norm_num
      exact ((avg_mono leOne).trans_eq (avg_const _)).trans (le_add_of_nonneg_right (by dsimp [base]; positivity))
    · rw [ind,if_neg isper,zero_add]
      apply (structured_check_tail (P h).range (spreadRow j) isper η he).trans
      have hn := inverse_cosets (P h)
      calc
        _ = (2/η^2)*(1/(Fintype.card (Bits n ⧸ (P h).range):ℝ)) := by ring
        _ ≤ (2/η^2)*((2:ℝ)^k/2^n) := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = _ := by dsimp [base]; ring
  apply (avg_mono (fun h => avg_mono (per h))).trans
  simp_rw [avg_sum,avg_add,avg_const]
  have row j : avg (fun h => avg (fun f => cal h f j)) ≤ (2:ℝ)^k*atom + base := by
    exact (avg_mono (fun h => cell h j)).trans (by rw [avg_add,avg_const]; exact add_le_add_left (pr j) _)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => add_le_add_left (row j) expTail)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,J,spread_row_count,Nat.cast_mul,Nat.cast_add,Nat.cast_one,base,expTail]
theorem private_decoder_honest {n k m} (hk : 1≤ k) (join : Bits k × Bits m ≃+ Bits n)
    [∀ H, Fintype (Bits n ⧸ (privatePeriod join H).range)]
    (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I] (η : ℝ) (he : 0<η) (h1 : η≤1) :
    structuredReject (privatePeriod join) I (2*η) ≤ ((n:ℝ)+1)*n*
      ((2:ℝ)^k*(1/2^m)+2*(2:ℝ)^k/((2:ℝ)^n*η^2) + 2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)) :=
  structured_honest_bound hk (privatePeriod join) (1/2^m) (by positivity)
    (private_atom join) I η he h1

theorem public_decoder_honest {n k} (hk : 1≤ k) (P₀ : Bits k →+ Bits n) (hi : Function.Injective P₀)
    [∀ T : LinearChange n, Fintype (Bits n ⧸ (T.toAddMonoidHom.comp P₀).range)]
    (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I] (η : ℝ) (he : 0<η) (h1 : η≤1) :
    structuredReject (fun T : LinearChange n => T.toAddMonoidHom.comp P₀) I (2*η) ≤
      ((n:ℝ)+1)*n* ((2:ℝ)^k*(1/Fintype.card (NZ (Bits n)))+
       2*(2:ℝ)^k/((2:ℝ)^n*η^2)+2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)) := by
  apply structured_honest_bound hk _ _ (by positivity) _ I η he h1
  intro d hd z
  have nz : P₀ d≠0 := fun e => hd (hi (e.trans P₀.map_zero.symm))
  exact gl_atom ⟨P₀ d,nz⟩ z

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionCommonExperiment
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

/-- Restricting a uniformly random function to any distinct representatives
gives a uniformly random table on the representatives. -/
theorem avg_injection {X C Y : Type*} [Fintype X] [Fintype C] [Fintype Y]
    [DecidableEq X] [DecidableEq C] [Nonempty Y]
    (j : C→X) (hj : Function.Injective j) (F : (C→Y)→ℝ) :
    avg (fun g : X→Y => F (fun c => g (j c))) = avg F := by
  let e := Equiv.ofInjective j hj
  let B (g : Set.range j → Y) := F (fun c => g (e c))
  have a := avg_restriction (fun x => x∈Set.range j) B
  let changeDomain : (Set.range j→Y) ≃ (C→Y) := e.symm.arrowCongr (Equiv.refl Y)
  apply a.trans
  convert avg_equiv changeDomain F using 2 <;> rfl

def fourTables {X : Type*} : (X→Label) ≃ (X→Bool) × (X→SignTriple) × (X→SignTriple) × (X→Bool) :=
  { toFun := fun f => (fun x => (f x).1.1, fun x => (f x).2.1, fun x => (f x).2.2, fun x => (f x).1.2)
    invFun := fun p x => ((p.1 x,p.2.2.2 x),p.2.1 x,p.2.2.1 x)
    left_inv := by intro f; rfl
    right_inv := by intro p; rfl }

theorem avg_label_tables {X : Type*} [Fintype X] [DecidableEq X] (F : (X→Label)→ℝ) :
    avg F = avg (fun a : X→Bool => tripleAvg (fun ρ σ g =>
      F (fun x => ((a x,g x),ρ x,σ x)))) := by
  rw [← avg_equiv fourTables.symm F]
  simp_rw [avg_prod]; rfl

/-- Honest Bob uses exactly the same full value-oracle table as the classical
prover. His submitted histogram comes from the Fourier Born law fixed by that table. -/
def fullValueReject {n : ℕ} (I : Type*) [Fintype I] [DecidableEq I] (θ τ : ℝ) :=
  avg (fun h : Hidden n => avg (fun f : Bits n→Label =>
    let p := phaseLaw (fun x => polar (labelPhase θ (actual (cosetKey h) (valueMask h) f x)))
    ∑ s : I→Bits n, iid p s*ind (¬hits h (histogram s) θ τ)))

theorem same_honest_experiment {n : ℕ} [∀ h : Hidden n,Fintype (Cosets h)]
    (I : Type*) [Fintype I] [DecidableEq I] (θ τ : ℝ) :
    fullValueReject (n:=n) I θ τ =
    avg (fun a : Bits n→Bool => honestReject (n:=n) I (fun _ c => if a c.out then Real.pi/2 else 0) θ τ) := by
  let payoff (h : Hidden n) (l : Cosets h→Label) :=
    let p := phaseLaw (fun x => polar (labelPhase θ (labelLaw h l x)))
    ∑ s : I→Bits n, iid p s*ind (¬hits h (histogram s) θ τ)
  have one h : avg (fun f : Bits n→Label => payoff h (fun c => f c.out)) =
      avg (fun a : Bits n→Bool => tripleAvg (C:=Cosets h) (fun ρ σ g =>
        payoff h (fun c => ((a c.out,g c),ρ c,σ c)))) := by
    let j : Cosets h → Bits n := Quotient.out
    have ij : Function.Injective j := Quotient.out_injective
    have first : avg (fun f : Bits n→Label => payoff h (fun c => f c.out)) = avg (payoff h) := by
      convert avg_injection j ij (payoff h) using 2
    rw [first,avg_label_tables (payoff h)]
    symm
    let G (a : Cosets h→Bool) := tripleAvg (fun ρ σ g => payoff h (fun c => ((a c,g c),ρ c,σ c)))
    convert avg_injection j ij G using 2
  change avg (fun h : Hidden n => avg (fun f : Bits n→Label => payoff h (fun c => f c.out))) = _
  simp_rw [one]
  rw [avg_comm]
  apply avg_congr
  intro a; unfold honestReject
  apply avg_congr; intro h
  unfold tripleAvg
  apply avg_congr; intro ρ; apply avg_congr; intro σ; apply avg_congr; intro g
  unfold payoff
  simp_rw [value_phase]

/-- Complete measured-oracle bound, over the identical uniform choice of oracle
table in both experiments. -/
theorem same_value_honest_bound {n : ℕ} (hs : 2≤ n) [∀ h : Hidden n,Fintype (Cosets h)]
    (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I] (θ τ η : ℝ) (he : 0<η) (h1 : η≤1)
    (hτ : 2*η≤τ) (hθ : 2*η≤ Real.sin (2*θ)^4/8) :
    fullValueReject (n:=n) I θ τ ≤
      ((n:ℝ)+1)*n * (3/((2:ℝ)^n-1)+8/((2:ℝ)^n*η^2)) + 8/((2:ℝ)^n*η^2) +
      (((n:ℝ)+1)*n+2)*(2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)) := by
  rw [same_honest_experiment (n:=n) I θ τ]
  let B := ((n:ℝ)+1)*n * (3/((2:ℝ)^n-1)+8/((2:ℝ)^n*η^2)) + 8/((2:ℝ)^n*η^2) +
      (((n:ℝ)+1)*n+2)*(2*Real.exp (-(Fintype.card I:ℝ)*η^2/16))
  have per (a : Bits n→Bool) : honestReject (n:=n) I
      (fun _ c => if a c.out then Real.pi/2 else 0) θ τ ≤ B :=
    honest_two_gap_hoeffding hs I _ θ τ η he h1 hτ hθ
  exact (avg_mono per).trans_eq (avg_const _)
end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionWalk
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

def walk {X : Type*} [Fintype X] (f : X→Bool) := ∑ x,sign (f x)
def absWalk (m : ℕ) := avg (fun f : Fin m→Bool => |walk f|)

theorem walk_atom_zero {X : Type*} [Fintype X] [DecidableEq X] (f : X→Bool) :
    walk f=0 ↔ Fintype.card X=2*(supportEquiv f).card := by
  rw [walk,sign_sum,sub_eq_zero]
  exact_mod_cast Iff.rfl

theorem abs_step (m : ℕ) :
    absWalk (m+1)=absWalk m+avg (fun f : Fin m→Bool => ind (walk f=0)) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
  have step (f : Fin m→Bool) : avg (fun b : Bool => |sign b+walk f|) = |walk f|+ind (walk f=0) := by
    have integer : walk f = ((m:ℤ)-2*((supportEquiv f).card:ℤ) : ℤ) := by
      simp [walk,sign_sum]
    set z : ℤ := (m:ℤ)-2*((supportEquiv f).card:ℤ)
    unfold avg
    simp only [Fintype.sum_bool,sign, ↓reduceIte,Bool.false_eq_true,Fintype.card_bool,Nat.cast_ofNat]
    rw [integer]
    rcases lt_trichotomy z 0 with neg|zero|pos
    · have hz : (z:ℝ)≤ -1 := by exact_mod_cast (by omega : z≤ -1)
      rw [abs_of_nonpos (by linarith : (-1:ℝ)+z≤0),abs_of_nonpos (by linarith : (1:ℝ)+z≤0),abs_of_neg (by linarith : (z:ℝ)<0)]
      rw [ind,if_neg (by exact_mod_cast neg.ne)]; ring
    · simp [zero,ind]
    · have hz : 1≤(z:ℝ) := by exact_mod_cast (by omega : 1≤ z)
      rw [abs_of_nonneg (by linarith : 0≤(-1:ℝ)+z),abs_of_nonneg (by linarith : 0≤(1:ℝ)+z),abs_of_nonneg (by linarith : 0≤(z:ℝ))]
      rw [ind,if_neg (by exact_mod_cast pos.ne')]; ring
  unfold absWalk
  rw [←avg_equiv e (fun f => |walk f|),avg_prod,avg_comm]
  have row (f:Fin m→Bool) (b : Bool) : walk (e (b,f))=sign b+walk f := by
    simp [walk,e,Fin.sum_univ_succ,Fin.consEquiv]
  simp_rw [row,step,avg_add]

theorem even_atom (m : ℕ) : avg (fun f : Fin (2*m)→Bool => ind (walk f=0)) = center m := by
  have eq (f:Fin (2*m)→Bool) : (walk f=0) ↔ (supportEquiv f).card=m := by
    rw [walk_atom_zero,Fintype.card_fin]; omega
  simp_rw [eq]
  rw [support_mass,Fintype.card_fin]; unfold center
  rw [Nat.centralBinom_eq_two_mul_choose,pow_mul]; norm_num

theorem odd_atom (m : ℕ) : avg (fun f : Fin (2*m+1)→Bool => ind (walk f=0)) = 0 := by
  have eq (f:Fin (2*m+1)→Bool) : walk f≠0 := by
    rw [ne_eq,walk_atom_zero,Fintype.card_fin]; omega
  simp only [ind,eq,if_false,avg_const]

theorem expected_even_abs (m : ℕ) : absWalk (2*m) = 2*(m:ℝ)*center m := by
  induction m with
  | zero => norm_num [absWalk,walk,avg_const]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,abs_step,odd_atom,abs_step,even_atom,ih]
    push_cast
    nlinarith [center_step m]

theorem lower_center : ∀ m : ℕ, 1≤ m → 1 ≤ 4*(m:ℝ)*center m^2 := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro _
    by_cases e : m=0
    · subst m; norm_num [center,Nat.centralBinom_eq_two_mul_choose,Nat.choose]
    have ih := ih (by omega)
    have r := congrArg (fun v : ℝ => v^2) (center_step m)
    try dsimp only at r
    push_cast
    have pos : 0<(2*((m:ℝ)+1))^2 := by positivity
    apply le_of_mul_le_mul_right (a:=(2*((m:ℝ)+1))^2) _ pos
    calc
      _ ≤ (4*(m:ℝ)*center m^2)*(2*((m:ℝ)+1))^2 := mul_le_mul_of_nonneg_right ih pos.le
      _ ≤ (4*((m:ℝ)+1)*(2*m+1)^2)*center m^2 := by
        have HH : (4*(m:ℝ)*(2*(m+1))^2) ≤ 4*(m+1)*(2*m+1)^2 := by nlinarith [show 0≤(m:ℝ) by positivity]
        nlinarith only [mul_le_mul_of_nonneg_right HH (sq_nonneg (center m))]
      _ = _ := by nlinarith only [congrArg (fun x : ℝ => 4*((m:ℝ)+1)*x) r]

theorem walk_card {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (size : Fintype.card X=m) :
    avg (fun f : X→Bool => |walk f|) = absWalk m := by
  let e : X ≃ Fin m := (Fintype.equivFin X).trans (finCongr size)
  let E : (X→Bool) ≃ (Fin m→Bool) := e.arrowCongr (Equiv.refl Bool)
  have row (f:X→Bool) : walk (E f)=walk f := Equiv.sum_comp e.symm (fun x => sign (f x))
  have h := avg_equiv E (fun f => |walk f|)
  simpa only [row,absWalk] using h

theorem walk_abs_lower {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (size : Fintype.card X=2*m) :
    (m:ℝ) ≤ (avg (fun f : X→Bool => |walk f|))^2 := by
  let e : X ≃ Fin (2*m) := (Fintype.equivFin X).trans (finCongr size)
  let E : (X→Bool) ≃ (Fin (2*m)→Bool) := e.arrowCongr (Equiv.refl Bool)
  have row (f:X→Bool) : walk (E f)=walk f := Equiv.sum_comp e.symm (fun x => sign (f x))
  have h := avg_equiv E (fun f => |walk f|)
  simp_rw [row] at h
  change _=absWalk (2*m) at h
  rw [h,expected_even_abs]
  by_cases z : m=0
  · simp [z]
  · nlinarith only [mul_le_mul_of_nonneg_right (lower_center m (by omega)) (show 0≤(m:ℝ) by positivity)]
end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionPeak
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

abbrev rawCoeff {n} (f : Bits n → Bool) (a : Bits n) := amplitude (fun x => sign (f x)) a

theorem independent_halves {X : Type*} [Fintype X] [DecidableEq X] (p : X→Prop) [DecidablePred p]
    (F : (Subtype p→Bool)→ℝ) (G : ({x // ¬p x}→Bool)→ℝ) :
    avg (fun f : X→Bool => F (fun i => f i.val)*G (fun i => f i.val)) = avg F*avg G := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
  have eq := avg_equiv e (fun s => F s.1 * G s.2)
  rw [avg_prod] at eq
  simp_rw [avg_scale] at eq
  exact eq.trans (by unfold avg; rw [← Finset.sum_mul]; ring)

theorem coeff_variance {n} (a : Bits n) : avg (fun f : Bits n→Bool => rawCoeff f a^2) = (2:ℝ)^n := by
  let W := fun v => walsh v a
  have each (x y : Bits n) : avg (fun f : Bits n→Bool => sign (f x)*sign (f y)) =
      (if x=y then 1 else 0) := by
    by_cases h : x=y
    · subst y
      have row (f : Bits n→Bool) : sign (f x)*sign (f x)=1 := by cases e : f x <;> norm_num [sign,e]
      simp_rw [row]; simp [avg_const]
    · let t (f : Bits n→Bool) := sign (f x)*sign (f y)
      have neg (f : Bits n→Bool) : t (flipAt x f) = -t f := by
        simp only [t,flipAt,Equiv.coe_fn_mk,if_pos rfl,if_neg h]
        cases e : f x <;> cases k : f y <;> norm_num [sign,e,k]
      have eq := avg_perm (flipAt x) t
      simp_rw [neg] at eq
      have z : avg (fun f => -t f)= -avg t := by simp [avg,Finset.sum_neg_distrib,neg_div]
      rw [z] at eq
      rw [if_neg h]; change avg t=0; linarith
  have row (f : Bits n→Bool) : rawCoeff f a^2 =
      ∑ x, ∑ y, (W x*W y)*(sign (f x)*sign (f y)) := by
    unfold rawCoeff amplitude W; rw [pow_two]; simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
  have sq x : W x*W x=1 := by
    rcases dichotomy (W x) (walsh_abs ..) with e|e <;> norm_num [e]
  simp_rw [row,avg_sum,avg_scale,each]
  simp [mul_ite,sq,card_bits]

/-- Exact elementary formula for a pair of Walsh coefficients, valid before a
Gaussian limit. Their sum and difference are independent signed walks on two
complementary halves of the oracle input space. -/
theorem abs_pair_product {n m : ℕ} (a b : Bits n) (ne : a≠b) (size : 2^n=4*m) :
    avg (fun f : Bits n→Bool => |rawCoeff f a+rawCoeff f b| * |rawCoeff f a-rawCoeff f b|) =
      4*(absWalk (2*m))^2 := by
  let p := active a b 1
  let neg := active a b (-1)
  let W := fun x => walsh x a
  have comp x : neg x ↔ ¬p x := by
    dsimp [p,neg,active]
    rcases dichotomy (walsh x a) (walsh_abs ..) with A|A <;>
      rcases dichotomy (walsh x b) (walsh_abs ..) with B|B <;> norm_num [A,B]
  let e : Subtype neg ≃ {x // ¬p x} :=
    ⟨fun i => ⟨i.val,(comp _).mp i.2⟩,fun i => ⟨i.val,(comp _).mpr i.2⟩,fun _ => rfl,fun _ => rfl⟩
  let F (f : Bits n→Bool) := |walk (fun i : Subtype p => f i.val)| *
    |walk (fun i : {x // ¬p x} => f i.val)|
  have row (f : Bits n→Bool) : |rawCoeff f a+rawCoeff f b| * |rawCoeff f a-rawCoeff f b| = 4*F (signMask W f) := by
    have A := signed_pair_sum a b 1 (by norm_num) f
    have B := signed_pair_sum a b (-1) (by norm_num) f
    simp only [one_mul] at A
    simp only [neg_one_mul,←sub_eq_add_neg] at B
    have sel := Equiv.sum_comp e (fun i => sign (signMask W f i.val))
    change (∑ x : Subtype neg, sign (signMask W f x.val)) = _ at sel
    rw [show rawCoeff f a+rawCoeff f b=_ from A,show rawCoeff f a-rawCoeff f b=_ from B]
    unfold F walk
    rw [←sel,abs_mul,abs_mul]; norm_num; ring
  have yes : Fintype.card (Subtype p)=2*m := active_count a b ne 1 (by norm_num) size
  have no : Fintype.card {x // ¬p x}=2*m :=
    (Fintype.card_congr e).symm.trans (active_count a b ne (-1) (by norm_num) size)
  simp_rw [row,avg_scale,avg_perm]
  have factor := independent_halves p (fun g => |walk g|) (fun g => |walk g|)
  change avg F=_ at factor
  rw [factor,walk_card (2*m) yes,walk_card (2*m) no,pow_two]

/-- Any two distinct normalized Walsh coefficients already contribute expected
maximum squared value at least 3/2. This lower bound holds for each finite
N divisible by four, independently of the multivariate CLT. -/
theorem honest_pair_maximum {n m : ℕ} (a b : Bits n) (ne : a≠b) (size : 2^n=4*m) :
    3/2 ≤ avg (fun f : Bits n→Bool => max (coefficient f a^2) (coefficient f b^2)) := by
  let N : ℝ := 2^n
  have Npos : 0< N := by positivity
  have rat (z : Bits n) (f : Bits n→Bool) : coefficient f z^2 = rawCoeff f z^2/N := by
    unfold coefficient rawCoeff N; rw [div_pow,Real.sq_sqrt (by positivity)]
  have row (f : Bits n→Bool) : N*2*max (coefficient f a^2) (coefficient f b^2) =
      (rawCoeff f a^2 + rawCoeff f b^2) + |rawCoeff f a+rawCoeff f b| * |rawCoeff f a-rawCoeff f b| := by
    rw [rat,rat,max_div_div_right (le_of_lt Npos),←abs_mul]
    rw [show (rawCoeff f a+rawCoeff f b)*(rawCoeff f a-rawCoeff f b)=rawCoeff f a^2-rawCoeff f b^2 by ring]
    rcases le_total (rawCoeff f a^2) (rawCoeff f b^2) with le|le
    · rw [max_eq_right le,abs_of_nonpos (sub_nonpos.mpr le)]; field_simp <;> ring
    · rw [max_eq_left le,abs_of_nonneg (sub_nonneg.mpr le)]; field_simp <;> ring
  have t := congrArg avg (funext row)
  simp only [avg_scale,avg_add,coeff_variance,abs_pair_product a b ne size] at t
  have L := walk_abs_lower (X:=Fin (2*m)) m (by simp)
  change (m:ℝ) ≤ absWalk (2*m)^2 at L
  have s : N=4*m := by unfold N; exact_mod_cast size
  change N*2*_=(N+N)+_ at t
  apply le_of_mul_le_mul_left (a:=N*2) _ (by positivity)
  nlinarith only [t,L,s]
/-- α(f) is the honest marginal probability of the decoder-selected peaks,
one outcome per syndrome fiber. -/
def hiddenPeak {n : ℕ} {S J : Type*} [Fintype S] (join : S × J ≃ Bits n)
    (D : (Bits n→Bool)→S→J) (f : Bits n→Bool) :=
  ∑ s, phaseLaw (fun x => ((sign (f x):ℝ):ℂ)) (join (s,D f s))

theorem coefficient_mass {n} (f : Bits n→Bool) (z : Bits n) :
    phaseLaw (fun x => ((sign (f x):ℝ):ℂ)) z = coefficient f z^2 / (2:ℝ)^n := by
  unfold phaseLaw coefficient
  simp only [Complex.ofReal_re,Complex.ofReal_im,div_pow,Real.sq_sqrt (by positivity : 0≤(2:ℝ)^n)]
  rw [two_mul,pow_add]
  have zero : amplitude (fun _ : Bits n => (0:ℝ)) z=0 := by simp [amplitude]
  rw [zero]; ring

theorem honest_hidden_peak {n m : ℕ} (size : 2^n=4*m)
    {S J : Type*} [Fintype S] [Fintype J] [Nonempty S] [Nonempty J]
    (join : S × J ≃ Bits n) (D : (Bits n→Bool)→S→J) (j₀ j₁ : J) (ne : j₀≠j₁)
    (maximal : ∀ f s j,coefficient f (join (s,j))^2 ≤ coefficient f (join (s,D f s))^2) :
    3/(2*Fintype.card J) ≤ avg (hiddenPeak join D) := by
  let N : ℝ := 2^n
  have per (s:S) : 3/2 ≤ avg (fun f : Bits n→Bool => coefficient f (join (s,D f s))^2) := by
    have distinct : join (s,j₀)≠join (s,j₁) := fun e => ne (congrArg Prod.snd (join.injective e))
    exact (honest_pair_maximum _ _ distinct size).trans
      (avg_mono (fun f => max_le (maximal f s j₀) (maximal f s j₁)))
  have card : (Fintype.card S:ℝ)*Fintype.card J=N := by
    have c := Fintype.card_congr join
    rw [Fintype.card_prod,card_bits] at c; unfold N; exact_mod_cast c
  have flatten (f:Bits n→Bool) : hiddenPeak join D f =
      (1/N)*∑ s,coefficient f (join (s,D f s))^2 := by
    unfold hiddenPeak; simp_rw [coefficient_mass,←Finset.sum_div]; dsimp [N]; ring
  rw [show (hiddenPeak join D) = _ from funext flatten,avg_scale,avg_sum]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => per s)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  have pos : 0< N := by positivity
  have jpos : (0:ℝ)< Fintype.card J := by positivity
  calc
    _ = (1/N)*(Fintype.card S*(3/2)) := by rw [←card]; field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sum (by positivity)

theorem honest_peak_constant_chance {n m : ℕ} (size : 2^n=4*m)
    {S J : Type*} [Fintype S] [Fintype J] [Nonempty S] [Nonempty J]
    (join : S × J ≃ Bits n) (D : (Bits n→Bool)→S→J) (j₀ j₁ : J) (ne : j₀≠j₁)
    (maximal : ∀ f s j,coefficient f (join (s,j))^2 ≤ coefficient f (join (s,D f s))^2) :
    1/(12*Fintype.card J) ≤ avg (fun f => ind (17/(12*Fintype.card J) ≤ hiddenPeak join D f)) := by
  let r : ℝ := Fintype.card J
  have pos : 0< r := by dsimp [r]; positivity
  have upper (f : Bits n→Bool) : hiddenPeak join D f ≤ 1 := by
    let p := phaseLaw (fun x => ((sign (f x):ℝ):ℂ))
    have unit (v : Bits n) : Complex.normSq ((sign (f v):ℝ):ℂ)=1 := by
      cases e : f v <;> norm_num [sign,e]
    have total := phaseLaw_total _ unit
    have all := Equiv.sum_comp join p
    rw [Fintype.sum_prod_type] at all
    apply le_trans (b:=∑ s : S,∑ j : J,p (join (s,j))) ?_ (all.trans total).le
    exact Finset.sum_le_sum (fun s _ => Finset.single_le_sum (f:=fun j => p (join (s,j)))
      (fun _ _ => phaseLaw_nonneg _ _) (Finset.mem_univ (D f s)))
  have point f : hiddenPeak join D f ≤ 17/(12*r)+ind (17/(12*r)≤ hiddenPeak join D f) := by
    by_cases e : 17/(12*r)≤ hiddenPeak join D f
    · rw [ind,if_pos e]; linarith [upper f,show 0≤17/(12*r) by positivity]
    · rw [ind,if_neg e,add_zero]; exact (lt_of_not_ge e).le
  have maj := avg_mono point
  rw [avg_add,avg_const] at maj
  have lower := honest_hidden_peak size join D j₀ j₁ ne maximal
  change 3/(2*r) ≤ _ at lower
  have diff : 3/(2*r) - 17/(12*r) = 1/(12*r) := by ring
  change 1/(12*r) ≤ _
  linarith

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionAffine
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! An affine symmetry of the uniformly random Boolean phase table moves the
logical labels independently in two distinct syndrome fibers. -/
namespace PeakedCircuits.OracleReduction
open scoped BigOperators Classical
noncomputable section

private theorem symWalsh {n} (v x : Bits n) : walsh v x = walsh x v := by
  unfold walsh; simp only [mul_comm]
private theorem basisWalsh {n} (v : Bits n) (i : Fin n) : walsh v (unitBit i)=sbit (v i) := by
  unfold walsh; rw [Finset.prod_eq_single i]
  · simp [unitBit]
  · intro j _ hj; simp [unitBit,hj,sbit]
  · simp

private def dualAction {n} (A : Bits n ≃+ Bits n) (v : Bits n) : Bits n :=
  fun i => if walsh v (A (unitBit i))=1 then 0 else 1

private theorem dual_pair {n} (A : Bits n ≃+ Bits n) (v x : Bits n) :
    walsh (dualAction A v) x = walsh v (A x) := by
  have total (s : Finset (Fin n)) : walsh v (A (∑ i ∈ s,x i • unitBit i)) =
      ∏ i ∈ s, walsh v (A (x i • unitBit i)) := by
    induction s using Finset.induction with
    | empty => simp [walsh,sbit]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,map_add,symWalsh v _,walsh_shift,symWalsh _ v,symWalsh _ v,ih,Finset.prod_insert hi]
  rw [←unit_expansion x] at total ⊢
  simp only [unit_expansion] at total ⊢
  rw [←unit_expansion x,show (∑ i, x i • unitBit i)=x from unit_expansion x]
  have H := total Finset.univ
  rw [unit_expansion] at H
  rw [H]
  unfold walsh; apply Finset.prod_congr rfl
  intro i _
  change sbit (dualAction A v i*x i)=walsh v (A (x i • unitBit i))
  generalize ex : x i=b
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl
  · simp [sbit,walsh]
  · simp only [mul_one,one_smul]
    rcases dichotomy _ (walsh_abs v (A (unitBit i))) with h|h <;> norm_num [dualAction,sbit,h]

private theorem dual_inj {n} (A : Bits n ≃+ Bits n) : Function.Injective (dualAction A) := by
  intro x y h; funext i
  have k := congrArg (fun z => walsh z (A.symm (unitBit i))) h
  simp only [dual_pair,AddEquiv.apply_symm_apply,basisWalsh] at k
  revert k; generalize x i=b; generalize y i=c
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;> rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> norm_num [sbit]

/-- An invertible affine relabeling of Fourier frequencies is implemented by
a permutation of the Boolean oracle tables. -/
theorem permute_spectrum {n} (A : Bits n ≃+ Bits n) (b : Bits n) :
    ∃ P : Equiv.Perm (Bits n→Bool), ∀ f x, rawCoeff (P f) x=rawCoeff f (A x+b) := by
  let e := Equiv.ofBijective (dualAction A) (Finite.injective_iff_bijective.mp (dual_inj A))
  let p := (signMask (fun v => walsh v b)).trans (e.arrowCongr (Equiv.refl Bool))
  refine ⟨p,?_⟩
  intro f x
  rw [rawCoeff,amplitude,←e.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  change sign ((e.arrowCongr (Equiv.refl Bool)) (signMask (fun z => walsh z b) f) (e v))*walsh (dualAction A v) x=_
  rw [dual_pair]
  simp only [Equiv.arrowCongr_apply,Equiv.symm_apply_apply,Equiv.refl_apply,Function.comp_apply]
  rw [signMask_apply (fun z => walsh z b) (fun z => walsh_abs z b) f v,symWalsh v (A x+b),walsh_shift,symWalsh (A x) v,symWalsh b v]
  ring

private def shear {m k} (i : Fin m) (d : Bits k) : Bits m × Bits k ≃+ Bits m × Bits k where
  toFun x := (x.1,x.2+x.1 i • d)
  invFun x := (x.1,x.2+x.1 i • d)
  left_inv x := by
    refine Prod.ext ?_ ?_
    · rfl
    change x.2 + x.1 i • d + x.1 i • d = _
    rw [add_assoc,bits_two,add_zero]
  right_inv x := by
    refine Prod.ext ?_ ?_
    · rfl
    change x.2 + x.1 i • d + x.1 i • d = _
    rw [add_assoc,bits_two,add_zero]
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · rfl
    change x.2+y.2+(x.1 i+y.1 i) • d=(x.2+x.1 i • d)+(y.2+y.1 i • d)
    rw [add_smul]; abel

theorem two_fiber_shifts {m k n} (join : Bits m × Bits k ≃+ Bits n) (s t : Bits m) (hne : s≠t)
    (a b : Bits k) : ∃ P : Equiv.Perm (Bits n→Bool), ∀ f l,
    rawCoeff (P f) (join (s,l))=rawCoeff f (join (s,l+a)) ∧
    rawCoeff (P f) (join (t,l))=rawCoeff f (join (t,l+b)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let d := a+b
  let A := (join.symm.trans (shear i d)).trans join
  let c := a+s i • d
  obtain ⟨P,hP⟩ := permute_spectrum A (join (0,c))
  refine ⟨P,fun f l => ⟨?_,?_⟩⟩ <;> rw [hP] <;> apply congrArg (rawCoeff f)
  · change join ((shear i d) (join.symm (join (s,l))))+join (0,c)=_
    rw [join.symm_apply_apply,←map_add]
    apply congrArg join
    apply Prod.ext (by simp [shear])
    change (l+s i • d)+(a+s i • d)=_
    rw [show (l+s i • d)+(a+s i • d)=(l+a)+(s i • d+s i • d) by abel,bits_two,add_zero]
  · change join ((shear i d) (join.symm (join (t,l))))+join (0,c)=_
    rw [join.symm_apply_apply,←map_add]
    apply congrArg join
    apply Prod.ext (by simp [shear])
    change (l+t i • d)+(a+s i • d)=l+b
    generalize H : t i=u at hi ⊢
    generalize G : s i=v at hi ⊢
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) u with rfl | rfl <;> rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) v with rfl | rfl <;> simp_all [d,add_comm,add_left_comm,add_assoc,bits_two] <;> rw [←add_assoc,bits_two,zero_add]

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionPairLaw
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! The fresh Boolean oracle gives an almost uniform pair of decoded labels.
The bound is stable under changing up to q oracle answers. It follows from
an exact two-fiber symmetry and the finite binomial near-tie estimate. -/
namespace PeakedCircuits.OracleReduction
open scoped BigOperators Classical
noncomputable section
open Classical
attribute [local instance] propDecidable

private def crowd {m k n} (join : Bits m × Bits k ≃+ Bits n) (s : Bits m) (q : ℕ)
    (f : Bits n → Bool) : Prop := ∃ i j, i≠j ∧
      abs (|rawCoeff f (join (s,i))| - |rawCoeff f (join (s,j))|) ≤ 4*q

private theorem crowd_mass {m k n M : ℕ} (join : Bits m × Bits k ≃+ Bits n)
    (s : Bits m) (q : ℕ) (size : 2^n=4*M) :
    avg (fun f => ind (crowd join s q f)) ≤ ((2:ℝ)^k)^2 * (2*((2*(q:ℝ)+1)/Real.sqrt ((M:ℝ)+1))) := by
  let E := fun (p : Bits k × Bits k) (f : Bits n→Bool) => p.1≠p.2 ∧
    abs (|rawCoeff f (join (s,p.1))| - |rawCoeff f (join (s,p.2))|) ≤ 4*q
  have H := avg_union (crowd join s q) E (by
    intro f h; obtain ⟨i,j,h⟩ := h; exact ⟨(i,j),h⟩)
  apply H.trans
  calc
    _ ≤ ∑ _p : Bits k × Bits k, (2*((2*(q:ℝ)+1)/Real.sqrt ((M:ℝ)+1))) := by
      apply Finset.sum_le_sum; intro p _
      by_cases h : p.1=p.2
      · simp [E,h,ind,avg_const]; positivity
      · have he : join (s,p.1)≠join (s,p.2) := fun e => h (congrArg Prod.snd (join.injective e))
        simpa [E,h,rawCoeff] using walsh_near_tie _ _ he size q
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,card_bits,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_two]

private theorem chosen_shift {m k n} (join : Bits m × Bits k ≃+ Bits n)
    (D : (Bits n→Bool)→ Bits m→Bits k)
    (maximal : ∀ f s j, |rawCoeff f (join (s,j))|≤|rawCoeff f (join (s,D f s))|)
    (s : Bits m) (a : Bits k) (f g : Bits n→Bool) (q : ℕ)
    (delta : ∀ j, |rawCoeff f (join (s,j)) - rawCoeff g (join (s,j+a))|≤2*q)
    (h : ¬crowd join s q f) : D g s + a = D f s := by
  by_contra neq
  let j := D g s+a
  have hj : j+a = D g s := by dsimp [j]; rw [add_assoc,bits_two,add_zero]
  have H := decoder_switch (fun l => rawCoeff f (join (s,l))) (fun l => rawCoeff g (join (s,l+a)))
    (D f s) j (2*q) delta (maximal _ _) (by intro i; simpa only [hj] using maximal g s (i+a))
  apply h ⟨D f s,j,Ne.symm neq,?_⟩
  rw [abs_of_nonneg H.1]; linarith [H.2]

/-- The pair prediction law, including changes made to the fresh table.
There is no Gaussian comparison assumption. -/
theorem patched_decoder_pair {m k n M : ℕ} (join : Bits m × Bits k ≃+ Bits n)
    (D : (Bits n→Bool)→Bits m→Bits k)
    (maximal : ∀ f s j, |rawCoeff f (join (s,j))|≤|rawCoeff f (join (s,D f s))|)
    (s t : Bits m) (hne : s≠t) (a b : Bits k) (q : ℕ) (size : 2^n=4*M)
    (R : (Bits n→Bool)→(Bits n→Bool))
    (change : ∀ f z, |rawCoeff f z-rawCoeff (R f) z|≤2*q) :
    |avg (fun f => ind (D (R f) s=a ∧ D (R f) t=b)) - 1/((2:ℝ)^k)^2| ≤
       4*((2:ℝ)^k)^2*(2*q+1)/Real.sqrt ((M:ℝ)+1) := by
  let E := fun f => ind (D (R f) s=a ∧ D (R f) t=b)
  let base := fun (u : Bits k × Bits k) f => ind (D f s=a+u.1 ∧ D f t=b+u.2)
  let bad := fun f => ind (crowd join s q f)+ind (crowd join t q f)
  have trans (u : Bits k × Bits k) : |avg E-avg (base u)| ≤ avg bad := by
    obtain ⟨P,hP⟩ := two_fiber_shifts join s t hne u.1 u.2
    have point (f : Bits n→Bool) : |E (P f)-base u f|≤ bad f := by
      by_cases hs : crowd join s q f
      · dsimp [E,base,bad,ind]; simp only [if_pos hs]; split_ifs <;> norm_num
      by_cases ht : crowd join t q f
      · dsimp [E,base,bad,ind]; simp only [if_pos ht,if_neg hs]; split_ifs <;> norm_num
      have H (z v : Bits k) : z+v+v=z := by rw [add_assoc,bits_two,add_zero]
      have mk (w : Bits m) (v : Bits k) (hP : ∀ j,rawCoeff (P f) (join (w,j))=rawCoeff f (join (w,j+v)))
          (ok : ¬crowd join w q f) : D (R (P f)) w+v=D f w :=
        chosen_shift join D maximal w v f (R (P f)) q (fun j => by
          have K := change (P f) (join (w,j+v)); rwa [hP,H] at K) ok
      have eqs := mk s u.1 (fun j => (hP f j).1) hs
      have eqt := mk t u.2 (fun j => (hP f j).2) ht
      have iff : (D (R (P f)) s=a ∧ D (R (P f)) t=b) ↔ (D f s=a+u.1 ∧ D f t=b+u.2) := by rw [←eqs,←eqt]; simp
      simp only [E,base,bad,propext iff,sub_self,abs_zero,ind,if_neg hs,if_neg ht,add_zero,le_refl]
      by_cases yes : D f s=a+u.1 ∧ D f t=b+u.2 <;> simp [yes]
    have hu := avg_mono (fun f => (le_abs_self _).trans (point f))
    have hd := avg_mono (fun f => (neg_le_abs _).trans (point f))
    rw [avg_sub,avg_perm] at hu
    have hn : avg (fun f => -(E (P f)-base u f))=avg (base u)-avg E := by
      simp_rw [neg_sub]; rw [avg_sub,avg_perm]
    rw [hn] at hd
    exact abs_le.mpr ⟨by linarith,hu⟩
  have one (f : Bits n→Bool) : avg (fun u => base u f) = 1/((2:ℝ)^k)^2 := by
    have iff (u : Bits k × Bits k) : (D f s=a+u.1 ∧ D f t=b+u.2) ↔ u=(a+D f s,b+D f t) := by
      have bit (x z v:Bits k) : x=z+v ↔ v=z+x := by
        constructor <;> intro hh <;> rw [hh,←add_assoc,bits_two,zero_add]
      rcases u with ⟨u,v⟩; rw [Prod.mk.injEq]; exact and_congr (bit _ _ _) (bit _ _ _)
    unfold avg; simp [base,ind,iff,card_bits,Fintype.card_prod,pow_two]
  have mids : avg (fun u => avg (base u)) = 1/((2:ℝ)^k)^2 := by
    rw [avg_comm]; simp_rw [one]; rw [avg_const]
  have upper := avg_mono (fun u => (abs_le.mp (trans u)).2)
  have lower := avg_mono (fun u => (abs_le.mp (trans u)).1)
  simp only [avg_sub,avg_const,mids] at upper lower
  have err : avg bad ≤ 4*((2:ℝ)^k)^2*(2*q+1)/Real.sqrt ((M:ℝ)+1) := by
    unfold bad; rw [avg_add]
    exact (add_le_add (crowd_mass join s q size) (crowd_mass join t q size)).trans_eq (by ring)
  exact (abs_le.mpr ⟨lower,upper⟩).trans err

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionTranscript
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Conditional resampling of the unseen cells of a uniform Boolean oracle,
including adaptive, repeated queries and randomized classical strategies. -/
namespace PeakedCircuits.OracleReduction
open scoped BigOperators Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ}

def queriedSites (t : Tree X Bool q) (y : Fin q → Bool) : Finset X :=
  Finset.univ.image (t.sites y)

omit [Fintype X] in
theorem queriedSites_card_le (t : Tree X Bool q) (y : Fin q → Bool) :
    (queriedSites t y).card ≤ q :=
  (Finset.card_image_le).trans_eq (by simp)

def patchTable (S : Finset X) (fixed fresh : X → Bool) (x : X) : Bool :=
  if x ∈ S then fixed x else fresh x

omit [Fintype X] in
theorem run_patch (t : Tree X Bool q) (f g : X → Bool) :
    t.run (patchTable (queriedSites t (t.run f)) f g) = t.run f := by
  apply (Tree.run_eq_iff _ _ _).mpr
  intro i
  have hm : t.sites (t.run f) i ∈ queriedSites t (t.run f) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simpa only [patchTable,if_pos hm] using ((Tree.run_eq_iff t f (t.run f)).mp rfl i)

/-- Swap the unqueried cells of two tables. Running the tree on the first
table chooses the cells to preserve and produces the same transcript after
the swap. Therefore this operation is its own inverse. -/
private def swapUnseen (t : Tree X Bool q) :
    Equiv.Perm ((X → Bool) × (X → Bool)) := by
  let swap := fun p : (X → Bool) × (X → Bool) =>
    let S := queriedSites t (t.run p.1)
    (patchTable S p.1 p.2, patchTable S p.2 p.1)
  have inv : Function.Involutive swap := by
    intro p
    rcases p with ⟨f,g⟩
    dsimp [swap]
    rw [run_patch]
    apply Prod.ext <;> funext x <;>
      by_cases hs : x ∈ queriedSites t (t.run f) <;> simp [patchTable,hs]
  exact { toFun := swap, invFun := swap, left_inv := inv, right_inv := inv }

/-- The actual joint law of the transcript and full oracle table can be
generated by sampling a transcript and independently refreshing every cell
outside its query set. -/
theorem adaptive_patched_identity (t : Tree X Bool q)
    (score : (Fin q → Bool) → (X → Bool) → ℝ) :
    avg (fun f => score (t.run f) f) =
      avg (fun f => avg (fun g => score (t.run f) (patchTable (queriedSites t (t.run f)) f g))) := by
  let orig := fun p : (X→Bool) × (X→Bool) => score (t.run p.1) p.1
  have hp := (avg_perm (swapUnseen t) orig).symm
  rw [avg_prod,avg_prod] at hp
  simpa only [orig,swapUnseen,Equiv.coe_fn_mk,run_patch,avg_const] using hp

/-- At a specified consistent leaf, the unnormalized joint expectation
factors into its leaf probability and the patched-table expectation. -/
theorem consistent_leaf_patch (t : Tree X Bool q) (y : Fin q → Bool)
    (fixed : X → Bool) (hy : t.run fixed = y) (V : (X → Bool) → ℝ) :
    avg (fun f => ind (t.run f = y) * V f) =
      avg (fun f => ind (t.run f = y)) *
      avg (fun g => V (patchTable (queriedSites t y) fixed g)) := by
  let M := avg (fun g => V (patchTable (queriedSites t y) fixed g))
  have law := adaptive_patched_identity t (fun z f => ind (z=y) * V f)
  apply law.trans
  have row (f : X → Bool) :
      avg (fun g => ind (t.run f=y) * V (patchTable (queriedSites t (t.run f)) f g)) =
      M * ind (t.run f=y) := by
    by_cases h : t.run f=y
    · have eq (g : X → Bool) : patchTable (queriedSites t y) f g =
          patchTable (queriedSites t y) fixed g := by
        funext x
        by_cases hx : x ∈ queriedSites t y
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
          simpa only [patchTable,if_pos hx] using
            (((t.run_eq_iff f y).mp h i).trans (((t.run_eq_iff fixed y).mp hy i).symm))
        · simp [patchTable,hx]
      simp [h,ind,eq,M]
    · simp [ind,h,avg_const]
  simp_rw [row]
  rw [avg_scale,mul_comm]

/-- Promote any uniform bound on the fresh-table score at each realized leaf
to a bound against the fully adaptive classical decision tree. -/
theorem adaptive_patched_bound (t : Tree X Bool q)
    (score : (Fin q → Bool) → (X → Bool) → ℝ) (δ : ℝ)
    (h : ∀ f, avg (fun g => score (t.run f) (patchTable (queriedSites t (t.run f)) f g)) ≤ δ) :
    avg (fun f => score (t.run f) f) ≤ δ := by
  rw [adaptive_patched_identity]
  exact (avg_mono h).trans_eq (avg_const δ)

/-- Arbitrary independent random coins select a tree, a leaf-dependent batch
and score. Each coin value can use the same uniform bound. -/
theorem randomized_patched_bound {R : Type*} [Fintype R] (w : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (total : ∑ r, w r = 1) (t : R → Tree X Bool q)
    (score : R → (Fin q → Bool) → (X → Bool) → ℝ) (δ : ℝ)
    (h : ∀ r f, avg (fun g => score r ((t r).run f)
       (patchTable (queriedSites (t r) ((t r).run f)) f g)) ≤ δ) :
    (∑ r, w r * avg (fun f => score r ((t r).run f) f)) ≤ δ := by
  calc
    _ ≤ ∑ r, w r * δ := Finset.sum_le_sum (fun r _ =>
      mul_le_mul_of_nonneg_left (adaptive_patched_bound (t r) (score r) δ (h r)) (hw r))
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionUnstructured
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Classical soundness for the original unstructured Boolean phase oracle.
The empirical batch may repeat outputs and can depend on an adaptive transcript. -/
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

def unstructuredAccept {m k n : ℕ} (join : Bits m × Bits k ≃+ Bits n)
    (D : (Bits n→Bool)→Bits m→Bits k) (w : Bits n→ℝ) (τ : ℝ) (f : Bits n→Bool) : Prop :=
  Spread w τ ∧ 4/(3*(2:ℝ)^k) ≤ batchHit w (fun g x => D g (join.symm x).1=(join.symm x).2) f

def classicalPeakBound (n k : ℕ) (τ e : ℝ) :=
  9*((2:ℝ)^k)^2*((2:ℝ)^k*((1+n*τ^2)/(n+1))+3*e)

private theorem marginal_from_pair {Ω A S : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype A] [Nonempty A] (F : Ω→S→A) (s t : S) (a : A) (e : ℝ)
    (hp : ∀ b : A, |avg (fun f => ind (F f s=a ∧ F f t=b)) - 1/(Fintype.card A:ℝ)^2| ≤ e) :
    1/(Fintype.card A:ℝ) - (Fintype.card A:ℝ)*e ≤ avg (fun f => ind (F f s=a)) := by
  classical
  have h0 : (Fintype.card A:ℝ)≠0 := by positivity
  have sum (f : Ω) : (∑ b : A,ind (F f s=a ∧ F f t=b)) = ind (F f s=a) := by
    by_cases h : F f s=a <;> simp [ind,h]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun b (_ : b∈Finset.univ) =>
    show 1/(Fintype.card A:ℝ)^2-e ≤ avg (fun f => ind (F f s=a ∧ F f t=b)) by linarith [(abs_le.mp (hp b)).1])
  rw [←avg_sum] at total
  simp_rw [sum] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  calc
    _ = (Fintype.card A:ℝ)*(1/(Fintype.card A:ℝ)^2-e) := by field_simp <;> ring
    _ ≤ _ := total

private theorem label_fiber {m k n : ℕ} (join : Bits m × Bits k ≃+ Bits n) (x : Bits n) :
    (Finset.univ.filter fun y => (join.symm x).1=(join.symm y).1).card ≤ 2^k := by
  classical
  let row := fun v : Bits k => join ((join.symm x).1,v)
  have hsub : Finset.univ.filter (fun y => (join.symm x).1=(join.symm y).1) ⊆ Finset.univ.image row := by
    intro y hy
    exact Finset.mem_image.mpr ⟨(join.symm y).2,Finset.mem_univ _,
      by simp [row,(Finset.mem_filter.mp hy).2]⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp [card_bits])

theorem classical_batch_from_pair {m k n : ℕ} (hm : 0< m) (join : Bits m × Bits k ≃+ Bits n)
    (D : (Bits n→Bool)→Bits m→Bits k) (R : (Bits n→Bool)→(Bits n→Bool))
    (w : Bits n→ℝ) (hw : ∀ x,0≤ w x) (hwt : ∑x,w x=1)
    (τ e : ℝ) (he : 0≤ e)
    (hp : ∀ s t : Bits m,s≠t → ∀ a b : Bits k,
      |avg (fun f => ind (D (R f) s=a ∧ D (R f) t=b)) - 1/((2:ℝ)^k)^2| ≤ e) :
    avg (fun f => ind (unstructuredAccept join D w τ (R f))) ≤ classicalPeakBound n k τ e := by
  let r : ℝ := 2^k
  have hr : 0< r := by dsimp [r];positivity
  have hN : (0:ℝ) < (n:ℝ)+1 := by positivity
  have B0 : 0≤ classicalPeakBound n k τ e := by unfold classicalPeakBound;positivity
  by_cases hs : Spread w τ
  · letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    let S := fun x : Bits n => (join.symm x).1
    let E := fun (h : Bits n→Bool) (x : Bits n) => D (R h) (S x)=(join.symm x).2
    have marg (x : Bits n) : 1/r - r*e ≤ avg (fun h => ind (E h x)) := by
      obtain ⟨t,ht⟩ := exists_ne (S x)
      have h := marginal_from_pair (fun h s => D (R h) s) (S x) t ((join.symm x).2) e (fun b =>
        by simpa [card_bits] using hp (S x) t ht.symm ((join.symm x).2) b)
      simpa [E,r,card_bits] using h
    have hT := maximum_decoder_tail w hw hwt E S (1/r) (r*e) e (1/(3*r))
      (by positivity) he (by positivity) marg (fun x y h => by
        have q := (abs_le.mp (hp (S x) (S y) h (join.symm x).2 (join.symm y).2)).2
        have heq : (1/r)^2=1/r^2 := by ring
        rw [heq];dsimp only [E];linarith)
    have hf := fiber_collision w S (2^k) (label_fiber join)
    have hm' := spread_bound w τ hw hwt hs
    have ht' : 1/r+1/(3*r)=4/(3*r) := by field_simp <;> ring
    rw [ht'] at hT
    have hg : avg (fun f => ind (unstructuredAccept join D w τ (R f))) =
      avg (fun f => ind (4/(3*r) ≤ batchHit w E f)) := by simp [unstructuredAccept,hs,E,S,r,batchHit]
    rw [hg]
    apply hT.trans
    unfold classicalPeakBound
    change _ ≤ 9*r^2*(r*((1+n*τ^2)/(n+1))+3*e)
    have hcol := hf.trans (mul_le_mul_of_nonneg_left hm' (by positivity))
    push_cast at hcol
    change _ ≤ r*((1+n*τ^2)/(n+1)) at hcol
    calc
      _ = (9*r^2)*((∑ x,∑ y,(w x*w y)*ind (S x=S y))+3*e) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · simpa [unstructuredAccept,hs,ind,avg_const] using B0


def patchError (k M q : ℕ) : ℝ :=
  4*((2:ℝ)^k)^2*(2*q+1)/Real.sqrt ((M:ℝ)+1)

theorem raw_patch_bound {n q : ℕ} (S : Finset (Bits n)) (hs : S.card≤ q)
    (fixed fresh : Bits n→Bool) (z : Bits n) :
    |rawCoeff fresh z-rawCoeff (patchTable S fixed fresh) z| ≤ 2*q := by
  have hs1 (f : Bits n→Bool) (x : Bits n) : |sign (f x)|≤1 := by cases h : f x <;> norm_num [sign]
  have h := query_perturbation (fun x => sign (fresh x))
    (fun x => sign (patchTable S fixed fresh x)) S (fun x hx => by simp [patchTable,hx])
    (hs1 fresh) (hs1 _) z
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^n),
    div_le_div_iff_of_pos_right (by positivity : 0<(2:ℝ)^n)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by norm_num))

/-- The full classical fixed-batch estimate conditioned on a realized transcript.
The maximizer may use any deterministic tie rule. -/
theorem patched_batch_soundness {m k n M q : ℕ} (hm : 0< m) (join : Bits m × Bits k ≃+ Bits n)
    (D : (Bits n→Bool)→Bits m→Bits k)
    (maximal : ∀ f s j, |rawCoeff f (join (s,j))|≤|rawCoeff f (join (s,D f s))|)
    (size : 2^n=4*M) (S : Finset (Bits n)) (hs : S.card≤ q) (fixed : Bits n→Bool)
    (w : Bits n→ℝ) (hw : ∀ x,0≤ w x) (hwt : ∑x,w x=1) (τ : ℝ) :
    avg (fun f => ind (unstructuredAccept join D w τ (patchTable S fixed f))) ≤
      classicalPeakBound n k τ (patchError k M q) := by
  apply classical_batch_from_pair hm _ _ _ _ hw hwt _ _ (by unfold patchError;positivity)
  intro s t hst a b
  exact patched_decoder_pair join D maximal s t hst a b q size (patchTable S fixed)
    (raw_patch_bound S hs fixed)

/-- Joint MeanTest and peak soundness for every adaptive classical decision tree
with arbitrary independent coins and arbitrary normalized leaf batch weights. -/
theorem unstructured_oracle_soundness {m k n M q : ℕ} (hm : 0< m) (join : Bits m × Bits k ≃+ Bits n)
    (D : (Bits n→Bool)→Bits m→Bits k)
    (maximal : ∀ f s j, |rawCoeff f (join (s,j))|≤|rawCoeff f (join (s,D f s))|)
    (size : 2^n=4*M) {C : Type*} [Fintype C] (coins : C→ℝ) (hc : ∀c,0≤ coins c)
    (hc1 : ∑c,coins c=1) (t : C→Tree (Bits n) Bool q) (w : C→(Fin q→Bool)→Bits n→ℝ)
    (hw : ∀c y x,0≤ w c y x) (ht : ∀c y,∑x,w c y x=1) (τ : ℝ) :
    (∑ c,coins c*avg (fun f => ind (unstructuredAccept join D (w c ((t c).run f)) τ f))) ≤
      classicalPeakBound n k τ (patchError k M q) := by
  apply randomized_patched_bound coins hc hc1 t (fun c y f => ind (unstructuredAccept join D (w c y) τ f))
  intro c f
  exact patched_batch_soundness hm join D maximal size _ (queriedSites_card_le _ _) _
    _ (hw c _) (ht c _) _

theorem oracle_bound_scale (n k M q : ℕ) (size : 2^n=4*M) (τ : ℝ) :
    classicalPeakBound n k τ (patchError k M q) ≤
      9*((2:ℝ)^k)^3*((1+n*τ^2)/(n+1))+
      432*((2:ℝ)^k)^4*(q+1)/Real.sqrt ((2:ℝ)^n) := by
  let r : ℝ := 2^k
  have hr : 0< r := by dsimp [r];positivity
  have hN : (2:ℝ)^n = 4*M := by exact_mod_cast size
  have hpos : 0< Real.sqrt ((2:ℝ)^n) := by positivity
  have hpos' : 0< Real.sqrt ((M:ℝ)+1) := by positivity
  have hcmp : Real.sqrt ((2:ℝ)^n) ≤ 2*Real.sqrt ((M:ℝ)+1) := by
    nlinarith [Real.sq_sqrt (show 0≤(2:ℝ)^n by positivity),Real.sq_sqrt (show 0≤(M:ℝ)+1 by positivity)]
  have he : patchError k M q ≤ 16*r^2*(q+1)/Real.sqrt ((2:ℝ)^n) := by
    unfold patchError
    apply (div_le_div_iff₀ hpos' hpos).mpr
    change (4*r^2*(2*q+1))*_≤_
    have h1 := mul_le_mul_of_nonneg_left hcmp (by positivity : 0≤4*r^2*(2*q+1))
    nlinarith only [h1,mul_nonneg (sq_nonneg r) hpos'.le]
  unfold classicalPeakBound
  change 9*r^2*(r*_+3*patchError k M q) ≤ 9*r^3*_+432*r^4*(q+1)/_
  calc
    _ ≤ 9*r^2*(r*((1+n*τ^2)/(n+1))+3*(16*r^2*(q+1)/Real.sqrt ((2:ℝ)^n))) := by gcongr
    _ = _ := by ring

/-- A finite-n form of the query lower bound: when the spread part takes at
most half of a target constant success probability, q+1 is Omega_k(sqrt(2^n)). -/
theorem oracle_constant_success_queries {n k M q : ℕ} (size : 2^n=4*M)
    (τ success P : ℝ) (sound : P≤ classicalPeakBound n k τ (patchError k M q))
    (hs : success≤ P) (small : 9*((2:ℝ)^k)^3*((1+n*τ^2)/(n+1))≤ success/2) :
    success*Real.sqrt ((2:ℝ)^n)/(864*((2:ℝ)^k)^4) ≤ q+1 := by
  have hn : 0< Real.sqrt ((2:ℝ)^n) := by positivity
  have a := (hs.trans sound).trans (oracle_bound_scale n k M q size τ)
  have b : success/2 ≤ 432*((2:ℝ)^k)^4*(q+1)/Real.sqrt ((2:ℝ)^n) := by linarith
  have h := (le_div_iff₀ hn).mp b
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionAdaptivePeak
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! At spread tolerance 1/n and fixed logical width, no polynomial-query
classical strategy has even a fixed positive probability of acceptance. -/
namespace PeakedCircuits.OracleReduction
open scoped BigOperators Topology Classical
open Filter
noncomputable section

private theorem sqrt_two_pow (n : ℕ) : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]

private def queryEnvelope (k d : ℕ) (C : ℝ) (n : ℕ) :=
  9*((2:ℝ)^k)^3 / n + 432*((2:ℝ)^k)^4*C*((n:ℝ)^d/(Real.sqrt 2)^n)

private theorem envelope_zero (k d : ℕ) (C : ℝ) :
    Tendsto (queryEnvelope k d C) atTop (𝓝 0) := by
  have h2 : (1:ℝ)< Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show 0≤(2:ℝ) by norm_num),Real.sqrt_nonneg 2]
  have h1 := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (9*((2:ℝ)^k)^3)
  have hp := (tendsto_pow_const_div_const_pow_of_one_lt d h2).const_mul (432*((2:ℝ)^k)^4*C)
  unfold queryEnvelope
  simpa only [mul_zero,add_zero] using h1.add hp

private theorem inv_tolerance_scale {n k M q d : ℕ} (hn : 0< n) (size : 2^n=4*M)
    (C : ℝ) (poly : (q:ℝ)+1 ≤ C*(n:ℝ)^d) :
    classicalPeakBound n k (1/(n:ℝ)) (patchError k M q) ≤ queryEnvelope k d C n := by
  have npos : (0:ℝ)< n := by exact_mod_cast hn
  have frac : (1+(n:ℝ)*(1/n)^2)/(n+1) = 1/n := by field_simp <;> ring
  have h := oracle_bound_scale n k M q size (1/(n:ℝ))
  rw [frac,sqrt_two_pow] at h
  apply h.trans
  unfold queryEnvelope
  have le := mul_le_mul_of_nonneg_left poly (by positivity : (0:ℝ)≤432*((2:ℝ)^k)^4)
  have e := div_le_div_of_nonneg_right le (show (0:ℝ)≤(Real.sqrt 2)^n by positivity)
  exact (add_le_add_right e _).trans_eq (by ring)

universe u

/-- For every fixed logical width, polynomial query budget and target
acceptance probability η>0, all sufficiently large valid instances have
classical acceptance below η. The same n cutoff applies to all choices of
coordinates, maximizing tie rules, randomized adaptive trees, and submitted
normalized batch weights. -/

theorem polynomial_query_acceptance_vanishes (k d : ℕ) (C η : ℝ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ (m M q : ℕ), 0< m → 2^n=4*M → (q:ℝ)+1≤ C*(n:ℝ)^d →
    ∀ (join : Bits m × Bits k ≃+ Bits n) (D : (Bits n→Bool) → Bits m → Bits k),
    (∀ f s j, |rawCoeff f (join (s,j))|≤|rawCoeff f (join (s,D f s))|) →
    ∀ (Coins : Type u) [Fintype Coins] (coins : Coins→ℝ), (∀c,0≤ coins c) → (∑ c,coins c)=1 →
    ∀ (tree : Coins→Tree (Bits n) Bool q) (w : Coins→(Fin q→Bool)→Bits n→ℝ),
    (∀ c y x,0≤ w c y x) → (∀ c y,∑ x,w c y x=1) →
    (∑ c,coins c*avg (fun f => ind (unstructuredAccept join D (w c ((tree c).run f)) (1/(n:ℝ)) f))) < η := by
  filter_upwards [(envelope_zero k d C).eventually_lt_const hη, eventually_gt_atTop (0:ℕ)] with n bound hn
  intro m M q hm size poly join D maximal Coins inst coins hc hc1 tree w hw ht
  have h := unstructured_oracle_soundness hm join D maximal size coins hc hc1 tree w hw ht (1/(n:ℝ))
  exact lt_of_le_of_lt (h.trans (inv_tolerance_scale hn size C poly)) bound

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.Decoding
section

open scoped BigOperators

namespace PeakedCircuits.Decoding

def complement {V : Type*} (y : V → Bool) : V → Bool := fun v => !y v

def weight {V : Type*} [Fintype V] (y : V → Bool) : ℕ :=
  ∑ v, if y v then 1 else 0

def syndrome {V : Type*} (root : V) (y : V → Bool) : V → Bool :=
  fun v => xor (y root) (y v)

private theorem xor_rectangle (a b c d : Bool) (h : xor a b = xor c d) :
    xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- The (b-1) non-root coordinates of the rooted syndrome encode the same
information as the pair checks on a spanning tree. -/
theorem same_connected_pair_checks {V : Type*} (edge : V → V → Prop)
    (root : V) (hconn : ∀ v, Relation.ReflTransGen edge root v) (x y : V → Bool)
    (hcheck : ∀ a b, edge a b → xor (x a) (x b) = xor (y a) (y b)) :
    syndrome root x = syndrome root y := by
  funext v
  have he (a b : V) (h : edge a b) : xor (x a) (y a) = xor (x b) (y b) := by
    exact xor_rectangle (x a) (x b) (y a) (y b) (hcheck a b h)
  have hv : ∀ v, Relation.ReflTransGen edge root v →
      xor (x root) (y root) = xor (x v) (y v) := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (he _ _ hab)
  exact xor_rectangle (x root) (y root) (x v) (y v) (hv v (hconn v))

theorem syndrome_eq_or_complement {V : Type*} (root : V) (y : V → Bool) :
    syndrome root y = y ∨ complement (syndrome root y) = y := by
  cases hy : y root
  · left
    funext v
    simp [syndrome, hy]
  · right
    funext v
    cases h : y v <;> simp [syndrome, complement, hy, h]

theorem weight_complement {V : Type*} [Fintype V] (y : V → Bool) :
    weight y + weight (complement y) = Fintype.card V := by
  unfold weight complement
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _v : V, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro v _
      cases y v <;> rfl
    _ = _ := by simp

/-- Choose a minimum-weight representative. At a tie choose the root-zero one. -/
def decode {V : Type*} [Fintype V] (s : V → Bool) : V → Bool :=
  if weight s ≤ weight (complement s) then s else complement s

theorem failure_requires_half {V : Type*} [Fintype V] (root : V) (y : V → Bool)
    (hfail : decode (syndrome root y) ≠ y) : Fintype.card V ≤ 2 * weight y := by
  have ht := weight_complement (syndrome root y)
  rcases syndrome_eq_or_complement root y with hs | hs
  · have hl : ¬weight (syndrome root y) ≤ weight (complement (syndrome root y)) := by
      intro hl
      exact hfail ((if_pos hl).trans hs)
    rw [hs] at ht hl
    omega
  · by_cases hl : weight (syndrome root y) ≤ weight (complement (syndrome root y))
    · rw [hs] at ht hl
      omega
    · exact False.elim (hfail ((if_neg hl).trans hs))

def addMask {V : Type*} (x y : V → Bool) : V → Bool :=
  fun v => xor (x v) (y v)

theorem weight_addMask {V : Type*} [Fintype V] (x y : V → Bool) :
    weight (addMask x y) ≤ weight x + weight y := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  unfold addMask
  cases x v <;> cases y v <;> decide

def combinedMask {V : Type*} : List (V → Bool) → V → Bool
  | [] => fun _ => false
  | mask :: masks => addMask mask (combinedMask masks)

theorem weight_combinedMask {V : Type*} [Fintype V] (masks : List (V → Bool)) (d : ℕ)
    (h : ∀ mask ∈ masks, weight mask ≤ d) : weight (combinedMask masks) ≤ d * masks.length := by
  induction masks with
  | nil => simp [combinedMask, weight]
  | cons mask masks ih =>
    have hm := h mask (by simp)
    have hs := ih (fun mask' hm' => h mask' (by simp [hm']))
    have hadd := weight_addMask mask (combinedMask masks)
    simp only [combinedMask, List.length_cons, Nat.mul_succ]
    omega

/-- Two-qubit Pauli rotations affect at most four faces per selected term. -/
theorem failure_requires_b_over_eight_faults {V : Type*} [Fintype V] (root : V)
    (masks : List (V → Bool)) (hm : ∀ mask ∈ masks, weight mask ≤ 4)
    (hf : decode (syndrome root (combinedMask masks)) ≠ combinedMask masks) :
    Fintype.card V ≤ 8 * masks.length := by
  have h₁ := failure_requires_half root (combinedMask masks) hf
  have h₂ := weight_combinedMask masks 4 hm
  omega

/-- Sum the projected amplitudes of all potentially failing paths, then square. -/
theorem coherent_mass_bound {E : Type*} (paths : Finset E) (amp : E → ℝ) (a p : ℝ)
    (hamp : ∀ e ∈ paths, 0 ≤ amp e ∧ amp e ≤ a)
    (hp : p ≤ (∑ e ∈ paths, amp e) ^ 2) :
    p ≤ (paths.card * a) ^ 2 := by
  have hn : 0 ≤ ∑ e ∈ paths, amp e := Finset.sum_nonneg (fun x hx => (hamp x hx).1)
  have hsum : ∑ e ∈ paths, amp e ≤ paths.card * a := by
    simpa using Finset.sum_le_sum (fun x hx => (hamp x hx).2)
  exact hp.trans (pow_le_pow_left₀ hn hsum 2)

end PeakedCircuits.Decoding
end

-- Source module: PeakedCircuits.Torus
section

/-! Square-torus local decoding in physical X-readout coordinates.
A phase Pauli translates a physical X-readout word. Each rotation is evaluated
as the sum of the untranslated and translated amplitudes. -/
noncomputable section
namespace PeakedCircuits.Torus
open PeakedCircuits.Decoding

abbrev Site (L : ℕ) := ZMod L × ZMod L
/-- False denotes a vertical edge and true denotes a horizontal edge. -/
abbrev Edge (L : ℕ) := Bool × Site L
abbrev Word (L : ℕ) := Edge L → Bool

def dx (L : ℕ) : Site L := (1, 0)
def dy (L : ℕ) : Site L := (0, 1)

def face {L : ℕ} (x : Word L) (v : Site L) : Bool :=
  (x (false,v) ^^ x (false,v + dx L)) ^^ (x (true,v) ^^ x (true,v + dy L))

theorem face_add {L : ℕ} (x y : Word L) (v : Site L) :
    face (addMask x y) v = (face x v ^^ face y v) := by
  simp only [face, addMask, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

def single {L : ℕ} (e : Edge L) : Word L := fun q => decide (q = e)

/-- Incidence on both sides of a physical edge, with periodic coordinates.
The exclusive-or also handles coincident neighbors on a degenerate torus. -/
theorem single_face {L : ℕ} (dir : Bool) (u v : Site L) :
    face (single (dir,u)) v =
      (decide (v = u) ^^ decide (v = u - (if dir then dy L else dx L))) := by
  cases dir <;> simp [face, single, eq_sub_iff_add_eq]

inductive Fault (L : ℕ) where
  | singleZ (e : Edge L)
  | doubleZ (e f : Edge L)
  deriving DecidableEq

def Fault.mask {L : ℕ} : Fault L → Word L
  | .singleZ e => single e
  | .doubleZ e f => addMask (single e) (single f)

private theorem weight_indicator {α β : Type*} [Fintype α] [DecidableEq β]
    (v : α ↪ β) (u : β) : weight (fun f => decide (v f = u)) ≤ 1 := by
  classical
  by_cases h : ∃ i, v i = u
  · obtain ⟨i,rfl⟩ := h
    simp [weight, v.injective.eq_iff]
  · have hn (i : α) : v i ≠ u := fun h' => h ⟨_, h'⟩
    simp [weight, hn]

theorem single_flips_at_most_two {L : ℕ} {B : Type*} [Fintype B]
    (v : B ↪ Site L) (e : Edge L) : weight (fun i => face (single e) (v i)) ≤ 2 := by
  obtain ⟨dir,u⟩ := e
  simp_rw [single_face]
  exact (weight_addMask (fun i => decide (v i = u))
    (fun i => decide (v i = u - (if dir then dy L else dx L)))).trans
    (Nat.add_le_add (weight_indicator v _) (weight_indicator v _))

theorem fault_flips_at_most_four {L : ℕ} {B : Type*} [Fintype B]
    (v : B ↪ Site L) (g : Fault L) : weight (fun i => face g.mask (v i)) ≤ 4 := by
  cases g with
  | singleZ e => exact (single_flips_at_most_two v e).trans (by decide)
  | doubleZ e f =>
    simp_rw [Fault.mask, face_add]
    exact (weight_addMask (fun i => face (single e) (v i))
      (fun i => face (single f) (v i))).trans
      (Nat.add_le_add (single_flips_at_most_two v e) (single_flips_at_most_two v f))

def toggle {L : ℕ} (g : Fault L) : Word L ≃ Word L where
  toFun := addMask g.mask
  invFun := addMask g.mask
  left_inv x := by funext q; simp [addMask]
  right_inv x := by funext q; simp [addMask]

/-- A cut has zero parity on the boundary of each square. -/
def cut {L : ℕ} (a : Site L → Bool) : Word L :=
  fun ⟨dir,u⟩ => a u ^^ a (u + (if dir then dx L else dy L))

theorem face_cut {L : ℕ} (a : Site L → Bool) (u : Site L) : face (cut a) u = false := by
  simp [face,cut,add_assoc,add_comm,add_left_comm,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

/-- The physical X-readout Hilbert space. -/
abbrev State (L : ℕ) [NeZero L] := EuclideanSpace ℂ (Word L)

def permute {L : ℕ} [NeZero L] (g : Fault L) :
    State L ≃ₗᵢ[ℂ] State L := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (toggle g)

@[simp] theorem permute_apply {L : ℕ} [NeZero L] (g : Fault L) (ψ : State L) (x : Word L) :
    permute g ψ x = ψ (addMask g.mask x) := rfl

structure Gate (L : ℕ) where
  op : Fault L
  angle : ℝ

def rotate {L : ℕ} [NeZero L] (g : Gate L) : State L →ₗ[ℂ] State L :=
  (Real.cos g.angle : ℂ) • LinearMap.id +
  (Complex.I * (Real.sin g.angle : ℂ)) • (permute g.op).toLinearEquiv.toLinearMap

/-- Gates are listed in the order in which they act. -/
def circuit {L : ℕ} [NeZero L] : List (Gate L) → State L →ₗ[ℂ] State L
  | [] => LinearMap.id
  | g :: gs => (circuit gs).comp (rotate g)

/-- Keep just the physical X-readout amplitudes where the block decoder fails. -/
def failProject {L : ℕ} [NeZero L] {B : Type*} [Fintype B] (v : B ↪ Site L)
    (root : B) : State L →ₗ[ℂ] State L where
  toFun ψ := (WithLp.equiv 2 _).symm fun x =>
    if decode (syndrome root (fun i => face x (v i))) ≠ (fun i => face x (v i))
    then ψ x else 0
  map_add' u w := by ext x; change (if _ then u x + w x else 0) = _; split <;> simp_all
  map_smul' c u := by ext x; change (if _ then c * u x else 0) = _; split <;> simp_all

theorem failProject_contracts {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (ψ : State L) : ‖failProject v root ψ‖ ≤ ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro x _
  change ‖if _ then ψ x else 0‖ ^ 2 ≤ _
  split <;> simp

def supported {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L) (y : B → Bool)
    (ψ : State L) : Prop := ∀ x, ψ x ≠ 0 → (fun i => face x (v i)) = y

theorem supported_permute {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L) (y : B → Bool)
    (ψ : State L) (hψ : supported v y ψ) (g : Fault L) :
    supported v (addMask (fun i => face g.mask (v i)) y) (permute g ψ) := by
  intro x hx
  have h := hψ (addMask g.mask x) hx
  funext i
  have h' := congrFun h i
  simp only [face_add] at h'
  change face x (v i) = (face g.mask (v i) ^^ y i)
  rw [← h']
  simp

theorem failProject_eq_zero {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (y : B → Bool) (ψ : State L) (hψ : supported v y ψ)
    (hw : 2 * weight y < Fintype.card B) : failProject v root ψ = 0 := by
  ext x
  change (if _ then ψ x else 0) = 0
  by_cases hx : ψ x = 0
  · simp [hx]
  · rw [hψ x hx, if_neg]
    exact fun hf => (Nat.not_le_of_lt hw) (failure_requires_half root y hf)

/-- Uniform bound for every intermediate branch of the physical circuit:
r selected faults can change at most 4r face outcomes. This induction
allows arbitrary coherent interference and uses the actual failure projector. -/
theorem weighted_circuit_bound {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (gs : List (Gate L)) (ht : ∀ g ∈ gs, |g.angle| ≤ δ ^ 8)
    (r : ℕ) (y : B → Bool) (ψ : State L)
    (hψ : supported v y ψ) (hy : weight y ≤ 4 * r) :
    δ ^ (8*r) * ‖failProject v root (circuit gs ψ)‖ ≤
      2 ^ gs.length * δ ^ Fintype.card B * ‖ψ‖ := by
  induction gs generalizing r y ψ with
  | nil =>
    simp only [circuit, LinearMap.id_coe, id_eq, List.length_nil, pow_zero, one_mul]
    by_cases h : Fintype.card B ≤ 8*r
    · exact mul_le_mul (pow_le_pow_of_le_one hδ hδ₁ h)
        (failProject_contracts v root ψ) (norm_nonneg _) (pow_nonneg hδ _)
    · rw [failProject_eq_zero v root y ψ hψ (by omega), norm_zero, mul_zero]
      positivity
  | cons g gs ih =>
    have ht' : ∀ j ∈ gs, |j.angle| ≤ δ ^ 8 := fun j hj => ht j (by simp [hj])
    have h₀ := ih ht' r y ψ hψ hy
    have hmask := weight_addMask (fun i => face g.op.mask (v i)) y
    have hfour := fault_flips_at_most_four v g.op
    have h₁ := ih ht' (r+1) _ _ (supported_permute v y ψ hψ g.op) (by omega)
    rw [(permute g.op).norm_map ψ] at h₁
    let a : ℂ := Real.cos g.angle
    let d : ℂ := Complex.I * (Real.sin g.angle : ℂ)
    let F := (failProject v root).comp (circuit gs)
    have ha : ‖a‖ ≤ 1 := by simpa only [a, Complex.norm_real,Real.norm_eq_abs] using Real.abs_cos_le_one g.angle
    have hd : ‖d‖ ≤ δ^8 := by
      simpa only [d, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul] using Real.abs_sin_le_abs.trans (ht g (by simp))
    have hcos := mul_le_mul_of_nonneg_right ha (norm_nonneg (F ψ))
    have hsin := mul_le_mul_of_nonneg_right hd (norm_nonneg (F (permute g.op ψ)))
    change δ ^ (8*r) * ‖F (a • ψ + d • (permute g.op ψ))‖ ≤ _
    rw [map_add, map_smul, map_smul]
    have ht₂ := norm_add_le (a • F ψ) (d • F (permute g.op ψ))
    rw [norm_smul, norm_smul] at ht₂
    have hstep := mul_le_mul_of_nonneg_left
      (ht₂.trans (add_le_add hcos hsin)) (pow_nonneg hδ (8*r))
    simp only [one_mul, mul_add, ←mul_assoc, ←pow_add] at hstep
    change δ ^ (8*r) * ‖F ψ‖ ≤ _ at h₀
    change δ ^ (8*(r+1)) * ‖F (permute g.op ψ)‖ ≤ _ at h₁
    rw [Nat.mul_add, Nat.mul_one] at h₁
    refine hstep.trans ((add_le_add h₀ h₁).trans ?_)
    simp only [List.length_cons,pow_succ]
    linarith

/-- Per-block coherent Born probability, directly for a list of physical
one-edge Z and two-edge ZZ rotations. -/
theorem block_failure_bound {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (gs : List (Gate L)) (ht : ∀ g ∈ gs, |g.angle| ≤ δ ^ 8)
    (ψ : State L) (hψ : supported v (fun _ => false) ψ) (hn : ‖ψ‖ = 1) :
    ‖failProject v root (circuit gs ψ)‖^2 ≤ (2^gs.length * δ^Fintype.card B)^2 := by
  have h := weighted_circuit_bound v root δ hδ hδ₁ gs ht 0 (fun _ => false) ψ hψ
    (by simp [weight])
  simp [hn] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem cut_state_supported {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L)
    (ψ : State L) (hc : ∀ x, ψ x ≠ 0 → ∃ a, x = cut a) :
    supported v (fun _ => false) ψ := by
  intro x hx
  obtain ⟨a,rfl⟩ := hc x hx
  funext i
  exact face_cut a (v i)

/-- The factor two disappears on the squared norm after reindexing the
two terms by the involutive Pauli shift. -/
private theorem rotate_pair (t : ℝ) (a b : ℂ) :
    ‖(Real.cos t : ℂ)*a + Complex.I*(Real.sin t : ℂ)*b‖^2 +
    ‖(Real.cos t : ℂ)*b + Complex.I*(Real.sin t : ℂ)*a‖^2 =
    ‖a‖^2 + ‖b‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  nlinarith only [Real.sin_sq_add_cos_sq t,
    congrArg (fun x : ℝ => x*(a.re^2 + a.im^2 + b.re^2 + b.im^2))
      (Real.sin_sq_add_cos_sq t)]

theorem rotate_norm {L : ℕ} [NeZero L] (g : Gate L) (ψ : State L) :
    ‖rotate g ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  let e := toggle g.op
  let f := fun x : Word L => ‖(rotate g ψ) x‖^2
  let h := fun x : Word L => ‖ψ x‖^2
  have hp (x : Word L) : f x + f (e x) = h x + h (e x) := by
    have hh : e (e x) = x := e.left_inv x
    change ‖(Real.cos g.angle : ℂ) * ψ x + Complex.I * (Real.sin g.angle : ℂ) * ψ (e x)‖^2 +
      ‖(Real.cos g.angle : ℂ) * ψ (e x) + Complex.I * (Real.sin g.angle : ℂ) * ψ (e (e x))‖^2 = _
    rw [hh]
    exact rotate_pair _ _ _
  have hs : ∑ x, (f x + f (e x)) = ∑ x, (h x + h (e x)) := Finset.sum_congr rfl (fun x _ => hp x)
  simp only [Finset.sum_add_distrib, e.sum_comp] at hs
  change ∑ x, f x = ∑ x, h x
  linarith

private theorem rotate_comm {L : ℕ} [NeZero L] (f g : Gate L) (ψ : State L) :
    rotate f (rotate g ψ) = rotate g (rotate f ψ) := by
  ext x
  have h : addMask g.op.mask (addMask f.op.mask x) =
      addMask f.op.mask (addMask g.op.mask x) := by
    funext i; simp only [addMask, Bool.xor_left_comm]
  change (Real.cos f.angle : ℂ) * (_ * _ + _ * _) + _ * (_ * _ + _ * _) =
    (Real.cos g.angle : ℂ) * (_ * _ + _ * _) + _ * (_ * _ + _ * _)
  exact (show
    (Real.cos f.angle : ℂ) * ((Real.cos g.angle : ℂ)*ψ x + Complex.I*(Real.sin g.angle : ℂ)*ψ (addMask g.op.mask x)) +
    Complex.I*(Real.sin f.angle : ℂ) * ((Real.cos g.angle : ℂ)*ψ (addMask f.op.mask x) +
    Complex.I*(Real.sin g.angle : ℂ)*ψ (addMask g.op.mask (addMask f.op.mask x))) =
    (Real.cos g.angle : ℂ) * ((Real.cos f.angle : ℂ)*ψ x + Complex.I*(Real.sin f.angle : ℂ)*ψ (addMask f.op.mask x)) +
    Complex.I*(Real.sin g.angle : ℂ) * ((Real.cos f.angle : ℂ)*ψ (addMask g.op.mask x) +
    Complex.I*(Real.sin f.angle : ℂ)*ψ (addMask f.op.mask (addMask g.op.mask x))) by rw [h]; ring)


theorem circuit_rotate_comm {L : ℕ} [NeZero L] (gs : List (Gate L))
    (g : Gate L) (ψ : State L) : circuit gs (rotate g ψ) = rotate g (circuit gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons f fs ih =>
    change circuit fs (rotate f (rotate g ψ)) = rotate g (circuit fs (rotate f ψ))
    rw [rotate_comm f g, ih]

def active {L : ℕ} {B : Type*} [Fintype B] (v : B ↪ Site L) (g : Gate L) : Bool :=
  decide (∃ i, face g.op.mask (v i) = true)

private theorem read_inactive {L : ℕ} {B : Type*} [Fintype B] (v : B ↪ Site L)
    (g : Gate L) (hg : active v g = false) (x : Word L) :
    (fun i => face (addMask g.op.mask x) (v i)) = (fun i => face x (v i)) := by
  simp only [active,decide_eq_false_iff_not,not_exists] at hg
  funext i
  have h : face g.op.mask (v i) = false := Bool.eq_false_iff.mpr (hg i)
  simp [face_add,h]

private theorem project_inactive {L : ℕ} [NeZero L] {B : Type*} [Fintype B] (v : B ↪ Site L)
    (root : B) (g : Gate L) (hg : active v g = false) (ψ : State L) :
    failProject v root (rotate g ψ) = rotate g (failProject v root ψ) := by
  ext x
  let y := fun i => face x (v i)
  let z := fun i => face (addMask g.op.mask x) (v i)
  change (if decode (syndrome root y) ≠ y then
    (Real.cos g.angle : ℂ) * ψ x + Complex.I * (Real.sin g.angle : ℂ) * ψ (addMask g.op.mask x) else 0) =
    (Real.cos g.angle : ℂ) * (if decode (syndrome root y) ≠ y then ψ x else 0) +
    (Complex.I * (Real.sin g.angle : ℂ)) * (if decode (syndrome root z) ≠ z then ψ (addMask g.op.mask x) else 0)
  have hz : z = y := read_inactive v g hg x
  rw [hz]
  split <;> simp

/-- Gates invisible to every measured face can be discarded even in the
presence of coherent interference. -/
theorem discard_inactive {L : ℕ} [NeZero L] {B : Type*} [Fintype B] (v : B ↪ Site L)
    (root : B) (gs : List (Gate L)) (ψ : State L) :
    ‖failProject v root (circuit gs ψ)‖ = ‖failProject v root (circuit (gs.filter (active v)) ψ)‖ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    cases h : active v g with
    | true =>
      simp only [List.filter_cons, h, if_true, Bool.true_eq]
      exact ih (rotate g ψ)
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false]
      change ‖failProject v root (circuit gs (rotate g ψ))‖ = _
      rw [circuit_rotate_comm, project_inactive v root g h, rotate_norm, ih]

/-- An explicit constant angle threshold for a circuit with at most c b
active rotations on this block. Entries of the list may include any
number of rotations disjoint from the block. -/
theorem local_decoding_threshold {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (c : ℕ) (gs : List (Gate L))
    (hm : (gs.filter (active v)).length ≤ c * Fintype.card B)
    (ht : ∀ g ∈ gs, |g.angle| ≤ ((1/2 : ℝ)^(c+1))^8)
    (ψ : State L) (hψ : supported v (fun _ => false) ψ) (hn : ‖ψ‖ = 1) :
    ‖failProject v root (circuit gs ψ)‖^2 ≤ (1/2 : ℝ)^Fintype.card B := by
  rw [discard_inactive]
  have hd : 0 ≤ (1/2 : ℝ)^(c+1) := by positivity
  have hd₁ : (1/2 : ℝ)^(c+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  apply (block_failure_bound v root _ hd hd₁ _ (fun g hg => ht g (List.mem_filter.mp hg).1) ψ hψ hn).trans
  have hm' : (2 : ℝ) ^ (gs.filter (active v)).length ≤ 2 ^ (c * Fintype.card B) :=
    pow_le_pow_right₀ (by norm_num) hm
  have hconst : (2 : ℝ)^c * (1/2 : ℝ)^(c+1) = 1/2 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hprod := mul_le_mul_of_nonneg_right hm' (pow_nonneg hd (Fintype.card B))
  rw [pow_mul, ←mul_pow, hconst] at hprod
  refine (pow_le_pow_left₀ (by positivity) hprod 2).trans ?_
  have ht' : (1/2 : ℝ)^Fintype.card B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (Fintype.card B))
    (sub_nonneg.mpr ht')]


/-- Four vertices on a face, and four edges incident to a vertex. -/
def corner {L : ℕ} (f : Site L) (i : Fin 4) : Site L :=
  ![f, f + dx L, f + dy L, f + dx L + dy L] i

def spoke {L : ℕ} (u : Site L) (i : Fin 4) : Edge L :=
  ![(true,u), (false,u), (true,u - dx L), (false,u - dy L)] i

private theorem either_on (a b : Bool) (h : (a ^^ b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

theorem spoke_on_corner {L : ℕ} (u f : Site L) (j : Fin 4)
    (h : face (single (spoke u j)) f = true) : ∃ i, corner f i = u := by
  fin_cases j
  · change face (single (true,u)) f = true at h
    rw [single_face] at h
    rcases either_on _ _ h with h | h
    · exact ⟨0,of_decide_eq_true h⟩
    · exact ⟨2,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
  · change face (single (false,u)) f = true at h
    rw [single_face] at h
    rcases either_on _ _ h with h | h
    · exact ⟨0,of_decide_eq_true h⟩
    · exact ⟨1,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
  · change face (single (true,u - dx L)) f = true at h
    rw [single_face] at h
    rcases either_on _ _ h with h | h
    · exact ⟨1,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
    · have hh := eq_sub_iff_add_eq.mp (eq_sub_iff_add_eq.mp (of_decide_eq_true h))
      exact ⟨3, by simpa [corner,add_comm,add_left_comm,add_assoc] using hh⟩
  · change face (single (false,u - dy L)) f = true at h
    rw [single_face] at h
    rcases either_on _ _ h with h | h
    · exact ⟨2,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
    · exact ⟨3,eq_sub_iff_add_eq.mp (eq_sub_iff_add_eq.mp (of_decide_eq_true h))⟩

/-- Two single-edge rotations per vertex, and all six unordered pairs of its four
incident edges. Every slot may have its own real angle. -/
def slotFault {L : ℕ} (u : Site L) (j : Fin 8) : Fault L :=
  let one := fun i => Fault.singleZ (spoke u i)
  let two := fun i j => Fault.doubleZ (spoke u i) (spoke u j)
  ![one 0, one 1, two 0 1, two 0 2, two 0 3, two 1 2, two 1 3, two 2 3] j

private theorem double_on_corner {L : ℕ} (u f : Site L) (i j : Fin 4)
    (h : face (Fault.doubleZ (spoke u i) (spoke u j)).mask f = true) :
    ∃ k, corner f k = u := by
  rw [Fault.mask,face_add] at h
  rcases either_on _ _ h with h | h
  · exact spoke_on_corner _ _ i h
  · exact spoke_on_corner _ _ j h

theorem slot_on_corner {L : ℕ} (u f : Site L) (j : Fin 8)
    (h : face (slotFault u j).mask f = true) : ∃ i, corner f i = u := by
  fin_cases j
  · exact spoke_on_corner _ _ 0 h
  · exact spoke_on_corner _ _ 1 h
  · exact double_on_corner _ _ 0 1 h
  · exact double_on_corner _ _ 0 2 h
  · exact double_on_corner _ _ 0 3 h
  · exact double_on_corner _ _ 1 2 h
  · exact double_on_corner _ _ 1 3 h
  · exact double_on_corner _ _ 2 3 h

abbrev SlotKind := Fin 8 ⊕ Bool
abbrev Slot (L : ℕ) := Site L × SlotKind

/-- The two additional interactions on each elementary square join its opposite edges. -/
def allFault {L : ℕ} (u : Site L) : SlotKind → Fault L
  | .inl j => slotFault u j
  | .inr dir => .doubleZ (dir,u) (dir,u + (if dir then dy L else dx L))

def nearSite {L : ℕ} (f : Site L) (j : Fin 6) : Site L :=
  ![f,f + dx L,f + dy L,f + dx L + dy L,f - dx L,f - dy L] j

theorem active_near_site {L : ℕ} (u f : Site L) (j : SlotKind)
    (h : face (allFault u j).mask f = true) : ∃ i, nearSite f i = u := by
  cases j with
  | inl j =>
    obtain ⟨i,hi⟩ := slot_on_corner u f j h
    fin_cases i
    · exact ⟨0,hi⟩
    · exact ⟨1,hi⟩
    · exact ⟨2,hi⟩
    · exact ⟨3,hi⟩
  | inr dir =>
    cases dir with
    | false =>
      change face (addMask (single (false,u)) (single (false,u + dx L))) f = true at h
      rw [face_add,single_face,single_face] at h
      rcases either_on _ _ h with h | h <;> rcases either_on _ _ h with h | h
      · exact ⟨0,of_decide_eq_true h⟩
      · exact ⟨1,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
      · exact ⟨4,sub_eq_iff_eq_add.mpr (of_decide_eq_true h)⟩
      · exact ⟨0,by simpa [nearSite] using of_decide_eq_true h⟩
    | true =>
      change face (addMask (single (true,u)) (single (true,u + dy L))) f = true at h
      rw [face_add,single_face,single_face] at h
      rcases either_on _ _ h with h | h <;> rcases either_on _ _ h with h | h
      · exact ⟨0,of_decide_eq_true h⟩
      · exact ⟨2,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
      · exact ⟨5,sub_eq_iff_eq_add.mpr (of_decide_eq_true h)⟩
      · exact ⟨0,by simpa [nearSite] using of_decide_eq_true h⟩

def slotGate {L : ℕ} (t : Slot L → ℝ) (s : Slot L) : Gate L :=
  ⟨allFault s.1 s.2, t s⟩

def sitesOf {L : ℕ} {B : Type*} [Fintype B] (v : B ↪ Site L) : Finset (Site L) :=
  Finset.univ.image (fun p : B × Fin 6 => nearSite (v p.1) p.2)

theorem count_active_slots {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (slots : List (Slot L)) (hslots : slots.Nodup) (t : Slot L → ℝ) :
    (((slots.map (slotGate t)).filter (active v)).length) ≤ 60 * Fintype.card B := by
  classical
  let use := fun s : Slot L => active v (slotGate t s)
  have heq : ((slots.map (slotGate t)).filter (active v)).length = (slots.filter use).length := by
    induction slots with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.filter_cons]
      have hi := ih (List.nodup_cons.mp hslots).2
      cases h : active v (slotGate t a) <;> simp_all [use]
  rw [heq, ←List.toFinset_card_of_nodup (hslots.filter _)]
  have hsub : (slots.filter use).toFinset ⊆ (sitesOf v) ×ˢ (Finset.univ : Finset SlotKind) := by
    intro s hs
    have hu := (List.mem_filter.mp (List.mem_toFinset.mp hs)).2
    obtain ⟨i,hi⟩ := of_decide_eq_true (show decide (∃ i, face (allFault s.1 s.2).mask (v i) = true) = true from hu)
    obtain ⟨j,hj⟩ := active_near_site s.1 (v i) s.2 hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, hj⟩, Finset.mem_univ _⟩
  have hc : (sitesOf v).card ≤ Fintype.card B * 6 := by
    simpa [sitesOf,Fintype.card_prod] using
      (Finset.card_image_le (s := Finset.univ) (f := fun p : B × Fin 6 => nearSite (v p.1) p.2))
  have hs := Finset.card_le_card hsub
  simp only [Finset.card_product, Finset.card_univ, SlotKind, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at hs
  omega

/-- Small-angle threshold for the explicit square-torus circuit, including
all vertex-sharing and face-opposite edge pairs. No local gate-count assumption. -/
theorem square_torus_threshold {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (slots : List (Slot L)) (hslots : slots.Nodup)
    (t : Slot L → ℝ) (ht : ∀ s ∈ slots, |t s| ≤ ((1/2 : ℝ)^61)^8)
    (ψ : State L) (hψ : supported v (fun _ => false) ψ) (hn : ‖ψ‖ = 1) :
    ‖failProject v root (circuit (slots.map (slotGate t)) ψ)‖^2 ≤ (1/2 : ℝ)^Fintype.card B := by
  apply local_decoding_threshold v root 60 _ (count_active_slots v slots hslots t) _ ψ hψ hn
  intro g hg
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  exact ht s hs


def cuts (L : ℕ) [NeZero L] : Finset (Word L) := Finset.univ.image cut

def input (L : ℕ) [NeZero L] : State L :=
  (WithLp.equiv 2 _).symm fun x => if x ∈ cuts L then ((Real.sqrt (cuts L).card)⁻¹ : ℝ) else 0

theorem input_supported {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L) :
    supported v (fun _ => false) (input L) := by
  apply cut_state_supported
  intro x hx
  by_cases hm : x ∈ cuts L
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
    exact ⟨a,ha.symm⟩
  · exact False.elim (hx (by simp [input,hm]))

theorem input_normalized (L : ℕ) [NeZero L] : ‖input L‖ = 1 := by
  classical
  have hne : (cuts L).Nonempty := ⟨cut (fun _ => false),
    Finset.mem_image.mpr ⟨_, Finset.mem_univ _,rfl⟩⟩
  have hc : (0 : ℝ) < (cuts L).card := by exact_mod_cast hne.card_pos
  rw [EuclideanSpace.norm_eq]
  have hrs : ∀ x : Word L, ‖input L x‖^2 =
      if x ∈ cuts L then ((cuts L).card : ℝ)⁻¹ else 0 := by
    intro x
    by_cases hx : x ∈ cuts L
    · simp only [input,WithLp.equiv_symm_apply, WithLp.ofLp_toLp, hx,if_true,Complex.norm_real,
        Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,
        Real.sq_sqrt hc.le]
    · simp [input,hx]
  simp_rw [hrs]
  simp [← Finset.sum_filter, hc.ne']

open scoped Classical

def failed {L : ℕ} {B : Type*} [Fintype B] (v : B ↪ Site L) (root : B)
    (x : Word L) : Prop := decode (syndrome root (fun i => face x (v i))) ≠ (fun i => face x (v i))

theorem failure_mass {L : ℕ} [NeZero L] {B : Type*} [Fintype B] (v : B ↪ Site L)
    (root : B) (ψ : State L) :
    (∑ x, if failed v root x then ‖ψ x‖^2 else 0) = ‖failProject v root ψ‖^2 := by
  classical
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : failed v root x
  · rw [if_pos h]; unfold failed at h; simp [failProject, h]
  · rw [if_neg h]; unfold failed at h; simp [failProject, not_not.mp h]

/-- Full union bound for retained blocks of possibly different sizes, from a
normalized physical X-basis cut superposition and the original list of slots. -/
theorem square_torus_any_failure {L : ℕ} [NeZero L] {I : Type*} [Fintype I]
    (B : I → Type*) [∀ i, Fintype (B i)] (v : ∀ i, B i ↪ Site L) (root : ∀ i, B i)
    (b : ℕ) (hb : ∀ i, b ≤ Fintype.card (B i)) (slots : List (Slot L)) (hslots : slots.Nodup)
    (t : Slot L → ℝ) (ht : ∀ s ∈ slots, |t s| ≤ ((1/2 : ℝ)^61)^8) :
    (∑ x : Word L, if ∃ i, failed (v i) (root i) x then
      ‖circuit (slots.map (slotGate t)) (input L) x‖^2 else 0) ≤
      Fintype.card I * (1/2 : ℝ)^b := by
  classical
  let ψ := circuit (slots.map (slotGate t)) (input L)
  let law := fun x : Word L => ‖ψ x‖^2
  change FiniteProbability.eventMass law (fun x => ∃ i, failed (v i) (root i) x) ≤ _
  refine (FiniteProbability.union_bound law (fun x => sq_nonneg _)
    (fun x => ∃ i, failed (v i) (root i) x) (fun i => failed (v i) (root i)) (fun _ h => h)).trans ?_
  calc
    _ ≤ ∑ _i : I, (1/2 : ℝ)^b := by
      apply Finset.sum_le_sum
      intro i _
      change (∑ x, if failed (v i) (root i) x then ‖ψ x‖^2 else 0) ≤ _
      rw [failure_mass]
      exact (square_torus_threshold (v i) (root i) slots hslots t ht _ (input_supported _) (input_normalized L)).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hb i))
    _ = _ := by simp

/-- b ≥ (a+1) log₂ n turns the global bound into n⁻ᵃ. -/
theorem logarithmic_block_bound (n b : ℕ) (hn : 0 < n) (a : ℝ)
    (hb : (a+1) * Real.logb 2 n ≤ b) :
    n * (1/2 : ℝ)^b ≤ (n : ℝ)^(-a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ)^(a+1) ≤ (2 : ℝ)^b := by
    rw [← Real.rpow_natCast]
    apply (Real.logb_le_iff_le_rpow (by norm_num) (Real.rpow_pos_of_pos hn' _)).mp
    simpa only [Real.logb_rpow_eq_mul_logb_of_pos hn'] using hb
  have hh : (1/2 : ℝ)^b = ((2 : ℝ)^b)⁻¹ := by simp
  rw [hh]
  calc
    _ ≤ (n : ℝ) * ((n : ℝ)^(a+1))⁻¹ := by
      gcongr
    _ = _ := by
      rw [←Real.rpow_neg hn'.le, show -(a+1) = (-a)-1 by ring,
        Real.rpow_sub hn', Real.rpow_one]
      field_simp

/-- The exact diagonal phase on each two-qubit basis state. Multiplying the
four factors produces the original controlled phase including its global factor. -/
theorem controlled_phase_decomposition (t : ℝ) (a b : Bool) :
    let c := Complex.I * (t : ℂ) / 4
    let z := fun bit : Bool => if bit then (-1 : ℂ) else 1
    Complex.exp c * Complex.exp (-c * z a) * Complex.exp (-c * z b) *
      Complex.exp (c * z a * z b) =
      if a && b then Complex.exp (Complex.I * (t : ℂ)) else 1 := by
  dsimp only
  repeat rw [←Complex.exp_add]
  cases a <;> cases b <;> simp <;> ring_nf

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusInput
section

/-! Identifies the explicit X-readout cut superposition with the computational
basis equal superposition over the dual code (the cycle space). -/
noncomputable section
namespace PeakedCircuits.Torus
open Decoding
open scoped Classical

def binarySign (a b : Bool) : ℝ := if a && b then -1 else 1

def character {E : Type*} [Fintype E] [DecidableEq E] (x y : E → Bool) : ℝ :=
  ∏ i, binarySign (x i) (y i)

theorem character_comm {E : Type*} [Fintype E] [DecidableEq E] (x y : E → Bool) :
    character x y = character y x := by
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> rfl

theorem character_add {E : Type*} [Fintype E] [DecidableEq E] (a x y : E → Bool) :
    character a (addMask x y) = character a x * character a y := by
  unfold character
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change binarySign (a i) (x i ^^ y i) = _
  cases a i <;> cases x i <;> cases y i <;> norm_num [binarySign]

theorem char_squares {E : Type*} [Fintype E] [DecidableEq E] (x y : E → Bool) : character x y ^2 = 1 := by
  unfold character
  rw [←Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> cases y i <;> norm_num [binarySign]

theorem char_orthogonality {E : Type*} [Fintype E] [DecidableEq E] (x y : E → Bool) :
    (∑ z, character z x * character z y) =
      if x=y then (2:ℝ)^Fintype.card E else 0 := by
  have hb (a b : Bool) : (∑ t : Bool, binarySign t a * binarySign t b) = if a=b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [Fintype.sum_bool,binarySign]
  unfold character
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i (t:Bool) => binarySign t (x i)*binarySign t (y i))]
  simp_rw [hb]
  split_ifs with h
  · subst y; simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ _) (if_neg hi)

/-- Computational labels orthogonal to every cut. -/
def cycles (L : ℕ) [NeZero L] : Finset (Word L) :=
  Finset.univ.filter (fun z => ∀ a : Site L → Bool, character z (cut a) = 1)

theorem cut_shift_mem {L : ℕ} [NeZero L] (a : Site L → Bool) (x : Word L) :
    addMask (cut a) x ∈ cuts L ↔ x ∈ cuts L := by
  have hi (w : Word L) (hw : w ∈ cuts L) : addMask (cut a) w ∈ cuts L := by
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_image.mpr ⟨addMask a b,Finset.mem_univ _,?_⟩
    funext e; obtain ⟨d,u⟩ := e
    simp only [cut,addMask,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  refine ⟨fun h => ?_,hi x⟩
  have hh := hi _ h
  have he : addMask (cut a) (addMask (cut a) x) = x := by funext i; simp [addMask]
  rwa [he] at hh

theorem cut_fourier_sum {L : ℕ} [NeZero L] (z : Word L) :
    (∑ x : Word L, if x ∈ cuts L then character z x else 0) =
      if z ∈ cycles L then ((cuts L).card : ℝ) else 0 := by
  by_cases h : z ∈ cycles L
  · rw [if_pos h]
    have hz := (Finset.mem_filter.mp h).2
    calc
      _ = ∑ x : Word L, (if x ∈ cuts L then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ cuts L
        · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
          rw [if_pos hx,if_pos hx,hz a]
        · simp [hx]
      _ = _ := by simp
  · rw [if_neg h]
    obtain ⟨a,ha⟩ : ∃ a : Site L → Bool, character z (cut a) ≠ 1 := by simpa [cycles] using h
    have hs := char_squares z (cut a)
    have hneg : character z (cut a) = -1 := (sq_eq_one_iff.mp hs).resolve_left ha
    let g := fun x : Word L => if x ∈ cuts L then character z x else 0
    let e : Word L ≃ Word L := {
      toFun := addMask (cut a), invFun := addMask (cut a)
      left_inv := by intro x; funext i; simp [addMask]
      right_inv := by intro x; funext i; simp [addMask] }
    have hfl (x : Word L) : g (e x) = -g x := by
      change (if addMask (cut a) x ∈ cuts L then character z (addMask (cut a) x) else 0) = _
      simp only [cut_shift_mem,character_add,hneg]
      dsimp [g]; split <;> simp_all
    have hsum := e.sum_comp g
    simp_rw [hfl] at hsum
    rw [Finset.sum_neg_distrib] at hsum
    change ∑ x, g x = 0; linarith

def uniformAmp {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E) (x : E) : ℝ :=
  if x∈s then (Real.sqrt (s.card:ℝ))⁻¹ else 0

def hadamard {E : Type*} [Fintype E] [DecidableEq E] (a : (E → Bool) → ℝ) (z : E → Bool) : ℝ :=
  (Real.sqrt ((2:ℝ)^Fintype.card E))⁻¹ * Fourier.transform character a z

private theorem input_coord {L : ℕ} [NeZero L] (x : Word L) :
    input L x = (uniformAmp (cuts L) x : ℝ) := by
  by_cases h : x∈cuts L <;> simp [input,uniformAmp,h]

theorem uniformAmp_norm {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E) (h : s.Nonempty) :
    ∑ x, uniformAmp s x ^2 = 1 := by
  have hpos : (0:ℝ)< s.card := by exact_mod_cast h.card_pos
  have he (x : E) : uniformAmp s x ^2 = if x∈s then (s.card:ℝ)⁻¹ else 0 := by
    by_cases h : x∈s <;> simp [uniformAmp,h,inv_pow,Real.sq_sqrt hpos.le]
  simp_rw [he]; simp [←Finset.sum_filter,hpos.ne']

theorem hadamard_norm {E : Type*} [Fintype E] [DecidableEq E] (a : (E → Bool) → ℝ) :
    ∑ z, (hadamard a z)^2 = ∑ z, (a z)^2 := by
  have hp : (0:ℝ)<2^Fintype.card E := by positivity
  simp only [hadamard,mul_pow,←Finset.mul_sum]
  rw [Fourier.parseval character a _ char_orthogonality,inv_pow,Real.sq_sqrt hp.le]
  field_simp

theorem hadamard_twice {E : Type*} [Fintype E] [DecidableEq E] (a : (E → Bool) → ℝ) (x : E → Bool) :
    hadamard (hadamard a) x = a x := by
  let N := (2:ℝ)^Fintype.card E
  have hp : 0< N := by dsimp [N]; positivity
  have ho (y : E → Bool) : ∑ z, character z y * character x z = if y=x then N else 0 := by
    simp_rw [character_comm x]
    exact char_orthogonality y x
  unfold hadamard Fourier.transform
  change (Real.sqrt N)⁻¹ * (∑ i, ((Real.sqrt N)⁻¹ * ∑ z, a z * character i z) * character x i) = _
  simp_rw [mul_assoc,←Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,←Finset.mul_sum,ho]
  simp [mul_ite,←mul_assoc,←mul_pow,←sq,inv_pow,Real.sq_sqrt hp.le,hp.ne']
  field_simp

theorem cut_to_cycle_input {L : ℕ} [NeZero L] (z : Word L) :
    hadamard (uniformAmp (cuts L)) z = uniformAmp (cycles L) z := by
  let A := (Real.sqrt ((2:ℝ)^Fintype.card (Edge L)))⁻¹ *
    ((cuts L).card * (Real.sqrt ((cuts L).card:ℝ))⁻¹)
  have he (z : Word L) : hadamard (uniformAmp (cuts L)) z = if z∈cycles L then A else 0 := by
    unfold hadamard Fourier.transform uniformAmp
    have eq (x : Word L) : (if x∈cuts L then (Real.sqrt ((cuts L).card:ℝ))⁻¹ else 0) * character z x =
        (if x∈cuts L then character z x else 0)*(Real.sqrt ((cuts L).card:ℝ))⁻¹ := by
      split <;> ring
    simp_rw [eq]; rw [←Finset.sum_mul,cut_fourier_sum]
    by_cases hz : z∈cycles L <;> simp [hz,A]
  have hc : (cuts L).Nonempty := ⟨cut (fun _ => false), Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hnorm := (hadamard_norm (uniformAmp (cuts L))).trans (uniformAmp_norm _ hc)
  simp_rw [he,ite_pow,zero_pow (by decide : 2≠0)] at hnorm
  simp [←Finset.sum_filter] at hnorm
  have hA' : Real.sqrt ((cycles L).card:ℝ) * A = 1 := by
    have hz := Real.sq_sqrt ((by positivity : (0:ℝ) ≤ (cycles L).card))
    have hh : (Real.sqrt ((cycles L).card:ℝ) * A)^2 = 1 := by
      rw [mul_pow,hz]; exact hnorm
    exact (sq_eq_one_iff.mp hh).resolve_right (by nlinarith [mul_nonneg (Real.sqrt_nonneg ((cycles L).card:ℝ)) hA])
  rw [he]; by_cases h : z ∈ cycles L
  · simp only [uniformAmp,if_pos h]
    apply Eq.symm; exact inv_eq_of_mul_eq_one_right hA'
  · simp [uniformAmp,h]

/-- The X readout amplitude of the normalized computational logical-plus
state is the normalized cut amplitude used by the physical circuit proofs. -/
theorem cycle_state_x_readout {L : ℕ} [NeZero L] (x : Word L) :
    (hadamard (uniformAmp (cycles L)) x : ℂ) = input L x := by
  have he : hadamard (uniformAmp (cuts L)) = uniformAmp (cycles L) := funext cut_to_cycle_input
  rw [←he,hadamard_twice,input_coord]

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.OracleReductionPoincare
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! A Poincaré bound for the uniform signs on the original oracle domain.
The positive squared increments suffice, with sharp coefficient one half. -/
namespace PeakedCircuits.OracleReduction
noncomputable section
open scoped BigOperators Classical
open Torus
variable {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] in
private theorem flip_self (i : E) (x : E→Bool) : flipAt i (flipAt i x)=x :=
  (flipAt i).symm_apply_apply x

private theorem shift_character (i : E) (z x : E→Bool) :
    character z (flipAt i x) = character z x * (if z i then (-1:ℝ) else 1) := by
  let e := fun j : E => decide (j=i)
  have H : flipAt i x = Decoding.addMask x e := by
    funext j
    by_cases h : j=i
    · subst j; simp [flipAt,e,Decoding.addMask]
    · simp [flipAt,e,Decoding.addMask,h,Ne.symm h]
  rw [H,character_add]
  congr 1
  unfold character
  rw [Finset.prod_eq_single i]
  · simp [binarySign,e]
  · intro j _ hj; simp [e,hj,binarySign]
  · simp

private theorem flip_derivative (F : (E→Bool)→ℝ) (i : E) (z : E→Bool) :
    hadamard (fun x => F x - F (flipAt i x)) z =
      (if z i then 2 else 0) * hadamard F z := by
  let η : ℝ := if z i then -1 else 1
  have hs := Equiv.sum_comp (flipAt i) (fun x => F (flipAt i x)*character z x)
  simp_rw [flip_self,shift_character] at hs
  change (∑ x, F x * (character z x*η)) = _ at hs
  have hu : (∑ x, F (flipAt i x)*character z x) = (∑ x, F x*character z x)*η := by
    rw [←hs,Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold hadamard Fourier.transform
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [hu]
  cases hh : z i <;> simp [η,hh]
  ring

private theorem zero_frequency (F : (E→Bool)→ℝ) :
    hadamard (fun x => F x-avg F) (fun _ => false) = 0 := by
  have hc : (Fintype.card (E→Bool):ℝ)≠0 := by positivity
  simp [hadamard,Fourier.transform,character,binarySign,Finset.sum_sub_distrib,
    avg,nsmul_eq_mul,mul_div_cancel₀ _ hc]
  field_simp <;> ring

private theorem spectral_energy (F : (E→Bool)→ℝ) :
    4 * (∑ x, (F x-avg F)^2) ≤ ∑ i, ∑ x, (F x - F (flipAt i x))^2 := by
  let G := fun x => F x-avg F
  have hz : hadamard G (fun _ => false)=0 := zero_frequency F
  have hrow (z : E→Bool) : 4*(hadamard G z)^2 ≤ ∑ i : E, ((if z i then (2:ℝ) else 0)*hadamard G z)^2 := by
    by_cases he : z = fun _ => false
    · subst z; simp [hz]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      have ht : z i = true := by simpa using hi
      have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : E => ((if z j then (2:ℝ) else 0)*hadamard G z)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      simpa only [ht, if_true] using (show 4*(hadamard G z)^2 ≤ _ from
        (show 4*(hadamard G z)^2 = ((if z i then (2:ℝ) else 0)*hadamard G z)^2 by rw [ht]; norm_num; ring).le.trans hh)
  have hd (i : E) : (∑ z : E→Bool, ((if z i then (2:ℝ) else 0)*hadamard G z)^2) =
      ∑ x, (F x-F (flipAt i x))^2 := by
    simp_rw [←flip_derivative G i,hadamard_norm]
    apply Finset.sum_congr rfl
    intro x _
    simp [G]
  change 4*(∑ x, (G x)^2) ≤ _
  rw [←hadamard_norm G,Finset.mul_sum]
  apply (Finset.sum_le_sum (fun z _ => hrow z)).trans
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl (fun i _ => hd i)).le

private theorem positive_energy (F : (E→Bool)→ℝ) (i : E) :
    (∑ x, (F x-F (flipAt i x))^2) = 2*∑ x, (max (F x-F (flipAt i x)) 0)^2 := by
  let d := fun x => F x-F (flipAt i x)
  have hflip (x : E→Bool) : d (flipAt i x) = -(d x) := by simp [d,flip_self]
  have hs := Equiv.sum_comp (flipAt i) (fun x => (max (d x) 0)^2)
  simp_rw [hflip] at hs
  have hd (x : E→Bool) : (d x)^2 = (max (d x) 0)^2 + (max (-(d x)) 0)^2 := by
    by_cases h : 0≤ d x <;> simp [max_def,h,le_of_not_ge,le_of_lt]
  change (∑ x, (d x)^2) = _
  simp_rw [hd,Finset.sum_add_distrib,hs]
  ring

/-- In the actual Boolean sign table indexed by E, a uniform bound on the
squared positive changes at every table controls the variance of the score. -/
theorem cube_variance_of_positive_gradient (F : (E→Bool)→ℝ) (κ : ℝ)
    (h : ∀ x, (∑ i, (max (F x-F (flipAt i x)) 0)^2) ≤ κ) :
    avg (fun x => (F x-avg F)^2) ≤ κ/2 := by
  have H := spectral_energy F
  simp_rw [positive_energy F,←Finset.mul_sum] at H
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i x => (max (F x-F (flipAt i x)) 0)^2)] at H
  have bound := Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : E→Bool => κ) (fun x _ => h x)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  change (∑ x, (F x-avg F)^2)/(Fintype.card (E→Bool):ℝ) ≤ κ/2
  apply (div_le_iff₀ (by positivity : 0<(Fintype.card (E→Bool):ℝ))).2
  nlinarith

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionPeakInfluence
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

theorem flipped_coefficient {n} (f : Bits n→Bool) (v z : Bits n) :
    rawCoeff (flipAt v f) z = rawCoeff f z - 2*sign (f v)*walsh v z := by
  have row (i : Bits n) : sign (flipAt v f i)*walsh i z = sign (f i)*walsh i z -
      (if i=v then 2*sign (f v)*walsh v z else 0) := by
    by_cases e : v=i
    · subst i; cases h : f v <;> simp [flipAt,sign,h] <;> ring
    · simp [flipAt,e,Ne.symm e]
  simp [rawCoeff,amplitude,row,Finset.sum_sub_distrib]

theorem raw_parseval {n} (f : Bits n→Bool) : (∑ z,rawCoeff f z^2)=((2:ℝ)^n)^2 := by
  have eq (z : Bits n) : rawCoeff f z = Fourier.transform walsh (fun i=> sign (f i)) z := by
    unfold rawCoeff amplitude Fourier.transform; simp_rw [walsh_swap z]
  have one (i : Bits n) : sign (f i)^2=1 := by cases h:f i <;> norm_num [sign,h]
  simp_rw [eq]; rw [Fourier.parseval _ _ _ walsh_orth]
  simp [one,card_bits,pow_two]

theorem peak_positive_influence {n : ℕ} {S J : Type*} [Fintype S] [Fintype J]
    (join : S × J ≃ Bits n) (D : (Bits n→Bool)→S→J)
    (maximal : ∀ f s j,coefficient f (join (s,j))^2 ≤ coefficient f (join (s,D f s))^2)
    (f : Bits n→Bool) :
    (∑ v, max (hiddenPeak join D f - hiddenPeak join D (flipAt v f)) 0 ^2) ≤ 16/(2:ℝ)^n := by
  let N : ℝ := 2^n
  have Np : 0< N := by positivity
  let win := fun s => join (s,D f s)
  let masked := fun z => if (join.symm z).2=D f (join.symm z).1 then rawCoeff f z else 0
  have maskSum (g : Bits n→ℝ) : (∑ z, masked z*g z) = ∑ s,rawCoeff f (win s)*g (win s) := by
    rw [←Equiv.sum_comp join, Fintype.sum_prod_type]
    simp [masked,win,ite_mul]
  have energy : (∑ z,masked z^2) ≤ N^2 := by
    rw [←raw_parseval f]
    exact Finset.sum_le_sum fun z _=> by dsimp [masked]; split <;> simp [sq_nonneg]
  have rawMass (g : Bits n→Bool) z : phaseLaw (fun i=>((sign (g i):ℝ):ℂ)) z=rawCoeff g z^2/N^2 := by
    rw [coefficient_mass]; unfold coefficient rawCoeff N; rw [div_pow,Real.sq_sqrt (by positivity),div_div]; ring
  have dominates (g : Bits n→Bool) : (∑ s,rawCoeff g (win s)^2)/N^2 ≤ hiddenPeak join D g := by
    unfold hiddenPeak; simp_rw [rawMass,←Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply Finset.sum_le_sum; intro s _
    have h := maximal g s (D f s)
    unfold coefficient at h; rw [div_pow,div_pow] at h
    exact (div_le_div_iff_of_pos_right (by positivity)).mp h
  have self : hiddenPeak join D f = (∑ s,rawCoeff f (win s)^2)/N^2 := by
    unfold hiddenPeak; simp_rw [rawMass,←Finset.sum_div]; rfl
  have single (v : Bits n) :
      max (hiddenPeak join D f - hiddenPeak join D (flipAt v f)) 0 ^2 ≤
        (4/N^2)^2 * (Fourier.transform walsh masked v)^2 := by
    let h := flipAt v f
    let a := fun s => rawCoeff f (win s)
    let χ := fun s => walsh v (win s)
    have row s : a s^2 - rawCoeff h (win s)^2 ≤ 4*sign (f v)*(a s*χ s) := by
      unfold h a χ; rw [flipped_coefficient]; nlinarith only [sq_nonneg (2*sign (f v)*walsh v (win s))]
    have T := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => row s)
    rw [Finset.sum_sub_distrib,←Finset.mul_sum] at T
    have fft : Fourier.transform walsh masked v = ∑ s,a s*χ s := maskSum _
    have dec : hiddenPeak join D f-hiddenPeak join D h ≤ 4/N^2 * |Fourier.transform walsh masked v| := by
      apply le_trans (sub_le_sub_left (dominates h) _)
      rw [self,←sub_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply T.trans
      rw [←fft]
      rcases dichotomy (sign (f v)) (by cases e:f v <;> simp [sign,e]) with e|e <;> rw [e] <;>
        linarith [le_abs_self (Fourier.transform walsh masked v),neg_le_abs (Fourier.transform walsh masked v)]
    have non : 0≤4/N^2 * |Fourier.transform walsh masked v| := by positivity
    have sq := pow_le_pow_left₀ (le_max_right _ 0) (max_le dec non) 2
    simpa [mul_pow,sq_abs] using sq
  calc
    _ ≤ _ := Finset.sum_le_sum (s:=Finset.univ) (fun v _=> single v)
    _ = (4/N^2)^2 * (N * ∑ z,masked z^2) := by
      rw [←Finset.mul_sum,Fourier.parseval _ _ _ walsh_orth]
    _ ≤ (4/N^2)^2 * (N*N^2) := by gcongr
    _ = 16/(2:ℝ)^n := by change _=16/N; field_simp <;> ring

/-- Uniform full oracles have an honest peak above 17/(12r), except on
at most 1152 r² / N of the Boolean tables. This leaves margin 1/(12r)
above the empirical verifier threshold 4/(3r). -/
theorem honest_peak_lower_tail {n m : ℕ} (size : 2^n=4*m)
    {S J : Type*} [Fintype S] [Fintype J] [Nonempty S] [Nonempty J]
    (join : S × J ≃ Bits n) (D : (Bits n→Bool)→S→J) (j₀ j₁ : J) (ne : j₀≠j₁)
    (maximal : ∀ f s j,coefficient f (join (s,j))^2 ≤ coefficient f (join (s,D f s))^2) :
    avg (fun f => ind (hiddenPeak join D f ≤ 17/(12*Fintype.card J))) ≤
      1152*(Fintype.card J:ℝ)^2/(2:ℝ)^n := by
  let r : ℝ := Fintype.card J
  let F := hiddenPeak join D
  have pos : 0< r := by dsimp [r]; positivity
  have mean := honest_hidden_peak size join D j₀ j₁ ne maximal
  change 3/(2*r) ≤ avg F at mean
  have var := cube_variance_of_positive_gradient F _ (peak_positive_influence join D maximal)
  have T := avg_tail_square (fun f=> F f-avg F) (1/(12*r)) (by positivity)
  have row f : ind (F f≤17/(12*r)) ≤ ind (1/(12*r) ≤ |F f - avg F|) := by
    by_cases e:F f≤17/(12*r)
    · have dif : 3/(2*r) -17/(12*r)=1/(12*r) := by ring
      have lower : 1/(12*r) ≤ |F f - avg F| := by linarith [neg_le_abs (F f-avg F)]
      simp only [ind,if_pos e,if_pos lower,le_refl]
    · simp [ind,e]; split <;> norm_num
  apply (avg_mono row).trans (T.trans _)
  apply (div_le_div_of_nonneg_right var (sq_nonneg _)).trans
  change (16/(2:ℝ)^n/2)/(1/(12*r))^2 ≤ 1152*r^2/2^n
  apply le_of_eq; field_simp <;> ring

end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.OracleReductionUnstructuredHonest
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PeakedCircuits.OracleReduction
noncomputable section
open Classical
attribute [local instance] propDecidable

def signLaw {n} (f : Bits n→Bool) := phaseLaw (fun i=>((sign (f i):ℝ):ℂ))
theorem signLaw_total {n} (f : Bits n→Bool) : ∑ z, signLaw f z=1 := by
  apply phaseLaw_total; intro i; cases e:f i <;> norm_num [sign,e]

theorem unstructured_spread_second {n} (z : Bits n) (nz : z≠0) :
    avg (fun f => (Fourier.transform walsh (signLaw f) z)^2) ≤ 2/(2:ℝ)^n := by
  let e := Equiv.addLeft z
  have free i : e i ≠ i := by change z+i≠i; exact fun h => nz ((add_left_inj i).mp (h.trans (zero_add i).symm))
  have inv : Function.Involutive e := by
    intro i; change z+(z+i)=i; rw [←add_assoc]; have h : z+z=0 := by funext j; change z j+z j=0; exact CharTwo.add_self_eq_zero _
    rw [h,zero_add]
  have row f : Fourier.transform walsh (signLaw f) z = avg (fun i=> pairTerm e (fun _=>1) f i) := by
    rw [signLaw,phase_parity]; simp [avg,pairTerm,e,card_bits,Complex.mul_re]
  simp_rw [row]
  simpa [card_bits] using random_phase_second e free inv (fun _=>1) (fun _=> by norm_num)

def decoderScore {n} {S J : Type*} (join : S × J ≃ Bits n) (D : (Bits n→Bool)→S→J)
    (f : Bits n→Bool) (z : Bits n) := ind ((join.symm z).2=D f (join.symm z).1)

theorem score_mean {n} {S J : Type*} [Fintype S] [Fintype J] (join : S × J ≃ Bits n)
    (D : (Bits n→Bool)→S→J) (f : Bits n→Bool) :
    (∑ z,signLaw f z*decoderScore join D f z)=hiddenPeak join D f := by
  rw [←Equiv.sum_comp join,Fintype.sum_prod_type]; simp [decoderScore,hiddenPeak,signLaw,ind,mul_ite]

variable {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype X]
/-- A calibration exception can be charged at its exact probability before
the empirical Hoeffding bound is applied at every remaining oracle. -/
theorem sample_with_exception (p v : X→ℝ) (hn : ∀ x,0≤ p x) (ht : ∑ x,p x=1)
    (hv : ∀ x,|v x|≤1) (η : ℝ) (he : 0<η) (h1 : η≤1) (exception : Prop) (fail : (I→X)→Prop)
    (cover : ∀ s, fail s → exception ∨ η≤|avg (fun i=> v (s i))-∑ x,p x*v x|) :
    (∑ s : I→X,iid p s*ind (fail s)) ≤ ind exception+2*Real.exp (-(Fintype.card I:ℝ)*η^2/16) := by
  have non (s:I→X) : 0 ≤ iid p s := Finset.prod_nonneg (fun i _=> hn (s i))
  by_cases e : exception
  · rw [ind,if_pos e]
    apply le_trans (b:=∑ s : I→X,iid p s)
    · apply Finset.sum_le_sum; intro s _
      by_cases b:fail s <;> simp [ind,b,non s]
    · rw [iid_total _ ht]; linarith [Real.exp_pos (-(Fintype.card I:ℝ)*η^2/16)]
  · rw [ind,if_neg e,zero_add]
    apply le_trans _ (sample_hoeffding (I:=I) p v hn ht hv η he h1)
    apply Finset.sum_le_sum; intro s _
    apply mul_le_mul_of_nonneg_left _ (non s)
    by_cases b:fail s
    · simp only [ind,if_pos b,if_pos ((cover s b).resolve_left e),le_refl]
    · simp only [ind,if_neg b]; split <;> norm_num

/-- Honest rejection probability under a uniformly random Boolean sign oracle
and independent one-query Fourier outputs, for the original decoder and
exactly the raw weight-one/two parity tests of the verifier. -/
theorem unstructured_honest_rejection_of_calibration {n m : ℕ} (size : 2^n=4*m)
    {S J : Type*} [Fintype S] [Fintype J] [Nonempty S] [Nonempty J]
    (join : S × J ≃ Bits n) (D : (Bits n→Bool)→S→J) (j₀ j₁ : J) (ne : j₀≠j₁)
    (maximal : ∀ f s j,coefficient f (join (s,j))^2 ≤ coefficient f (join (s,D f s))^2)
    (η : ℝ) (he : 0<η) (h1 : η≤1) (β : ℝ)
    (calibration : ∀ z : Bits n, z≠0 →
      avg (fun f=> ind (η≤|Fourier.transform walsh (signLaw f) z|)) ≤ β) :
    avg (fun f => ∑ s : I→Bits n, iid (signLaw f) s *
      ind (¬(Spread (histogram s) (2*η) ∧ 4/(3*Fintype.card J) ≤ avg (fun i=> decoderScore join D f (s i))))) ≤
      (1152*(Fintype.card J:ℝ)^2/2^n + 2*Real.exp (-(Fintype.card I:ℝ)*(1/(12*Fintype.card J))^2/16)) +
      ((n:ℝ)+1)*n*(β+2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)) := by
  let r : ℝ := Fintype.card J
  have r1 : 1≤ r := by dsimp [r]; exact_mod_cast (Fintype.card_pos (α:=J) : 1≤ Fintype.card J)
  let δ := 1/(12*r)
  have dp : 0<δ := by dsimp [δ]; positivity
  have d1 : δ≤1 := by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
  let T (t : ℝ) := 2*Real.exp (-(Fintype.card I:ℝ)*t^2/16)
  let R := Pair (Option (Fin n))
  let cal (f : Bits n→Bool) (j : R) := ind (η≤|Fourier.transform walsh (signLaw f) (spreadRow j)|)
  let low (f : Bits n→Bool) := ind (hiddenPeak join D f ≤ 17/(12*r))
  have per f : (∑ s : I→Bits n, iid (signLaw f) s * ind (¬(Spread (histogram s) (2*η) ∧
      4/(3*r)≤ avg (fun i=> decoderScore join D f (s i))))) ≤ low f + T δ + ∑ j:R, (cal f j+T η) := by
    let B : Option R → (I→Bits n) → Prop := fun j s => match j with
      | none => avg (fun i=> decoderScore join D f (s i)) < 4/(3*r)
      | some j => 2*η < |avg (fun i=> walsh (spreadRow j) (s i))|
    have cover s : ¬(Spread (histogram s) (2*η) ∧ 4/(3*r)≤ avg (fun i=> decoderScore join D f (s i))) → ∃ j,B j s := by
      intro fail; apply Classical.byContradiction; intro nosuch
      have good (j : Option R) : ¬B j s := fun e => nosuch ⟨j,e⟩
      apply fail
      refine ⟨?_,le_of_not_gt (good none)⟩
      intro i j ne; rw [histogram_mean]
      let ij : R := ⟨(i,j),ne⟩
      have ok : |avg (fun k=> walsh (spreadRow ij) (s k))|≤2*η := le_of_not_gt (good (some ij))
      simpa only [spreadRow_mean] using ok
    have bound := iid_union (signLaw f) (fun z => phaseLaw_nonneg _ z) _ B cover
    rw [Fintype.sum_option] at bound
    apply bound.trans (add_le_add _ (Finset.sum_le_sum (fun j _=>?_)))
    · apply sample_with_exception (signLaw f) (decoderScore join D f) (fun z=> phaseLaw_nonneg _ z) (signLaw_total f)
        (fun z=> by unfold decoderScore ind; split <;> norm_num) δ dp d1 _ _
      intro s bad; change _ < _ at bad; rw [score_mean]
      by_cases e : hiddenPeak join D f≤17/(12*r)
      · exact Or.inl e
      · right; have gap : 17/(12*r)-4/(3*r)=δ := by dsimp [δ]; ring
        linarith [neg_le_abs ((avg (fun i=> decoderScore join D f (s i)))-hiddenPeak join D f),lt_of_not_ge e]
    · apply sample_with_exception (signLaw f) (walsh (spreadRow j)) (fun z=> phaseLaw_nonneg _ z) (signLaw_total f)
        (walsh_abs_le _) η he h1 _ _
      intro s bad; change 2*η < _ at bad
      change η≤|Fourier.transform walsh (signLaw f) (spreadRow j)| ∨ _
      by_cases e : η≤|Fourier.transform walsh (signLaw f) (spreadRow j)|
      · exact Or.inl e
      · right; let μ := Fourier.transform walsh (signLaw f) (spreadRow j)
        change η≤|avg (fun i=> walsh (spreadRow j) (s i))-μ|
        have tri := abs_sub_le (avg (fun i=> walsh (spreadRow j) (s i))) μ 0
        simp only [sub_zero] at tri
        linarith [lt_of_not_ge e]
  have fbound (j : R) : avg (fun f=> cal f j) ≤ β := calibration _ (spreadRow_nz j)
  have sum := avg_mono per
  apply sum.trans
  rw [avg_add,avg_add,avg_const,avg_sum]
  simp_rw [avg_add,avg_const]
  apply add_le_add (add_le_add_left (honest_peak_lower_tail size join D j₀ j₁ ne maximal) _)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _=> add_le_add_left (fbound j) (T η))).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (Fintype.card (Pair (Option (Fin n))):ℝ)*_= _
  rw [spread_row_count]; push_cast; rfl

theorem unstructured_honest_rejection {n m : ℕ} (size : 2^n=4*m)
    {S J : Type*} [Fintype S] [Fintype J] [Nonempty S] [Nonempty J]
    (join : S × J ≃ Bits n) (D : (Bits n→Bool)→S→J) (j₀ j₁ : J) (ne : j₀≠j₁)
    (maximal : ∀ f s j,coefficient f (join (s,j))^2 ≤ coefficient f (join (s,D f s))^2)
    (η : ℝ) (he : 0<η) (h1 : η≤1) :
    avg (fun f => ∑ s : I→Bits n, iid (signLaw f) s *
      ind (¬(Spread (histogram s) (2*η) ∧ 4/(3*Fintype.card J) ≤ avg (fun i=> decoderScore join D f (s i))))) ≤
      (1152*(Fintype.card J:ℝ)^2/2^n + 2*Real.exp (-(Fintype.card I:ℝ)*(1/(12*Fintype.card J))^2/16)) +
      ((n:ℝ)+1)*n*(2/((2:ℝ)^n*η^2)+2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)) := by
  apply unstructured_honest_rejection_of_calibration size join D j₀ j₁ ne maximal η he h1
  intro z nz
  apply (avg_tail_square _ η he).trans
  apply (div_le_div_of_nonneg_right (unstructured_spread_second z nz) (sq_nonneg _)).trans_eq
  rw [div_div]
end
end PeakedCircuits.OracleReduction
end

-- Source module: PeakedCircuits.SubmittedOracle
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Section 6 of arXiv:2510.05262v2. Theorems 6.1 and 6.2 use one Boolean
table for the entire experiment and one phase query per honest sample. In the
code, the inverse coordinate map takes a pair in syndrome, logical order. -/
namespace PeakedCircuits.SubmittedOracle
open OracleReduction
open scoped BigOperators Classical Topology
open Filter
noncomputable section
open Classical
set_option maxHeartbeats 1200000
attribute [local instance] propDecidable

private theorem four_divides_cube (n : ℕ) (hn : 2 ≤ n) : 2^n = 4 * 2^(n-2) := by
  have h : n=(n-2)+2 := by omega
  conv_lhs => rw [h, pow_add]
  ring

/-- Theorem 6.1, equation (67), with constants depending only on k. -/
theorem classical_acceptance {n m k q : ℕ} (hm : 0< m) (hn : 2≤ n)
    (join : Bits m × Bits k ≃+ Bits n) (D : (Bits n→Bool)→Bits m→Bits k)
    (maximal : ∀ f s j, |rawCoeff f (join (s,j))|≤|rawCoeff f (join (s,D f s))|)
    {C : Type*} [Fintype C] (coins : C→ℝ) (hc : ∀c,0≤ coins c) (hc1 : ∑c,coins c=1)
    (tree : C → Tree (Bits n) Bool q) (w : C→(Fin q→Bool)→Bits n→ℝ)
    (hw : ∀c y x,0≤ w c y x) (ht : ∀c y, ∑x,w c y x=1) (τ : ℝ) :
    (∑ c,coins c*avg (fun f => ind (unstructuredAccept join D (w c ((tree c).run f)) τ f))) ≤
      9*((2:ℝ)^k)^3 * (1/(n:ℝ)+τ^2) +
      432*((2:ℝ)^k)^4 * (q+1)/Real.sqrt ((2:ℝ)^n) := by
  have div4 := four_divides_cube n hn
  apply (unstructured_oracle_soundness hm join D maximal div4 coins hc hc1 tree w hw ht τ).trans
  apply (oracle_bound_scale n k _ q div4 τ).trans
  have hp : (0:ℝ)< n := by exact_mod_cast (by omega : 0< n)
  have spread : (1+(n:ℝ)*τ^2)/(n+1) ≤ 1/(n:ℝ)+τ^2 := by
    calc
      _ ≤ (1+(n:ℝ)*τ^2)/n := div_le_div_of_nonneg_left (by positivity) hp (by linarith)
      _ = _ := by field_simp [hp.ne'] <;> ring
  gcongr

private theorem pair_coords {n : ℕ} (z : Bits n) (nz : z≠0) :
    ∃ i : Fin n, ∃ e : {x : Bits n // x i=0} × Bool ≃ Bits n,
      ∀ t, e (t,true) = z+e (t,false) := by
  obtain ⟨i,hi⟩ : ∃ i,z i≠0 := by by_contra! h; exact nz (funext h)
  let X := {x : Bits n // x i=0}
  let F : X × Bool → Bits n := fun (x,b) => if b then z+x.1 else x.1
  have zz : z+z=0 := by funext j; exact CharTwo.add_self_eq_zero _
  have zi : z i=1 := by revert hi; generalize z i = a; rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl <;> norm_num
  have bip : Function.Bijective F := by
    constructor
    · rintro ⟨s,a⟩ ⟨t,b⟩ same
      cases a <;> cases b <;> simp only [F,Bool.false_eq_true,↓reduceIte,add_right_inj] at same ⊢
      · exact Prod.ext (Subtype.ext same) rfl
      · have h := congrFun same i; simp [Pi.add_apply,s.2,t.2,zi] at h
      · have h := congrFun same i; simp [Pi.add_apply,s.2,t.2,zi] at h
      · exact Prod.ext (Subtype.ext same) rfl
    · intro x
      by_cases hx : x i=0
      · exact ⟨(⟨x,hx⟩,false),rfl⟩
      · have hx' : x i=1 := by revert hx; generalize x i=a; rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl <;> norm_num
        have h0 : (z+x) i=0 := by rw [Pi.add_apply,zi,hx']; decide
        exact ⟨(⟨z+x,h0⟩,true),by simp [F,←add_assoc,zz]⟩
  exact ⟨i,Equiv.ofBijective F bip, fun _=> rfl⟩

private def splitBits {X R : Type*} (e : R × Bool ≃ X) :
    (X→Bool) ≃ (R→Bool) × (R→Bool) :=
  (e.symm.arrowCongr (Equiv.refl Bool)).trans
    { toFun := fun f => (fun r=> xor (f (r,false)) (f (r,true)),fun r=> f (r,false))
      invFun := fun p (r,b) => if b then xor (p.2 r) (p.1 r) else p.2 r
      left_inv := by intro f; funext ⟨r,b⟩; cases b <;> cases h:f (r,false) <;> cases h':f (r,true) <;> simp_all
      right_inv := by rintro ⟨g,h⟩; ext r <;> cases h r <;> cases g r <;> simp_all }

private theorem bool_avg_tail {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (η : ℝ) (he : 0<η) (h1 : η≤1) :
    avg (fun g : R→Bool => ind (η≤|avg (fun r=> sign (g r))|)) ≤
    2*Real.exp (-(Fintype.card R:ℝ)*η^2/16) := by
  let p : Bool→ℝ := fun _=>1/2
  have H := sample_hoeffding (I:=R) p sign (fun _ => by dsimp [p]; norm_num)
    (by norm_num [p,Fintype.sum_bool]) (fun b=> by cases b <;> norm_num [sign]) η he h1
  have μ : ∑ b, p b * sign b=0 := by norm_num [Fintype.sum_bool,p,sign]
  rw [μ] at H
  simp only [sub_zero] at H
  convert H using 1
  simp [avg,iid,p,Fintype.card_fun,←Finset.mul_sum,div_eq_inv_mul]

/-- Appendix D.2.2, the oracle part of (68). The correlation of the signs
on disjoint translated pairs is the average of independent fair signs. -/
theorem honest_parity_tail {n : ℕ} (z : Bits n) (nz : z≠0)
    (η : ℝ) (he : 0<η) (h1 : η≤1) :
    avg (fun f => ind (η≤|Fourier.transform walsh (signLaw f) z|)) ≤
      2*Real.exp (-((2:ℝ)^n)*η^2/32) := by
  obtain ⟨i,e,step⟩ := pair_coords z nz
  let R := {x : Bits n // x i=0}
  letI : Nonempty R := ⟨⟨0,rfl⟩⟩
  have zz : z+z=0 := by funext j; exact CharTwo.add_self_eq_zero _
  have row (f : Bits n→Bool) : Fourier.transform walsh (signLaw f) z =
        avg (fun t=> sign ((splitBits e f).1 t)) := by
    have A : Fourier.transform walsh (signLaw f) z=avg (fun u=> sign (f u) * sign (f (z+u))) := by
      rw [signLaw,phase_parity]; simp [avg,card_bits,Complex.mul_re]
    rw [A,←avg_equiv e,avg_prod]
    apply avg_congr; intro t
    change avg (fun b:Bool=> sign (f (e (t,b)))*sign (f (z+e (t,b)))) =
        sign (xor (f (e (t,false))) (f (e (t,true))))
    have back : z+e (t,true) = e (t,false) := by rw [step,←add_assoc,zz,zero_add]
    simp only [avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat,back,←step]
    cases f (e (t,false)) <;> cases f (e (t,true)) <;> norm_num [sign]
  simp_rw [row]
  let F (p : (R→Bool) × (R→Bool)) := ind (η ≤ |avg (fun t=> sign (p.1 t))|)
  change avg (fun f=> F (splitBits e f))≤_
  rw [avg_equiv,avg_prod]
  simp only [F,avg_const]
  have card : 2*(Fintype.card R:ℝ)=(2:ℝ)^n := by
    have h:=Fintype.card_congr e
    rw [Fintype.card_prod,Fintype.card_bool,card_bits] at h
    exact_mod_cast (mul_comm 2 _).trans h
  apply (bool_avg_tail (R:=R) η he h1).trans_eq
  rw [←card]
  congr 2
  ring

/-- Equation (68) with explicit constants for the calibration and sampling tails. -/
theorem honest_rejection_exponential {n m : ℕ} (size : 2^n=4*m)
    {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {S J : Type*} [Fintype S] [Fintype J] [Nonempty S] [Nonempty J]
    (join : S × J ≃ Bits n) (D : (Bits n→Bool)→S→J) (j₀ j₁ : J) (ne : j₀≠j₁)
    (maximal : ∀ f s j,coefficient f (join (s,j))^2 ≤ coefficient f (join (s,D f s))^2)
    (η : ℝ) (he : 0<η) (h1 : η≤1) :
    avg (fun f => ∑ s : I→Bits n, iid (signLaw f) s *
      ind (¬(Spread (histogram s) (2*η) ∧ 4/(3*Fintype.card J) ≤ avg (fun i=> decoderScore join D f (s i))))) ≤
      (1152*(Fintype.card J:ℝ)^2/2^n + 2*Real.exp (-(Fintype.card I:ℝ)*(1/(12*Fintype.card J))^2/16)) +
      ((n:ℝ)+1)*n*(2*Real.exp (-((2:ℝ)^n)*η^2/32)+2*Real.exp (-(Fintype.card I:ℝ)*η^2/16)) := by
  exact unstructured_honest_rejection_of_calibration size join D j₀ j₁ ne maximal η he h1 _
    (fun z nz=> honest_parity_tail z nz η he h1)

/-- Explicit finite-size form of honest quantum easiness. For fixed r=2^k,
the right-hand side tends to zero. No Gaussian approximation is required. -/
theorem honest_acceptance {n : ℕ} (hn : 2≤ n)
    {S J I : Type*} [Fintype S] [Nonempty S] [Fintype J] [Nonempty J]
    [Fintype I] [Nonempty I] [DecidableEq I]
    (join : S × J ≃ Bits n) (D : (Bits n→Bool)→S→J) (j₀ j₁ : J) (ne : j₀≠j₁)
    (maximal : ∀ f s j,coefficient f (join (s,j))^2 ≤ coefficient f (join (s,D f s))^2)
    (large : 6*Fintype.card J≤ n)
    (samples : 256*(n:ℝ)^2*Real.log n ≤ Fintype.card I) :
    avg (fun f => ∑ s : I→Bits n, iid (signLaw f) s *
      ind (¬(Spread (histogram s) (1/(n:ℝ)) ∧ 4/(3*Fintype.card J) ≤ avg (fun i=> decoderScore join D f (s i))))) ≤
      (1152*(Fintype.card J:ℝ)^2+16*(n:ℝ)^4)/(2:ℝ)^n + 6/(n:ℝ)^2 := by
  let x : ℝ := n
  let r : ℝ := Fintype.card J
  let M : ℝ := Fintype.card I
  have one : 1≤ x := by dsimp [x]; exact_mod_cast (by omega : 1≤ n)
  have pos : 0< x := lt_of_lt_of_le zero_lt_one one
  have rp : 0< r := by dsimp [r]; exact_mod_cast Fintype.card_pos
  have big : 6*r≤ x := by dsimp [r,x]; exact_mod_cast large
  have mp : 0≤ M := by dsimp [M]; positivity
  have ep : 0<1/(2*x) := by positivity
  have es : 1/(2*x)≤1 := (div_le_one (by positivity)).2 (by linarith)
  have bound := unstructured_honest_rejection (I:=I) (four_divides_cube n hn) join D j₀ j₁ ne maximal _ ep es
  have tol : 2*(1/(2*x))=1/(n:ℝ) := by change 2*(1/(2*x))=1/x; field_simp
  rw [tol] at bound
  simp only [neg_mul] at bound
  apply bound.trans
  change 1152*r^2/(2:ℝ)^n + 2*Real.exp (-(M*(1/(12*r))^2)/16) +
      (x+1)*x*(2/((2:ℝ)^n*(1/(2*x))^2)+2*Real.exp (-(M*(1/(2*x))^2)/16)) ≤ _
  have E : Real.exp (-(M*(1/(2*x))^2)/16) ≤ 1/x^4 := by
    have H : 4*Real.log x≤ (M*(1/(2*x))^2)/16 := by
      change 256*x^2*Real.log x≤ M at samples
      rw [show M*(1/(2*x))^2/16=M/(64*x^2) by field_simp [pos.ne']; ring <;> simp]
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [samples]
    calc
      _ ≤ Real.exp (-(4*Real.log x)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg,show 4*Real.log x=Real.log (x^4) by rw [Real.log_pow]; norm_num,Real.exp_log (by positivity)]; ring
  have fac : 1/(2*x) ≤ 1/(12*r) := by apply one_div_le_one_div_of_le (by positivity); linarith
  have Es : Real.exp (-(M*(1/(12*r))^2)/16) ≤ 1/x^4 := by
    apply le_trans _ E; apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep.le fac 2) mp
    linarith
  have ncast : (n:ℝ) = x := rfl
  have rcast : (Fintype.card J:ℝ)=r := rfl
  rw [ncast,rcast]
  have var : 2/((2:ℝ)^n*(1/(2*x))^2)=8*x^2/(2:ℝ)^n := by field_simp <;> ring
  rw [var]
  have nr : 0 ≤ 8*x^2/(2:ℝ)^n + 2*(1/x^4) := by positivity
  have xx : (x+1)*x ≤ 2*x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) pos.le]
  calc
    _ ≤ 1152*r^2/(2:ℝ)^n + 2*(1/x^4) + (x+1)*x*(8*x^2/(2:ℝ)^n+2*(1/x^4)) := by gcongr
    _ ≤ 1152*r^2/(2:ℝ)^n + 2*(1/x^4) + (2*x^2)*(8*x^2/(2:ℝ)^n+2*(1/x^4)) := by gcongr
    _ ≤ _ := by
      have x2 : 1≤ x^2 := one_le_pow₀ one
      have inv : 1/x^4 ≤ 1/x^2 := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.mpr x2) (sq_nonneg x)]
      calc
        _ = (1152*r^2+16*x^4)/(2:ℝ)^n + (2*(1/x^4)+4*(1/x^2)) := by field_simp <;> ring
        _ ≤ _ := by linarith only [inv, show 6/x^2=6*(1/x^2) by ring]

/-- The error envelope above is o(1) at fixed logical width. -/
theorem honest_error_tends_to_zero (r : ℝ) : Tendsto (fun n : ℕ =>
    (1152*r^2+16*(n:ℝ)^4)/(2:ℝ)^n+6/(n:ℝ)^2) atTop (𝓝 0) := by
  have A := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop (1152*r^2)
  have B := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<2)).const_mul 16
  have C := ((tendsto_pow_atTop (α:=ℝ) (by decide : 2≠0)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (6:ℝ)
  convert (A.add B).add C using 1
  · ext n
    simp only [Function.comp_apply]
    ring
  · norm_num

/- Sections 6.3 and 6.4. These are the submitted efficient-decoder experiments. -/
export OracleReduction (coordinate_decoder private_decoder_bound private_decoder_honest
  public_decoder_bound public_decoder_honest oracle_constant_success_queries)
end
end PeakedCircuits.SubmittedOracle
end


set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section
namespace HiddenCodeSampling

/-- Each honest run uses one phase-oracle gate and two layers of `n` Hadamards. -/
theorem honestCircuit_gate_count :
    ∀ n : ℕ, oracleCalls (honestCircuit n) = 1 ∧ (honestCircuit n).length = 2 * n + 1 := by
  intro n
  constructor
  · simp [oracleCalls, honestCircuit, List.countP_cons, Function.comp_def, Gate.isOracle]
  · simp [honestCircuit, Nat.two_mul, Nat.add_assoc]

end HiddenCodeSampling
end

section
namespace HiddenCodeSampling
namespace FourierCircuit

noncomputable section
open scoped BigOperators

private abbrev scale : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)

/-- The matrix entry of the Hadamard transform on a subset of coordinates.
Untouched coordinates contribute the identity matrix. -/
private def kernel {n : ℕ} (S : Finset (Fin n)) (y x : Fin n → ZMod 2) : ℂ :=
  ∏ i, if i ∈ S then scale * (chi (x i * y i) : ℂ) else if x i = y i then 1 else 0

/-- One Hadamard extends a partial transform to a fresh coordinate. -/
private theorem kernel_step {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (fresh : i ∉ S)
    (y x : Fin n → ZMod 2) :
    scale * (∑ b : ZMod 2, (chi (x i * b) : ℂ) * kernel S y (Function.update x i b)) =
      kernel (insert i S) y x := by
  classical
  let rest : ℂ := ∏ j ∈ (Finset.univ.erase i),
    if j ∈ S then scale * (chi (x j * y j) : ℂ) else if x j = y j then 1 else 0
  have upd (b : ZMod 2) : kernel S y (Function.update x i b) =
      (if b = y i then 1 else 0) * rest := by
    unfold kernel
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [fresh, if_false, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have ins : kernel (insert i S) y x = (scale * (chi (x i * y i) : ℂ)) * rest := by
    unfold kernel
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Finset.mem_insert_self, if_true]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  rw [ins]
  simp_rw [upd]
  simp [ite_mul, mul_ite, mul_assoc]

private def transform {n : ℕ} (S : Finset (Fin n)) (ψ : QState n) : QState n :=
  fun x => ∑ y, ψ y * kernel S y x

private theorem transform_empty {n : ℕ} (ψ : QState n) : transform ∅ ψ = ψ := by
  classical
  funext x
  have hk (y : Fin n → ZMod 2) : kernel ∅ y x = if x = y then 1 else 0 := by
    simp [kernel, Finset.prod_boole, funext_iff]
  simp [transform, hk, mul_ite]

private theorem transform_step {n : ℕ} (f : (Fin n → ZMod 2) → ℤˣ)
    (ψ : QState n) (S : Finset (Fin n)) (i : Fin n) (fresh : i ∉ S) :
    (Gate.hadamard i).apply f (transform S ψ) = transform (insert i S) ψ := by
  classical
  funext x
  change scale * (∑ b : ZMod 2, (chi (x i * b) : ℂ) *
    ∑ y, ψ y * kernel S y (Function.update x i b)) = ∑ y, ψ y * kernel (insert i S) y x
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← kernel_step S i fresh y x, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem partial_layer {n : ℕ} (f : (Fin n → ZMod 2) → ℤˣ)
    (ψ : QState n) (l : List (Fin n)) (hl : l.Nodup) :
    (l.map Gate.hadamard).foldl (fun state g => g.apply f state) ψ = transform l.toFinset ψ := by
  classical
  induction l using List.reverseRecOn with
  | nil => simpa only [List.map_nil, List.foldl_nil, List.toFinset_nil] using (transform_empty ψ).symm
  | append_singleton l i ih =>
    have fresh : i ∉ l.toFinset := by
      simpa using (List.nodup_append'.mp hl).2.2.symm (by simp : i ∈ [i])
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih hl.of_append_left]
    have hs : (l ++ [i]).toFinset = insert i l.toFinset := by ext j; simp [or_comm]
    rw [hs]
    exact transform_step f ψ l.toFinset i fresh

private theorem chi_addition (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> norm_num [chi]
  decide

private theorem chi_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ZMod 2) :
    chi (∑ j ∈ s, a j) = ∏ j ∈ s, chi (a j) := by
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert j s hj ih => rw [Finset.sum_insert hj, chi_addition, ih, Finset.prod_insert hj]

private theorem kernel_full {n : ℕ} (y x : Fin n → ZMod 2) :
    kernel Finset.univ y x = scale ^ n * (chi (dot y x) : ℂ) := by
  simp only [kernel, Finset.mem_univ, if_true, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [dot, chi_sum, Complex.ofReal_prod]
  simp_rw [mul_comm (x _) (y _)]

/-- Applying a complete Hadamard layer gives the normalized binary Fourier transform. -/
theorem hadamard_layer {n : ℕ} (f : (Fin n → ZMod 2) → ℤˣ) (ψ : QState n)
    (x : Fin n → ZMod 2) :
    ((List.finRange n).map Gate.hadamard).foldl (fun state g => g.apply f state) ψ x =
      ((Real.sqrt 2)⁻¹ : ℂ) ^ n * ∑ y, ψ y * (chi (dot y x) : ℂ) := by
  rw [partial_layer f ψ _ (List.nodup_finRange n)]
  have hs : (List.finRange n).toFinset = Finset.univ := by ext; simp [List.mem_finRange]
  rw [hs]
  simp only [transform, kernel_full, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem prepare {n : ℕ} (f : (Fin n → ZMod 2) → ℤˣ) :
    ((List.finRange n).map Gate.hadamard).foldl (fun state g => g.apply f state) (zeroState n) =
      fun _ => scale ^ n := by
  classical
  funext x
  rw [hadamard_layer]
  simp [zeroState, ite_mul, dot, chi]

/-- The complex amplitude of the ledger's explicit honest circuit is the ledger's real
Fourier coefficient, with the same sign and normalization. -/
theorem honest_amplitude {k m : ℕ} (f : BoolOracle k m) (x : RawVec k m) :
    runCircuit f (honestCircuit (k + m)) x = (fourierCoeff f x : ℂ) := by
  classical
  unfold runCircuit honestCircuit
  rw [List.foldl_append, List.foldl_append, prepare]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hadamard_layer]
  simp only [Gate.apply, fourierCoeff, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sum]
  have hscale : scale * scale = (2 : ℂ)⁻¹ := by
    have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    rw [← h, mul_inv]
  have hpow : scale ^ (k + m) * scale ^ (k + m) = ((2 : ℂ) ^ (k + m))⁻¹ := by
    rw [← mul_pow, hscale, inv_pow]
  rw [← hpow]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The probability of measuring a single string is its squared Fourier coefficient. -/
theorem honest_output_probability {k m : ℕ} (f : BoolOracle k m) (x : RawVec k m) :
    outProb f (honestCircuit (k + m)) x = fourierProb f x := by
  rw [outProb, honest_amplitude, Complex.normSq_ofReal, fourierProb, pow_two]

/-- The probability of an entire batch is the product of the Fourier probabilities. -/
theorem honest_batch_probability {k m M : ℕ} (f : BoolOracle k m) (xs : Fin M → RawVec k m) :
    honestBatchProb f xs = ∏ i, fourierProb f (xs i) := by
  unfold honestBatchProb
  simp_rw [honest_output_probability]

end
end FourierCircuit
end HiddenCodeSampling
end

section
namespace HiddenCodeSampling.HonestCoordinates
open PeakedCircuits.OracleReduction
noncomputable section

/-- The local inverse coordinate map takes syndrome followed by logical outcome. -/
def join {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) :
    Bits m × Bits k ≃+ Bits (k + m) where
  toFun p := rawOf T p.2 p.1
  invFun x := (syndOf T x, labelOf T x)
  left_inv := by
    rintro ⟨s, j⟩
    apply Prod.ext <;> funext i
    · simp only [syndOf, rawOf, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Fin.append_right]
    · simp only [labelOf, rawOf, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Fin.append_left]
  right_inv := by
    intro x
    have h (v : RawVec k m) : Fin.append (fun i => v (Fin.castAdd m i))
        (fun i => v (Fin.natAdd k i)) = v := by
      funext i
      exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i
    change rawOf T (labelOf T x) (syndOf T x) = x
    have undo : Fin.append (labelOf T x) (syndOf T x) = (T.val.mulVec x) := h _
    rw [rawOf, undo, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  map_add' := by
    rintro ⟨s, j⟩ ⟨t, h⟩
    change rawOf T (j + h) (s + t) = rawOf T j s + rawOf T h t
    unfold rawOf
    rw [← Matrix.mulVec_add]
    apply congrArg _
    funext i
    exact Fin.addCases (fun a => by simp) (fun b => by simp) i

@[simp] theorem join_apply {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) (s : Bits m) (j : Bits k) :
    join T (s,j) = rawOf T j s := rfl

@[simp] theorem join_symm_apply {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) (x : RawVec k m) :
    (join T).symm x = (syndOf T x, labelOf T x) := rfl

/-- False represents +1 and true represents −1. -/
def unitSign : Bool ≃ ℤˣ where
  toFun b := if b then -1 else 1
  invFun u := decide (u = -1)
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

def oracles {k m : ℕ} : (Bits (k+m) → Bool) ≃ BoolOracle k m :=
  (Equiv.refl _).arrowCongr unitSign

@[simp] theorem pm_oracles {k m : ℕ} (f : Bits (k+m) → Bool) (x : Bits (k+m)) :
    pm ((oracles f : BoolOracle k m) x) = sign (f x) := by
  change pm (if f x then -1 else 1) = sign (f x)
  cases f x <;> norm_num [pm, sign]

theorem chi_dot_eq_walsh {n : ℕ} (a b : Bits n) : chi (dot a b) = walsh a b := by
  have h (s : Finset (Fin n)) : sbit (∑ j ∈ s, a j * b j) = ∏ j ∈ s, sbit (a j * b j) := by
    induction s using Finset.induction_on with
    | empty => simp [sbit]
    | insert i s hi ih => rw [Finset.sum_insert hi, sbit_add, ih, Finset.prod_insert hi]
  exact h Finset.univ

theorem fourierCoeff_eq_rawCoeff {k m : ℕ} (f : Bits (k+m) → Bool) (x : RawVec k m) :
    fourierCoeff (oracles f) x = ((2:ℝ)^(k+m))⁻¹ * rawCoeff f x := by
  simp [fourierCoeff, amplitude, pm_oracles, chi_dot_eq_walsh]

theorem fourierProb_eq_signLaw {k m : ℕ} (f : Bits (k+m) → Bool) (x : RawVec k m) :
    fourierProb (oracles f) x = signLaw f x := by
  rw [fourierProb, fourierCoeff_eq_rawCoeff, signLaw, coefficient_mass,
    coefficient, div_pow, Real.sq_sqrt (by positivity)]
  field_simp <;> ring_nf <;> simp

end
end HiddenCodeSampling.HonestCoordinates
end

section
namespace HiddenCodeSampling.HonestTests
open PeakedCircuits.OracleReduction HiddenCodeSampling.HonestCoordinates
noncomputable section

private def support {n : ℕ} (z : Bits n) := Finset.univ.filter fun i => z i ≠ 0

private theorem support_injective {n : ℕ} : Function.Injective (@support n) := by
  intro x y h
  funext j
  have h' : x j ≠ 0 ↔ y j ≠ 0 := by
    simpa [support] using Finset.ext_iff.mp h j
  revert h'
  generalize x j = a
  generalize y j = b
  fin_cases a <;> fin_cases b <;> norm_num

private theorem support_one {n : ℕ} (i : Fin n) :
    support (featureRow (some i)) = {i} := by
  ext j
  by_cases h : j = i <;> simp [support, featureRow, h]

private theorem support_two {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    support (featureRow (some i) + featureRow (some j)) = {i,j} := by
  ext a
  by_cases e : a = i <;> by_cases d : a = j <;> simp_all [support, featureRow]

/-- A nonzero check of weight at most two is the product of two distinct feature rows. -/
private theorem check_rows {n : ℕ} (z : Bits n) (lo : 1 ≤ wt z) (hi : wt z ≤ 2) :
    ∃ i j : Option (Fin n), i ≠ j ∧ z = featureRow i + featureRow j := by
  change 1 ≤ (support z).card at lo
  change (support z).card ≤ 2 at hi
  by_cases one : (support z).card = 1
  · obtain ⟨i,h⟩ := Finset.card_eq_one.mp one
    refine ⟨some i, none, by simp, ?_⟩
    have e : z = featureRow (some i) := support_injective (h.trans (support_one i).symm)
    simpa [featureRow] using e
  · obtain ⟨i,j,ne,h⟩ := Finset.card_eq_two.mp (show (support z).card = 2 by omega)
    exact ⟨some i,some j, by simpa using ne, support_injective (h.trans (support_two i j ne).symm)⟩

private theorem rows_check {n : ℕ} (i j : Option (Fin n)) (ne : i ≠ j) :
    1 ≤ wt (featureRow i + featureRow j) ∧ wt (featureRow i + featureRow j) ≤ 2 := by
  change 1 ≤ (support _).card ∧ (support _).card ≤ 2
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some j =>
      rw [show (@featureRow n none) = 0 by rfl, zero_add, support_one]; simp
  | some i =>
    cases j with
    | none =>
      rw [show (@featureRow n none) = 0 by rfl, add_zero, support_one]; simp
    | some j =>
      have h : i ≠ j := fun e => ne (congrArg some e)
      rw [support_two i j h]; simp [h]

private theorem empirical_features {n M : ℕ} (xs : Fin M → Bits n) (i j : Option (Fin n)) :
    empMean xs (featureRow i + featureRow j) =
      ∑ x, histogram xs x * (feature i x * feature j x) := by
  rw [histogram_mean]
  simp [empMean, avg, chi_dot_eq_walsh, walsh_shift, featureRow_mean]

theorem meanTest_iff_spread {n M : ℕ} (xs : Fin M → Bits n) (τ : ℝ) :
    MeanTest12 τ xs ↔ Spread (histogram xs) τ := by
  constructor
  · intro h i j ne
    rw [← empirical_features]
    exact h _ (rows_check i j ne).1 (rows_check i j ne).2
  · intro h z lo hi
    obtain ⟨i,j,ne,rfl⟩ := check_rows z lo hi
    rw [empirical_features]
    exact h i j ne

theorem peak_iff_score {k m M : ℕ} (pos : 0 < M) (T : GL (Fin (k + m)) (ZMod 2))
    (D : BoolOracle k m → Bits m → Bits k) (f : Bits (k+m) → Bool) (xs : Fin M → Bits (k+m)) :
    PeakVerification T (D (oracles f)) xs ↔
      4 / (3 * (2:ℝ)^k) ≤ avg (fun i => decoderScore (join T).toEquiv (fun g => D (oracles g)) f (xs i)) := by
  classical
  have h (i : Fin M) : decoderScore (join T).toEquiv (fun g => D (oracles g)) f (xs i) =
      (if labelOf T (xs i) = D (oracles f) (syndOf T (xs i)) then 1 else 0 : ℝ) := by
    by_cases ok : labelOf T (xs i) = D (oracles f) (syndOf T (xs i)) <;>
      simp [decoderScore, PeakedCircuits.OracleReduction.ind, join, ok]
  simp only [avg, h, Fintype.card_fin]
  rw [le_div_iff₀ (by exact_mod_cast pos : (0:ℝ) < M)]
  unfold PeakVerification peakCount
  simp

end
end HiddenCodeSampling.HonestTests
end

section
namespace HiddenCodeSampling.HonestAcceptance
open HiddenCodeSampling.HonestCoordinates HiddenCodeSampling.HonestTests
open PeakedCircuits.OracleReduction
open Filter
open scoped Topology

noncomputable section

/-- The public maximum-likelihood condition gives exactly the maximization needed by the
finite rejection bound, including every tie rule. -/
theorem maximal {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2))
    (D : BoolOracle k m → Bits m → Bits k) (hD : IsMLDecoderRule T D)
    (f : Bits (k+m) → Bool) (s : Bits m) (j : Bits k) :
    coefficient f (join T (s,j)) ^ 2 ≤ coefficient f (join T (s,D (oracles f) s)) ^ 2 := by
  have h := hD (oracles f) s j
  simp only [fourierProb_eq_signLaw, signLaw, coefficient_mass] at h
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^(k+m))).mp h

private def localAccept {k m M : ℕ} (T : GL (Fin (k+m)) (ZMod 2))
    (D : BoolOracle k m → Bits m → Bits k) (τ : ℝ) (g : Bits (k+m) → Bool)
    (s : Fin M → Bits (k+m)) :=
  Spread (histogram s) τ ∧ 4/(3*(2:ℝ)^k) ≤
    avg (fun i => decoderScore (join T).toEquiv (fun f => D (oracles f)) g (s i))

private theorem probability_complement {k m M : ℕ} (hM : 0 < M) (τ : ℝ)
    (T : GL (Fin (k+m)) (ZMod 2)) (D : BoolOracle k m → Bits m → Bits k) :
    honestAcceptProb M τ T D +
      avg (fun f => ∑ s : Fin M → Bits (k+m), iid (signLaw f) s *
        PeakedCircuits.OracleReduction.ind (¬ localAccept T D τ f s)) = 1 := by
  classical
  change (avg (fun f : BoolOracle k m => ∑ xs : Fin M → RawVec k m,
    honestBatchProb f xs * HiddenCodeSampling.ind (Accepts τ T (D f) xs))) + _ = _
  rw [← avg_equiv oracles, ← avg_add]
  trans avg (fun _ : Bits (k+m) → Bool => (1:ℝ))
  · apply avg_congr
    intro f
    rw [← Finset.sum_add_distrib, ← iid_total (I:=Fin M) (signLaw f) (signLaw_total f)]
    apply Finset.sum_congr rfl
    intro xs _
    have tests : Accepts τ T (D (oracles f)) xs ↔ localAccept T D τ f xs :=
      and_congr (meanTest_iff_spread xs τ) (peak_iff_score hM T D f xs)
    have law : honestBatchProb (oracles f : BoolOracle k m) xs = iid (signLaw f) xs := by
      rw [FourierCircuit.honest_batch_probability]
      simp only [fourierProb_eq_signLaw, iid]
    rw [law, propext tests]
    by_cases ok : localAccept T D τ f xs <;>
      simp [HiddenCodeSampling.ind, PeakedCircuits.OracleReduction.ind, ok]
  · exact avg_const 1

/-- Finite-size acceptance for the ledger's exact honest verifier and circuit. -/
theorem finite {k m M : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ k+m) (hM : 0 < M)
    (T : GL (Fin (k+m)) (ZMod 2)) (D : BoolOracle k m → Bits m → Bits k)
    (hD : IsMLDecoderRule T D) (large : 6 * 2^k ≤ k+m)
    (samples : 256 * ((k+m:ℕ):ℝ)^2 * Real.log (k+m:ℕ) ≤ (M:ℝ)) :
    1 - ((1152*((2:ℝ)^k)^2 + 16*((k+m:ℕ):ℝ)^4)/(2:ℝ)^(k+m) + 6/((k+m:ℕ):ℝ)^2)
      ≤ honestAcceptProb M (1/((k+m:ℕ):ℝ)) T D := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let j₀ : Bits k := 0
  let j₁ : Bits k := fun _ => 1
  have ne : j₀ ≠ j₁ := by
    intro e
    have hi := congrFun e (⟨0,hk⟩ : Fin k)
    change (0 : ZMod 2) = 1 at hi
    exact zero_ne_one hi
  have bound := PeakedCircuits.SubmittedOracle.honest_acceptance (I:=Fin M) hn
    (join T).toEquiv (fun f => D (oracles f)) j₀ j₁ ne (maximal T D hD)
    (by simpa [card_bits] using large) (by simpa using samples)
  have total := probability_complement hM (1/((k+m:ℕ):ℝ)) T D
  simp only [card_bits, Nat.cast_pow, Nat.cast_ofNat] at bound
  unfold localAccept at total
  linarith

/-- The honest-easiness conjunct of the ledger's Theorem 6.2, with the explicit witness 256. -/
theorem honest_clause (k : ℕ) (hk : 1 ≤ k) :
    ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ (T : GL (Fin (k + m)) (ZMod 2)) (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2),
        IsMLDecoderRule T Dec →
        1 - ε ≤ honestAcceptProb (sampleSize C (k + m)) (1 / ((k + m : ℕ) : ℝ)) T Dec := by
  refine ⟨256, ?_⟩
  intro C hC ε hε
  have tail := (tendsto_order.mp (PeakedCircuits.SubmittedOracle.honest_error_tends_to_zero ((2:ℝ)^k))).2 ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 tail
  refine ⟨max N (6*2^k+2), ?_⟩
  intro m hm T D hD
  have hn : 2 ≤ k+m := by omega
  have large : 6*2^k ≤ k+m := by omega
  have err := hN (k+m) (by omega)
  have logpos : 0 < Real.log ((k+m:ℕ):ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k+m by omega))
  have samples : 256 * ((k+m:ℕ):ℝ)^2 * Real.log (k+m:ℕ) ≤ (sampleSize C (k+m) : ℝ) := by
    calc
      _ ≤ C * ((k+m:ℕ):ℝ)^2 * Real.log (k+m:ℕ) := by gcongr
      _ ≤ _ := Nat.le_ceil _
  have positive : 0 < sampleSize C (k+m) := by
    have hn' : (0:ℝ) < (k+m:ℕ) := by exact_mod_cast (show 0 < k+m by omega)
    have h : (0:ℝ) < (sampleSize C (k+m):ℝ) := lt_of_lt_of_le (by positivity) samples
    exact_mod_cast h
  apply le_trans _ (finite hk hn positive T D hD large samples)
  linarith

end
end HiddenCodeSampling.HonestAcceptance
end

section
namespace HiddenCodeSampling.ClassicalAcceptance
open PeakedCircuits.OracleReduction HiddenCodeSampling.HonestCoordinates HiddenCodeSampling.HonestTests
open Filter
open scoped Topology
noncomputable section

/-- Run an early-stopping tree for exactly the query budget, padding after it stops. -/
def padded {V O : Type} [Inhabited V] :
    (q : ℕ) → QueryTree V ℤˣ O → Tree V Bool q
  | 0, _ => .stop
  | q+1, .done o => .ask default (fun _ => padded q (.done o))
  | q+1, .query v next => .ask v (fun b => padded q (next (unitSign b)))

/-- Read the original output from a fixed-length answer transcript.
The default continuation only matters on transcripts inconsistent with the query budget. -/
def replay {V O : Type} :
    (q : ℕ) → QueryTree V ℤˣ O → (Fin q → Bool) → O
  | 0, t, _ => t.run (fun _ => 1)
  | _+1, .done o, _ => o
  | q+1, .query _ next, y => replay q (next (unitSign (y 0))) (Fin.tail y)

theorem replay_run {V O : Type} [Inhabited V] (q : ℕ)
    (t : QueryTree V ℤˣ O) (g : V → Bool) (hq : t.numQueries (fun v => unitSign (g v)) ≤ q) :
    replay q t ((padded q t).run g) = t.run (fun v => unitSign (g v)) := by
  induction q generalizing t with
  | zero =>
    cases t with
    | done o => rfl
    | query v next => simp [QueryTree.numQueries] at hq
  | succ q ih =>
    cases t with
    | done o => rfl
    | query v next =>
      apply ih (next (unitSign (g v)))
      simp only [QueryTree.numQueries] at hq
      omega

private theorem verifier {k m M : ℕ} (hM : 0 < M) (τ : ℝ) (T : GL (Fin (k+m)) (ZMod 2))
    (D : BoolOracle k m → Bits m → Bits k) (f : Bits (k+m) → Bool) (xs : Fin M → Bits (k+m)) :
    Accepts τ T (D (oracles f)) xs ↔
      unstructuredAccept (join T) (fun g => D (oracles g)) (histogram xs) τ f := by
  unfold Accepts unstructuredAccept
  rw [meanTest_iff_spread, peak_iff_score hM T D f xs]
  unfold batchHit
  rw [histogram_mean]
  apply and_congr_right
  intro _
  have h (i : Fin M) : decoderScore (join T).toEquiv (fun g => D (oracles g)) f (xs i) =
      PeakedCircuits.OracleReduction.ind (D (oracles f) ((join T).symm (xs i)).1 = ((join T).symm (xs i)).2) := by
    unfold decoderScore
    congr 1
    exact propext eq_comm
  simp_rw [h]

private theorem probability {k m M q : ℕ} (hM : 0 < M) (τ : ℝ)
    (T : GL (Fin (k+m)) (ZMod 2)) (D : BoolOracle k m → Bits m → Bits k)
    {Ω : Type} [Fintype Ω] (P : ClassicalProver Ω k m M) (hq : P.QueryBounded q) :
    classicalAcceptProb τ T D P = ∑ w, P.weight w * avg (fun g =>
      PeakedCircuits.OracleReduction.ind (unstructuredAccept (join T) (fun f => D (oracles f))
        (histogram (replay q (P.tree w) ((padded q (P.tree w)).run g))) τ g)) := by
  classical
  change avg (fun f : BoolOracle k m => ∑ w, P.weight w *
    HiddenCodeSampling.ind (Accepts τ T (D f) ((P.tree w).run f))) = _
  rw [← avg_equiv oracles, avg_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [avg_scale]
  congr 1
  apply avg_congr
  intro f
  rw [replay_run q (P.tree w) f (hq w (oracles f))]
  rw [propext (verifier hM τ T D f ((P.tree w).run (oracles f)))]
  rfl

/-- A finite bound, uniform over sample size and all randomized classical provers. -/
theorem finite {k m M q : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hM : 1 ≤ M) (τ : ℝ)
    (T : GL (Fin (k+m)) (ZMod 2)) (D : BoolOracle k m → Bits m → Bits k) (hD : IsMLDecoderRule T D)
    {Ω : Type} [Fintype Ω] (P : ClassicalProver Ω k m M) (hq : P.QueryBounded q) :
    classicalAcceptProb τ T D P ≤ 9*((2:ℝ)^k)^3*(1/((k+m:ℕ):ℝ)+τ^2) +
      432*((2:ℝ)^k)^4*((q:ℝ)+1)/Real.sqrt ((2:ℝ)^(k+m)) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  rw [probability hM τ T D P hq]
  refine PeakedCircuits.SubmittedOracle.classical_acceptance hm (by omega) (join T)
    (fun f => D (oracles f)) ?_ P.weight P.weight_nonneg P.weight_sum
    (fun w => padded q (P.tree w)) (fun w y => histogram (replay q (P.tree w) y)) ?_ ?_ τ
  · intro f s j
    have h := HonestAcceptance.maximal T D hD f s j
    simp only [coefficient, div_pow, Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^(k+m))] at h
    exact sq_le_sq.mp ((div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<2^(k+m))).mp h)
  · intro w y x
    unfold histogram avg PeakedCircuits.OracleReduction.ind
    positivity
  · intro w y
    simpa [avg_const] using histogram_mean (replay q (P.tree w) y) (fun _ => (1:ℝ))

/-- The classical soundness estimate in the platform's exact Theorem 6.1 form. -/
theorem soundness_clause (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ m M : ℕ, 1 ≤ m → 1 ≤ M → ∀ τ : ℝ, 0 < τ → τ < 1 →
      ∀ (T : GL (Fin (k + m)) (ZMod 2)) (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2),
        IsMLDecoderRule T Dec →
        ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
          classicalAcceptProb τ T Dec P ≤
            C * (1 / ((k + m : ℕ) : ℝ) + τ ^ 2 +
              ((q : ℝ) + 1) / Real.sqrt ((2 : ℝ) ^ (k + m))) := by
  let a := 9*((2:ℝ)^k)^3
  let b := 432*((2:ℝ)^k)^4
  refine ⟨max a b, ?_⟩
  intro m M hm hM τ _ _ T D hD q Ω _ P hq
  apply (finite hk hm hM τ T D hD P hq).trans
  let x : ℝ := 1/((k+m:ℕ):ℝ) + τ^2
  let y : ℝ := ((q:ℝ)+1)/Real.sqrt ((2:ℝ)^(k+m))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  calc
    _ = a*x + b*y := by dsimp [x,y,a,b]; ring
    _ ≤ max a b*x + max a b*y := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left a b) hx)
      (mul_le_mul_of_nonneg_right (le_max_right a b) hy)
    _ = _ := (mul_add _ _ _).symm

/-- At constant success and tolerance 1/n the query count is at least a constant times √(2ⁿ). -/
theorem hardness_clause (k : ℕ) (hk : 1 ≤ k) :
    ∀ p₀ : ℝ, 0 < p₀ → ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ M : ℕ, 1 ≤ M →
      ∀ (T : GL (Fin (k + m)) (ZMod 2)) (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2),
        IsMLDecoderRule T Dec →
        ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
          p₀ ≤ classicalAcceptProb (1 / ((k + m : ℕ) : ℝ)) T Dec P →
          c * Real.sqrt ((2 : ℝ) ^ (k + m)) ≤ (q : ℝ) := by
  let a := 9*((2:ℝ)^k)^3
  let b := 432*((2:ℝ)^k)^4
  have bp : 0 < b := by dsimp [b]; positivity
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1
  have sqrt_pow (n : ℕ) : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have base : (1:ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have sqroot : Tendsto (fun n : ℕ => Real.sqrt ((2:ℝ)^n)) atTop atTop := by
    simpa only [sqrt_pow] using tendsto_pow_atTop_atTop_of_one_lt base
  have tends : Tendsto (fun n : ℕ => a*(1/(n:ℝ)+(1/(n:ℝ))^2) +
      b/Real.sqrt ((2:ℝ)^n)) atTop (𝓝 0) := by
    simpa using ((inv.add (inv.pow 2)).const_mul a).add (sqroot.const_div_atTop b)
  intro p hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp tends).2 (p/2) (by positivity))
  refine ⟨p/(2*b), by positivity, max 1 N, ?_⟩
  intro m hm M hM T D hD q Ω _ P hq success
  have tail := (hN (k+m) (by omega)).le
  have sound := success.trans (finite hk (by omega) hM _ T D hD P hq)
  let s := Real.sqrt ((2:ℝ)^(k+m))
  have sp : 0 < s := by dsimp [s]; positivity
  change a * _ + b/s ≤ _ at tail
  change p ≤ a * _ + b*((q:ℝ)+1)/s at sound
  have h : p/2 ≤ b*(q:ℝ)/s := by
    rw [mul_add b (q:ℝ) 1, mul_one, add_div] at sound
    linarith
  have h' := (le_div_iff₀ sp).mp h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*b)]
  linarith

end
end HiddenCodeSampling.ClassicalAcceptance
end

section
namespace HiddenCodeSampling.StructuredCoordinates
open PeakedCircuits.OracleReduction HiddenCodeSampling.HonestCoordinates
noncomputable section

def block {k m : ℕ} : Bits k × Bits m ≃+ Bits (k+m) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd m i), fun i => x (Fin.natAdd k i))
  left_inv := fun p => Prod.ext (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2))
  right_inv x := funext (Fin.addCases (fun _ => Fin.append_left _ _ _) (fun _ => Fin.append_right _ _ _))
  map_add' _ _ := funext (Fin.addCases (fun _ => by simp) (fun _ => by simp))

def dualChange {n : ℕ} (T : GL (Fin n) (ZMod 2)) : LinearChange n where
  toFun x := T.val.transpose.mulVec x
  invFun x := (T⁻¹).val.transpose.mulVec x
  left_inv x := by dsimp only; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv]; simp
  right_inv x := by dsimp only; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.inv_mul]; simp
  map_add' := Matrix.mulVec_add _

def dualJoin {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) : Bits k × Bits m ≃+ Bits (k+m) :=
  block.trans (dualChange T)

def cols {k m : ℕ} : Matrix (Fin m) (Fin k) (ZMod 2) ≃ (Fin k → Bits m) where
  toFun H i j := H j i
  invFun C i j := C j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrixAction_cols {k m : ℕ} (H : Matrix (Fin m) (Fin k) (ZMod 2)) (b : Bits k) :
    matrixAction (cols H) b = H.mulVec b := by
  funext j
  simp [matrixAction, Matrix.mulVec, dotProduct, Finset.sum_apply, cols, mul_comm]

abbrev period {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :=
  privatePeriod (dualJoin T) (cols H)

def project {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    Bits (k+m) →+ Bits m where
  toFun v := ((dualJoin T).symm v).2 + H.mulVec ((dualJoin T).symm v).1
  map_zero' := by simp
  map_add' u v := by simp [Matrix.mulVec_add]; abel

theorem structOracle_apply {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (g : Bits m → ℤˣ) (v : Bits (k+m)) : structOracle T H g v = g (project T H v) := rfl

theorem project_dualJoin {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (b : Bits k) (u : Bits m) : project T H (dualJoin T (b,u)) = u + H.mulVec b := by
  simp [project]

theorem period_apply {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (d : Bits k) : period T H d = dualJoin T (d,H.mulVec d) := by
  change dualJoin T (d, matrixAction (cols H) d) = _
  rw [matrixAction_cols]

theorem project_surj {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    Function.Surjective (project T H) := fun u => ⟨dualJoin T (0,u), by simp [project_dualJoin]⟩

theorem project_ker {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    (project T H).ker = (period T H).range := by
  ext v
  obtain ⟨⟨b,u⟩,rfl⟩ := (dualJoin T).surjective v
  change project T H (dualJoin T (b,u)) = 0 ↔ ∃ d, period T H d = dualJoin T (b,u)
  rw [project_dualJoin]
  constructor
  · intro h
    refine ⟨b,?_⟩
    rw [period_apply]
    have eq := congrArg (fun v => v + H.mulVec b) h
    simpa [add_assoc, bits_two] using congrArg (fun v => dualJoin T (b,v)) eq.symm
  · rintro ⟨d,hd⟩
    rw [period_apply] at hd
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp ((dualJoin T).injective hd)
    exact bits_two _

def quotientEquiv {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    (Bits (k+m) ⧸ (period T H).range) ≃+ Bits m :=
  (QuotientAddGroup.quotientAddEquivOfEq (project_ker T H).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (project T H) (project_surj T H))

@[simp] theorem quotientEquiv_mk {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (v : Bits (k+m)) : quotientEquiv T H (QuotientAddGroup.mk v) = project T H v := rfl

theorem dual_dot {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (b : Bits k) (u : Bits m)
    (x : Bits (k+m)) : dot (dualJoin T (b,u)) x = dot b (labelOf T x) + dot u (syndOf T x) := by
  change T.val.transpose.mulVec (Fin.append b u) ⬝ᵥ x = _
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp [dot, labelOf, syndOf]

private theorem chi_inj : Function.Injective chi := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [chi]

theorem decoder_iff {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (x : RawVec k m) :
    (∀ d, walsh (period T H d) x = 1) ↔ labelOf T x = linDecoder H (syndOf T x) := by
  rw [coordinate_decoder]
  have left (i : Fin k) : dot (dualJoin T (unitBit i,0)) x = labelOf T x i := by
    rw [dual_dot]
    simp [dot,unitBit,ite_mul]
  have right (i : Fin k) : dot (dualJoin T (0,cols H i)) x = linDecoder H (syndOf T x) i := by
    rw [dual_dot]
    simp [dot,cols,linDecoder,Matrix.mulVec,dotProduct]
  simp only [← chi_dot_eq_walsh,left,right, chi_inj.eq_iff]
  exact funext_iff.symm

/-- Fourier support of the structured sign oracle lies on the stated decoder graph. -/
theorem quantum_support {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (g : Bits m → ℤˣ) (x : RawVec k m) (h : fourierProb (structOracle T H g) x ≠ 0) :
    labelOf T x = linDecoder H (syndOf T x) := by
  apply (decoder_iff T H x).mp
  have coeff : amplitude (fun v => pm (g (project T H v))) x ≠ 0 := by
    intro hz
    apply h
    simp only [fourierProb,fourierCoeff,structOracle_apply,chi_dot_eq_walsh]
    simp [amplitude] at hz
    rw [hz]; simp
  intro d
  apply periodic_support (fun v => pm (g (project T H v))) _ _ _ coeff
  intro v
  have hz : project T H (period T H d) = 0 := by
    change period T H d ∈ (project T H).ker
    rw [project_ker]
    exact ⟨d,rfl⟩
  simp [hz]

theorem ml_rule {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (g : Bits m → ℤˣ) : IsMLDecoder T (structOracle T H g) (linDecoder H) := by
  intro s j
  by_cases e : j = linDecoder H s
  · rw [e]
  · have off : fourierProb (structOracle T H g) (rawOf T j s) = 0 := by
      by_contra hn
      have h := quantum_support T H g (rawOf T j s) hn
      have c := (join T).symm_apply_apply (s,j)
      change (syndOf T (rawOf T j s), labelOf T (rawOf T j s)) = (s,j) at c
      have hs : syndOf T (rawOf T j s) = s := congrArg Prod.fst c
      have hl : labelOf T (rawOf T j s) = j := congrArg Prod.snd c
      exact e (by simpa only [hs,hl] using h)
    rw [off]
    exact sq_nonneg _

end
end HiddenCodeSampling.StructuredCoordinates
end

section
namespace HiddenCodeSampling.StructuredCoordinates
open PeakedCircuits.OracleReduction
noncomputable section

private def flip {n : ℕ} (T : GL (Fin n) (ZMod 2)) : GL (Fin n) (ZMod 2) where
  val := T.val.transpose
  inv := (T⁻¹).val.transpose
  val_inv := by rw [←Matrix.transpose_mul,Units.inv_mul,Matrix.transpose_one]
  inv_val := by rw [←Matrix.transpose_mul,Units.mul_inv,Matrix.transpose_one]

private def flipEquiv (n : ℕ) : Equiv.Perm (GL (Fin n) (ZMod 2)) where
  toFun := flip
  invFun := flip
  left_inv _ := Units.ext rfl
  right_inv _ := Units.ext rfl

private def additive {n : ℕ} : (Bits n ≃ₗ[ZMod 2] Bits n) ≃ LinearChange n where
  toFun e := e.toAddEquiv
  invFun e := { e with map_smul' := by
                         intro a x
                         fin_cases a <;> simp }
  left_inv _ := LinearEquiv.ext (fun _ => rfl)
  right_inv _ := AddEquiv.ext (fun _ => rfl)

/-- Uniform invertible matrices in the ledger induce uniform additive coordinate changes
in the local period experiment. -/
def dualChanges (n : ℕ) : GL (Fin n) (ZMod 2) ≃ LinearChange n :=
  (flipEquiv n).trans (Matrix.GeneralLinearGroup.toLin.toEquiv.trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Bits n)).toEquiv.trans additive))

@[simp] theorem dualChanges_apply {n : ℕ} (T : GL (Fin n) (ZMod 2)) :
    dualChanges n T = dualChange T := AddEquiv.ext (fun _ => rfl)

theorem public_period {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    period T H = (dualChange T).toAddMonoidHom.comp (privatePeriod block (cols H)) := by
  ext d
  rfl

end
end HiddenCodeSampling.StructuredCoordinates
end

section
namespace HiddenCodeSampling.StructuredExperiments
open PeakedCircuits.OracleReduction HiddenCodeSampling.HonestCoordinates
open HiddenCodeSampling.HonestTests HiddenCodeSampling.StructuredCoordinates
open HiddenCodeSampling.ClassicalAcceptance

noncomputable section
open Classical
attribute [local instance] propDecidable

theorem verifier {k m M : ℕ} (hm : 0 < M) (τ : ℝ)
    (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) (xs : Fin M → RawVec k m) :
    Accepts τ T (linDecoder H) xs ↔ Spread (histogram xs) τ ∧
      4/(3*(2:ℝ)^k) ≤ peakMass (period T H) (histogram xs) := by
  unfold Accepts
  rw [meanTest_iff_spread]
  apply and_congr_right
  intro _
  have peak := peak_iff_score hm T (fun _ => linDecoder H) (fun _ => false) xs
  rw [peak,peakMass,histogram_mean]
  have h (i : Fin M) : decoderScore (join T).toEquiv (fun _ => linDecoder H) (fun _ => false) (xs i) =
      PeakedCircuits.OracleReduction.ind (∀ d, walsh (period T H d) (xs i) = 1) := by
    rw [decoder_iff]
    rfl
  simp only [h]

private def repr {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    Bits m → Bits (k+m) := fun s => ((quotientEquiv T H).symm s).out

private theorem repr_injective {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    Function.Injective (repr T H) := Quotient.out_injective.comp (quotientEquiv T H).symm.injective

private theorem repr_proj {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (v : RawVec k m) : repr T H (project T H v) = periodKey (period T H) v := by
  change ((quotientEquiv T H).symm (quotientEquiv T H (QuotientAddGroup.mk v))).out = _
  rw [AddEquiv.symm_apply_apply]
  rfl

private theorem deterministic {k m q M : ℕ} (hM : 0 < M) (τ : ℝ) (T : GL (Fin (k+m)) (ZMod 2))
    (H : Matrix (Fin m) (Fin k) (ZMod 2)) (t : QueryTree (RawVec k m) ℤˣ (Fin M → RawVec k m))
    (hq : ∀ f, t.numQueries f ≤ q) :
    avg (fun g : Bits m → ℤˣ => HiddenCodeSampling.ind (Accepts τ T (linDecoder H) (t.run (structOracle T H g)))) =
    avg (fun f : Bits (k+m) → Bool =>
      let y := (padded q t).run (fun x => f (periodKey (period T H) x))
      let w := histogram (replay q t y)
      PeakedCircuits.OracleReduction.ind (Spread w τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (period T H) w)) := by
  let e : (Bits m → Bool) ≃ (Bits m → ℤˣ) := (Equiv.refl _).arrowCongr unitSign
  rw [← avg_equiv e, ← avg_injection (repr T H) (repr_injective T H)]
  apply avg_congr
  intro f
  let oracle := fun x => f (periodKey (period T H) x)
  have he : structOracle T H (e (fun s => f (repr T H s))) = fun x => unitSign (oracle x) := by
    funext x
    change unitSign (f (repr T H (project T H x))) = _
    rw [repr_proj]
  dsimp only
  rw [he, replay_run q t oracle (hq _)]
  rw [propext (verifier hM τ T H (t.run (fun x => unitSign (oracle x))))]
  rfl

private theorem same_avg {X : Type} {a b : Fintype X} {p q : X → ℝ} (h : ∀ x, p x=q x) :
    @avg X a p = @avg X b q := by
  cases Subsingleton.elim a b
  exact @avg_congr X a p q h

set_option maxHeartbeats 350000 in
theorem classical_bound {k m q M : ℕ} (hM : 0 < M) (τ : ℝ)
    {A : Type} [Fintype A] [Nonempty A] (T : A → GL (Fin (k+m)) (ZMod 2)) (H : A → Matrix (Fin m) (Fin k) (ZMod 2))
    {Ω : Type} [Fintype Ω] (P : ClassicalProver Ω k m M) (hq : P.QueryBounded q)
    (a : ℝ) (ha : 0 ≤ a) (atom : ∀ d : Bits k, d ≠ 0 → ∀ z, avg (fun h => PeakedCircuits.OracleReduction.ind (period (T h) (H h) d = z)) ≤ a) :
    avg (fun h => avg (fun g : Bits m → ℤˣ => P.successProb (structOracle (T h) (H h) g)
      (Accepts τ (T h) (linDecoder (H h))))) ≤
      9*((2:ℝ)^k)^2 * (a*(2:ℝ)^(k+m)) * ((1+(k+m:ℕ)*τ^2)/((k+m:ℕ)+1))
      + (q.choose 2:ℝ)*((2:ℝ)^k*a) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let B : ℝ := 9*((2:ℝ)^k)^2 * (a*(2:ℝ)^(k+m)) * ((1+(k+m:ℕ)*τ^2)/((k+m:ℕ)+1))
      + (q.choose 2:ℝ)*((2:ℝ)^k*a)
  have each (c : Ω) : avg (fun h => avg (fun g : Bits m → ℤˣ =>
      HiddenCodeSampling.ind (Accepts τ (T h) (linDecoder (H h)) ((P.tree c).run (structOracle (T h) (H h) g))))) ≤ B := by
    let weights := fun y => histogram (replay q (P.tree c) y)
    trans acceptance (padded q (P.tree c)) (fun h => periodKey (period (T h) (H h))) (fun _ _ => Equiv.refl Bool)
      (fun h y => Spread (weights y) τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (period (T h) (H h)) (weights y))
    · apply le_of_eq
      unfold acceptance
      apply avg_congr
      intro h
      have hh := deterministic (q:=q) hM τ (T h) (H h) (P.tree c) (hq c)
      rw [hh]
      apply same_avg
      intro f
      have act : actual (periodKey (period (T h) (H h))) (fun _ => Equiv.refl Bool) f =
          (fun x => f (periodKey (period (T h) (H h)) x)) := by funext x; rfl
      dsimp only [weights]
      rw [act]
    refine period_query_bound (fun h => period (T h) (H h)) a ha atom (padded q (P.tree c))
      (fun _ _ => Equiv.refl Bool) (fun y => histogram (replay q (P.tree c) y)) ?_ ?_ τ
    · intro y x; unfold histogram avg PeakedCircuits.OracleReduction.ind; positivity
    · intro y
      simpa [avg_const] using histogram_mean (replay q (P.tree c) y) (fun _ => (1:ℝ))
  simp only [RandProver.successProb, avg_sum, avg_scale]
  calc
    _ ≤ ∑ c, P.weight c * B := Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (each c) (P.weight_nonneg c))
    _ = _ := by rw [← Finset.sum_mul, P.weight_sum,one_mul]

private def signs {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    ((Bits (k+m) ⧸ (period T H).range) → Bool) ≃ (Bits m → ℤˣ) :=
  (quotientEquiv T H).toEquiv.arrowCongr unitSign

private theorem sign_apply {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (f : (Bits (k+m) ⧸ (period T H).range) → Bool) :
    structOracle T H (signs T H f) = oracles (fun x => f (QuotientAddGroup.mk x)) := by
  funext v
  change unitSign (f ((quotientEquiv T H).symm (quotientEquiv T H (QuotientAddGroup.mk v)))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

def honestProb {k m M : ℕ} (τ : ℝ) (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :=
  avg (fun g : Bits m → ℤˣ => ∑ xs : Fin M → RawVec k m,
    honestBatchProb (structOracle T H g) xs * HiddenCodeSampling.ind (Accepts τ T (linDecoder H) xs))

theorem honest_complement {k m M : ℕ} (hM : 0 < M) (τ : ℝ) {A : Type} [Fintype A] [Nonempty A]
    (T : A → GL (Fin (k+m)) (ZMod 2)) (H : A → Matrix (Fin m) (Fin k) (ZMod 2))
    [∀ h, Fintype (Bits (k+m) ⧸ (period (T h) (H h)).range)] :
    avg (fun h => honestProb (M:=M) τ (T h) (H h)) +
      structuredReject (fun h => period (T h) (H h)) (Fin M) τ = 1 := by
  classical
  unfold structuredReject
  rw [← avg_add]
  trans avg (fun _ : A => (1:ℝ))
  · apply avg_congr
    intro h
    unfold honestProb
    rw [← avg_equiv (signs (T h) (H h)), ← avg_add]
    trans avg (fun _ : (Bits (k+m) ⧸ (period (T h) (H h)).range) → Bool => (1:ℝ))
    · apply avg_congr
      intro f
      rw [← Finset.sum_add_distrib, ← iid_total (I:=Fin M) _ (structured_total _ f)]
      apply Finset.sum_congr rfl
      intro xs _
      rw [sign_apply, FourierCircuit.honest_batch_probability]
      simp only [fourierProb_eq_signLaw]
      have law : (∏ i, signLaw (fun x => f (QuotientAddGroup.mk x)) (xs i)) = iid (structuredLaw _ f) xs := rfl
      rw [law, propext (verifier hM τ (T h) (H h) xs)]
      by_cases good : Spread (histogram xs) τ ∧ 4/(3*(2:ℝ)^k) ≤ peakMass (period (T h) (H h)) (histogram xs) <;>
        simp [HiddenCodeSampling.ind, PeakedCircuits.OracleReduction.ind, good]
    · exact avg_const 1
  · exact avg_const 1

end
end HiddenCodeSampling.StructuredExperiments
end

section
namespace HiddenCodeSampling.StructuredBounds
open PeakedCircuits.OracleReduction HiddenCodeSampling.StructuredCoordinates HiddenCodeSampling.StructuredExperiments
open Filter
open scoped Topology
noncomputable section
open Classical

private theorem private_atoms {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (d : Bits k) (hd : d ≠ 0) (z : RawVec k m) :
    avg (fun H => PeakedCircuits.OracleReduction.ind (period T H d = z)) ≤ (2:ℝ)^k / 2^(k+m) := by
  change avg (fun H => (fun c => PeakedCircuits.OracleReduction.ind (privatePeriod (dualJoin T) c d = z)) (cols H)) ≤ _
  rw [avg_equiv cols (fun c => PeakedCircuits.OracleReduction.ind (privatePeriod (dualJoin T) c d = z))]
  apply (private_atom (dualJoin T) d hd z).trans_eq
  rw [pow_add]
  field_simp

private theorem public_atoms {k m : ℕ} (hk : 1 ≤ k) (H : Matrix (Fin m) (Fin k) (ZMod 2)) (d : Bits k) (hd : d ≠ 0) (z : RawVec k m) :
    avg (fun T => PeakedCircuits.OracleReduction.ind (period T H d = z)) ≤ (2:ℝ)^k / 2^(k+m) := by
  let v : Bits (k+m) := privatePeriod block (cols H) d
  have vne : v ≠ 0 := by
    intro he
    have e : block (d,matrixAction (cols H) d) = block (0,0) := by simpa [v,privatePeriod] using he
    exact hd (congrArg Prod.fst (block.injective e))
  have same (T : GL (Fin (k+m)) (ZMod 2)) : period T H d = dualChanges (k+m) T v := rfl
  simp_rw [same]
  rw [avg_equiv (dualChanges (k+m)) (fun e => PeakedCircuits.OracleReduction.ind (e v=z))]
  have nh : 0 < 2^(k+m) := by positivity
  have r2 : (2:ℝ) ≤ 2^k := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk
  have N2 : (2:ℝ) ≤ 2^(k+m) := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1 ≤ k+m by omega)
  apply (gl_atom ⟨v,vne⟩ z).trans
  rw [card_nz_bits, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat,Nat.cast_one]
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr r2) (show 0 ≤ (2:ℝ)^(k+m)-1 by linarith)]

private theorem finite_envelope (n k q : ℕ) (hn : 1 ≤ n) (τ : ℝ) :
    9*((2:ℝ)^k)^2 * (((2:ℝ)^k/2^n)*2^n) * ((1+n*τ^2)/(n+1)) +
        (q.choose 2:ℝ)*((2:ℝ)^k*((2:ℝ)^k/2^n)) ≤
      9*((2:ℝ)^k)^3 * (1/(n:ℝ)+τ^2) + ((2:ℝ)^k)^2 * ((q:ℝ)^2/2^n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have frac : (1+(n:ℝ)*τ^2)/(n+1) ≤ 1/(n:ℝ)+τ^2 := by
    calc
      _ ≤ (1+(n:ℝ)*τ^2)/n := div_le_div_of_nonneg_left (by positivity) np (by linarith)
      _ = _ := by field_simp <;> ring
  have qc : (q.choose 2:ℝ) ≤ (q:ℝ)^2 := by
    rw [Nat.cast_choose_two]; nlinarith [sq_nonneg (q:ℝ),show 0≤(q:ℝ) by positivity]
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
  calc
    _ ≤ 9*((2:ℝ)^k)^2*((2:ℝ)^k)*(1/(n:ℝ)+τ^2) + (q:ℝ)^2*((2:ℝ)^k*((2:ℝ)^k/2^n)) := by gcongr
    _ = _ := by ring

/-- A common finite bound at every tolerance for the two structured variants. -/
theorem private_classical {k m M q : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (τ : ℝ) (T : GL (Fin (k+m)) (ZMod 2))
    {Ω : Type} [Fintype Ω] (P : ClassicalProver Ω k m M) (hq : P.QueryBounded q) :
    classicalAcceptProbHS τ T P ≤ 9*((2:ℝ)^k)^3*(1/((k+m:ℕ):ℝ)+τ^2) + ((2:ℝ)^k)^2*((q:ℝ)^2/2^(k+m)) := by
  have b := classical_bound hM τ (fun _ => T) id P hq _ (by positivity) (private_atoms T)
  exact b.trans (finite_envelope (k+m) k q (by omega) τ)

theorem public_classical {k m M q : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (τ : ℝ) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    {Ω : Type} [Fintype Ω] (P : ClassicalProver Ω k m M) (hq : P.QueryBounded q) :
    classicalAcceptProbPD τ H P ≤ 9*((2:ℝ)^k)^3*(1/((k+m:ℕ):ℝ)+τ^2) + ((2:ℝ)^k)^2*((q:ℝ)^2/2^(k+m)) := by
  have b := classical_bound hM τ id (fun _ => H) P hq _ (by positivity) (public_atoms hk H)
  exact b.trans (finite_envelope (k+m) k q (by omega) τ)

private def envelope (r : ℝ) (n : ℕ) :=
  (2*(r^2+8*r)) * ((n:ℝ)^4 / 2^n) + 4/(n:ℝ)^2

private theorem envelope_zero (r : ℝ) : Tendsto (envelope r) atTop (𝓝 0) := by
  have a := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<2)).const_mul (2*(r^2+8*r))
  have b := ((tendsto_pow_atTop (α:=ℝ) (by decide : 2≠0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (4:ℝ)
  change Tendsto (fun n : ℕ => (2*(r^2+8*r))*((n:ℝ)^4 / 2^n)+4/(n:ℝ)^2) atTop (𝓝 0)
  simpa [Function.comp_def] using a.add b

private theorem envelope_bound (n k M : ℕ) (hn : 2 ≤ n)
    (samples : 256*(n:ℝ)^2*Real.log n ≤ (M:ℝ)) :
    ((n:ℝ)+1)*n * (((2:ℝ)^k)*(((2:ℝ)^k)/2^n)
      + 2*(2:ℝ)^k/((2:ℝ)^n*(1/(2*(n:ℝ)))^2)
      + 2*Real.exp (-(M:ℝ)*(1/(2*(n:ℝ)))^2/16)) ≤ envelope ((2:ℝ)^k) n := by
  let x : ℝ := n
  let r : ℝ := 2^k
  let N : ℝ := 2^n
  have one : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ n by omega)
  have xp : 0 < x := by linarith
  have Np : 0 < N := by dsimp [N]; positivity
  have rp : 0 < r := by dsimp [r]; positivity
  have expb : Real.exp (-(M:ℝ)*(1/(2*x))^2/16) ≤ 1/x^4 := by
    have e : 4*Real.log x ≤ (M:ℝ)*(1/(2*x))^2/16 := by
      change 256*x^2*Real.log x ≤ M at samples
      rw [show (M:ℝ)*(1/(2*x))^2/16 = M/(64*x^2) by field_simp <;> ring_nf <;> simp]
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [samples]
    calc
      _ ≤ Real.exp (-(4 * Real.log x)) := by apply Real.exp_le_exp.mpr; linarith
      _ = 1/x^4 := by rw [Real.exp_neg,show 4*Real.log x=Real.log (x^4) by rw [Real.log_pow]; norm_num,Real.exp_log (by positivity)]; ring
  change (x+1)*x*(r*(r/N)+2*r/(N*(1/(2*x))^2)+2*Real.exp (-(M:ℝ)*(1/(2*x))^2/16)) ≤ 2*(r^2+8*r)*(x^4/N)+4/x^2
  have evar : 2*r/(N*(1/(2*x))^2) = 8*r*x^2/N := by field_simp; ring
  rw [evar]
  have small : (x+1)*x ≤ 2*x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) xp.le]
  have x2 : 1 ≤ x^2 := one_le_pow₀ one
  calc
    _ ≤ 2*x^2 * (r*(r/N) + 8*r*x^2/N + 2*(1/x^4)) := by gcongr
    _ = 2*r^2*x^2/N + 16*r*x^4/N + 4/x^2 := by field_simp; ring
    _ ≤ 2*r^2*(x^2*x^2)/N + 16*r*x^4/N + 4/x^2 := by gcongr; nlinarith [mul_nonneg (sub_nonneg.mpr x2) (sq_nonneg x)]
    _ = _ := by ring

/-- Uniform finite-size lower bound for either structured honest experiment. -/
theorem honest_finite {k m M : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ k+m) (hM : 0 < M)
    {A : Type} [Fintype A] [Nonempty A] (T : A → GL (Fin (k+m)) (ZMod 2)) (H : A → Matrix (Fin m) (Fin k) (ZMod 2))
    (atom : ∀ d : Bits k, d ≠ 0 → ∀ z, avg (fun h => PeakedCircuits.OracleReduction.ind (period (T h) (H h) d=z)) ≤ (2:ℝ)^k/2^(k+m))
    (samples : 256*((k+m:ℕ):ℝ)^2*Real.log (k+m:ℕ) ≤ (M:ℝ)) :
    1-envelope ((2:ℝ)^k) (k+m) ≤ avg (fun h => honestProb (M:=M) (1/((k+m:ℕ):ℝ)) (T h) (H h)) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  letI (h : A) : Fintype (Bits (k+m) ⧸ (period (T h) (H h)).range) := Fintype.ofFinite _
  let x : ℝ := ((k+m:ℕ):ℝ)
  have xp : 0 < x := by change 0 < ((k+m:ℕ):ℝ); exact_mod_cast (show 0 < k+m by omega)
  have x1 : 1 ≤ x := by change 1 ≤ ((k+m:ℕ):ℝ); exact_mod_cast (show 1 ≤ k+m by omega)
  have h := structured_honest_bound hk (fun h => period (T h) (H h)) _
    (by positivity) atom (Fin M) (1/(2*x)) (by positivity)
    (by apply (div_le_one (by positivity)).mpr; linarith)
  have tol : 2*(1/(2*x)) = 1/((k+m:ℕ):ℝ) := by change 2*(1/(2*x))=1/x; field_simp
  rw [tol] at h
  simp only [Fintype.card_fin] at h
  have le := h.trans (envelope_bound (k+m) k M hn samples)
  have c := honest_complement hM (1/((k+m:ℕ):ℝ)) T H
  linarith

theorem sample_eventually (k : ℕ) (ε : ℝ) (hε : 0 < ε) (C : ℝ) (hC : 256 ≤ C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 ≤ k+m ∧ 0 < sampleSize C (k+m) ∧
      256*((k+m:ℕ):ℝ)^2*Real.log (k+m:ℕ) ≤ (sampleSize C (k+m):ℝ) ∧
      envelope ((2:ℝ)^k) (k+m) ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp (envelope_zero ((2:ℝ)^k))).2 ε hε)
  refine ⟨max N 2,?_⟩
  intro m hm
  have hn : 2 ≤ k+m := by omega
  have logpos : 0 < Real.log ((k+m:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k+m by omega))
  have xs : 256*((k+m:ℕ):ℝ)^2*Real.log (k+m:ℕ) ≤ (sampleSize C (k+m):ℝ) := by
    calc
      _ ≤ C*((k+m:ℕ):ℝ)^2*Real.log (k+m:ℕ) := by gcongr
      _ ≤ _ := Nat.le_ceil _
  have x0 : (0:ℝ) < ((k+m:ℕ):ℝ) := by exact_mod_cast (show 0 < k+m by omega)
  have pos : (0:ℝ) < (sampleSize C (k+m):ℝ) := lt_of_lt_of_le (by positivity) xs
  exact ⟨hn,by exact_mod_cast pos,xs,(hN _ (by omega)).le⟩

theorem sound_constant (k : ℕ) :
    ∃ C : ℝ, ∀ (n q : ℕ) (τ : ℝ), 9*((2:ℝ)^k)^3*(1/n+τ^2) + ((2:ℝ)^k)^2*((q:ℝ)^2/2^n)
      ≤ C*(1/n+τ^2+(q:ℝ)^2/2^n) := by
  let a := 9*((2:ℝ)^k)^3
  let b := ((2:ℝ)^k)^2
  refine ⟨max a b,?_⟩
  intro n q τ
  rw [mul_add (max a b)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left a b) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right a b) (by positivity))

theorem private_honest (k : ℕ) (hk : 1 ≤ k) :
    ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ T : GL (Fin (k+m)) (ZMod 2), 1-ε ≤ honestAcceptProbHS (sampleSize C (k+m)) (1/((k+m:ℕ):ℝ)) T := by
  refine ⟨256,?_⟩
  intro C hC ε hε
  obtain ⟨m₀,hm₀⟩ := sample_eventually k ε hε C hC
  refine ⟨m₀,?_⟩
  intro m hm T
  obtain ⟨hn,pos,samples,err⟩ := hm₀ m hm
  exact (sub_le_sub_left err 1).trans (honest_finite hk hn pos (fun _ => T) id (private_atoms T) samples)

theorem public_honest (k : ℕ) (hk : 1 ≤ k) :
    ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ H : Matrix (Fin m) (Fin k) (ZMod 2), 1-ε ≤ honestAcceptProbPD (sampleSize C (k+m)) (1/((k+m:ℕ):ℝ)) H := by
  refine ⟨256,?_⟩
  intro C hC ε hε
  obtain ⟨m₀,hm₀⟩ := sample_eventually k ε hε C hC
  refine ⟨m₀,?_⟩
  intro m hm H
  obtain ⟨hn,pos,samples,err⟩ := hm₀ m hm
  exact (sub_le_sub_left err 1).trans (honest_finite hk hn pos id (fun _ => H) (public_atoms hk H) samples)

theorem hardness_scaling (k : ℕ) (p : ℝ) (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ q : ℕ,
      p ≤ 9*((2:ℝ)^k)^3*(1/((k+m:ℕ):ℝ)+(1/((k+m:ℕ):ℝ))^2) + ((2:ℝ)^k)^2*((q:ℝ)^2/2^(k+m)) →
      c * Real.sqrt ((2:ℝ)^(k+m)) ≤ (q:ℝ) := by
  let a := 9*((2:ℝ)^k)^3
  let b := ((2:ℝ)^k)^2
  have bp : 0 < b := by dsimp [b]; positivity
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1
  have tends : Tendsto (fun n : ℕ => a*(1/(n:ℝ)+(1/(n:ℝ))^2)) atTop (𝓝 0) := by
    simpa using (inv.add (inv.pow 2)).const_mul a
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp tends).2 (p/2) (by positivity))
  refine ⟨Real.sqrt (p/(2*b)), by positivity, N, ?_⟩
  intro m hm q bound
  let D : ℝ := 2^(k+m)
  have Dp : 0 < D := by dsimp [D]; positivity
  have tail := hN (k+m) (by omega)
  change p ≤ a*(1/((k+m:ℕ):ℝ)+(1/((k+m:ℕ):ℝ))^2)+b*((q:ℝ)^2/D) at bound
  have bnd : p/2 ≤ (b*(q:ℝ)^2)/D := by rw [mul_div_assoc]; linarith
  have sq : (p/(2*b))*D ≤ (q:ℝ)^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0<2*b)]
    linarith [(le_div_iff₀ Dp).mp bnd]
  calc
    _ = Real.sqrt ((p/(2*b))*D) := (Real.sqrt_mul (by positivity) D).symm
    _ ≤ Real.sqrt ((q:ℝ)^2) := Real.sqrt_le_sqrt sq
    _ = _ := Real.sqrt_sq (by positivity)

end
end HiddenCodeSampling.StructuredBounds
end

section
namespace HiddenCodeSampling.StructuredFeatures
noncomputable section
open Classical

theorem verifier {k m M : ℕ} (hM : 1 ≤ M) (τ : ℝ)
    (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) (xs : Fin M → RawVec k m) :
    Accepts τ T (linDecoder H) xs ↔
      ((∀ z : LowChecks (k+m), |∑ i, chi (aliceFeatures T H (xs i) (Sum.inl z))| ≤ τ*(M:ℝ)) ∧
       4/(3*(2:ℝ)^k)*(M:ℝ) ≤ ((Finset.univ.filter fun i => ∀ j, aliceFeatures T H (xs i) (Sum.inr j)=0).card : ℝ)) := by
  classical
  have pos : 0 < (M:ℝ) := by exact_mod_cast hM
  apply and_congr
  · have row (z : Fin (k+m) → ZMod 2) : |empMean xs z| ≤ τ ↔ |∑ i, chi (dot z (xs i))| ≤ τ*(M:ℝ) := by
      rw [empMean,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact ⟨fun h z => (row z.val).mp (h z.val z.property.1 z.property.2),
      fun h z lo hi => (row z).mpr (h ⟨z,lo,hi⟩)⟩
  · have bits (a b : ZMod 2) : a = b ↔ a+b = 0 := by
      constructor
      · rintro rfl; exact CharTwo.add_self_eq_zero _
      · intro h
        calc
          a = (a+b)+b := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
          _ = b := by rw [h,zero_add]
    unfold PeakVerification peakCount
    have eq : (Finset.univ.filter fun i => labelOf T (xs i) = linDecoder H (syndOf T (xs i))) =
        (Finset.univ.filter fun i => ∀ j, aliceFeatures T H (xs i) (Sum.inr j)=0) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [funext_iff]
      exact forall_congr' (fun j => bits _ _)
    rw [eq]

end
end HiddenCodeSampling.StructuredFeatures
end

section
namespace HiddenCodeSampling.XorPrograms
noncomputable section
open scoped BigOperators

private def dest {β : Type} [Fintype β] (a : ℕ) (j : β) : ℕ :=
  a + (Fintype.equivFin β j).val

private theorem dest_inj {β : Type} [Fintype β] (a : ℕ) : Function.Injective (dest (β:=β) a) := by
  intro i j h
  apply (Fintype.equivFin β).injective
  apply Fin.ext
  exact Nat.add_left_cancel h

private theorem accumulate {a : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    (l : List (Σ _ : β, Fin a)) (r : ℕ → ZMod 2) (j : β) :
    LinProg.exec (l.map (fun p => (dest a p.1,p.2.val))) r (dest a j) =
       r (dest a j) + (l.map (fun p => if p.1 = j then r p.2 else 0)).sum := by
  induction l generalizing r with
  | nil => simp [LinProg.exec]
  | cons p l ih =>
    let r' := Function.update r (dest a p.1) (r (dest a p.1) + r p.2)
    change LinProg.exec _ r' _ = _
    rw [ih]
    have inp (i : Fin a) : r' i.val = r i.val := by
      apply Function.update_of_ne
      have := i.isLt
      unfold dest
      omega
    have eq : (l.map (fun t => if t.1 = j then r' t.2 else 0)) =
        l.map (fun t => if t.1 = j then r t.2 else 0) := by simp only [inp]
    rw [eq]
    by_cases h : p.1 = j
    · simp [r',h,add_assoc]
    · have h' : dest a j ≠ dest a p.1 := fun e => h ((dest_inj a e).symm)
      simp [r',Function.update_of_ne h',h]

/-- Each nonzero entry in the matrix costs one XOR into a fresh output register. -/
theorem mask_program {a : ℕ} {β : Type} [Fintype β] [DecidableEq β] (mask : β → Finset (Fin a)) :
    LinComputable (fun x j => ∑ i ∈ mask j, x i) (∑ j, (mask j).card) := by
  classical
  let ops := Finset.univ.sigma mask
  refine ⟨ops.toList.map (fun p => (dest a p.1,p.2.val)),dest a,?_,?_⟩
  · simp [ops,Finset.card_sigma]
  intro x j
  rw [accumulate]
  have zero : loadInput x (dest a j) = 0 := by
    simp [loadInput,dest]
  have inp (i : Fin a) : loadInput x i.val = x i := by simp [loadInput,i.isLt]
  rw [zero,zero_add]
  simp only [inp]
  rw [Finset.sum_map_toList]
  simp [ops,Finset.sum_sigma,Finset.sum_ite_irrel]

private def supp {n : ℕ} (u : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun j => u j ≠ 0)

private theorem supp_dot {n : ℕ} (u x : Fin n → ZMod 2) :
    (∑ j ∈ supp u, x j) = dot u x := by
  classical
  unfold supp dot
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : u j = 0
  · simp [h]
  · have one : u j = 1 := by
      have z (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert
      exact (z _).resolve_left h
    simp [one]

private theorem checks_card (n : ℕ) [Fintype (LowChecks n)] :
    Fintype.card (LowChecks n) ≤ n^2 := by
  classical
  have rep (z : LowChecks n) : ∃ p : Fin n × Fin n, supp z.1 = {p.1,p.2} := by
    have lo : 1 ≤ (supp z.1).card := z.2.1
    have hi : (supp z.1).card ≤ 2 := z.2.2
    rcases (show (supp z.1).card = 1 ∨ (supp z.1).card = 2 by omega) with h | h
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
      exact ⟨(i,i),by simp [hi]⟩
    · obtain ⟨i,j,_,h⟩ := Finset.card_eq_two.mp h
      exact ⟨(i,j),h⟩
  let code := fun z => (rep z).choose
  have inj : Function.Injective code := by
    intro z y he
    have equal : supp z.1 = supp y.1 := by
      calc
        _ = {(code z).1,(code z).2} := (rep z).choose_spec
        _ = {(code y).1,(code y).2} := by rw [he]
        _ = _ := (rep y).choose_spec.symm
    apply Subtype.ext
    funext j
    have same := Finset.ext_iff.mp equal j
    simp [supp] at same
    have bit (b c : ZMod 2) : (b=0 ↔ c=0) → b=c := by decide +revert
    exact bit _ _ (by tauto)
  simpa [pow_two] using Fintype.card_le_of_injective code inj

theorem decoder_cost {k m : ℕ} (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    LinComputable (linDecoder H) (k*(k+m)) := by
  classical
  obtain ⟨P,out,len,correct⟩ := mask_program (fun i => supp (fun j => H j i))
  refine ⟨P,out,len.trans ?_,?_⟩
  · calc
      _ ≤ ∑ _ : Fin k, m := Finset.sum_le_sum (fun i _ => by simpa only [Fintype.card_fin] using Finset.card_le_univ (supp (fun j => H j i)))
      _ ≤ _ := by simp; nlinarith
  · intro x i
    exact (correct x i).trans (supp_dot _ _)

private def featuresRow {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (i : Fin k) (j : Fin (k+m)) : ZMod 2 :=
  T.val (i.castAdd m) j + ∑ u, H u i * T.val (u.natAdd k) j

private theorem featuresRow_dot {k m : ℕ} (T : GL (Fin (k+m)) (ZMod 2))
    (H : Matrix (Fin m) (Fin k) (ZMod 2)) (x : RawVec k m) (i : Fin k) :
    dot (featuresRow T H i) x = aliceFeatures T H x (.inr i) := by
  simp only [dot,featuresRow,add_mul,Finset.sum_add_distrib,Finset.sum_mul,aliceFeatures,
    labelOf,linDecoder,syndOf,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum,mul_assoc]
  congr 1
  rw [Finset.sum_comm]

theorem features_cost {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    LinComputable (aliceFeatures T H) (3*(k+m)^2) := by
  classical
  let n := k+m
  letI : Fintype (LowChecks (k+m)) := by unfold LowChecks; infer_instance
  let mask : LowChecks n ⊕ Fin k → Finset (Fin n) :=
    Sum.elim (fun z => supp z.1) (fun i => supp (featuresRow T H i))
  obtain ⟨P,out,len,correct⟩ := mask_program mask
  refine ⟨P,out,len.trans ?_,?_⟩
  · rw [Fintype.sum_sum_type]
    have low : (∑ z : LowChecks n, (mask (.inl z)).card) ≤ ∑ _ : LowChecks n, 2 :=
      Finset.sum_le_sum (fun z _ => z.2.2)
    have logi : (∑ i : Fin k, (mask (.inr i)).card) ≤ ∑ _ : Fin k, n :=
      Finset.sum_le_sum (fun i _ => by simpa only [Fintype.card_fin] using Finset.card_le_univ (mask (.inr i)))
    have c := checks_card n
    have d : k ≤ n := by dsimp [n]; omega
    calc
      _ ≤ _ := add_le_add low logi
      _ ≤ 3*n^2 := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
        nlinarith [Nat.mul_le_mul_right n d]
  · intro x j
    cases j with
    | inl z => exact (correct x (.inl z)).trans (supp_dot _ _)
    | inr i => exact (correct x (.inr i)).trans ((supp_dot _ _).trans (featuresRow_dot T H x i))

end
end HiddenCodeSampling.XorPrograms
end

open HiddenCodeSampling
open Classical in
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    (∀ (m : ℕ) (T : GL (Fin (k + m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
        (g : (Fin m → ZMod 2) → ℤˣ) (x : RawVec k m),
        fourierProb (structOracle T H g) x ≠ 0 → labelOf T x = linDecoder H (syndOf T x)) ∧
    (∀ (m : ℕ) (H : Matrix (Fin m) (Fin k) (ZMod 2)), LinComputable (linDecoder H) (k * (k + m))) ∧
    (∀ (m : ℕ) (T : GL (Fin (k + m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)),
        LinComputable (aliceFeatures T H) (3 * (k + m) ^ 2)) ∧
    (∀ (m M : ℕ), 1 ≤ M → ∀ (τ : ℝ) (T : GL (Fin (k + m)) (ZMod 2))
        (H : Matrix (Fin m) (Fin k) (ZMod 2)) (xs : Fin M → RawVec k m),
        Accepts τ T (linDecoder H) xs ↔
          ((∀ z : LowChecks (k + m),
              |∑ i, chi (aliceFeatures T H (xs i) (Sum.inl z))| ≤ τ * (M : ℝ)) ∧
           4 / (3 * (2 : ℝ) ^ k) * (M : ℝ) ≤
             ((Finset.univ.filter fun i => ∀ j, aliceFeatures T H (xs i) (Sum.inr j) = 0).card : ℝ))) ∧
    (∃ C : ℝ, ∀ m M : ℕ, 1 ≤ m → 1 ≤ M → ∀ (τ : ℝ) (H : Matrix (Fin m) (Fin k) (ZMod 2)),
      ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
        classicalAcceptProbPD τ H P ≤
          C * (1 / ((k + m : ℕ) : ℝ) + τ ^ 2 + (q : ℝ) ^ 2 / (2 : ℝ) ^ (k + m))) ∧
    (∀ n : ℕ, oracleCalls (honestCircuit n) = 1 ∧ (honestCircuit n).length = 2 * n + 1) ∧
    (∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ H : Matrix (Fin m) (Fin k) (ZMod 2),
        1 - ε ≤ honestAcceptProbPD (sampleSize C (k + m)) (1 / ((k + m : ℕ) : ℝ)) H) ∧
    (∀ p₀ : ℝ, 0 < p₀ → ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ M : ℕ, 1 ≤ M →
      ∀ (H : Matrix (Fin m) (Fin k) (ZMod 2)),
      ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
        p₀ ≤ classicalAcceptProbPD (1 / ((k + m : ℕ) : ℝ)) H P →
        c * Real.sqrt ((2 : ℝ) ^ (k + m)) ≤ (q : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, honestCircuit_gate_count, StructuredBounds.public_honest k hk, ?_⟩
  · intro m T H g x
    exact StructuredCoordinates.quantum_support T H g x
  · intro m H
    exact XorPrograms.decoder_cost H
  · intro m T H
    exact XorPrograms.features_cost T H
  · intro m M hM τ T H xs
    exact StructuredFeatures.verifier hM τ T H xs
  · obtain ⟨C,hC⟩ := StructuredBounds.sound_constant k
    refine ⟨C,?_⟩
    intro m M _ hM τ H q Ω _ P hq
    exact (StructuredBounds.public_classical hk hM τ H P hq).trans (hC (k+m) q τ)
  · intro p hp
    obtain ⟨c,hc,m₀,hm₀⟩ := StructuredBounds.hardness_scaling k p hp
    refine ⟨c,hc,m₀,?_⟩
    intro m hm M hM H q Ω _ P hq hs
    exact hm₀ m hm q (hs.trans (StructuredBounds.public_classical hk hM _ H P hq))
