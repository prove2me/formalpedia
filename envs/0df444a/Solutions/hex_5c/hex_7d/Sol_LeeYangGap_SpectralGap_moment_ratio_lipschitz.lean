-- Prove2me | solution 1 for LeeYangGap.SpectralGap.moment_ratio_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:31:20.338049+00:00
-- url     : https://prove2.me/submissions/03bc5289-eefd-43bf-b84a-e200e145db48

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_11.hex_aa.Thm_LeeYangGap_SpectralGap_trace_three_insertion_le
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open LeeYangGap.SpectralGap

namespace HOLaux2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma entry_le (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  calc ‖A i j‖ = ‖(T (WithLp.toLp 2 (Pi.single j (1 : ℂ)))) i‖ := by
        rw [Matrix.toEuclideanCLM_toLp]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    _ ≤ ‖T (WithLp.toLp 2 (Pi.single j (1 : ℂ)))‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ ι)‖ := T.le_opNorm _
    _ = ‖T‖ := by simp

lemma trace_norm_le (A : Matrix ι ι ℂ) : ‖Matrix.trace A‖ ≤ Fintype.card ι * ‖A‖ := by
  unfold Matrix.trace
  calc ‖∑ i, Matrix.diag A i‖ ≤ ∑ i, ‖Matrix.diag A i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ => entry_le A i i
    _ = _ := by simp

lemma norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

/-- trace as a continuous linear map -/
def trCLM : Matrix ι ι ℂ →L[ℂ] ℂ :=
  (Matrix.traceLinearMap ι ℂ ℂ).mkContinuous (Fintype.card ι) (fun A => by
    simpa using trace_norm_le A)

@[simp] lemma trCLM_apply (A : Matrix ι ι ℂ) : trCLM A = Matrix.trace A := rfl

/-- the insertion derivative of `n ↦ R^n` in direction `Δ` -/
def dpow (R Δ : Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  ∑ j ∈ Finset.range n, R ^ j * Δ * R ^ (n - 1 - j)

lemma hasDerivAt_pow (R0 Δ : Matrix ι ι ℂ) (z : ℂ) (n : ℕ) :
    HasDerivAt (fun w : ℂ => (R0 + w • Δ) ^ n) (dpow (R0 + z • Δ) Δ n) z := by
  have hR : HasDerivAt (fun w : ℂ => R0 + w • Δ) Δ z := by
    simpa using ((hasDerivAt_id z).smul_const Δ).const_add R0
  induction n with
  | zero => simpa [dpow] using hasDerivAt_const z (1 : Matrix ι ι ℂ)
  | succ n ih =>
    have h := ih.mul hR
    have e : (fun w : ℂ => (R0 + w • Δ) ^ (n + 1)) = fun w => (R0 + w • Δ) ^ n * (R0 + w • Δ) := by
      funext w; rw [pow_succ]
    rw [e]
    refine h.congr_deriv ?_
    simp only [dpow, Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [mul_assoc (_ * _), ← pow_succ]
      congr 2; omega
    · simp

lemma trace_pow_succ_ge (R : Matrix ι ι ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hR : (R - (b : ℂ) • 1).PosSemidef) (n : ℕ) :
    b * (Matrix.trace (R ^ n)).re ≤ (Matrix.trace (R ^ (n + 1))).re := by
  set M := R - (b : ℂ) • 1 with hMdef
  have hRM : R = M + (b : ℂ) • 1 := by rw [hMdef]; abel
  have hbH : ((b : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hb)).isHermitian
  have hH : R.IsHermitian := by rw [hRM]; exact hR.isHermitian.add hbH
  have key : Matrix.trace (R ^ (n + 1)) - (b : ℂ) * Matrix.trace (R ^ n)
      = Matrix.trace (R ^ n * M) := by
    rw [hMdef, mul_sub, Matrix.trace_sub, pow_succ, Matrix.mul_smul, Matrix.trace_smul,
      mul_one, smul_eq_mul]
  have hnn : 0 ≤ Matrix.trace (R ^ n * M) := by
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
    · have e : Matrix.trace (R ^ n * M) = Matrix.trace (R ^ m * M * (R ^ m)ᴴ) := by
        rw [(hH.pow m).eq, hm, two_mul, pow_add, Matrix.trace_mul_comm (R ^ m * M)]
        simp only [Matrix.mul_assoc]
      rw [e]; exact (hR.mul_mul_conjTranspose_same _).trace_nonneg
    · have hRMp : (R * M).PosSemidef := by
        have : R * M = Mᴴ * M + (b : ℂ) • M := by
          rw [hR.isHermitian.eq, hRM, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        rw [this]
        exact (Matrix.posSemidef_conjTranspose_mul_self M).add
          (hR.smul (Complex.zero_le_real.mpr hb))
      have e : Matrix.trace (R ^ n * M) = Matrix.trace (R ^ m * (R * M) * (R ^ m)ᴴ) := by
        rw [(hH.pow m).eq, hm, pow_succ, two_mul, pow_add, Matrix.trace_mul_comm (R ^ m * (R * M))]
        simp only [Matrix.mul_assoc]
      rw [e]; exact (hRMp.mul_mul_conjTranspose_same _).trace_nonneg
  rw [← key] at hnn
  have := (Complex.le_def.mp hnn).1
  simp at this
  linarith


lemma posDef_of (R : Matrix ι ι ℂ) (b : ℝ) (hb : 0 < b) (hR : (R - (b : ℂ) • 1).PosSemidef) :
    R.PosDef := by
  have : R = (b : ℂ) • 1 + (R - (b : ℂ) • 1) := by abel
  rw [this]
  exact ((Matrix.PosDef.one (n := ι) (R := ℂ)).smul (Complex.zero_lt_real.mpr hb)).add_posSemidef hR

lemma trace_pow_ge (R : Matrix ι ι ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hR : (R - (b : ℂ) • 1).PosSemidef) (n : ℕ) :
    b ^ n * Fintype.card ι ≤ (Matrix.trace (R ^ n)).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc b ^ (n + 1) * Fintype.card ι = b * (b ^ n * Fintype.card ι) := by ring
      _ ≤ b * (Matrix.trace (R ^ n)).re := mul_le_mul_of_nonneg_left ih hb
      _ ≤ _ := trace_pow_succ_ge R b hb hR n

lemma ins_le (R : Matrix ι ι ℂ) (hR : R.PosDef) (X Y Z : Matrix ι ι ℂ) (a b c : ℕ) (C : ℝ)
    (hC : ‖X‖ * ‖Y‖ * ‖Z‖ ≤ C) (hT : 0 ≤ (Matrix.trace (R ^ (a + b + c))).re) :
    ‖Matrix.trace (X * R ^ a * Y * R ^ b * Z * R ^ c)‖ ≤ C * (Matrix.trace (R ^ (a + b + c))).re :=
  (LeeYangGap.SpectralGap.trace_three_insertion_le R hR X Y Z a b c).trans
    (mul_le_mul_of_nonneg_right hC hT)

lemma three_le (x y z w : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hzw : z ≤ w) :
    x * y * z ≤ w :=
  calc x * y * z ≤ 1 * z := mul_le_mul_of_nonneg_right (mul_le_one₀ hx hy0 hy) hz0
    _ ≤ w := by simpa using hzw

lemma alg (x y u d T S c b : ℝ) (hx : x ≤ c * S) (hy : y ≤ c * S) (hu : u ≤ T) (hTd : T ≤ d)
    (hT : 0 < T) (hbS : b * S ≤ T) (hb : 0 < b) (hc : 0 ≤ c) (hS : 0 ≤ S) (hu0 : 0 ≤ u)
    (hy0 : 0 ≤ y) : (x * d + u * y) / d ^ 2 ≤ 2 * c / b := by
  have hd : 0 < d := hT.trans_le hTd
  rw [div_le_div_iff₀ (by positivity) hb]
  have h1 : x * d * b ≤ c * d ^ 2 :=
    calc x * d * b ≤ (c * S) * d * b := by gcongr
      _ = c * d * (b * S) := by ring
      _ ≤ c * d * T := by gcongr
      _ ≤ c * d * d := by gcongr
      _ = c * d ^ 2 := by ring
  have h2 : u * y * b ≤ c * d ^ 2 :=
    calc u * y * b ≤ d * (c * S) * b := by gcongr; exact hu.trans hTd
      _ = c * d * (b * S) := by ring
      _ ≤ c * d * T := by gcongr
      _ ≤ c * d * d := by gcongr
      _ = c * d ^ 2 := by ring
  nlinarith

/-- derivative bound at a point of the path -/
lemma deriv_bound [Nonempty ι] (R Δ A B : Matrix ι ι ℂ) (b η : ℝ) (hb : 0 < b)
    (hR : (R - (b : ℂ) • 1).PosSemidef) (hΔ : ‖Δ‖ ≤ η) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (k l : ℕ) (hN : k + l ≠ 0) :
    Matrix.trace (R ^ (k + l)) ≠ 0 ∧
    ‖(Matrix.trace (A * dpow R Δ k * B * R ^ l + A * R ^ k * B * dpow R Δ l) *
        Matrix.trace (R ^ (k + l)) - Matrix.trace (A * R ^ k * B * R ^ l) *
        Matrix.trace (dpow R Δ (k + l))) / Matrix.trace (R ^ (k + l)) ^ 2‖ ≤
      2 * ((k : ℝ) + l) * (η / b) := by
  have hpd := posDef_of R b hb hR
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hΔ
  have hTge := trace_pow_ge R b hb.le hR (k + l)
  set T := (Matrix.trace (R ^ (k + l))).re with hTdef
  set S := (Matrix.trace (R ^ (k + l - 1))).re with hSdef
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hTge
  have hS : 0 ≤ S := le_trans (by positivity) (trace_pow_ge R b hb.le hR (k + l - 1))
  have hbS : b * S ≤ T := by
    have := trace_pow_succ_ge R b hb.le hR (k + l - 1)
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN)] at this
  have hd : T ≤ ‖Matrix.trace (R ^ (k + l))‖ := Complex.re_le_norm _
  have hden0 : Matrix.trace (R ^ (k + l)) ≠ 0 := by
    intro h; rw [h] at hd; simp at hd; linarith
  refine ⟨hden0, ?_⟩
  -- numerator value
  have hu : ‖Matrix.trace (A * R ^ k * B * R ^ l)‖ ≤ T := by
    have := ins_le R hpd A B 1 k l 0 1 (three_le _ _ _ _ hA hB (norm_nonneg _) (norm_nonneg _)
      norm_one_le) (by simpa using hT.le)
    simpa using this
  -- numerator derivative
  have hx1 : ‖Matrix.trace (A * dpow R Δ k * B * R ^ l)‖ ≤ k * η * S := by
    have e : Matrix.trace (A * dpow R Δ k * B * R ^ l) =
        ∑ j ∈ Finset.range k, Matrix.trace (A * R ^ j * Δ * R ^ (k - 1 - j) * B * R ^ l) := by
      simp only [dpow, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_assoc]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range k, ‖Matrix.trace (A * R ^ j * Δ * R ^ (k - 1 - j) * B * R ^ l)‖
        ≤ ∑ _j ∈ Finset.range k, η * S := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have ex : j + (k - 1 - j) + l = k + l - 1 := by omega
          have := ins_le R hpd A Δ B j (k - 1 - j) l η
            (by nlinarith [norm_nonneg A, norm_nonneg Δ, norm_nonneg B,
                  mul_le_mul_of_nonneg_right hA (norm_nonneg Δ),
                  mul_le_mul hA hB (norm_nonneg B) zero_le_one,
                  mul_nonneg (norm_nonneg A) (norm_nonneg Δ)])
            (by rw [ex]; exact hS)
          rwa [ex] at this
      _ = k * η * S := by simp [Finset.sum_const, Finset.card_range]; ring
  have hx2 : ‖Matrix.trace (A * R ^ k * B * dpow R Δ l)‖ ≤ l * η * S := by
    have e : Matrix.trace (A * R ^ k * B * dpow R Δ l) =
        ∑ j ∈ Finset.range l, Matrix.trace (A * R ^ k * B * R ^ j * Δ * R ^ (l - 1 - j)) := by
      simp only [dpow, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_assoc]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range l, ‖Matrix.trace (A * R ^ k * B * R ^ j * Δ * R ^ (l - 1 - j))‖
        ≤ ∑ _j ∈ Finset.range l, η * S := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have ex : k + j + (l - 1 - j) = k + l - 1 := by omega
          have := ins_le R hpd A B Δ k j (l - 1 - j) η
            (three_le _ _ _ _ hA hB (norm_nonneg _) (norm_nonneg _) hΔ)
            (by rw [ex]; exact hS)
          rwa [ex] at this
      _ = l * η * S := by simp [Finset.sum_const, Finset.card_range]; ring
  have hx : ‖Matrix.trace (A * dpow R Δ k * B * R ^ l + A * R ^ k * B * dpow R Δ l)‖ ≤
      ((k : ℝ) + l) * η * S := by
    rw [Matrix.trace_add]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- denominator derivative
  have hy : ‖Matrix.trace (dpow R Δ (k + l))‖ ≤ ((k : ℝ) + l) * η * S := by
    have e : Matrix.trace (dpow R Δ (k + l)) =
        ∑ j ∈ Finset.range (k + l),
          Matrix.trace (1 * R ^ 0 * 1 * R ^ j * Δ * R ^ (k + l - 1 - j)) := by
      simp only [dpow, Matrix.trace_sum, pow_zero, Matrix.one_mul]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range (k + l), ‖Matrix.trace (1 * R ^ 0 * 1 * R ^ j * Δ * R ^ (k + l - 1 - j))‖
        ≤ ∑ _j ∈ Finset.range (k + l), η * S := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have ex : 0 + j + (k + l - 1 - j) = k + l - 1 := by omega
          have := ins_le R hpd 1 1 Δ 0 j (k + l - 1 - j) η
            (three_le _ _ _ _ norm_one_le norm_one_le (norm_nonneg _) (norm_nonneg _) hΔ)
            (by rw [ex]; exact hS)
          rwa [ex] at this
      _ = ((k : ℝ) + l) * η * S := by simp [Finset.sum_const, Finset.card_range]; ring
  rw [norm_div, norm_pow]
  refine le_trans (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (by rw [norm_mul, norm_mul])) (by positivity)) ?_
  have := alg _ _ _ _ T S (((k : ℝ) + l) * η) b hx hy hu hd hT hbS hb (by positivity) hS
    (norm_nonneg _) (norm_nonneg _)
  calc _ ≤ 2 * (((k : ℝ) + l) * η) / b := this
    _ = 2 * ((k : ℝ) + l) * (η / b) := by ring

theorem main (P Q : Matrix ι ι ℂ)
    (b η : ℝ) (hb : 0 < b) (hP : (P - (b : ℂ) • 1).PosSemidef) (hQ : (Q - (b : ℂ) • 1).PosSemidef)
    (hη : ‖P - Q‖ ≤ η) (A B : Matrix ι ι ℂ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (k l : ℕ) :
    ‖Matrix.trace (A * P ^ k * B * P ^ l) / Matrix.trace (P ^ (k + l)) -
      Matrix.trace (A * Q ^ k * B * Q ^ l) / Matrix.trace (Q ^ (k + l))‖ ≤
      2 * ((k : ℝ) + l) * (η / b) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  by_cases hN : k + l = 0
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    simp
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : ∀ X : Matrix ι ι ℂ, Matrix.trace X = 0 := fun X => by simp [Matrix.trace]
    simp only [h0, div_zero, sub_self, norm_zero]
    positivity
  set Δ := P - Q with hΔdef
  let Rf : ℂ → Matrix ι ι ℂ := fun w => Q + w • Δ
  let num : ℂ → ℂ := fun w => Matrix.trace (A * Rf w ^ k * B * Rf w ^ l)
  let den : ℂ → ℂ := fun w => Matrix.trace (Rf w ^ (k + l))
  have hRt : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (Rf t - (b : ℂ) • 1).PosSemidef := by
    intro t h0 h1
    have : Rf t - (b : ℂ) • 1 =
        ((1 - t : ℝ) : ℂ) • (Q - (b : ℂ) • 1) + ((t : ℝ) : ℂ) • (P - (b : ℂ) • 1) := by
      simp only [Rf, hΔdef]; push_cast; module
    rw [this]
    exact (hQ.smul (Complex.zero_le_real.mpr (by linarith))).add
      (hP.smul (Complex.zero_le_real.mpr h0))
  have hnum : ∀ z : ℂ, HasDerivAt num (Matrix.trace (A * dpow (Rf z) Δ k * B * Rf z ^ l +
      A * Rf z ^ k * B * dpow (Rf z) Δ l)) z := by
    intro z
    have h := (((hasDerivAt_pow Q Δ z k).const_mul A).mul_const B).mul (hasDerivAt_pow Q Δ z l)
    have h2 := (trCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt z h
    simp only [Function.comp_def, trCLM_apply] at h2
    exact h2
  have hden : ∀ z : ℂ, HasDerivAt den (Matrix.trace (dpow (Rf z) Δ (k + l))) z := by
    intro z
    have h2 := (trCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_pow Q Δ z (k + l))
    simp only [Function.comp_def, trCLM_apply] at h2
    exact h2
  let F : ℂ → ℂ := fun w => num w / den w
  have hmem : ∀ z ∈ segment ℝ (0 : ℂ) 1, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = t := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
    exact ⟨t, h0, h1, by simp⟩
  have hF : ∀ z ∈ segment ℝ (0 : ℂ) 1, HasDerivWithinAt F
      ((Matrix.trace (A * dpow (Rf z) Δ k * B * Rf z ^ l + A * Rf z ^ k * B * dpow (Rf z) Δ l) *
        den z - num z * Matrix.trace (dpow (Rf z) Δ (k + l))) / den z ^ 2)
      (segment ℝ (0 : ℂ) 1) z := by
    intro z hz
    obtain ⟨t, h0, h1, rfl⟩ := hmem z hz
    exact ((hnum _).div (hden _) (deriv_bound (Rf t) Δ A B b η hb (hRt t h0 h1) hη hA hB k l hN).1
      ).hasDerivWithinAt
  have hbd : ∀ z ∈ segment ℝ (0 : ℂ) 1,
      ‖(Matrix.trace (A * dpow (Rf z) Δ k * B * Rf z ^ l + A * Rf z ^ k * B * dpow (Rf z) Δ l) *
        den z - num z * Matrix.trace (dpow (Rf z) Δ (k + l))) / den z ^ 2‖ ≤
        2 * ((k : ℝ) + l) * (η / b) := by
    intro z hz
    obtain ⟨t, h0, h1, rfl⟩ := hmem z hz
    exact (deriv_bound (Rf t) Δ A B b η hb (hRt t h0 h1) hη hA hB k l hN).2
  have hmvt := (convex_segment (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hF hbd
    (left_mem_segment ℝ (0 : ℂ) 1) (right_mem_segment ℝ (0 : ℂ) 1)
  have hR1 : Rf 1 = P := by simp [Rf, hΔdef]
  have hR0 : Rf 0 = Q := by simp [Rf]
  simpa [F, num, den, hR1, hR0] using hmvt

end HOLaux2

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Operator ι)
    (b η : ℝ) (hb : 0 < b) (hP : (P - (b : ℂ) • 1).PosSemidef) (hQ : (Q - (b : ℂ) • 1).PosSemidef)
    (hη : ‖P - Q‖ ≤ η) (A B : Operator ι) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (k l : ℕ) :
    ‖Matrix.trace (A * P ^ k * B * P ^ l) / Matrix.trace (P ^ (k + l)) -
      Matrix.trace (A * Q ^ k * B * Q ^ l) / Matrix.trace (Q ^ (k + l))‖ ≤
      2 * ((k : ℝ) + l) * (η / b) :=
  HOLaux2.main P Q b η hb hP hQ hη A B hA hB k l
