-- Prove2me | solution 1 for GottesmanChuang.weight_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:12:54.653222+00:00
-- url     : https://prove2.me/submissions/7be83bec-a965-4ad8-ba67-bb8273e66576

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_44.hex_48.Thm_HammingCount_card_weight_le_le_exp

open QAlgorithms Finset
open QAlgorithms.Papers.Independent.Intake100.P99
open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

variable {ι : Type*}

/-- Cauchy–Schwarz for the entries of a positive semidefinite matrix. -/
theorem psd_norm_sq_le {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
  classical
  have hA0 : 0 ≤ (M i i).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := i))).1
  have hB0 : 0 ≤ (M j j).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := j))).1
  have hjj_im : (M j j).im = 0 := by
    have := (Complex.le_def.mp (hM.diag_nonneg (i := j))).2
    simpa using this.symm
  have hii_im : (M i i).im = 0 := by
    have := (Complex.le_def.mp (hM.diag_nonneg (i := i))).2
    simpa using this.symm
  have hji : M j i = (starRingEnd ℂ) (M i j) := by
    have h := hM.1.apply j i
    simpa using h.symm
  have hnorm : ‖M i j‖ ^ 2 = (M i j).re ^ 2 + (M i j).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have key : ∀ t : ℝ,
      0 ≤ ((M i j).re ^ 2 + (M i j).im ^ 2) * (M i i).re
        - 2 * t * ((M i j).re ^ 2 + (M i j).im ^ 2) + t ^ 2 * (M j j).re := by
    intro t
    have hS := (hM.submatrix ![i, j]).dotProduct_mulVec_nonneg ![M i j, -(t : ℂ)]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def] at hS
    rw [hji] at hS
    have hre := (Complex.le_def.mp hS).1
    simp only [Complex.zero_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im] at hre
    nlinarith [hre, hii_im, hjj_im]
  rw [hnorm]
  set p : ℝ := (M i j).re ^ 2 + (M i j).im ^ 2 with hp
  have hp0 : 0 ≤ p := by positivity
  rcases eq_or_lt_of_le hp0 with hzero | hpos
  · nlinarith [mul_nonneg hA0 hB0]
  · rcases eq_or_lt_of_le hB0 with hB00 | hBpos
    · exfalso
      have h1 := key ((M i i).re / 2 + 1)
      rw [← hB00] at h1
      nlinarith [h1, hpos]
    · have h1 := key (p / (M j j).re)
      have h4 : 0 ≤ (p * (M i i).re - 2 * (p / (M j j).re) * p
          + (p / (M j j).re) ^ 2 * (M j j).re) * (M j j).re := mul_nonneg h1 hB0
      have h5 : (p * (M i i).re - 2 * (p / (M j j).re) * p
          + (p / (M j j).re) ^ 2 * (M j j).re) * (M j j).re
          = p * ((M i i).re * (M j j).re) - p ^ 2 := by
        field_simp
        ring
      rw [h5] at h4
      by_contra hcon
      push_neg at hcon
      nlinarith [h4, hpos, mul_lt_mul_of_pos_left hcon hpos]


/-- A PSD matrix with a vanishing diagonal entry has a vanishing row. -/
theorem psd_apply_eq_zero {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {i : ι}
    (hi : (M i i).re = 0) (j : ι) : M i j = 0 := by
  have h := psd_norm_sq_le hM i j
  rw [hi, zero_mul] at h
  have : ‖M i j‖ = 0 := by nlinarith [norm_nonneg (M i j), sq_nonneg ‖M i j‖]
  simpa using this

/-- Entries of a PSD matrix are bounded via the square roots of the diagonal. -/
theorem psd_norm_le_sqrt {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ≤ Real.sqrt ((M i i).re) * Real.sqrt ((M j j).re) := by
  have h := psd_norm_sq_le hM i j
  have hA : 0 ≤ (M i i).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := i))).1
  have hB : 0 ≤ (M j j).re := by
    simpa using (Complex.le_def.mp (hM.diag_nonneg (i := j))).1
  have hrhs : Real.sqrt ((M i i).re) * Real.sqrt ((M j j).re)
      = Real.sqrt ((M i i).re * (M j j).re) := (Real.sqrt_mul hA _).symm
  rw [hrhs]
  calc ‖M i j‖ = Real.sqrt (‖M i j‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := Real.sqrt_le_sqrt h


noncomputable def sgn (b : Bool) : ℂ := if b then -1 else 1

theorem sgn_add (x y : Bool) : sgn (x + y) = sgn x * sgn y := by
  rw [Bool.add_eq_xor]; cases x <;> cases y <;> simp [sgn]

theorem sgn_sum {n : ℕ} (s : Finset (Fin n)) (b : Fin n → Bool) :
    sgn (∑ k ∈ s, b k) = ∏ k ∈ s, sgn (b k) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [sgn]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, ← ih, sgn_add]

theorem dotBits_comm {n : ℕ} (i j : Qubits n) : dotBits i j = dotBits j i := by
  simp only [dotBits]
  exact Finset.sum_congr rfl fun k _ => Bool.and_comm _ _

theorem dotBits_add_right {n : ℕ} (i j l : Qubits n) :
    dotBits i j + dotBits i l = dotBits i (fun k => j k + l k) := by
  simp only [dotBits]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.add_eq_xor]
  cases i k <;> cases j k <;> cases l k <;> simp

theorem sum_sgn_dotBits {n : ℕ} (m : Qubits n) :
    ∑ i : Qubits n, sgn (dotBits i m) = if m = (fun _ => false) then (2 ^ n : ℂ) else 0 := by
  classical
  have hstep : ∀ i : Qubits n, sgn (dotBits i m) = ∏ k : Fin n, sgn (i k && m k) := by
    intro i; rw [dotBits, sgn_sum]
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  rw [← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => (Finset.univ : Finset Bool))
      (fun (k : Fin n) (b : Bool) => sgn (b && m k))]
  by_cases hm : m = (fun _ => false)
  · subst hm; simp [sgn]
  · rw [if_neg hm]
    obtain ⟨k, hk⟩ : ∃ k, m k = true := by
      by_contra h
      push_neg at h
      exact hm (funext fun k => by simpa using h k)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, sgn])

theorem hadamardN_apply (n : ℕ) (j i : Qubits n) :
    hadamardN n j i = sgn (dotBits i j) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) := by
  simp only [hadamardN, Matrix.of_apply, sgn]
  by_cases h : dotBits i j <;> simp [h]

theorem coeff_sq (n : ℕ) : ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) ^ 2 * (2 ^ n : ℂ) = 1 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (((Real.sqrt 2)⁻¹ ^ n : ℝ)) ^ 2 = ((2:ℝ) ^ n)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, h2, ← inv_pow]
  have hc : ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) ^ 2 = (((((Real.sqrt 2)⁻¹ ^ n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, hr]; push_cast; field_simp

/-- The `n`-fold Hadamard transform is its own inverse. -/
theorem hadamardN_mul_self (n : ℕ) : hadamardN n * hadamardN n = 1 := by
  ext j l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ i : Qubits n, hadamardN n j i * hadamardN n i l
      = sgn (dotBits i (fun k => j k + l k)) * ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) ^ 2 := by
    intro i
    simp only [hadamardN_apply, dotBits_comm l i]
    rw [← dotBits_add_right i j l, sgn_add]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, sum_sgn_dotBits]
  by_cases hjl : j = l
  · subst hjl
    have hz : (fun k => j k + j k) = (fun _ : Fin n => false) := by
      funext k; simp only [Bool.add_eq_xor]; cases j k <;> simp
    rw [hz, if_pos rfl, if_pos rfl, mul_comm]
    exact coeff_sq n
  · have hne : (fun k => j k + l k) ≠ (fun _ : Fin n => false) := by
      intro h
      apply hjl
      funext k
      have hk := congrFun h k
      simp only [Bool.add_eq_xor] at hk
      cases hjk : j k <;> cases hlk : l k <;> simp [hjk, hlk] at hk ⊢
    rw [if_neg hne, if_neg hjl, zero_mul]

/-- The `n`-fold Hadamard transform is Hermitian. -/
theorem hadamardN_isHermitian (n : ℕ) : (hadamardN n).IsHermitian := by
  ext j i
  simp only [Matrix.conjTranspose_apply, hadamardN_apply, dotBits_comm i j]
  rw [star_mul', ← Complex.conj_conj (sgn (dotBits j i))]
  simp only [sgn]
  by_cases h : dotBits j i <;> simp [h, Complex.conj_ofReal]

/-- The `n`-fold Hadamard transform is unitary. -/
theorem hadamardN_conjTranspose_mul_self (n : ℕ) :
    (hadamardN n)ᴴ * hadamardN n = 1 := by
  rw [(hadamardN_isHermitian n).eq, hadamardN_mul_self]


theorem hadamardN_norm (n : ℕ) (j i : Qubits n) :
    ‖hadamardN n j i‖ = ((Real.sqrt 2)⁻¹ ^ n : ℝ) := by
  have hc : (0:ℝ) ≤ ((Real.sqrt 2)⁻¹ ^ n) := by positivity
  simp only [hadamardN, Matrix.of_apply]
  by_cases h : dotBits i j <;>
    simp [h, Complex.norm_real, abs_of_nonneg hc, abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- Complementing every bit maps strings of weight `≤ m` onto strings of weight `≥ n - m`. -/
theorem card_weight_ge (n m : ℕ) (hm : m ≤ n) :
    ((Finset.univ : Finset (Qubits n)).filter fun x => n - m ≤ hammingWeight x).card
      = ((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x ≤ m).card := by
  classical
  have hw : ∀ x : Qubits n, hammingWeight (fun i => !x i) + hammingWeight x = n := by
    intro x
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i = true)
    simp only [hammingWeight]
    have h2 : ((Finset.univ : Finset (Fin n)).filter fun i => (fun i => !x i) i = true)
        = (Finset.univ : Finset (Fin n)).filter fun i => ¬ (x i = true) := by
      refine Finset.filter_congr fun i _ => ?_
      cases hx : x i <;> simp [hx]
    rw [h2]
    simpa [Finset.card_univ, Nat.add_comm] using this
  refine Finset.card_bij (fun x _ => fun i => !x i) ?_ ?_ ?_
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    have := hw x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro x hx y hy hxy
    funext i
    have := congrFun hxy i
    cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at this ⊢
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    refine ⟨fun i => !y i, ?_, ?_⟩
    · have := hw y
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · funext i; cases hyi : y i <;> simp [hyi]


/-- Gottesman–Chuang, Appendix A, the per-string bound: if `σ` is a state supported on a set `S`
of computational basis strings, then every diagonal entry of its Hadamard conjugate is at most
`|S| / 2 ^ n`. -/
theorem densityProb_hadamardConj_le (n : ℕ) (σ : Matrix (Qubits n) (Qubits n) ℂ)
    (hσ : IsDensityMatrix σ) (S : Finset (Qubits n))
    (hsupp : ∀ x ∉ S, (σ x x).re = 0) (z : Qubits n) :
    densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z ≤ (S.card : ℝ) / 2 ^ n := by
  classical
  set c : ℝ := ((Real.sqrt 2)⁻¹ ^ n) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hcsq : c * c = ((2:ℝ) ^ n)⁻¹ := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hcdef, ← pow_two, ← pow_mul, mul_comm, pow_mul, inv_pow, h2, ← inv_pow]
  -- entries outside the support vanish
  have hzero : ∀ x y, x ∉ S → σ x y = 0 := fun x y hx => psd_apply_eq_zero hσ.1 (hsupp x hx) y
  have hzero' : ∀ x y, y ∉ S → σ x y = 0 := by
    intro x y hy
    have h1 := psd_apply_eq_zero hσ.1 (hsupp y hy) x
    have h2 := hσ.1.1.apply x y
    rw [h1] at h2
    simpa using h2.symm
  -- diagonal entries are nonnegative reals summing to one
  have hdiag0 : ∀ x, 0 ≤ (σ x x).re := fun x => by
    simpa using (Complex.le_def.mp (hσ.1.diag_nonneg (i := x))).1
  have hdiagsum : ∑ x, (σ x x).re = 1 := by
    have : (σ.trace).re = (1 : ℂ).re := by rw [hσ.2]
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
  -- expand the diagonal entry of the conjugate
  have hexp : (hadamardN n * σ * (hadamardN n)ᴴ) z z
      = ∑ y, (∑ x, hadamardN n z x * σ x y) * hadamardN n y z := by
    rw [(hadamardN_isHermitian n).eq, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_apply]
  have hbound : ‖(hadamardN n * σ * (hadamardN n)ᴴ) z z‖ ≤ (S.card : ℝ) / 2 ^ n := by
    rw [hexp]
    calc ‖∑ y, (∑ x, hadamardN n z x * σ x y) * hadamardN n y z‖
        ≤ ∑ y, ‖(∑ x, hadamardN n z x * σ x y) * hadamardN n y z‖ := norm_sum_le _ _
      _ ≤ ∑ y, (∑ x, c * ‖σ x y‖) * c := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [norm_mul, hadamardN_norm]
          refine mul_le_mul_of_nonneg_right ?_ hc0
          calc ‖∑ x, hadamardN n z x * σ x y‖ ≤ ∑ x, ‖hadamardN n z x * σ x y‖ := norm_sum_le _ _
            _ = ∑ x, c * ‖σ x y‖ := by
                exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, hadamardN_norm]
      _ = (c * c) * ∑ y, ∑ x, ‖σ x y‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum]
          ring
      _ ≤ (c * c) * (S.card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          -- restrict to the support and apply Cauchy-Schwarz
          have hrestrict : ∑ y, ∑ x, ‖σ x y‖ = ∑ y ∈ S, ∑ x ∈ S, ‖σ x y‖ := by
            rw [← Finset.sum_subset (Finset.subset_univ S)
              (fun y _ hy => by simp [hzero' _ y hy])]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ S)
              (fun x _ hx => by simp [hzero x y hx])]
          rw [hrestrict]
          calc ∑ y ∈ S, ∑ x ∈ S, ‖σ x y‖
              ≤ ∑ y ∈ S, ∑ x ∈ S, Real.sqrt ((σ x x).re) * Real.sqrt ((σ y y).re) :=
                Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => psd_norm_le_sqrt hσ.1 x y
            _ = (∑ x ∈ S, Real.sqrt ((σ x x).re)) * (∑ y ∈ S, Real.sqrt ((σ y y).re)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul]; ring
            _ = (∑ x ∈ S, Real.sqrt ((σ x x).re)) ^ 2 := by ring
            _ ≤ (S.card : ℝ) * ∑ x ∈ S, (Real.sqrt ((σ x x).re)) ^ 2 :=
                sq_sum_le_card_mul_sum_sq
            _ = (S.card : ℝ) * ∑ x ∈ S, (σ x x).re := by
                congr 1
                exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hdiag0 x)
            _ ≤ (S.card : ℝ) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [← hdiagsum]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  (fun x _ _ => hdiag0 x)
            _ = (S.card : ℝ) := mul_one _
      _ = (S.card : ℝ) / 2 ^ n := by rw [hcsq]; ring
  calc densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z
      = ((hadamardN n * σ * (hadamardN n)ᴴ) z z).re := rfl
    _ ≤ ‖(hadamardN n * σ * (hadamardN n)ᴴ) z z‖ := Complex.re_le_norm _
    _ ≤ (S.card : ℝ) / 2 ^ n := hbound


/-- Gottesman–Chuang, Appendix A, eq. (1): the out-of-range probability bound, with explicit
constants in place of the paper's asymptotic estimates. -/
theorem weight_concentration (n r m : ℕ) (σ : Matrix (Qubits n) (Qubits n) ℂ)
    (hσ : IsDensityMatrix σ) (hsupp : ∀ x : Qubits n, r < hammingWeight x → (σ x x).re = 0)
    (hr : 2 * r ≤ n) (hm : 2 * m ≤ n) (hmn : m ≤ n) :
    densityEvent (hadamardN n * σ * (hadamardN n)ᴴ)
        (fun z => hammingWeight z ≤ m ∨ n - m ≤ hammingWeight z)
      ≤ 2 * Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ)))
          * Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ))) / 2 ^ n := by
  classical
  set S : Finset (Qubits n) := Finset.univ.filter (fun x => hammingWeight x ≤ r) with hS
  have hsupp' : ∀ x ∉ S, (σ x x).re = 0 := by
    intro x hx
    refine hsupp x ?_
    by_contra hcon
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hper := fun z => densityProb_hadamardConj_le n σ hσ S hsupp' z
  set B : Finset (Qubits n) :=
    Finset.univ.filter (fun z => hammingWeight z ≤ m ∨ n - m ≤ hammingWeight z) with hB
  -- the event probability is at most (number of bad strings) * (per-string bound)
  have hev : densityEvent (hadamardN n * σ * (hadamardN n)ᴴ)
      (fun z => hammingWeight z ≤ m ∨ n - m ≤ hammingWeight z)
      ≤ (B.card : ℝ) * ((S.card : ℝ) / 2 ^ n) := by
    have hsplit : densityEvent (hadamardN n * σ * (hadamardN n)ᴴ)
        (fun z => hammingWeight z ≤ m ∨ n - m ≤ hammingWeight z)
        = ∑ z ∈ B, densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z := by
      rw [hB, Finset.sum_filter, densityEvent]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
    rw [hsplit]
    calc ∑ z ∈ B, densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z
        ≤ ∑ _z ∈ B, ((S.card : ℝ) / 2 ^ n) := Finset.sum_le_sum fun z _ => hper z
      _ = (B.card : ℝ) * ((S.card : ℝ) / 2 ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- count the bad strings
  have hBcard : (B.card : ℝ) ≤ 2 * Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ))) := by
    have hsub : B ⊆ (Finset.univ.filter (fun z : Qubits n => hammingWeight z ≤ m))
        ∪ (Finset.univ.filter (fun z : Qubits n => n - m ≤ hammingWeight z)) := by
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      rcases hz' with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 : B.card ≤ 2 * (Finset.univ.filter (fun z : Qubits n => hammingWeight z ≤ m)).card := by
      calc B.card ≤ _ := Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (fun z : Qubits n => hammingWeight z ≤ m)).card
            + (Finset.univ.filter (fun z : Qubits n => n - m ≤ hammingWeight z)).card :=
              Finset.card_union_le _ _
        _ = 2 * (Finset.univ.filter (fun z : Qubits n => hammingWeight z ≤ m)).card := by
              rw [card_weight_ge n m hmn]; ring
    have h2 := HammingCount.card_weight_le_le_exp n m hm
    calc (B.card : ℝ) ≤ (2 * (Finset.univ.filter (fun z : Qubits n => hammingWeight z ≤ m)).card : ℕ) := by
          exact_mod_cast h1
      _ = 2 * ((Finset.univ.filter (fun z : Qubits n => hammingWeight z ≤ m)).card : ℝ) := by
          push_cast; ring
      _ ≤ 2 * Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ))) := by linarith
  have hScard : (S.card : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ))) :=
    HammingCount.card_weight_le_le_exp n r hr
  have hpow : (0:ℝ) < 2 ^ n := by positivity
  have hB0 : (0:ℝ) ≤ (B.card : ℝ) := by positivity
  have hS0 : (0:ℝ) ≤ (S.card : ℝ) := by positivity
  calc densityEvent (hadamardN n * σ * (hadamardN n)ᴴ)
        (fun z => hammingWeight z ≤ m ∨ n - m ≤ hammingWeight z)
      ≤ (B.card : ℝ) * ((S.card : ℝ) / 2 ^ n) := hev
    _ ≤ (2 * Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ))))
          * (Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ))) / 2 ^ n) := by
        refine mul_le_mul hBcard ?_ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right hScard hpow.le
    _ = 2 * Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ)))
          * Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ))) / 2 ^ n := by ring


theorem solution (n r m : ℕ) (σ : Matrix (Qubits n) (Qubits n) ℂ)
    (hσ : IsDensityMatrix σ) (hsupp : ∀ x : Qubits n, r < hammingWeight x → (σ x x).re = 0)
    (hr : 2 * r ≤ n) (hm : 2 * m ≤ n) (hmn : m ≤ n) :
    densityEvent (hadamardN n * σ * (hadamardN n)ᴴ)
        (fun z => hammingWeight z ≤ m ∨ n - m ≤ hammingWeight z)
      ≤ 2 * Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ)))
          * Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ))) / 2 ^ n :=
  weight_concentration n r m σ hσ hsupp hr hm hmn

end
