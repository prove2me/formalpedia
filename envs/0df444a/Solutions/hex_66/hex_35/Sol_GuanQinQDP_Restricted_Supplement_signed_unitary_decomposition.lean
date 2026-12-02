-- Prove2me | solution 1 for GuanQinQDP.Restricted.Supplement.signed_unitary_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:56:44.569513+00:00
-- url     : https://prove2.me/submissions/d56e7430-7a7f-4aa2-bd12-f37d946f753c

import Definitions.hex_52.hex_76.Def_GuanQinQDP_Restricted_Supplement_Model

section
open QAlgorithms GuanQinQDP.Restricted WildeQIT.EntBreaking
open scoped Matrix ComplexOrder

namespace GuanQinQDP.Dev.SignedUnitary

open GuanQinQDP.Restricted.Supplement QAlgorithms.Entanglement
open BaconThesis.ExchangeUniv

/-! ### Section 1: Pauli expansion -/

theorem pauli_expand (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M 0 0 + M 1 1 = 0) :
    M = ∑ a : Fin 3, ((1 / 2 : ℂ) * (pauli a * M).trace) • pauli a := by
  have h' : M 1 1 = -M 0 0 := by linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, h'] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem pauli_trace (a : Fin 3) : (pauli a).trace = 0 := by
  fin_cases a <;> simp [pauli, Matrix.trace, Fin.sum_univ_succ]


/-! ### Section 2: channel facts -/

theorem E_psd (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hCP : IsCompletelyPositive E) (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.PosSemidef) :
    (E X).PosSemidef := by
  have h := hCP 1 (X.submatrix Prod.snd Prod.snd) (hX.submatrix _)
  have h2 := h.submatrix (fun i => ((0 : Fin 1), i))
  convert h2 using 1
  ext i j
  rfl

theorem one_add_pauli_psd (a : Fin 3) :
    (1 + pauli a : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  have h0 : (1 + pauli 0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    have : (1 + pauli 0 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 1, 0] * (!![1, 0; 1, 0])ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have h1 : (1 + pauli 1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    have : (1 + pauli 1 : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1, 0; Complex.I, 0] * (!![1, 0; Complex.I, 0])ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have h2 : (1 + pauli 2 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    have : (1 + pauli 2 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 0] * (!![1, 1; 0, 0])ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
  fin_cases a
  exacts [h0, h1, h2]

theorem E_herm (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hE : IsQuantumChannel E) (a : Fin 3) : (E (pauli a)).IsHermitian := by
  have h1 := (E_psd E hE.1 _ (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))).isHermitian
  have h2 := (E_psd E hE.1 _ (one_add_pauli_psd a)).isHermitian
  have : E (pauli a) = E (1 + pauli a) - E 1 := by rw [map_add]; abel
  rw [this]; exact h2.sub h1

theorem coeff_real (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) (b : Fin 3) :
    ((1 / 2 : ℂ) * (pauli b * M).trace) = (((1 / 2 : ℝ) * (pauli b * M).trace.re : ℝ) : ℂ) := by
  have h00 := hM.apply 0 0
  have h11 := hM.apply 1 1
  have h01 := hM.apply 0 1
  have h10 := hM.apply 1 0
  simp only [Complex.star_def, Complex.ext_iff, Complex.conj_re, Complex.conj_im] at h00 h11 h01 h10
  apply Complex.ext
  · fin_cases b <;> simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  · fin_cases b <;> simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.vecMul, dotProduct] <;> linarith

theorem E_expand (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hE : IsQuantumChannel E) (a : Fin 3) :
    E (pauli a) = ∑ b : Fin 3, ((blochMatrix ⇑E b a : ℝ) : ℂ) • pauli b := by
  have htr : E (pauli a) 0 0 + E (pauli a) 1 1 = 0 := by
    have := hE.2 (pauli a)
    rw [pauli_trace] at this
    simpa [Matrix.trace, Fin.sum_univ_two] using this
  conv_lhs => rw [pauli_expand _ htr]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_real _ (E_herm E hE a) b]
  rfl


/-! ### Section 3: reduction to the Bloch matrix -/

theorem reduce_block (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (Θ : Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ a, E (pauli a) = ∑ b, ((Θ b a : ℝ) : ℂ) • pauli b)
    {m : ℕ} (w : Fin m → ℝ) (c : ℝ) (U : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (Rm : Fin m → Matrix (Fin 3) (Fin 3) ℝ)
    (hU : ∀ k b, U k * pauli b * (U k)ᴴ = ∑ a, ((Rm k a b : ℝ) : ℂ) • pauli a)
    (hΘ : ∀ a b, Θ b a = c * ∑ k, w k * Rm k b a)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B 0 0 + B 1 1 = 0) :
    E B = (c : ℂ) • ∑ k, (w k : ℂ) • (U k * B * (U k)ᴴ) := by
  have hBe := pauli_expand B hB
  set κ : Fin 3 → ℂ := fun a => (1 / 2 : ℂ) * (pauli a * B).trace with hκ
  have e1 : E B = ∑ a, κ a • ∑ b, ((Θ b a : ℝ) : ℂ) • pauli b := by
    conv_lhs => rw [hBe]
    simp only [map_sum, map_smul, hE]
    rfl
  have e2 : ∀ k, U k * B * (U k)ᴴ = ∑ a, κ a • ∑ b, ((Rm k b a : ℝ) : ℂ) • pauli b := by
    intro k
    conv_lhs => rw [hBe]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hU k a]
  rw [e1]
  simp only [e2]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hΘ]
  push_cast
  simp only [Fin.sum_univ_three, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring


theorem kron_entry {R : Type} [Fintype R] [DecidableEq R] (U : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Qubit × R) (Qubit × R) ℂ) (p q : Qubit) (r s : R) :
    (Matrix.kronecker U (1 : Matrix R R ℂ) * X * (Matrix.kronecker U (1 : Matrix R R ℂ))ᴴ)
      (p, r) (q, s) =
    (U * (Matrix.of fun i i' => X (i, r) (i', s)) * Uᴴ) p q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.conjTranspose_apply, mul_comm, mul_left_comm, Finset.mul_sum]
  simp [apply_ite (starRingEnd ℂ), mul_ite, Finset.sum_ite_eq]

theorem reduce {R : Type} [Fintype R] [DecidableEq R]
    (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (Θ : Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ a, E (pauli a) = ∑ b, ((Θ b a : ℝ) : ℂ) • pauli b)
    {m : ℕ} (w : Fin m → ℝ) (c : ℝ) (U : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (Rm : Fin m → Matrix (Fin 3) (Fin 3) ℝ)
    (hU : ∀ k b, U k * pauli b * (U k)ᴴ = ∑ a, ((Rm k a b : ℝ) : ℂ) • pauli a)
    (hΘ : ∀ a b, Θ b a = c * ∑ k, w k * Rm k b a)
    (X : Matrix (Qubit × R) (Qubit × R) ℂ) (hX : traceLeft X = 0) :
    applyFirst ⇑E X = (c : ℂ) • ∑ k, (w k : ℂ) •
      (Matrix.kronecker (U k) (1 : Matrix R R ℂ) * X *
        (Matrix.kronecker (U k) (1 : Matrix R R ℂ))ᴴ) := by
  ext ⟨p, r⟩ ⟨q, s⟩
  have hB : (Matrix.of fun i i' => X (i, r) (i', s) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      (Matrix.of fun i i' => X (i, r) (i', s) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    have := congrFun (congrFun hX r) s
    simpa [traceLeft, Fin.sum_univ_two] using this
  have h := reduce_block E Θ hE w c U Rm hU hΘ _ hB
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, kron_entry]
  have h2 := congrFun (congrFun h p) q
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h2
  exact h2


/-! ### Section 4: operator norm -/

theorem opnorm_bound (Θ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ∑ i, ((Θ *ᵥ x) i) ^ 2 ≤ (Supplement.specNorm Θ) ^ 2 * ∑ i, (x i) ^ 2 := by
  have h := ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Θ)) (WithLp.toLp 2 x)
  have h2 : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Θ)) (WithLp.toLp 2 x)‖ ^ 2 ≤
      (Supplement.specNorm Θ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h2
  simpa [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin_toLp] using h2

theorem specNorm_zero (Θ : Matrix (Fin 3) (Fin 3) ℝ) (h : Supplement.specNorm Θ = 0) :
    Θ = 0 := by
  ext i j
  have h0 := opnorm_bound Θ (Pi.single j 1)
  rw [h] at h0
  have h1 : ∑ i, ((Θ *ᵥ (Pi.single j 1 : Fin 3 → ℝ)) i) ^ 2 ≤ 0 := by simpa using h0
  have h3 := Finset.single_le_sum (f := fun i => ((Θ *ᵥ (Pi.single j 1 : Fin 3 → ℝ)) i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have e : (Θ *ᵥ (Pi.single j 1 : Fin 3 → ℝ)) i = Θ i j := by simp
  simp only [e] at h3 h1
  have : Θ i j ^ 2 ≤ 0 := le_trans h3 h1
  simpa using (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))

/-! ### Section 5: rotations are unitary conjugations -/

def Good (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ∀ b, U * pauli b * Uᴴ = ∑ a, ((R a b : ℝ) : ℂ) • pauli a

theorem good_mul {R1 R2 : Matrix (Fin 3) (Fin 3) ℝ} (h1 : Good R1) (h2 : Good R2) :
    Good (R1 * R2) := by
  obtain ⟨U1, hU1, e1⟩ := h1
  obtain ⟨U2, hU2, e2⟩ := h2
  refine ⟨U1 * U2, Submonoid.mul_mem _ hU1 hU2, fun b => ?_⟩
  have : U1 * U2 * pauli b * (U1 * U2)ᴴ = U1 * (U2 * pauli b * U2ᴴ) * U1ᴴ := by
    simp [Matrix.mul_assoc]
  rw [this, e2 b]
  have e1' : ∀ c, U1 * pauli c * U1ᴴ = ∑ a, ((R1 a c : ℝ) : ℂ) • pauli a := e1
  have : ∀ c, U1 * (((R2 c b : ℝ) : ℂ) • pauli c) * U1ᴴ =
      ∑ a, ((R1 a c * R2 c b : ℝ) : ℂ) • pauli a := by
    intro c
    rw [Matrix.mul_smul, Matrix.smul_mul, e1' c, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]; push_cast; ring_nf
  calc U1 * (∑ c, ((R2 c b : ℝ) : ℂ) • pauli c) * U1ᴴ
      = ∑ c, U1 * (((R2 c b : ℝ) : ℂ) • pauli c) * U1ᴴ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ c, ∑ a, ((R1 a c * R2 c b : ℝ) : ℂ) • pauli a := Finset.sum_congr rfl fun c _ => this c
    _ = ∑ a, ∑ c, ((R1 a c * R2 c b : ℝ) : ℂ) • pauli a := Finset.sum_comm
    _ = ∑ a, (((R1 * R2) a b : ℝ) : ℂ) • pauli a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_smul, Matrix.mul_apply]; push_cast; rfl

def Rz (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![c, -s, 0; s, c, 0; 0, 0, 1]
def Rx (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, c, -s; 0, s, c]

theorem good_Rz (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Good (Rz (a ^ 2 - b ^ 2) (2 * a * b)) := by
  refine ⟨!![(a : ℂ) - b * Complex.I, 0; 0, (a : ℂ) + b * Complex.I], ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    have h' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · linear_combination h' + (-(b : ℂ) ^ 2) * Complex.I_sq
    · linear_combination h' + (-(b : ℂ) ^ 2) * Complex.I_sq
  · intro b'
    fin_cases b' <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, Rz, Matrix.mul_apply, Fin.sum_univ_succ, pow_two] <;>
      apply Complex.ext <;> simp <;> nlinarith [h]

theorem good_Rx (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Good (Rx (a ^ 2 - b ^ 2) (2 * a * b)) := by
  refine ⟨!![(a : ℂ), -(b * Complex.I); -(b * Complex.I), (a : ℂ)], ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    have h' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · linear_combination h' + (-(b : ℂ) ^ 2) * Complex.I_sq
    · ring
    · ring
    · linear_combination h' + (-(b : ℂ) ^ 2) * Complex.I_sq
  · intro b'
    fin_cases b' <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, Rx, Matrix.mul_apply, Fin.sum_univ_succ, pow_two] <;>
      apply Complex.ext <;> simp <;> nlinarith [h]

theorem unit_half (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a ^ 2 - b ^ 2 = c ∧ 2 * a * b = s := by
  set z : ℂ := ⟨c, s⟩ with hz
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [hz]
    nlinarith
  have hz0 : z ≠ 0 := by intro h0; rw [h0] at hn; simp at hn
  have hc : Real.cos (Complex.arg z) = c := by
    rw [Complex.cos_arg hz0, hn]; simp [hz]
  have hs : Real.sin (Complex.arg z) = s := by
    rw [Complex.sin_arg, hn]; simp [hz]
  refine ⟨Real.cos (Complex.arg z / 2), Real.sin (Complex.arg z / 2), ?_, ?_, ?_⟩
  · exact Real.cos_sq_add_sin_sq _
  · rw [← hc, show Complex.arg z = 2 * (Complex.arg z / 2) by ring, Real.cos_two_mul]
    have := Real.cos_sq_add_sin_sq (Complex.arg z / 2)
    simp only [show 2 * (Complex.arg z / 2) / 2 = Complex.arg z / 2 by ring]
    nlinarith
  · rw [← hs, show Complex.arg z = 2 * (Complex.arg z / 2) by ring, Real.sin_two_mul]
    simp only [show 2 * (Complex.arg z / 2) / 2 = Complex.arg z / 2 by ring]
    ring

theorem good_Rz_unit (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Good (Rz c s) := by
  obtain ⟨a, b, h1, h2, h3⟩ := unit_half c s h
  have := good_Rz a b h1
  rwa [h2, h3] at this

theorem good_Rx_unit (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Good (Rx c s) := by
  obtain ⟨a, b, h1, h2, h3⟩ := unit_half c s h
  have := good_Rx a b h1
  rwa [h2, h3] at this

theorem Rz_orth (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (Rz c s)ᵀ * Rz c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith

theorem Rx_orth (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (Rx c s)ᵀ * Rx c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rx, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith

theorem Rz_det (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (Rz c s).det = 1 := by
  simp [Rz, Matrix.det_fin_three]; nlinarith

theorem Rx_det (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (Rx c s).det = 1 := by
  simp [Rx, Matrix.det_fin_three]; nlinarith

theorem block_eq (q00 q01 q10 q11 : ℝ) (o00 : q00 ^ 2 + q10 ^ 2 = 1) (o11 : q01 ^ 2 + q11 ^ 2 = 1)
    (hd : q00 * q11 - q01 * q10 = 1) : q11 = q00 ∧ q01 = -q10 := by
  have hsq : (q11 - q00) ^ 2 + (q01 + q10) ^ 2 = 0 := by nlinarith
  have h1 : (q11 - q00) ^ 2 = 0 := by nlinarith [sq_nonneg (q11 - q00), sq_nonneg (q01 + q10)]
  have h2 : (q01 + q10) ^ 2 = 0 := by nlinarith [sq_nonneg (q11 - q00), sq_nonneg (q01 + q10)]
  have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
  have := pow_eq_zero_iff (two_ne_zero) |>.mp h2
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
theorem good_so3 (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1) (hd : R.det = 1) :
    Good R := by
  have hc : R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 = 1 := by
    have := congrFun (congrFun hR 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_succ] at this
    nlinarith [this]
  set sb : ℝ := Real.sqrt (1 - R 2 2 ^ 2) with hsbdef
  have hsb : sb ^ 2 = R 0 2 ^ 2 + R 1 2 ^ 2 := by
    rw [hsbdef, Real.sq_sqrt (by nlinarith [sq_nonneg (R 0 2), sq_nonneg (R 1 2)])]
    linarith
  have hsb0 : 0 ≤ sb := Real.sqrt_nonneg _
  obtain ⟨ca, sa, hu, h1, h2⟩ : ∃ ca sa : ℝ, ca ^ 2 + sa ^ 2 = 1 ∧ sa * sb = R 0 2 ∧
      -ca * sb = R 1 2 := by
    by_cases h0 : sb = 0
    · have e0 : R 0 2 = 0 := by rw [h0] at hsb; nlinarith [sq_nonneg (R 0 2), sq_nonneg (R 1 2)]
      have e1 : R 1 2 = 0 := by rw [h0] at hsb; nlinarith [sq_nonneg (R 0 2), sq_nonneg (R 1 2)]
      exact ⟨1, 0, by norm_num, by rw [h0, e0]; ring, by rw [h0, e1]; ring⟩
    · refine ⟨-R 1 2 / sb, R 0 2 / sb, ?_, ?_, ?_⟩
      · field_simp; nlinarith
      · field_simp
      · field_simp
  have hu2 : R 2 2 ^ 2 + sb ^ 2 = 1 := by rw [hsb]; linarith
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A = Rz ca sa * Rx (R 2 2) sb := ⟨_, rfl⟩
  have hA : Good A := hAdef ▸ good_mul (good_Rz_unit _ _ hu) (good_Rx_unit _ _ hu2)
  have hAo : Aᵀ * A = 1 := by
    rw [hAdef, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Rz ca sa)ᵀ,
      Rz_orth _ _ hu, Matrix.one_mul, Rx_orth _ _ hu2]
  have hAd : A.det = 1 := by
    rw [hAdef, Matrix.det_mul, Rz_det _ _ hu, Rx_det _ _ hu2, one_mul]
  have hAo' : A * Aᵀ = 1 := mul_eq_one_comm.mp hAo
  have hAe : ∀ i, A i 2 = R i 2 := by
    intro i
    fin_cases i <;> simp [hAdef, Rz, Rx, Matrix.mul_apply, Fin.sum_univ_succ] <;> linarith
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q = Aᵀ * R := ⟨_, rfl⟩
  have hRQ : R = A * Q := by
    rw [hQdef, ← Matrix.mul_assoc, hAo', Matrix.one_mul]
  have hQo : Qᵀ * Q = 1 := by
    rw [hQdef, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Rᵀ * A * (Aᵀ * R) = Rᵀ * (A * Aᵀ) * R := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hAo', Matrix.mul_one, hR]
  have hQd : Q.det = 1 := by
    rw [hQdef, Matrix.det_mul, Matrix.det_transpose, hAd, hd, one_mul]
  have hQe : ∀ i, Q i 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
    intro i
    rw [← hAo]
    simp only [hQdef, Matrix.mul_apply, Matrix.transpose_apply, hAe]
  have q02 : Q 0 2 = 0 := by rw [hQe]; simp
  have q12 : Q 1 2 = 0 := by rw [hQe]; simp
  have q22 : Q 2 2 = 1 := by rw [hQe]; simp
  have hQo' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQo
  have row := congrFun (congrFun hQo' 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_succ, q22] at row
  have q20 : Q 2 0 = 0 := by nlinarith [sq_nonneg (Q 2 0), sq_nonneg (Q 2 1)]
  have q21 : Q 2 1 = 0 := by nlinarith [sq_nonneg (Q 2 0), sq_nonneg (Q 2 1)]
  have o00 := congrFun (congrFun hQo 0) 0
  have o11 := congrFun (congrFun hQo 1) 1
  have o01 := congrFun (congrFun hQo 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_succ, q20, q21] at o00 o11 o01
  have hdQ : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by
    rw [Matrix.det_fin_three] at hQd
    rw [q02, q12, q22, q20, q21] at hQd
    linarith
  have o00' : Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 := by linarith only [o00]
  have o11' : Q 0 1 ^ 2 + Q 1 1 ^ 2 = 1 := by linarith only [o11]
  obtain ⟨e1, e2⟩ := block_eq _ _ _ _ o00' o11' hdQ
  have hQz : Q = Rz (Q 0 0) (Q 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rz, e1, e2, q02, q12, q22, q20, q21]
  have hQg : Good Q := by
    rw [hQz]; exact good_Rz_unit _ _ (by nlinarith)
  rw [hRQ]
  exact good_mul hA hQg

/-! ### Section 6: singular value decomposition -/

theorem onb_orth (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    (Matrix.of fun i j => b j i)ᵀ * (Matrix.of fun i j => b j i) = 1 := by
  ext j k
  have := (orthonormal_iff_ite.mp b.orthonormal) j k
  simp only [PiLp.inner_apply] at this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← this]
  simp [mul_comm]

theorem svd3 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ x : Fin 3 → ℝ, ∑ i, ((A *ᵥ x) i) ^ 2 ≤ ∑ i, (x i) ^ 2) :
    ∃ (W V : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ), Wᵀ * W = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ A = W * Matrix.diagonal s * Vᵀ := by
  have hS : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  obtain ⟨b, hbdef⟩ : ∃ b, b = hS.eigenvectorBasis := ⟨_, rfl⟩
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = hS.eigenvalues := ⟨_, rfl⟩
  have hev : ∀ j, (Aᴴ * A) *ᵥ ⇑(b j) = lam j • ⇑(b j) := by
    intro j; rw [hbdef, hlamdef]; exact hS.mulVec_eigenvectorBasis j
  have F1 : ∀ j k, ∑ i, b j i * b k i = if j = k then 1 else 0 := by
    intro j k
    have := (orthonormal_iff_ite.mp b.orthonormal) j k
    simpa [PiLp.inner_apply, mul_comm] using this
  have F2 : ∀ j k, ∑ i, (A *ᵥ ⇑(b j)) i * (A *ᵥ ⇑(b k)) i = if j = k then lam k else 0 := by
    intro j k
    have e1 : ∑ i, (A *ᵥ ⇑(b j)) i * (A *ᵥ ⇑(b k)) i =
        ⇑(b j) ⬝ᵥ ((Aᴴ * A) *ᵥ ⇑(b k)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp [Matrix.vecMul_transpose, dotProduct]
    rw [e1, hev k]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    have := F1 j k
    split_ifs with h
    · subst h; simp only [if_true] at this
      calc ∑ i, b j i * (lam j * b j i) = lam j * ∑ i, b j i * b j i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = lam j := by rw [this]; ring
    · simp only [h, if_false] at this
      calc ∑ i, b j i * (lam k * b k i) = lam k * ∑ i, b j i * b k i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [this]; ring
  have F3 : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1 := by
    intro j
    have h2 := F2 j j
    simp only [if_true] at h2
    have h1 := F1 j j
    simp only [if_true] at h1
    have h3 := hA (⇑(b j))
    constructor
    · rw [← h2]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    · rw [← h2]
      calc ∑ i, (A *ᵥ ⇑(b j)) i * (A *ᵥ ⇑(b j)) i = ∑ i, ((A *ᵥ ⇑(b j)) i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i, (b j i) ^ 2 := h3
        _ = 1 := by rw [← h1]; exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨sv, hsv⟩ : ∃ sv : Fin 3 → ℝ, sv = fun j => Real.sqrt (lam j) := ⟨_, rfl⟩
  have hs2 : ∀ j, sv j ^ 2 = lam j := fun j => by
    rw [hsv]; exact Real.sq_sqrt (F3 j).1
  have hs0 : ∀ j, 0 ≤ sv j := fun j => by rw [hsv]; exact Real.sqrt_nonneg _
  obtain ⟨f, hfdef⟩ : ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 3),
      f = fun j => (sv j)⁻¹ • WithLp.toLp 2 (A *ᵥ ⇑(b j)) := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : Set (Fin 3), T = {j | 0 < lam j} := ⟨_, rfl⟩
  have hf : Orthonormal ℝ (T.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [hTdef] at hi hj
    have hi' : 0 < lam i := hi
    have hj' : 0 < lam j := hj
    have hsi : sv i ≠ 0 := by
      intro h0; have := hs2 i; rw [h0] at this; linarith
    have hsj : sv j ≠ 0 := by
      intro h0; have := hs2 j; rw [h0] at this; linarith
    have hin : inner ℝ (f i) (f j) = (sv i)⁻¹ * (sv j)⁻¹ * ∑ x, (A *ᵥ ⇑(b i)) x * (A *ᵥ ⇑(b j)) x := by
      rw [hfdef]
      simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
      ring
    simp only [Set.domRestrict_apply]
    rw [hin, F2 i j]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, Subtype.mk.injEq]
      rw [← hs2 i]
      field_simp
    · simp [hij]
  obtain ⟨b', hb'⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have key : ∀ j, A *ᵥ ⇑(b j) = sv j • ⇑(b' j) := by
    intro j
    by_cases hj : 0 < lam j
    · have := hb' j (by rw [hTdef]; exact hj)
      rw [this, hfdef]
      have hsj : sv j ≠ 0 := by
        intro h0; have := hs2 j; rw [h0] at this; linarith
      ext x
      simp [hsj]
    · have h0 : lam j = 0 := le_antisymm (not_lt.mp hj) (F3 j).1
      have h2 := F2 j j
      simp only [if_true, h0] at h2
      have hz : ∀ x, (A *ᵥ ⇑(b j)) x = 0 := by
        intro x
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg ((A *ᵥ ⇑(b j)) i))).mp h2
          x (Finset.mem_univ x)
        exact mul_self_eq_zero.mp this
      have : sv j = 0 := by have := hs2 j; rw [h0] at this; exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      ext x
      simp [hz x, this]
  refine ⟨Matrix.of fun i j => b' j i, Matrix.of fun i j => b j i, sv, onb_orth b', onb_orth b,
    fun i => ⟨hs0 i, ?_⟩, ?_⟩
  · have := (F3 i).2
    nlinarith [hs2 i, hs0 i]
  · have hVV : (Matrix.of fun i j => b j i) * (Matrix.of fun i j => b j i)ᵀ = 1 :=
      mul_eq_one_comm.mp (onb_orth b)
    have hAV : A * (Matrix.of fun i j => b j i) =
        (Matrix.of fun i j => b' j i) * Matrix.diagonal sv := by
      ext i j
      have := congrFun (key j) i
      rw [Matrix.mul_diagonal]
      simp only [Matrix.mul_apply, Matrix.of_apply]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [this]; ring
    calc A = A * ((Matrix.of fun i j => b j i) * (Matrix.of fun i j => b j i)ᵀ) := by
          rw [hVV, Matrix.mul_one]
      _ = (A * (Matrix.of fun i j => b j i)) * (Matrix.of fun i j => b j i)ᵀ := by
          rw [Matrix.mul_assoc]
      _ = _ := by rw [hAV, Matrix.mul_assoc]

/-! ### Section 7: the core (sorried pieces) -/

def dtab : Fin 8 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1],
    ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1]]

noncomputable def wtab (s : Fin 3 → ℝ) (k : Fin 8) : ℝ :=
  (1 + dtab k 0 * s 0) / 2 * ((1 + dtab k 1 * s 1) / 2) * ((1 + dtab k 2 * s 2) / 2)

theorem dtab_pm (k : Fin 8) (i : Fin 3) : dtab k i = 1 ∨ dtab k i = -1 := by
  fin_cases k <;> fin_cases i <;> simp [dtab]

theorem wtab_nonneg (s : Fin 3 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (k : Fin 8) : 0 ≤ wtab s k := by
  have h : ∀ i, 0 ≤ (1 + dtab k i * s i) / 2 := by
    intro i
    have := hs i
    rcases dtab_pm k i with h | h <;> rw [h] <;> linarith
  unfold wtab
  exact mul_nonneg (mul_nonneg (h 0) (h 1)) (h 2)

theorem wtab_sum (s : Fin 3 → ℝ) : ∑ k, wtab s k = 1 := by
  simp [Fin.sum_univ_eight, wtab, dtab]
  ring

theorem wtab_mean (s : Fin 3 → ℝ) (i : Fin 3) : ∑ k, wtab s k * dtab k i = s i := by
  fin_cases i <;> simp [Fin.sum_univ_eight, wtab, dtab] <;> ring

theorem core (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ x : Fin 3 → ℝ, ∑ i, ((M *ᵥ x) i) ^ 2 ≤ ∑ i, (x i) ^ 2) :
    ∃ (p ε : Fin 8 → ℝ) (U : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ)
      (Rm : Fin 8 → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k, ε k = 1 ∨ ε k = -1) ∧
      (∀ k, U k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ k b, U k * pauli b * (U k)ᴴ = ∑ a, ((Rm k a b : ℝ) : ℂ) • pauli a) ∧
      M = ∑ k, (p k * ε k) • Rm k := by
  obtain ⟨W, V, s, hW, hV, hs, hMsvd⟩ := svd3 M hM
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  set O : Fin 8 → Matrix (Fin 3) (Fin 3) ℝ := fun k => W * Matrix.diagonal (dtab k) * Vᵀ with hO
  have hOo : ∀ k, (O k)ᵀ * O k = 1 := by
    intro k
    have hdd : Matrix.diagonal (dtab k) * Matrix.diagonal (dtab k) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      rcases dtab_pm k i with h | h <;> simp [h]
    simp only [hO, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc _
        = V * (Matrix.diagonal (dtab k) * (Wᵀ * W) * Matrix.diagonal (dtab k)) * Vᵀ := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, hdd, Matrix.mul_one, hVV]
  have hεε : ∀ k, (O k).det = 1 ∨ (O k).det = -1 := by
    intro k
    have := congrArg Matrix.det (hOo k)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact mul_self_eq_one_iff.mp this
  have hsum : M = ∑ k, wtab s k • O k := by
    have : Matrix.diagonal s = ∑ k, wtab s k • Matrix.diagonal (dtab k) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [wtab_mean]
      · simp [hij]
    rw [hMsvd, this]
    simp only [hO, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hR : ∀ k, ((O k).det • O k)ᵀ * ((O k).det • O k) = 1 ∧ ((O k).det • O k).det = 1 := by
    intro k
    have h2 : (O k).det * (O k).det = 1 := mul_self_eq_one_iff.mpr (hεε k)
    constructor
    · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, one_smul, hOo]
    · rw [Matrix.det_smul]
      simp only [Fintype.card_fin]
      calc (O k).det ^ 3 * (O k).det = ((O k).det * (O k).det) * ((O k).det * (O k).det) := by ring
        _ = 1 := by rw [h2]; norm_num
  have hG := fun k => good_so3 _ (hR k).1 (hR k).2
  choose U hU hUR using hG
  refine ⟨wtab s, fun k => (O k).det, U, fun k => (O k).det • O k, wtab_nonneg s hs, wtab_sum s,
    hεε, hU, hUR, ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (O k).det * (O k).det = 1 := mul_self_eq_one_iff.mpr (hεε k)
  show wtab s k • O k = (wtab s k * (O k).det) • ((O k).det • O k)
  rw [smul_smul, mul_assoc, h2, mul_one]

end GuanQinQDP.Dev.SignedUnitary

namespace GuanQinQDP.Restricted.Supplement

open GuanQinQDP.Dev.SignedUnitary BaconThesis.ExchangeUniv

theorem chk_signed_unitary_decomposition (E : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ)
    (hE : IsQuantumChannel E) :
    (0 < specNorm (blochMatrix ⇑E) →
      ∃ m : ℕ, m ≤ 8 ∧ ∃ (p ε : Fin m → ℝ) (U : Fin m → Matrix Qubit Qubit ℂ),
        (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k, ε k = 1 ∨ ε k = -1) ∧
          (∀ k, U k ∈ Matrix.unitaryGroup Qubit ℂ) ∧
          ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (Qubit × R) (Qubit × R) ℂ),
            X.IsHermitian → traceLeft X = 0 →
              applyFirst ⇑E X = ((specNorm (blochMatrix ⇑E) : ℝ) : ℂ) •
                ∑ k, ((p k * ε k : ℝ) : ℂ) •
                  (Matrix.kronecker (U k) (1 : Matrix R R ℂ) * X * 
                    (Matrix.kronecker (U k) (1 : Matrix R R ℂ))ᴴ)) ∧
    (specNorm (blochMatrix ⇑E) = 0 →
      ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix (Qubit × R) (Qubit × R) ℂ),
        X.IsHermitian → traceLeft X = 0 → applyFirst ⇑E X = 0) := by
  have hexp := E_expand E hE
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · set Θ := blochMatrix ⇑E with hΘdef
    set s := specNorm Θ with hsdef
    have hM : ∀ x : Fin 3 → ℝ, ∑ i, (((s⁻¹ • Θ) *ᵥ x) i) ^ 2 ≤ ∑ i, (x i) ^ 2 := by
      intro x
      have h := opnorm_bound Θ x
      have : ∀ i, (((s⁻¹ • Θ) *ᵥ x) i) ^ 2 = (s⁻¹) ^ 2 * ((Θ *ᵥ x) i) ^ 2 := by
        intro i
        simp [Matrix.smul_mulVec]
        ring
      simp only [this, ← Finset.mul_sum]
      calc (s⁻¹) ^ 2 * ∑ i, ((Θ *ᵥ x) i) ^ 2 ≤ (s⁻¹) ^ 2 * (s ^ 2 * ∑ i, (x i) ^ 2) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = ∑ i, (x i) ^ 2 := by field_simp
    obtain ⟨p, ε, U, Rm, hp, hp1, hε, hU, hUR, hMs⟩ := core _ hM
    refine ⟨8, le_rfl, p, ε, U, hp, hp1, hε, hU, ?_⟩
    intro R _ _ X _ hX
    refine reduce E Θ hexp (fun k => p k * ε k) s U Rm hUR ?_ X hX
    intro a b
    have h1 : Θ = s • ∑ k, (p k * ε k) • Rm k := by rw [← hMs, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [h1]
    simp [Matrix.sum_apply]
  · have hΘ0 := specNorm_zero (blochMatrix ⇑E) hs
    intro R _ _ X _ hX
    have := reduce (m := 0) E (blochMatrix ⇑E) hexp (fun k => 0) 0 (fun k => 1) (fun k => 1)
      (fun k => k.elim0) (by intro a b; simp [hΘ0]) X hX
    simpa using this

end GuanQinQDP.Restricted.Supplement
end

theorem solution : type_of% @GuanQinQDP.Restricted.Supplement.chk_signed_unitary_decomposition := @GuanQinQDP.Restricted.Supplement.chk_signed_unitary_decomposition
