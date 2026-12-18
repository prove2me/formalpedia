-- Prove2me | solution 1 for OpCharQT.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:26:41.504926+00:00
-- url     : https://prove2.me/submissions/0c4cf1a6-2e0b-4163-a52b-a440a09ac79f

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic

set_option autoImplicit false

open OpCharQT Matrix
open Real

namespace L17NT

lemma norm_sigma_le {L : Type*} [Field L] [Algebra ℚ L] (σ : L →ₐ[ℚ] ℂ) {z : L} {m : ℕ}
    (hm : 0 < m) (hz : z ^ m = 1) : ‖σ ((z + z⁻¹) / 2)‖ ≤ 1 := by
  have hσz : (σ z) ^ m = 1 := by rw [← map_pow, hz, map_one]
  have hn : ‖σ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hσz hm.ne'
  rw [map_div₀, map_add, map_inv₀, map_ofNat, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2, div_le_one (by norm_num)]
  calc ‖σ z + (σ z)⁻¹‖ ≤ ‖σ z‖ + ‖(σ z)⁻¹‖ := norm_add_le _ _
    _ = 2 := by rw [norm_inv, hn]; norm_num

/-- `cos(qπ)` is not an algebraic integer when `0 < cos(qπ) < 1`. -/
theorem not_isIntegral_cos (q : ℚ) (h0 : 0 < Real.cos (q * π)) (h1 : Real.cos (q * π) < 1) :
    ¬ IsIntegral ℤ (Real.cos (q * π)) := by
  classical
  intro hint
  set ζ : ℂ := Complex.exp (q * π * Complex.I) with hζ
  set m := 2 * q.den with hm
  have hmpos : 0 < m := by positivity
  have hζm : ζ ^ m = 1 := Complex.exp_rat_mul_pi_mul_I_pow_two_mul_den q
  have hζint : IsIntegral ℚ ζ := by
    refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hmpos.ne', ?_⟩
    simp [hζm]
  set L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ) with hL
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hζint
  set z : L := IntermediateField.AdjoinSimple.gen ℚ ζ with hz
  have hzval : (z : ℂ) = ζ := IntermediateField.AdjoinSimple.coe_gen ℚ ζ
  have hzm : z ^ m = 1 := by
    apply Subtype.val_injective
    simp only [IntermediateField.coe_pow, hzval, hζm, IntermediateField.coe_one]
  set x : L := (z + z⁻¹) / 2 with hx
  have hxval : (x : ℂ) = ((Real.cos (q * π) : ℝ) : ℂ) := by
    rw [hx, IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_inv,
      hzval, Complex.ofReal_cos, Complex.cos, hζ]
    push_cast
    rw [← Complex.exp_neg]
    congr 1
    ring_nf
  -- integrality of `x`
  have hxintC : IsIntegral ℤ (x : ℂ) := by
    rw [hxval]
    have := hint.algebraMap (B := ℂ)
    simpa using this
  have hxint : IsIntegral ℤ x := by
    have hinj : Function.Injective ((IntermediateField.val L).restrictScalars ℤ) :=
      Subtype.val_injective
    exact (isIntegral_algHom_iff ((IntermediateField.val L).restrictScalars ℤ) hinj).mp hxintC
  have hnint : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ hxint
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnint
  -- product formula
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  have hle : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ 1 := fun σ => norm_sigma_le σ hmpos hzm
  set σ0 : L →ₐ[ℚ] ℂ := IntermediateField.val L with hσ0
  have hσ0x : ‖σ0 x‖ < 1 := by
    have : σ0 x = (x : ℂ) := rfl
    rw [this, hxval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact h1
  have hlt : ‖∏ σ : L →ₐ[ℚ] ℂ, σ x‖ < 1 := by
    rw [norm_prod, ← Finset.mul_prod_erase Finset.univ (fun σ => ‖σ x‖) (Finset.mem_univ σ0)]
    have hrest : ∏ σ ∈ Finset.univ.erase σ0, ‖σ x‖ ≤ 1 :=
      Finset.prod_le_one (fun σ _ => norm_nonneg _) (fun σ _ => hle σ)
    calc ‖σ0 x‖ * ∏ σ ∈ Finset.univ.erase σ0, ‖σ x‖ ≤ ‖σ0 x‖ * 1 :=
          mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hσ0x
  rw [← hprod, ← hk] at hlt
  have hk0 : k = 0 := by
    have : ‖((k : ℚ) : ℂ)‖ < 1 := by simpa using hlt
    have h2 : |(k : ℝ)| < 1 := by
      rw [show ((k : ℚ) : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs] at this
      exact this
    have : |k| < 1 := by exact_mod_cast h2
    have := abs_lt.mp this
    omega
  rw [hk0] at hk
  have hn0 : Algebra.norm ℚ x = 0 := by rw [← hk]; simp
  have hx0 : x = 0 := (Algebra.norm_eq_zero_iff).mp hn0
  have : ((Real.cos (q * π) : ℝ) : ℂ) = 0 := by rw [← hxval, hx0]; rfl
  have : Real.cos (q * π) = 0 := by exact_mod_cast this
  linarith

end L17NT

namespace L17

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

instance : FirstCountableTopology M3 :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

abbrev SO3 : Submonoid M3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

lemma mem_SO3 {A : M3} : A ∈ SO3 ↔ Aᵀ * A = 1 ∧ A.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']

lemma SO3_mul_transpose {A : M3} (h : A ∈ SO3) : A * Aᵀ = 1 := by
  have h1 := (Matrix.mem_specialOrthogonalGroup_iff.mp h).1
  exact (Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).mp h1

lemma SO3_transpose_mul {A : M3} (h : A ∈ SO3) : Aᵀ * A = 1 := (mem_SO3.mp h).1

lemma SO3_transpose_mem {A : M3} (h : A ∈ SO3) : Aᵀ ∈ SO3 := by
  rw [mem_SO3]
  refine ⟨by rw [transpose_transpose]; exact SO3_mul_transpose h, ?_⟩
  rw [det_transpose]; exact (mem_SO3.mp h).2

lemma Rz_eq (a : ℝ) : Rz a = Real.cos a • !![1, 0, 0; 0, 1, 0; 0, 0, 0] +
    Real.sin a • !![0, 1, 0; -1, 0, 0; 0, 0, 0] + !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rz]

lemma Rx_eq (a : ℝ) : Rx a = Real.cos a • !![0, 0, 0; 0, 1, 0; 0, 0, 1] +
    Real.sin a • !![0, 0, 0; 0, 0, 1; 0, -1, 0] + !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rx]

lemma continuous_Rz : Continuous Rz := by
  have : Rz = fun a => Real.cos a • !![(1 : ℝ), 0, 0; 0, 1, 0; 0, 0, 0] +
      Real.sin a • !![(0 : ℝ), 1, 0; -1, 0, 0; 0, 0, 0] + !![(0 : ℝ), 0, 0; 0, 0, 0; 0, 0, 1] :=
    funext Rz_eq
  rw [this]; fun_prop

lemma continuous_Rx : Continuous Rx := by
  have : Rx = fun a => Real.cos a • !![(0 : ℝ), 0, 0; 0, 1, 0; 0, 0, 1] +
      Real.sin a • !![(0 : ℝ), 0, 0; 0, 0, 1; 0, -1, 0] + !![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0] :=
    funext Rx_eq
  rw [this]; fun_prop

lemma Rz_mul (a b : ℝ) : Rz a * Rz b = Rz (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rz, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

lemma Rx_mul (a b : ℝ) : Rx a * Rx b = Rx (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rx, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

lemma Rz_zero : Rz 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rz]

lemma Rx_zero : Rx 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rx]

lemma Rz_two_pi : Rz (2 * Real.pi) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rz]

lemma Rx_two_pi : Rx (2 * Real.pi) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rx]

lemma Rz_mem (a : ℝ) : Rz a ∈ SO3 := by
  rw [mem_SO3]
  have h := Real.sin_sq_add_cos_sq a
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Rz, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · simp [Rz, Matrix.det_fin_three]; nlinarith

lemma Rx_mem (a : ℝ) : Rx a ∈ SO3 := by
  rw [mem_SO3]
  have h := Real.sin_sq_add_cos_sq a
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · simp [Rx, Matrix.det_fin_three]; nlinarith

lemma Rz_pow (a : ℝ) (k : ℕ) : Rz a ^ k = Rz (k * a) := by
  induction k with
  | zero => simp [Rz_zero]
  | succ k ih => rw [pow_succ, ih, Rz_mul]; push_cast; ring_nf

lemma Rz_transpose (a : ℝ) : (Rz a)ᵀ = Rz (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rz]

lemma Rx_transpose (a : ℝ) : (Rx a)ᵀ = Rx (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rx]


lemma isClosed_SO3 : IsClosed (SO3 : Set M3) := by
  have : (SO3 : Set M3) = {A : M3 | Aᵀ * A = 1} ∩ {A : M3 | A.det = 1} := by
    ext A; simp only [SetLike.mem_coe, mem_SO3, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [this]
  exact (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)

lemma SO3_entry_sq_le {A : M3} (h : A ∈ SO3) (i j : Fin 3) : A i j ^ 2 ≤ 1 := by
  have h1 := congrFun (congrFun (SO3_transpose_mul h) j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
  have h2 : ∑ k, A k j ^ 2 = 1 := by rw [← h1]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [← h2]
  exact Finset.single_le_sum (f := fun k => A k j ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)

lemma isCompact_SO3 : IsCompact (SO3 : Set M3) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.pi Set.univ fun _ : Fin 3 =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_SO3 ?_
  intro A hA
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i j
  have := SO3_entry_sq_le hA i j
  constructor <;> nlinarith [sq_nonneg (A i j + 1), sq_nonneg (A i j - 1)]

lemma pow_transpose_mul_pow {g : M3} (hg : g ∈ SO3) {m n : ℕ} (hmn : m ≤ n) :
    (g ^ m)ᵀ * g ^ n = g ^ (n - m) := by
  have hc : Commute gᵀ g := by
    rw [Commute, SemiconjBy, SO3_transpose_mul hg, SO3_mul_transpose hg]
  rw [Matrix.transpose_pow]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, ← mul_assoc, ← hc.mul_pow, SO3_transpose_mul hg, one_pow, one_mul,
    Nat.add_sub_cancel_left]

/-- A closed submonoid of `SO(3)` is closed under transposition (inverses). -/
lemma transpose_mem_of_closed {K : Set M3} (hKc : IsClosed K) (hKS : K ⊆ SO3)
    (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hone : (1 : M3) ∈ K) {g : M3} (hg : g ∈ K) :
    gᵀ ∈ K := by
  have hpow : ∀ k : ℕ, g ^ k ∈ K := by
    intro k
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ hg
  have hgS : g ∈ SO3 := hKS hg
  obtain ⟨L, hLS, φ, hφ, hlim⟩ := isCompact_SO3.tendsto_subseq (fun k => hKS (hpow k))
  have hlim2 : Filter.Tendsto (fun k => (g ^ φ k)ᵀ * g ^ φ (k + 1)) Filter.atTop
      (nhds (Lᵀ * L)) := by
    have h1 : Filter.Tendsto (fun k => g ^ φ (k + 1)) Filter.atTop (nhds L) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have hT : Filter.Tendsto (fun k => (g ^ φ k)ᵀ) Filter.atTop (nhds Lᵀ) :=
      ((continuous_id.matrix_transpose).tendsto L).comp hlim
    exact hT.mul h1
  rw [SO3_transpose_mul hLS] at hlim2
  have hlim3 : Filter.Tendsto (fun k => gᵀ * ((g ^ φ k)ᵀ * g ^ φ (k + 1))) Filter.atTop
      (nhds (gᵀ * 1)) := tendsto_const_nhds.mul hlim2
  rw [mul_one] at hlim3
  refine hKc.mem_of_tendsto hlim3 (Filter.Eventually.of_forall fun k => ?_)
  have hlt : φ k < φ (k + 1) := hφ (Nat.lt_succ_self k)
  have e : gᵀ * ((g ^ φ k)ᵀ * g ^ φ (k + 1)) = g ^ (φ (k + 1) - φ k - 1) := by
    rw [pow_transpose_mul_pow hgS hlt.le]
    obtain ⟨j, hj⟩ : ∃ j, φ (k + 1) - φ k = j + 1 := ⟨φ (k + 1) - φ k - 1, by omega⟩
    rw [hj, pow_succ', ← mul_assoc, SO3_transpose_mul hgS, one_mul, Nat.add_sub_cancel]
  rw [e]; exact hpow _


/-! ### Reflections through axes (half-turns) and stabilizers -/

abbrev V3 := Fin 3 → ℝ

/-- The half-turn about the axis `u ≠ 0`: `x ↦ 2 (u·x)/(u·u) u − x`. -/
noncomputable def refl (u : V3) : M3 := (2 / (u ⬝ᵥ u)) • vecMulVec u u - 1

lemma refl_mulVec (u x : V3) : refl u *ᵥ x = (2 * (u ⬝ᵥ x) / (u ⬝ᵥ u)) • u - x := by
  rw [refl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

lemma dot_pos_of_ne {u : V3} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  have h := dotProduct_self_star_pos_iff.mpr hu
  simpa using h

lemma smul_vecMulVec_sub_one_mem (u : V3) (c : ℝ) (hc : c * (u ⬝ᵥ u) = 2) :
    c • vecMulVec u u - 1 ∈ SO3 := by
  have hc' : c * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) = 2 := by
    simpa [dotProduct, Fin.sum_univ_three] using hc
  rw [mem_SO3]
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, Matrix.one_apply, Fin.sum_univ_three, smul_eq_mul]
    fin_cases i <;> fin_cases j
    · simp; linear_combination (c * u 0 * u 0) * hc'
    · simp; linear_combination (c * u 0 * u 1) * hc'
    · simp; linear_combination (c * u 0 * u 2) * hc'
    · simp; linear_combination (c * u 1 * u 0) * hc'
    · simp; linear_combination (c * u 1 * u 1) * hc'
    · simp; linear_combination (c * u 1 * u 2) * hc'
    · simp; linear_combination (c * u 2 * u 0) * hc'
    · simp; linear_combination (c * u 2 * u 1) * hc'
    · simp; linear_combination (c * u 2 * u 2) * hc'
  · simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      Matrix.one_apply, smul_eq_mul]
    simp
    linear_combination hc'

lemma refl_mem {u : V3} (hu : u ≠ 0) : refl u ∈ SO3 := by
  have hpos := dot_pos_of_ne hu
  exact smul_vecMulVec_sub_one_mem u _ (by field_simp)


/-- `K` contains the whole stabilizer of the vector `v` in `SO(3)`. -/
def StabIn (K : Set M3) (v : V3) : Prop := ∀ R ∈ SO3, R *ᵥ v = v → R ∈ K

lemma StabIn_conj {K : Set M3} (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) {v : V3} (hv : StabIn K v)
    {Q : M3} (hQS : Q ∈ SO3) (hQ : Q ∈ K) (hQt : Qᵀ ∈ K) : StabIn K (Q *ᵥ v) := by
  intro R hR hRv
  have h1 : Qᵀ * R * Q ∈ SO3 := mul_mem (mul_mem (SO3_transpose_mem hQS) hR) hQS
  have h2 : (Qᵀ * R * Q) *ᵥ v = v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_mulVec,
      SO3_transpose_mul hQS, Matrix.one_mulVec]
  have h3 := hv _ h1 h2
  have e : R = Q * (Qᵀ * R * Q) * Qᵀ := by
    have : Q * (Qᵀ * R * Q) * Qᵀ = (Q * Qᵀ) * R * (Q * Qᵀ) := by simp only [mul_assoc]
    rw [this, SO3_mul_transpose hQS, one_mul, mul_one]
  rw [e]; exact hmul _ (hmul _ hQ _ h3) _ hQt

lemma StabIn_smul {K : Set M3} {v : V3} {t : ℝ} (ht : t ≠ 0) (h : StabIn K v) :
    StabIn K (t • v) := by
  intro R hR hRv
  apply h R hR
  rw [Matrix.mulVec_smul] at hRv
  exact smul_right_injective _ ht hRv

lemma eq_of_dot_eq_one {a b : V3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 1) :
    a = b := by
  have h : (a - b) ⬝ᵥ (a - b) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm b a, ha, hb, hab]; ring
  have := dotProduct_self_eq_zero.mp h
  exact sub_eq_zero.mp this

/-- Rotations about the axis `n` act transitively on each circle `{x | x·n = β, x·x = r}`. -/
lemma circle_trans {n b c : V3} (hn : n ⬝ᵥ n = 1) (hbc : b ⬝ᵥ n = c ⬝ᵥ n)
    (hbb : b ⬝ᵥ b = c ⬝ᵥ c) : ∃ R ∈ SO3, R *ᵥ n = n ∧ R *ᵥ b = c := by
  set β := b ⬝ᵥ n with hβ
  set bp := b - β • n with hbp
  set cp := c - β • n with hcp
  have hbpn : bp ⬝ᵥ n = 0 := by
    rw [hbp, sub_dotProduct, smul_dotProduct, hn, smul_eq_mul, mul_one, sub_self]
  have hcpn : cp ⬝ᵥ n = 0 := by
    rw [hcp, sub_dotProduct, smul_dotProduct, hn, smul_eq_mul, mul_one, ← hbc, sub_self]
  have hnbp : n ⬝ᵥ bp = 0 := by rw [dotProduct_comm]; exact hbpn
  have hncp : n ⬝ᵥ cp = 0 := by rw [dotProduct_comm]; exact hcpn
  have hb_eq : b = β • n + bp := by rw [hbp]; abel
  have hc_eq : c = β • n + cp := by rw [hcp]; abel
  have hr : bp ⬝ᵥ bp = cp ⬝ᵥ cp := by
    have e1 : b ⬝ᵥ b = β ^ 2 + bp ⬝ᵥ bp := by
      rw [hb_eq]; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        hn, hnbp, hbpn, smul_eq_mul]; ring
    have e2 : c ⬝ᵥ c = β ^ 2 + cp ⬝ᵥ cp := by
      rw [hc_eq]; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        hn, hncp, hcpn, smul_eq_mul]; ring
    linarith
  by_cases h1 : bp = cp
  · refine ⟨1, one_mem _, by simp, ?_⟩
    rw [Matrix.one_mulVec, hb_eq, hc_eq, h1]
  by_cases h2 : bp + cp = 0
  · refine ⟨refl n, refl_mem (by intro h; rw [h] at hn; simp at hn), ?_, ?_⟩
    · rw [refl_mulVec, hn]; ext i; simp; ring
    · rw [refl_mulVec, hn, hc_eq]
      have : cp = -bp := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
      rw [this, hb_eq]
      have hd : n ⬝ᵥ (β • n + bp) = β := by
        rw [dotProduct_add, dotProduct_smul, hn, hnbp, smul_eq_mul]; ring
      rw [hd]; ext i; simp; ring
  · have hbp0 : bp ≠ 0 := by
      intro h0
      apply h1
      rw [h0] at hr ⊢
      simp at hr
      exact (dotProduct_self_eq_zero.mp hr.symm).symm
    have hq1 : 0 < bp ⬝ᵥ bp := dot_pos_of_ne hbp0
    have hq2 : 0 < (bp + cp) ⬝ᵥ (bp + cp) := dot_pos_of_ne h2
    refine ⟨refl (bp + cp) * refl bp, mul_mem (refl_mem h2) (refl_mem hbp0), ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, refl_mulVec bp n, hbpn]
      simp only [mul_zero, zero_div, zero_smul, zero_sub]
      rw [Matrix.mulVec_neg, refl_mulVec, add_dotProduct, hbpn, hcpn]
      simp
    · have e3 : refl bp *ᵥ b = -(β • n) + bp := by
        rw [refl_mulVec, hb_eq]
        have hd : bp ⬝ᵥ (β • n + bp) = bp ⬝ᵥ bp := by
          rw [dotProduct_add, dotProduct_smul, hbpn, smul_eq_mul]; ring
        rw [hd]
        have : 2 * (bp ⬝ᵥ bp) / (bp ⬝ᵥ bp) = 2 := by field_simp
        rw [this]; ext i; simp; ring
      rw [← Matrix.mulVec_mulVec, e3, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
        refl_mulVec, refl_mulVec, add_dotProduct, hbpn, hcpn, add_zero]
      have hd2 : (bp + cp) ⬝ᵥ bp = bp ⬝ᵥ bp + cp ⬝ᵥ bp := by rw [add_dotProduct]
      have hd3 : (bp + cp) ⬝ᵥ (bp + cp) = 2 * (bp ⬝ᵥ bp + cp ⬝ᵥ bp) := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm bp cp, ← hr]; ring
      rw [hd2, hd3]
      have hne : bp ⬝ᵥ bp + cp ⬝ᵥ bp ≠ 0 := by
        intro h0; rw [hd3, h0] at hq2; simp at hq2
      have : 2 * (bp ⬝ᵥ bp + cp ⬝ᵥ bp) / (2 * (bp ⬝ᵥ bp + cp ⬝ᵥ bp)) = 1 := by
        field_simp
      rw [this, hc_eq]; ext i; simp


/-- Cap doubling: if `K` contains the stabilizers of `n` and of every unit vector on the cone
`c·n = k`, then it contains the stabilizer of every unit `w` with `w·n ≥ 2k² − 1`. -/
lemma cap_double {K : Set M3} (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (htr : ∀ g ∈ K, gᵀ ∈ K)
    {n : V3} (hn : n ⬝ᵥ n = 1) (hSn : StabIn K n) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcone : ∀ c : V3, c ⬝ᵥ c = 1 → c ⬝ᵥ n = k → StabIn K c)
    {w : V3} (hw : w ⬝ᵥ w = 1) (hwn : 2 * k ^ 2 - 1 ≤ w ⬝ᵥ n) : StabIn K w := by
  obtain ⟨s, hws⟩ : ∃ s, w ⬝ᵥ n = s := ⟨_, rfl⟩
  have hnws : n ⬝ᵥ w = s := by rw [dotProduct_comm]; exact hws
  rw [hws] at hwn
  have hs1 : s ≤ 1 := by
    have h : 0 ≤ (w - n) ⬝ᵥ (w - n) := by
      have := dotProduct_star_self_nonneg (w - n); simpa using this
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hw, hn, hnws, hws] at h; linarith
  have hs2 : -1 ≤ s := by
    have h : 0 ≤ (w + n) ⬝ᵥ (w + n) := by
      have := dotProduct_star_self_nonneg (w + n); simpa using this
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hw, hn, hnws, hws] at h; linarith
  rcases eq_or_lt_of_le hs1 with h1 | h1
  · have : w = n := eq_of_dot_eq_one hw hn (by rw [hws, h1])
    rw [this]; exact hSn
  rcases eq_or_lt_of_le hs2 with h2 | h2
  · have hwn' : w = (-1 : ℝ) • n := by
      have h3 : (w + n) ⬝ᵥ (w + n) = 0 := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hw, hn, hnws, hws, ← h2]; ring
      have := dotProduct_self_eq_zero.mp h3
      rw [eq_neg_of_add_eq_zero_left this]; simp
    rw [hwn']; exact StabIn_smul (by norm_num) hSn
  have hpos1 : 0 < 1 + s := by linarith
  have hpos2 : 0 < 1 - s ^ 2 := by nlinarith
  have hk2 : 2 * k ^ 2 / (1 + s) ≤ 1 := by rw [div_le_one hpos1]; linarith
  obtain ⟨μ, hμsq⟩ : ∃ μ : ℝ, μ ^ 2 = (1 - 2 * k ^ 2 / (1 + s)) / (1 - s ^ 2) :=
    ⟨_, Real.sq_sqrt (div_nonneg (by linarith) hpos2.le)⟩
  obtain ⟨x, hx⟩ : ∃ x, n ⨯₃ w = x := ⟨_, rfl⟩
  have hnx : n ⬝ᵥ x = 0 := by rw [← hx]; exact dot_self_cross n w
  have hwx : w ⬝ᵥ x = 0 := by rw [← hx]; exact dot_cross_self n w
  have hxn : x ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact hnx
  have hxw : x ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact hwx
  have hxx : x ⬝ᵥ x = 1 - s ^ 2 := by
    rw [← hx, cross_dot_cross, hn, hw, hnws, hws]; ring
  set c : V3 := (k / (1 + s)) • (n + w) + μ • x with hc
  have hcn : c ⬝ᵥ n = k := by
    simp only [hc, add_dotProduct, smul_dotProduct, smul_eq_mul, hn, hws, hxn, mul_zero, add_zero]
    field_simp
  have hcw : c ⬝ᵥ w = k := by
    simp only [hc, add_dotProduct, smul_dotProduct, smul_eq_mul, hw, hnws, hxw]
    field_simp; ring
  have hcc : c ⬝ᵥ c = 1 := by
    simp only [hc, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hn, hw, hws, hnws, hxn, hxw, hnx, hwx, hxx]
    simp only [mul_zero, add_zero, zero_add]
    have e : k / (1 + s) * (k / (1 + s) * (1 + s) + k / (1 + s) * (s + 1)) + μ * (μ * (1 - s ^ 2)) =
        2 * k ^ 2 / (1 + s) + μ ^ 2 * (1 - s ^ 2) := by field_simp; ring
    rw [e, hμsq]
    field_simp
    ring
  obtain ⟨R, hRS, hRc, hRn⟩ := circle_trans hcc (b := n) (c := w)
    (by rw [dotProduct_comm, hcn, dotProduct_comm, hcw]) (by rw [hn, hw])
  have hRK : R ∈ K := hcone c hcc hcn R hRS hRc
  have := StabIn_conj hmul hSn hRS hRK (htr R hRK)
  rwa [hRn] at this


lemma dot_ge_neg_one {w n : V3} (hw : w ⬝ᵥ w = 1) (hn : n ⬝ᵥ n = 1) : -1 ≤ w ⬝ᵥ n := by
  have h : 0 ≤ (w + n) ⬝ᵥ (w + n) := by
    have := dotProduct_star_self_nonneg (w + n); simpa using this
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hw, hn, dotProduct_comm n w] at h; linarith

lemma dot_le_one {w n : V3} (hw : w ⬝ᵥ w = 1) (hn : n ⬝ᵥ n = 1) : w ⬝ᵥ n ≤ 1 := by
  have h : 0 ≤ (w - n) ⬝ᵥ (w - n) := by
    have := dotProduct_star_self_nonneg (w - n); simpa using this
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hw, hn, dotProduct_comm n w] at h; linarith

/-- Iterating the cap doubling from one cone reaches every axis. -/
lemma all_stab {K : Set M3} (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (htr : ∀ g ∈ K, gᵀ ∈ K)
    {n : V3} (hn : n ⬝ᵥ n = 1) (hSn : StabIn K n) {k0 : ℝ} (hk00 : 0 ≤ k0) (hk01 : k0 < 1)
    (hcone0 : ∀ c : V3, c ⬝ᵥ c = 1 → c ⬝ᵥ n = k0 → StabIn K c) :
    ∀ w : V3, w ⬝ᵥ w = 1 → StabIn K w := by
  set δ := 1 - k0 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have key : ∀ N : ℕ, ∀ k : ℝ, 0 ≤ k → k ≤ k0 → k ≤ N * δ →
      (∀ c : V3, c ⬝ᵥ c = 1 → c ⬝ᵥ n = k → StabIn K c) → ∀ w : V3, w ⬝ᵥ w = 1 → StabIn K w := by
    intro N
    induction N with
    | zero =>
      intro k hk0 _ hkN hcone w hw
      have hk : k = 0 := by simp at hkN; linarith
      subst hk
      exact cap_double hmul htr hn hSn le_rfl (by norm_num) hcone hw
        (by have := dot_ge_neg_one hw hn; linarith)
    | succ N ih =>
      intro k hk0 hkk0 hkN hcone
      have hk1 : k < 1 := lt_of_le_of_lt hkk0 hk01
      set k' := max (2 * k ^ 2 - 1) 0 with hk'
      apply ih k' (le_max_right _ _)
      · rw [hk', max_le_iff]; constructor
        · nlinarith
        · exact hk00
      · rw [hk', max_le_iff]; constructor
        · have h1 : δ ≤ k - (2 * k ^ 2 - 1) := by
            have : k - (2 * k ^ 2 - 1) = (1 - k) * (1 + 2 * k) := by ring
            rw [this, hδ]; nlinarith
          push_cast at hkN; nlinarith
        · positivity
      · intro c hc hcn
        exact cap_double hmul htr hn hSn hk0 hk1 hcone hc (by rw [hcn]; exact le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_ge (k0 / δ)
  refine key N k0 hk00 le_rfl ?_ hcone0
  rwa [div_le_iff₀ hδpos] at hN

/-- `refl u` fixes its axis. -/
lemma refl_mulVec_self {u : V3} (hu : u ≠ 0) : refl u *ᵥ u = u := by
  have hpos := dot_pos_of_ne hu
  rw [refl_mulVec]
  have : 2 * (u ⬝ᵥ u) / (u ⬝ᵥ u) = 2 := by field_simp
  rw [this]; ext i; simp; ring

lemma StabIn_of_ne {K : Set M3} (hall : ∀ w : V3, w ⬝ᵥ w = 1 → StabIn K w) {u : V3}
    (hu : u ≠ 0) : StabIn K u := by
  have hpos := dot_pos_of_ne hu
  set t := Real.sqrt (u ⬝ᵥ u) with ht
  have htpos : 0 < t := Real.sqrt_pos.mpr hpos
  have h1 : (t⁻¹ • u) ⬝ᵥ (t⁻¹ • u) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      inv_pow, ht, Real.sq_sqrt hpos.le]
    field_simp
  have := StabIn_smul (t := t) htpos.ne' (hall _ h1)
  rwa [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul] at this

/-- If `K` contains the stabilizer of every axis, it contains `SO(3)`. -/
lemma SO3_subset_of_all_stab {K : Set M3} (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K)
    (hall : ∀ w : V3, w ⬝ᵥ w = 1 → StabIn K w) : (SO3 : Set M3) ⊆ K := by
  intro R hR
  set e3 : V3 := ![0, 0, 1] with he3
  set v := R *ᵥ e3 with hv
  have he3u : e3 ⬝ᵥ e3 = 1 := by simp [he3, dotProduct, Fin.sum_univ_three]
  have hvu : v ⬝ᵥ v = 1 := by
    rw [hv, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, SO3_transpose_mul hR,
      Matrix.vecMul_one, he3u]
  -- a half-turn `Q ∈ K` with `Q e3 = v`
  obtain ⟨Q, hQS, hQK, hQe, hQt⟩ : ∃ Q ∈ SO3, Q ∈ K ∧ Q *ᵥ e3 = v ∧ Qᵀ = Q := by
    by_cases hv3 : e3 + v = 0
    · set e1 : V3 := ![1, 0, 0] with he1
      have he1ne : e1 ≠ 0 := by intro h; have := congrFun h 0; simp [he1] at this
      refine ⟨refl e1, refl_mem he1ne, StabIn_of_ne hall he1ne _ (refl_mem he1ne)
        (refl_mulVec_self he1ne), ?_, ?_⟩
      · rw [refl_mulVec]
        have : v = -e3 := eq_neg_of_add_eq_zero_right hv3
        rw [this]; ext i; fin_cases i <;> simp [he1, he3, dotProduct, Fin.sum_univ_three]
      · simp [refl, Matrix.transpose_sub, Matrix.transpose_smul, transpose_vecMulVec]
    · refine ⟨refl (e3 + v), refl_mem hv3, StabIn_of_ne hall hv3 _ (refl_mem hv3)
        (refl_mulVec_self hv3), ?_, ?_⟩
      · rw [refl_mulVec]
        have hpos := dot_pos_of_ne hv3
        have h1 : (e3 + v) ⬝ᵥ e3 = 1 + v ⬝ᵥ e3 := by rw [add_dotProduct, he3u]
        have h2 : (e3 + v) ⬝ᵥ (e3 + v) = 2 * (1 + v ⬝ᵥ e3) := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add, he3u, hvu, dotProduct_comm e3 v]; ring
        have hne : 1 + v ⬝ᵥ e3 ≠ 0 := by intro h0; rw [h2, h0] at hpos; simp at hpos
        rw [h1, h2]
        have : 2 * (1 + v ⬝ᵥ e3) / (2 * (1 + v ⬝ᵥ e3)) = 1 := by field_simp
        rw [this, one_smul]; abel
      · simp [refl, Matrix.transpose_sub, Matrix.transpose_smul, transpose_vecMulVec]
  have hQQ : Q * Q = 1 := by
    have := SO3_transpose_mul hQS; rwa [hQt] at this
  have hst : (Qᵀ * R) *ᵥ e3 = e3 := by
    rw [hQt, ← Matrix.mulVec_mulVec, ← hv, ← hQe, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hmem : Qᵀ * R ∈ K := hall e3 he3u _ (mul_mem (SO3_transpose_mem hQS) hR) hst
  have e : R = Q * (Qᵀ * R) := by rw [← mul_assoc, SO3_mul_transpose hQS, one_mul]
  rw [e]; exact hmul _ hQK _ hmem

/-- Main reduction: a closed submonoid of `SO(3)` containing the stabilizers of two
non-parallel axes is all of `SO(3)`. -/
lemma eq_SO3_of_two_stabs {K : Set M3} (hKc : IsClosed K) (hKS : K ⊆ SO3)
    (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hone : (1 : M3) ∈ K)
    {n b : V3} (hn : n ⬝ᵥ n = 1) (hb : b ⬝ᵥ b = 1) (hbn1 : b ⬝ᵥ n ≠ 1) (hbn2 : b ⬝ᵥ n ≠ -1)
    (hSn : StabIn K n) (hSb : StabIn K b) : K = SO3 := by
  have htr : ∀ g ∈ K, gᵀ ∈ K := fun g hg => transpose_mem_of_closed hKc hKS hmul hone hg
  -- choose the sign so that `k0 = b'·n ≥ 0`
  obtain ⟨b', hb', hSb', hk0, hk1⟩ : ∃ b' : V3, b' ⬝ᵥ b' = 1 ∧ StabIn K b' ∧ 0 ≤ b' ⬝ᵥ n ∧
      b' ⬝ᵥ n < 1 := by
    have h1 := dot_le_one hb hn
    have h2 := dot_ge_neg_one hb hn
    by_cases hs : 0 ≤ b ⬝ᵥ n
    · exact ⟨b, hb, hSb, hs, lt_of_le_of_ne h1 hbn1⟩
    · refine ⟨(-1 : ℝ) • b, ?_, StabIn_smul (by norm_num) hSb, ?_, ?_⟩
      · rw [smul_dotProduct, dotProduct_smul, hb]; simp
      · rw [smul_dotProduct]; simp; linarith
      · rw [smul_dotProduct]; simp
        have : b ⬝ᵥ n ≠ -1 := hbn2
        have h3 : -1 < b ⬝ᵥ n := lt_of_le_of_ne h2 (Ne.symm this)
        linarith
  have hcone : ∀ c : V3, c ⬝ᵥ c = 1 → c ⬝ᵥ n = b' ⬝ᵥ n → StabIn K c := by
    intro c hc hcn
    obtain ⟨R, hRS, hRn, hRb⟩ := circle_trans hn (b := b') (c := c) hcn.symm (by rw [hb', hc])
    have hRK : R ∈ K := hSn R hRS hRn
    have := StabIn_conj hmul hSb' hRS hRK (htr R hRK)
    rwa [hRb] at this
  apply Set.Subset.antisymm hKS
  exact SO3_subset_of_all_stab hmul (all_stab hmul htr hn hSn hk0 hk1 hcone)


/-! ### Stabilizers of the coordinate axes -/

lemma rot2 {a b c d : ℝ} (h1 : a ^ 2 + c ^ 2 = 1) (h2 : b ^ 2 + d ^ 2 = 1) (h3 : a * b + c * d = 0)
    (h4 : a * d - b * c = 1) : ∃ φ : ℝ, Real.cos φ = a ∧ Real.sin φ = b ∧ c = -b ∧ d = a := by
  have hsq : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by nlinarith
  have hda : d = a := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have hcb : c = -b := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [hcb] at h1; linarith
  set z : ℂ := ⟨a, b⟩ with hz
  have hzn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [hz]
    rw [show a * a + b * b = 1 by nlinarith]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzn; simp at hzn
  refine ⟨Complex.arg z, ?_, ?_, hcb, hda⟩
  · rw [Complex.cos_arg hz0, hzn]; simp [hz]
  · rw [Complex.sin_arg, hzn]; simp [hz]

lemma stab_e3_eq {R : M3} (hR : R ∈ SO3) (h : R *ᵥ ![0, 0, 1] = ![0, 0, 1]) :
    ∃ φ, R = Rz φ := by
  have hc : ∀ i, R i 2 = ![(0 : ℝ), 0, 1] i := by
    intro i
    have := congrFun h i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h02 := hc 0; have h12 := hc 1; have h22 := hc 2
  simp at h02 h12 h22
  have hT := SO3_transpose_mul hR
  have hT' := SO3_mul_transpose hR
  have hd := (mem_SO3.mp hR).2
  have e := fun i j => congrFun (congrFun hT i) j
  have e' := fun i j => congrFun (congrFun hT' i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at e e'
  have r2 := e' 2 2; simp [h22] at r2
  have h20 : R 2 0 = 0 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have h21 : R 2 1 = 0 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have c00 := e 0 0; have c11 := e 1 1; have c01 := e 0 1
  simp [h20, h21] at c00 c11 c01
  rw [Matrix.det_fin_three] at hd
  simp [h02, h12, h22, h20, h21] at hd
  obtain ⟨φ, hcos, hsin, hc', hd'⟩ := rot2 (a := R 0 0) (b := R 0 1) (c := R 1 0) (d := R 1 1)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  refine ⟨φ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rz, hcos, hsin, hc', hd', h02, h12, h22, h20, h21]

lemma stab_e1_eq {R : M3} (hR : R ∈ SO3) (h : R *ᵥ ![1, 0, 0] = ![1, 0, 0]) :
    ∃ φ, R = Rx φ := by
  have hc : ∀ i, R i 0 = ![(1 : ℝ), 0, 0] i := by
    intro i
    have := congrFun h i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h00 := hc 0; have h10 := hc 1; have h20 := hc 2
  simp at h00 h10 h20
  have hT := SO3_transpose_mul hR
  have hT' := SO3_mul_transpose hR
  have hd := (mem_SO3.mp hR).2
  have e := fun i j => congrFun (congrFun hT i) j
  have e' := fun i j => congrFun (congrFun hT' i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at e e'
  have r0 := e' 0 0; simp [h00] at r0
  have h01 : R 0 1 = 0 := by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
  have h02 : R 0 2 = 0 := by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
  have c11 := e 1 1; have c22 := e 2 2; have c12 := e 1 2
  simp [h01, h02] at c11 c22 c12
  rw [Matrix.det_fin_three] at hd
  simp [h00, h10, h20, h01, h02] at hd
  obtain ⟨φ, hcos, hsin, hc', hd'⟩ := rot2 (a := R 1 1) (b := R 1 2) (c := R 2 1) (d := R 2 2)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  refine ⟨φ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rx, hcos, hsin, hc', hd', h00, h10, h20, h01, h02]


/-! ### One-parameter subgroups inside `K` -/

/-- The parameters `φ` with `F φ ∈ K`, for a one-parameter subgroup `F` of `SO(3)`. -/
def paramSubgroup (K : Set M3) (F : ℝ → M3) (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K)
    (hone : (1 : M3) ∈ K) (htr : ∀ g ∈ K, gᵀ ∈ K) (hadd : ∀ a b, F (a + b) = F a * F b)
    (h0 : F 0 = 1) (hneg : ∀ a, F (-a) = (F a)ᵀ) : AddSubgroup ℝ where
  carrier := {φ | F φ ∈ K}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [hadd]; exact hmul _ ha _ hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, h0]; exact hone
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [hneg]; exact htr _ ha

lemma all_param_mem {K : Set M3} (hKc : IsClosed K) (F : ℝ → M3) (hF : Continuous F)
    (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hone : (1 : M3) ∈ K) (htr : ∀ g ∈ K, gᵀ ∈ K)
    (hadd : ∀ a b, F (a + b) = F a * F b) (h0 : F 0 = 1) (hneg : ∀ a, F (-a) = (F a)ᵀ)
    (h2pi : F (2 * Real.pi) = 1) {α : ℝ} (hα : F α ∈ K) (hirr : Irrational (α / (2 * Real.pi))) :
    ∀ φ, F φ ∈ K := by
  set S := paramSubgroup K F hmul hone htr hadd h0 hneg with hS
  have hSc : IsClosed (S : Set ℝ) := hKc.preimage hF
  have hcl : AddSubgroup.closure {α, 2 * Real.pi} ≤ S := by
    rw [AddSubgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hα
    · show F (2 * Real.pi) ∈ K
      rw [h2pi]; exact hone
  have hd : Dense (AddSubgroup.closure {α, 2 * Real.pi} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hirr
  have hdS : Dense (S : Set ℝ) := hd.mono hcl
  intro φ
  have : φ ∈ closure (S : Set ℝ) := hdS φ
  rw [hSc.closure_eq] at this
  exact this

lemma Rz_neg (a : ℝ) : Rz (-a) = (Rz a)ᵀ := by rw [Rz_transpose]
lemma Rx_neg (a : ℝ) : Rx (-a) = (Rx a)ᵀ := by rw [Rx_transpose]

lemma e3_unit : (![0, 0, 1] : V3) ⬝ᵥ ![0, 0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_three]
lemma e1_unit : (![1, 0, 0] : V3) ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]

/-- The irrational case. -/
lemma eq_SO3_irrational {K : Set M3} (hKc : IsClosed K) (hKS : K ⊆ SO3)
    (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hone : (1 : M3) ∈ K) {θ : ℝ}
    (hz : Rz θ ∈ K) (hx : Rx θ ∈ K) (hirr : Irrational (θ / (2 * Real.pi))) : K = SO3 := by
  have htr : ∀ g ∈ K, gᵀ ∈ K := fun g hg => transpose_mem_of_closed hKc hKS hmul hone hg
  have hRz := all_param_mem hKc Rz continuous_Rz hmul hone htr (fun a b => (Rz_mul a b).symm)
    Rz_zero Rz_neg Rz_two_pi hz hirr
  have hRx := all_param_mem hKc Rx continuous_Rx hmul hone htr (fun a b => (Rx_mul a b).symm)
    Rx_zero Rx_neg Rx_two_pi hx hirr
  have hS3 : StabIn K ![0, 0, 1] := by
    intro R hR hRv
    obtain ⟨φ, rfl⟩ := stab_e3_eq hR hRv
    exact hRz φ
  have hS1 : StabIn K ![1, 0, 0] := by
    intro R hR hRv
    obtain ⟨φ, rfl⟩ := stab_e1_eq hR hRv
    exact hRx φ
  exact eq_SO3_of_two_stabs hKc hKS hmul hone e3_unit e1_unit
    (by simp [dotProduct, Fin.sum_univ_three]) (by simp [dotProduct, Fin.sum_univ_three]) hS3 hS1

/-! ### Facts for the rational case -/

lemma exists_fixed_unit {g : M3} (hg : g ∈ SO3) : ∃ n : V3, n ⬝ᵥ n = 1 ∧ g *ᵥ n = n := by
  have hdet : (g - 1).det = 0 := by
    have e1 : g - 1 = g * (1 - gᵀ) := by rw [mul_sub, mul_one, SO3_mul_transpose hg]
    have e2 : (1 - gᵀ).det = (1 - g).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose]
    have e3 : (1 - g).det = -(g - 1).det := by
      rw [show (1 : M3) - g = -(g - 1) by abel, Matrix.det_neg]; simp; ring
    have : (g - 1).det = -(g - 1).det := by
      calc (g - 1).det = (g * (1 - gᵀ)).det := by rw [← e1]
        _ = (1 - g).det := by rw [Matrix.det_mul, (mem_SO3.mp hg).2, one_mul, e2]
        _ = -(g - 1).det := e3
    linarith
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hgv : g *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv; exact hv
  have hpos := dot_pos_of_ne hv0
  set t := Real.sqrt (v ⬝ᵥ v) with ht
  have htpos : 0 < t := Real.sqrt_pos.mpr hpos
  refine ⟨t⁻¹ • v, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      inv_pow, ht, Real.sq_sqrt hpos.le]
    field_simp
  · rw [Matrix.mulVec_smul, hgv]

lemma trace_Rz (a : ℝ) : (Rz a).trace = 2 * Real.cos a + 1 := by
  simp [Rz, Matrix.trace_fin_three]; ring

lemma trace_RzRx (a : ℝ) : (Rz a * Rx a).trace = Real.cos a ^ 2 + 2 * Real.cos a := by
  simp [Rz, Rx, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; ring

lemma Rz_fixed {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 4) {v : V3} (hv : Rz θ *ᵥ v = v) :
    v 0 = 0 ∧ v 1 = 0 := by
  have hc : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) (by linarith [Real.pi_pos]) h0
    simpa using this
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  simp [Rz, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
  have h : (1 - Real.cos θ) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    linear_combination (-v 0) * e0 + (-v 1) * e1
  have h2 : v 0 ^ 2 + v 1 ^ 2 = 0 := by
    rcases mul_eq_zero.mp h with h3 | h3
    · linarith
    · exact h3
  constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

lemma Rx_fixed {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 4) {v : V3} (hv : Rx θ *ᵥ v = v) :
    v 1 = 0 ∧ v 2 = 0 := by
  have hc : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) (by linarith [Real.pi_pos]) h0
    simpa using this
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e1 e2
  have h : (1 - Real.cos θ) * (v 1 ^ 2 + v 2 ^ 2) = 0 := by
    linear_combination (-v 1) * e1 + (-v 2) * e2
  have h2 : v 1 ^ 2 + v 2 ^ 2 = 0 := by
    rcases mul_eq_zero.mp h with h3 | h3
    · linarith
    · exact h3
  constructor <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

lemma Rz_antifixed {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 4) {v : V3}
    (hv : Rz θ *ᵥ v = -v) : v = 0 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by
    linarith [Real.pi_pos]⟩
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp [Rz, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  have hs := Real.sin_sq_add_cos_sq θ
  have h0' : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (Real.sin θ)]
  have h1' : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (Real.sin θ)]
  have h2' : v 2 = 0 := by linarith
  ext i; fin_cases i <;> simp [h0', h1', h2']

lemma Rx_antifixed {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 4) {v : V3}
    (hv : Rx θ *ᵥ v = -v) : v = 0 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by
    linarith [Real.pi_pos]⟩
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  have hs := Real.sin_sq_add_cos_sq θ
  have h1' : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (Real.sin θ)]
  have h2' : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (Real.sin θ)]
  have h0' : v 0 = 0 := by linarith
  ext i; fin_cases i <;> simp [h0', h1', h2']


lemma eq_neg_of_dot_eq_neg_one {a b : V3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hab : a ⬝ᵥ b = -1) : a = -b := by
  have h : (a + b) ⬝ᵥ (a + b) = 0 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a, ha, hb, hab]; ring
  exact eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.mp h)

lemma unit_ne_zero {v : V3} (hv : v ⬝ᵥ v = 1) : v ≠ 0 := by
  intro h; rw [h] at hv; simp at hv

lemma mulVec_unit {R : M3} (hR : R ∈ SO3) {v : V3} (hv : v ⬝ᵥ v = 1) :
    (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = 1 := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, SO3_transpose_mul hR, Matrix.vecMul_one, hv]

/-- A half-turn `Q` with `Q e3 = v`. -/
lemma exists_refl_map {v : V3} (hv : v ⬝ᵥ v = 1) :
    ∃ Q ∈ SO3, Q *ᵥ ![0, 0, 1] = v ∧ Qᵀ = Q := by
  set e3 : V3 := ![0, 0, 1] with he3
  have he3u : e3 ⬝ᵥ e3 = 1 := e3_unit
  by_cases hv3 : e3 + v = 0
  · set e1 : V3 := ![1, 0, 0] with he1
    have he1ne : e1 ≠ 0 := by intro h; have := congrFun h 0; simp [he1] at this
    refine ⟨refl e1, refl_mem he1ne, ?_, ?_⟩
    · rw [refl_mulVec]
      have : v = -e3 := eq_neg_of_add_eq_zero_right hv3
      rw [this]; ext i; fin_cases i <;> simp [he1, he3, dotProduct, Fin.sum_univ_three]
    · simp [refl, Matrix.transpose_sub, Matrix.transpose_smul, transpose_vecMulVec]
  · refine ⟨refl (e3 + v), refl_mem hv3, ?_, ?_⟩
    · rw [refl_mulVec]
      have hpos := dot_pos_of_ne hv3
      have h1 : (e3 + v) ⬝ᵥ e3 = 1 + v ⬝ᵥ e3 := by rw [add_dotProduct, he3u]
      have h2 : (e3 + v) ⬝ᵥ (e3 + v) = 2 * (1 + v ⬝ᵥ e3) := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, he3u, hv, dotProduct_comm e3 v]; ring
      have hne : 1 + v ⬝ᵥ e3 ≠ 0 := by intro h0; rw [h2, h0] at hpos; simp at hpos
      rw [h1, h2]
      have : 2 * (1 + v ⬝ᵥ e3) / (2 * (1 + v ⬝ᵥ e3)) = 1 := by field_simp
      rw [this, one_smul]; abel
    · simp [refl, Matrix.transpose_sub, Matrix.transpose_smul, transpose_vecMulVec]

/-- The rational case. -/
lemma eq_SO3_rational {K : Set M3} (hKc : IsClosed K) (hKS : K ⊆ SO3)
    (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hone : (1 : M3) ∈ K) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ Real.pi / 4) (hz : Rz θ ∈ K) (hx : Rx θ ∈ K) (q : ℚ) (hq : θ = q * Real.pi) :
    K = SO3 := by
  have htr : ∀ g ∈ K, gᵀ ∈ K := fun g hg => transpose_mem_of_closed hKc hKS hmul hone hg
  have hgK : Rz θ * Rx θ ∈ K := hmul _ hz _ hx
  have hgS : Rz θ * Rx θ ∈ SO3 := mul_mem (Rz_mem θ) (Rx_mem θ)
  obtain ⟨n, hn, hgn⟩ := exists_fixed_unit hgS
  obtain ⟨Q, hQS, hQe, hQt⟩ := exists_refl_map hn
  have hQQ : Q * Q = 1 := by have := SO3_transpose_mul hQS; rwa [hQt] at this
  set h := Qᵀ * (Rz θ * Rx θ) * Q with hh
  have hhS : h ∈ SO3 := mul_mem (mul_mem (SO3_transpose_mem hQS) hgS) hQS
  have hQn : Qᵀ *ᵥ n = ![0, 0, 1] := by
    rw [hQt, ← hQe, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hhe : h *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    rw [hh, ← Matrix.mulVec_mulVec, hQe, ← Matrix.mulVec_mulVec, hgn, hQn]
  obtain ⟨α, hα⟩ := stab_e3_eq hhS hhe
  -- trace comparison
  have htrace : 2 * Real.cos α + 1 = Real.cos θ ^ 2 + 2 * Real.cos θ := by
    rw [← trace_Rz, ← hα, ← trace_RzRx, hh, Matrix.trace_mul_cycle, ← mul_assoc,
      SO3_mul_transpose hQS, one_mul]
  -- `α/(2π)` is irrational
  have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  have hc1 : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0)
      (by linarith [Real.pi_pos]) h0
    simpa using this
  have hirr : Irrational (α / (2 * Real.pi)) := by
    rintro ⟨r, hr⟩
    have hαr : α = ((2 * r : ℚ) : ℝ) * Real.pi := by
      push_cast; rw [hr]; field_simp
    have hi1 : IsIntegral ℤ (2 * Real.cos α) := by
      rw [hαr]; exact Real.isIntegral_two_mul_cos_rat_mul_pi _
    have hi2 : IsIntegral ℤ (2 * Real.cos θ) := by
      rw [hq]; exact Real.isIntegral_two_mul_cos_rat_mul_pi _
    have hsq : IsIntegral ℤ (Real.cos θ ^ 2) := by
      have : Real.cos θ ^ 2 = 2 * Real.cos α + 1 - 2 * Real.cos θ := by linarith
      rw [this]; exact (hi1.add isIntegral_one).sub hi2
    have hcint : IsIntegral ℤ (Real.cos θ) := IsIntegral.of_pow (by norm_num) hsq
    rw [hq] at hcint hc0 hc1
    exact L17NT.not_isIntegral_cos q hc0 hc1 hcint
  -- the one-parameter group `Q Rz(φ) Qᵀ`
  set F : ℝ → M3 := fun φ => Q * Rz φ * Qᵀ with hF
  have hFc : Continuous F := by
    rw [hF]; exact (continuous_const.mul continuous_Rz).mul continuous_const
  have hQtQ : Qᵀ * Q = 1 := SO3_transpose_mul hQS
  have hFadd : ∀ a b, F (a + b) = F a * F b := by
    intro a b
    simp only [hF]
    rw [← Rz_mul]
    calc Q * (Rz a * Rz b) * Qᵀ = Q * Rz a * (Qᵀ * Q) * Rz b * Qᵀ := by
          rw [hQtQ]; simp only [mul_one, mul_assoc]
      _ = Q * Rz a * Qᵀ * (Q * Rz b * Qᵀ) := by simp only [mul_assoc]
  have hF0 : F 0 = 1 := by simp only [hF, Rz_zero, mul_one]; exact SO3_mul_transpose hQS
  have hFneg : ∀ a, F (-a) = (F a)ᵀ := by
    intro a
    simp only [hF, Matrix.transpose_mul, Matrix.transpose_transpose, Rz_neg, mul_assoc]
  have hF2 : F (2 * Real.pi) = 1 := by
    simp only [hF, Rz_two_pi, mul_one]; exact SO3_mul_transpose hQS
  have hFα : F α ∈ K := by
    have : F α = Rz θ * Rx θ := by
      simp only [hF]
      rw [← hα, hh]
      calc Q * (Qᵀ * (Rz θ * Rx θ) * Q) * Qᵀ = (Q * Qᵀ) * (Rz θ * Rx θ) * (Q * Qᵀ) := by
            simp only [mul_assoc]
        _ = Rz θ * Rx θ := by rw [SO3_mul_transpose hQS, one_mul, mul_one]
    rw [this]; exact hgK
  have hFall := all_param_mem hKc F hFc hmul hone htr hFadd hF0 hFneg hF2 hFα hirr
  have hSn : StabIn K n := by
    intro R hR hRn
    have hR' : (Qᵀ * R * Q) *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
      rw [← Matrix.mulVec_mulVec, hQe, ← Matrix.mulVec_mulVec, hRn, hQn]
    obtain ⟨φ, hφ⟩ := stab_e3_eq (mul_mem (mul_mem (SO3_transpose_mem hQS) hR) hQS) hR'
    have : R = F φ := by
      simp only [hF]
      rw [← hφ]
      calc R = (Q * Qᵀ) * R * (Q * Qᵀ) := by rw [SO3_mul_transpose hQS, one_mul, mul_one]
        _ = Q * (Qᵀ * R * Q) * Qᵀ := by simp only [mul_assoc]
    rw [this]; exact hFall φ
  -- a second axis
  have hn0 := unit_ne_zero hn
  obtain ⟨b, hb, hSb, hb1, hb2⟩ : ∃ b : V3, b ⬝ᵥ b = 1 ∧ StabIn K b ∧ b ⬝ᵥ n ≠ 1 ∧
      b ⬝ᵥ n ≠ -1 := by
    by_cases hzn : Rz θ *ᵥ n = n
    · have hfix := Rz_fixed h0 h1 hzn
      refine ⟨Rx θ *ᵥ n, mulVec_unit (Rx_mem θ) hn,
        StabIn_conj hmul hSn (Rx_mem θ) hx (htr _ hx), ?_, ?_⟩
      · intro hb1
        have := eq_of_dot_eq_one (mulVec_unit (Rx_mem θ) hn) hn hb1
        have h2 := Rx_fixed h0 h1 this
        apply hn0; ext i; fin_cases i <;> simp [hfix.1, hfix.2, h2.1, h2.2]
      · intro hb2
        have := eq_neg_of_dot_eq_neg_one (mulVec_unit (Rx_mem θ) hn) hn hb2
        exact hn0 (Rx_antifixed h0 h1 this)
    · refine ⟨Rz θ *ᵥ n, mulVec_unit (Rz_mem θ) hn,
        StabIn_conj hmul hSn (Rz_mem θ) hz (htr _ hz), ?_, ?_⟩
      · intro hb1
        exact hzn (eq_of_dot_eq_one (mulVec_unit (Rz_mem θ) hn) hn hb1)
      · intro hb2
        have := eq_neg_of_dot_eq_neg_one (mulVec_unit (Rz_mem θ) hn) hn hb2
        exact hn0 (Rz_antifixed h0 h1 this)
  exact eq_SO3_of_two_stabs hKc hKS hmul hone hn hb hb1 hb2 hSn hSb

/-- The closure of the monoid generated by `Rz θ` and `Rx θ` is `SO(3)`. -/
theorem closure_eq_SO3 {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 4) :
    closure (Submonoid.closure {Rz θ, Rx θ} : Set M3) = SO3 := by
  set T := Submonoid.closure ({Rz θ, Rx θ} : Set M3) with hT
  set K := closure (T : Set M3) with hK
  have hKc : IsClosed K := isClosed_closure
  have hTS : T ≤ SO3 := by
    rw [hT, Submonoid.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact Rz_mem θ
    · exact Rx_mem θ
  have hKS : K ⊆ SO3 := closure_minimal hTS isClosed_SO3
  have hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K := fun x hx y hy =>
    (T.topologicalClosure).mul_mem hx hy
  have hone : (1 : M3) ∈ K := (T.topologicalClosure).one_mem
  have hz : Rz θ ∈ K := subset_closure (Submonoid.subset_closure (Set.mem_insert _ _))
  have hx : Rx θ ∈ K := subset_closure (Submonoid.subset_closure (by simp))
  by_cases hrat : ∃ q : ℚ, θ = q * Real.pi
  · obtain ⟨q, hq⟩ := hrat
    exact eq_SO3_rational hKc hKS hmul hone h0 h1 hz hx q hq
  · have hirr : Irrational (θ / (2 * Real.pi)) := by
      rintro ⟨r, hr⟩
      apply hrat
      refine ⟨2 * r, ?_⟩
      push_cast; rw [hr]; field_simp
    exact eq_SO3_irrational hKc hKS hmul hone hz hx hirr


/-! ### Transport to `4 × 4` block matrices -/

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The upper-left `3 × 3` block. -/
def unblock (X : M4) : M3 := fun i j => X i.castSucc j.castSucc

lemma unblock_blockR (R : M3) : unblock (blockR R) = R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unblock, blockR]

lemma blockR_mul (A B : M3) : blockR (A * B) = blockR A * blockR B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockR, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]

lemma blockR_one : blockR (1 : M3) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockR]

lemma blockR_injective : Function.Injective blockR := by
  intro A B h; rw [← unblock_blockR A, h, unblock_blockR]

lemma continuous_unblock : Continuous unblock := by
  unfold unblock; fun_prop

lemma continuous_blockR : Continuous blockR := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [blockR] <;> fun_prop

/-- `blockR` as a monoid hom. -/
def blockHom : M3 →* M4 where
  toFun := blockR
  map_one' := blockR_one
  map_mul' := blockR_mul

lemma closure_image_blockR (T : Set M3) : closure (blockR '' T) = blockR '' closure T := by
  apply Set.Subset.antisymm
  · intro X hX
    -- the range of `blockR` is closed
    have hrange : IsClosed {Y : M4 | Y = blockR (unblock Y)} :=
      isClosed_eq continuous_id (continuous_blockR.comp continuous_unblock)
    have hsub : blockR '' T ⊆ {Y : M4 | Y = blockR (unblock Y)} := by
      rintro _ ⟨R, _, rfl⟩; simp [unblock_blockR]
    have hX' : X = blockR (unblock X) := closure_minimal hsub hrange hX
    refine ⟨unblock X, ?_, hX'.symm⟩
    have h1 : unblock X ∈ unblock '' closure (blockR '' T) := ⟨X, hX, rfl⟩
    have h2 := image_closure_subset_closure_image continuous_unblock h1
    rwa [Set.image_image, show (fun R => unblock (blockR R)) = id from
      funext unblock_blockR, Set.image_id] at h2
  · exact image_closure_subset_closure_image continuous_blockR


/-! ### The matrices `O⁽ʳ⁾_μ` -/

lemma K_zero : K 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K]

lemma M0_mul_M0 : M0 * M0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M0]

lemma M_zero (θ : ℝ) : M θ 0 = M0 := rfl
lemma M_one (θ : ℝ) : M θ 1 = blockR (Rz θ) * M0 := rfl
lemma M_two (θ : ℝ) : M θ 2 = blockR (Rx θ) * M0 := rfl

lemma Omat_eq (θ : ℝ) (r : Fin 3) (μ : Z22) : Omat θ r μ = K μ * (M θ r * M0) := by
  simp only [Omat, C, K_zero, one_mul, M_zero, mul_assoc]

/-- `K_μ = blockR D_μ` with `D_μ ∈ SO(3)`. -/
lemma K_eq_blockR (μ : Z22) : ∃ D ∈ SO3, K μ = blockR D := by
  refine ⟨Matrix.diagonal fun i : Fin 3 => k10 i.castSucc ^ μ.1.val * k01 i.castSucc ^ μ.2.val,
    ?_, ?_⟩
  · rw [mem_SO3]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [k10, k01, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp [pow_mul] <;>
        first
        | exact neg_one_pow_eq_or ℝ _
        | (rw [← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2, pow_mul, pow_mul]; simp)
    · simp [k10, k01, Matrix.det_diagonal, Fin.prod_univ_three] <;> ring_nf <;> simp [pow_mul] <;>
        (rw [← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2, pow_mul, pow_mul]; simp)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [K, blockR, k10, k01]

lemma Mr_M0 (θ : ℝ) : ∀ r : Fin 3, ∃ R ∈ SO3, M θ r * M0 = blockR R := by
  intro r
  match r with
  | 0 => exact ⟨1, one_mem _, by rw [M_zero, M0_mul_M0, blockR_one]⟩
  | 1 => exact ⟨Rz θ, Rz_mem θ, by rw [M_one, mul_assoc, M0_mul_M0, mul_one]⟩
  | 2 => exact ⟨Rx θ, Rx_mem θ, by rw [M_two, mul_assoc, M0_mul_M0, mul_one]⟩

end L17

open L17 in
theorem solution (θ : ℝ) (hθ : 0 < θ ∧ θ ≤ Real.pi / 4) :
    Omat θ 1 0 = blockR (Rz θ) ∧ Omat θ 2 0 = blockR (Rx θ) ∧
    closure (Submonoid.closure {blockR (Rz θ), blockR (Rx θ)} :
        Set (Matrix (Fin 4) (Fin 4) ℝ)) =
      {X | ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, X = blockR R} ∧
    ∀ (r : Fin 3) (μ : Z22), ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Omat θ r μ = blockR R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Omat_eq, K_zero, one_mul, M_one, mul_assoc, M0_mul_M0, mul_one]
  · rw [Omat_eq, K_zero, one_mul, M_two, mul_assoc, M0_mul_M0, mul_one]
  · have h1 : (Submonoid.closure ({blockR (Rz θ), blockR (Rx θ)} : Set M4) : Set M4) =
        blockR '' (Submonoid.closure ({Rz θ, Rx θ} : Set M3) : Set M3) := by
      have hmap : (Submonoid.closure ({Rz θ, Rx θ} : Set M3)).map blockHom =
          Submonoid.closure ({blockR (Rz θ), blockR (Rx θ)} : Set M4) := by
        rw [MonoidHom.map_mclosure, Set.image_pair]; rfl
      rw [← hmap, Submonoid.coe_map]; rfl
    rw [h1, closure_image_blockR, closure_eq_SO3 hθ.1 hθ.2]
    ext X
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨R, hR, rfl⟩; exact ⟨R, hR, rfl⟩
    · rintro ⟨R, hR, rfl⟩; exact ⟨R, hR, rfl⟩
  · intro r μ
    obtain ⟨D, hD, hKD⟩ := K_eq_blockR μ
    obtain ⟨R, hR, hMR⟩ := Mr_M0 θ r
    exact ⟨D * R, mul_mem hD hR, by rw [Omat_eq, hKD, hMR, blockR_mul]⟩
