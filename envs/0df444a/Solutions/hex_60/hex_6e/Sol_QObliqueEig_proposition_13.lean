-- Prove2me | solution 1 for QObliqueEig.proposition_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:14:12.425976+00:00
-- url     : https://prove2.me/submissions/d425a609-e171-4091-be34-97c2773f2fe1

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

open QObliqueEig

namespace P13Aux

open Matrix

lemma omega_ne_zero (n : ℕ) : omega n ≠ 0 := Complex.exp_ne_zero _

lemma norm_omega (n : ℕ) : ‖omega n‖ = 1 := by
  unfold omega
  have : 2 * (Real.pi : ℂ) * Complex.I / n = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma star_omega_zpow (n : ℕ) (k : ℤ) : star (omega n ^ k) = omega n ^ (-k) := by
  have h1 : star (omega n) = (omega n)⁻¹ := by
    have hn := norm_omega n
    have hne := omega_ne_zero n
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
    simp
  rw [star_zpow₀, h1, _root_.inv_zpow']

lemma omega_pow_n (n : ℕ) (hn : 0 < n) : omega n ^ n = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / n) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [this, Complex.exp_two_pi_mul_I]

lemma omega_zpow_ne_one (n : ℕ) (hn : 0 < n) (m : ℤ) (hm0 : m ≠ 0) (hm : |m| < n) :
    omega n ^ m ≠ 1 := by
  unfold omega
  rw [← Complex.exp_int_mul]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : (m : ℂ) = k * n := by
    have := hk
    field_simp at this
    linear_combination this
  have h3 : m = k * n := by exact_mod_cast h2
  have hk0 : k ≠ 0 := by
    rintro rfl; simp at h3; exact hm0 h3
  have : (n : ℤ) ≤ |m| := by
    rw [h3, abs_mul]
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have hn0 : (0 : ℤ) ≤ |(n : ℤ)| := abs_nonneg _
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
    nlinarith
  omega

/-- Orthogonality of the characters of `ℤ/n`. -/
lemma sum_omega (n : ℕ) (hn : 0 < n) (m : ℤ) (hm : |m| < n) :
    ∑ k : Fin n, omega n ^ ((k : ℤ) * m) = if m = 0 then (n : ℂ) else 0 := by
  split_ifs with hm0
  · subst hm0; simp
  · have hx := omega_zpow_ne_one n hn m hm0 hm
    have hpow : ∀ k : Fin n, omega n ^ ((k : ℤ) * m) = (omega n ^ m) ^ (k : ℕ) := by
      intro k
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
    simp_rw [hpow]
    rw [Fin.sum_univ_eq_sum_range (fun k => (omega n ^ m) ^ k), geom_sum_eq hx]
    have : (omega n ^ m) ^ n = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        omega_pow_n n hn, _root_.one_zpow]
    rw [this, sub_self, zero_div]


variable {n N : ℕ}

/-- The inclusion of the `k`-th block. -/
def Jm (n N : ℕ) (k : Fin n) : Matrix (Fin n × Fin N) (Fin N) ℂ :=
  Matrix.of fun p i => if p = (k, i) then 1 else 0

lemma Jm_conj_mul (k l : Fin n) :
    (Jm n N k)ᴴ * Jm n N l = if k = l then (1 : Matrix (Fin N) (Fin N) ℂ) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Matrix.of_apply]
  rw [Finset.sum_eq_single (k, i)]
  · simp only [if_true, star_one, one_mul]
    by_cases hkl : k = l
    · subst hkl
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Matrix.one_apply, Prod.ext_iff]
    · simp [hkl, Prod.ext_iff]
  · intro p _ hp
    simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma JX_apply (k : Fin n) (X : Matrix (Fin N) (Fin N) ℂ) (p : Fin n × Fin N) (j : Fin N) :
    (Jm n N k * X) p j = if p.1 = k then X p.2 j else 0 := by
  simp only [Matrix.mul_apply, Jm, Matrix.of_apply]
  rw [Finset.sum_eq_single p.2]
  · by_cases h : p.1 = k
    · rw [if_pos (by rw [← h]), if_pos h, one_mul]
    · rw [if_neg (by intro h'; rw [h'] at h; exact h rfl), if_neg h, zero_mul]
  · intro i _ hi
    rw [if_neg (by intro h'; rw [h'] at hi; exact hi rfl), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma JXJ_apply (k l : Fin n) (X : Matrix (Fin N) (Fin N) ℂ) (p r : Fin n × Fin N) :
    (Jm n N k * X * (Jm n N l)ᴴ) p r = if p.1 = k ∧ r.1 = l then X p.2 r.2 else 0 := by
  rw [Matrix.mul_apply]
  simp only [JX_apply]
  simp only [Matrix.conjTranspose_apply, Jm, Matrix.of_apply]
  rw [Finset.sum_eq_single r.2]
  · have hr : (r = (l, r.2)) ↔ r.1 = l := ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
    by_cases h1 : p.1 = k <;> by_cases h2 : r.1 = l
    · rw [if_pos h1, if_pos (hr.mpr h2), if_pos ⟨h1, h2⟩]; simp
    · rw [if_pos h1, if_neg (fun h => h2 (hr.mp h)), if_neg (fun h => h2 h.2)]; simp
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
  · intro j _ hj
    have : ¬ (r = (l, j)) := fun h => hj (congrArg Prod.snd h).symm
    rw [if_neg this]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma scaleI_inv (t : ℝ) (ht : t ≠ 0) :
    (scaleI n N t)⁻¹ = Matrix.diagonal (fun p : Fin n × Fin N =>
      if (p.1 : ℕ) = 0 then ((t : ℂ))⁻¹ else 1) := by
  have hdiag : scaleI n N t = Matrix.diagonal (fun p : Fin n × Fin N =>
      if (p.1 : ℕ) = 0 then (t : ℂ) else 1) := by
    ext p r
    simp only [scaleI, Matrix.diagonal_apply]
  rw [hdiag]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext p
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  split_ifs
  · field_simp
  · simp

lemma block_isUnit (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (j : Fin n) :
    (1 - (omega n ^ (-(j : ℤ))) • A).det ≠ 0 := by
  set c := omega n ^ (-(j : ℤ)) with hc
  have hc0 : c ≠ 0 := zpow_ne_zero _ (omega_ne_zero n)
  have e : 1 - c • A = c • (c⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) - A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [e, Matrix.det_smul]
  apply mul_ne_zero (pow_ne_zero _ hc0)
  have hnorm : ‖c⁻¹‖ = 1 := by
    rw [norm_inv, hc, norm_zpow, norm_omega, _root_.one_zpow, inv_one]
  have hu := hA c⁻¹ hnorm
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hu
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- The block-diagonal inverse of the block matrix `M = Σ_j |j⟩⟨j| ⊗ (I − ω^{−j} A)`. -/
lemma precM_inv (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) :
    (precM A n)⁻¹ = Matrix.of fun p r : Fin n × Fin N =>
      if p.1 = r.1 then (1 - (omega n ^ (-(p.1 : ℤ))) • A)⁻¹ p.2 r.2 else 0 := by
  apply Matrix.inv_eq_right_inv
  ext p r
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [precM, Matrix.of_apply]
  rw [Finset.sum_eq_single p.1]
  · simp only [if_true]
    have hB := Matrix.mul_nonsing_inv (1 - (omega n ^ (-(p.1 : ℤ))) • A)
      (isUnit_iff_ne_zero.mpr (block_isUnit A hA p.1))
    by_cases h1 : p.1 = r.1
    · simp only [h1, if_true]
      have := congrFun (congrFun hB p.2) r.2
      rw [Matrix.mul_apply] at this
      rw [h1] at this
      rw [this, Matrix.one_apply, Matrix.one_apply]
      by_cases h2 : p.2 = r.2
      · rw [if_pos h2, if_pos (Prod.ext h1 h2)]
      · rw [if_neg h2, if_neg (fun h => h2 (congrArg Prod.snd h))]
    · simp only [h1, if_false, mul_zero, Finset.sum_const_zero]
      rw [Matrix.one_apply, if_neg (fun h => h1 (congrArg Prod.fst h))]
  · intro j _ hj
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h


/-- The `j`-th diagonal block of `M⁻¹`. -/
noncomputable def Bi (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin n) : Matrix (Fin N) (Fin N) ℂ :=
  (1 - (omega n ^ (-(j : ℤ))) • A)⁻¹

lemma QB_apply (A : Matrix (Fin N) (Fin N) ℂ) (p s : Fin n × Fin N) :
    (qftI n N * (Matrix.of fun p r : Fin n × Fin N =>
      if p.1 = r.1 then (1 - (omega n ^ (-(p.1 : ℤ))) • A)⁻¹ p.2 r.2 else 0)) p s =
      ((Real.sqrt n : ℂ))⁻¹ * omega n ^ ((p.1 : ℕ) * (s.1 : ℕ)) * Bi A s.1 p.2 s.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [qftI, Matrix.of_apply]
  rw [Finset.sum_eq_single s.1]
  · rw [Finset.sum_eq_single p.2]
    · simp only [if_true]
      rfl
    · intro u _ hu
      rw [if_neg (Ne.symm hu), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero (fun v _ => ?_)
    rw [if_neg hu, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sqrt_inv_sq (n : ℕ) (hn : 0 < n) :
    ((Real.sqrt n : ℂ))⁻¹ * star (((Real.sqrt n : ℂ))⁻¹) = ((n : ℂ))⁻¹ := by
  have hs : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have : star (((Real.sqrt n : ℂ))⁻¹) = ((Real.sqrt n : ℂ))⁻¹ := by simp
  rw [this, ← mul_inv, ← sq]
  congr 1
  exact_mod_cast hs

lemma omega_mul_star (n : ℕ) (a b : ℕ) :
    omega n ^ a * star (omega n ^ b) = omega n ^ ((a : ℤ) - b) := by
  rw [← zpow_natCast, ← zpow_natCast, star_omega_zpow, ← zpow_add₀ (omega_ne_zero n)]
  ring_nf

/-- `C = QFT · M⁻¹ · QFT†` has blocks `S_{k−l}`. -/
lemma C_apply (A : Matrix (Fin N) (Fin N) ℂ) (hn : 0 < n) (p r : Fin n × Fin N) :
    (qftI n N * (Matrix.of fun p r : Fin n × Fin N =>
      if p.1 = r.1 then (1 - (omega n ^ (-(p.1 : ℤ))) • A)⁻¹ p.2 r.2 else 0) * (qftI n N)ᴴ) p r =
      dftRes A n ((p.1 : ℤ) - r.1) p.2 r.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [QB_apply, Matrix.conjTranspose_apply, qftI]
  have hinner : ∀ s1 : Fin n, (∑ s2 : Fin N,
      ((Real.sqrt n : ℂ))⁻¹ * omega n ^ ((p.1 : ℕ) * (s1 : ℕ)) * Bi A s1 p.2 s2 *
        star (if r.2 = s2 then ((Real.sqrt n : ℂ))⁻¹ * omega n ^ ((r.1 : ℕ) * (s1 : ℕ)) else 0)) =
      ((n : ℂ))⁻¹ * (omega n ^ ((s1 : ℤ) * ((p.1 : ℤ) - r.1)) * Bi A s1 p.2 r.2) := by
    intro s1
    rw [Finset.sum_eq_single r.2]
    · rw [if_pos rfl, star_mul']
      have h1 := sqrt_inv_sq n hn
      have h2 := omega_mul_star n ((p.1 : ℕ) * (s1 : ℕ)) ((r.1 : ℕ) * (s1 : ℕ))
      have h3 : (((p.1 : ℕ) * (s1 : ℕ) : ℕ) : ℤ) - (((r.1 : ℕ) * (s1 : ℕ) : ℕ) : ℤ) =
          (s1 : ℤ) * ((p.1 : ℤ) - r.1) := by push_cast; ring
      rw [h3] at h2
      calc ((Real.sqrt n : ℂ))⁻¹ * omega n ^ ((p.1 : ℕ) * (s1 : ℕ)) * Bi A s1 p.2 r.2 *
            (star ((Real.sqrt n : ℂ))⁻¹ * star (omega n ^ ((r.1 : ℕ) * (s1 : ℕ))))
          = (((Real.sqrt n : ℂ))⁻¹ * star ((Real.sqrt n : ℂ))⁻¹) *
            (omega n ^ ((p.1 : ℕ) * (s1 : ℕ)) * star (omega n ^ ((r.1 : ℕ) * (s1 : ℕ)))) *
            Bi A s1 p.2 r.2 := by ring
        _ = _ := by rw [h1, h2]; ring
    · intro s2 _ hs2
      rw [if_neg (Ne.symm hs2), star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  simp only [dftRes, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Bi]

lemma qft_conj_mul (hn : 0 < n) : (qftI n N)ᴴ * qftI n N = 1 := by
  ext p r
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, qftI]
  have hinner : ∀ s1 : Fin n, (∑ s2 : Fin N,
      star (if s2 = p.2 then ((Real.sqrt n : ℂ))⁻¹ * omega n ^ ((s1 : ℕ) * (p.1 : ℕ)) else 0) *
        (if s2 = r.2 then ((Real.sqrt n : ℂ))⁻¹ * omega n ^ ((s1 : ℕ) * (r.1 : ℕ)) else 0)) =
      if p.2 = r.2 then ((n : ℂ))⁻¹ * omega n ^ ((s1 : ℤ) * ((r.1 : ℤ) - p.1)) else 0 := by
    intro s1
    rw [Finset.sum_eq_single p.2]
    · rw [if_pos rfl]
      by_cases h : p.2 = r.2
      · rw [if_pos h, if_pos h, star_mul']
        have h1 := sqrt_inv_sq n hn
        have h2 := omega_mul_star n ((s1 : ℕ) * (r.1 : ℕ)) ((s1 : ℕ) * (p.1 : ℕ))
        have h3 : (((s1 : ℕ) * (r.1 : ℕ) : ℕ) : ℤ) - (((s1 : ℕ) * (p.1 : ℕ) : ℕ) : ℤ) =
            (s1 : ℤ) * ((r.1 : ℤ) - p.1) := by push_cast; ring
        rw [h3] at h2
        rw [← h2, ← h1]
        ring
      · rw [if_neg h, if_neg h, mul_zero]
    · intro s2 _ hs2
      rw [if_neg hs2, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  by_cases h2 : p.2 = r.2
  · simp only [h2, if_true]
    rw [← Finset.mul_sum, sum_omega n hn ((r.1 : ℤ) - p.1) (by
      have := p.1.isLt; have := r.1.isLt; rw [abs_lt]; constructor <;> omega)]
    rw [Matrix.one_apply]
    by_cases h1 : (r.1 : ℤ) - p.1 = 0
    · have hp : p = r := Prod.ext (Fin.ext (by omega)) h2
      rw [if_pos h1, if_pos hp]
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    · have hp : p ≠ r := fun h => h1 (by rw [h]; ring)
      rw [if_neg h1, if_neg hp, mul_zero]
  · simp only [h2, if_false, Finset.sum_const_zero]
    rw [Matrix.one_apply, if_neg (fun h => h2 (congrArg Prod.snd h))]


lemma dftRes_add_n (A : Matrix (Fin N) (Fin N) ℂ) (hn : 0 < n) (m : ℤ) :
    dftRes A n (m + n) = dftRes A n m := by
  unfold dftRes
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  rw [mul_add, zpow_add₀ (omega_ne_zero n)]
  have : omega n ^ ((j : ℤ) * (n : ℤ)) = 1 := by
    rw [mul_comm, _root_.zpow_mul, zpow_natCast (omega n) n, omega_pow_n n hn, _root_.one_zpow]
  rw [this, mul_one]

section Norms

open scoped Matrix.Norms.L2Operator

lemma specNorm_eq {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] (X : Matrix m k ℂ) :
    specNorm X = ‖X‖ := rfl

lemma norm_one_le {k : Type} [Fintype k] [DecidableEq k] : ‖(1 : Matrix k k ℂ)‖ ≤ 1 := by
  have h3 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix k k ℂ)
  rw [Matrix.conjTranspose_one, Matrix.mul_one] at h3
  nlinarith [norm_nonneg (1 : Matrix k k ℂ)]

lemma norm_le_one_of_conj_mul {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] [DecidableEq m]
    (X : Matrix m k ℂ) (h : Xᴴ * X = 1) : ‖X‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self X
  rw [h] at h1
  have h2 := norm_one_le (k := k)
  nlinarith [norm_nonneg X]

lemma norm_mul_conj {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] [DecidableEq m]
    (X : Matrix m k ℂ) : ‖X * Xᴴ‖ = ‖X‖ * ‖X‖ := by
  have := Matrix.l2_opNorm_conjTranspose_mul_self Xᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at this
  exact this

lemma norm_JXJ_le (k l : Fin n) (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖Jm n N k * X * (Jm n N l)ᴴ‖ ≤ ‖X‖ := by
  have hk : ‖Jm n N k‖ ≤ 1 := norm_le_one_of_conj_mul _ (by rw [Jm_conj_mul, if_pos rfl])
  have hl : ‖(Jm n N l)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_le_one_of_conj_mul _ (by rw [Jm_conj_mul, if_pos rfl])
  calc ‖Jm n N k * X * (Jm n N l)ᴴ‖ ≤ ‖Jm n N k * X‖ * ‖(Jm n N l)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Jm n N k‖ * ‖X‖) * 1 := by
        apply mul_le_mul (Matrix.l2_opNorm_mul _ _) hl (norm_nonneg _)
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ ≤ (1 * ‖X‖) * 1 := by
        gcongr
    _ = ‖X‖ := by ring

end Norms

end P13Aux

open P13Aux in
open scoped Matrix.Norms.L2Operator in
/-- **Proposition 13** (Preconditioned norm bound; arXiv:2609.40254v1, p. 29). Let `A` have no
eigenvalue on the unit circle (standing in Appendix B), `n ≥ 1`, `0 < t₁, t₂ ≤ 1`, and `S_m` (65).
With `M = Σ_j |j⟩⟨j| ⊗ (I − ω_n^{−j}A)` (60), `QFT` (p. 25) and `T_i = t_i|0⟩⟨0| + Σ_{k≥1}|k⟩⟨k|` (84),
the inverse (87) of the preconditioned matrix satisfies (88):
`‖(T₂⁻¹⊗I)(QFT⊗I)M⁻¹(QFT†⊗I)(T₁⁻¹⊗I)‖ ≤ ‖S_0‖/(t₁t₂) + (√(n−1)/t₁) max_m ‖S_m‖ + (√(n−1)/t₂) max_m ‖S_m‖ + ‖M⁻¹‖`,
the maxima over `0 ≤ m ≤ n − 1`. -/
theorem solution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (n : ℕ)
    (hn : 0 < n) (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₁' : t₁ ≤ 1) (ht₂ : 0 < t₂) (ht₂' : t₂ ≤ 1) :
    specNorm ((scaleI n N t₂)⁻¹ * qftI n N * (precM A n)⁻¹ * (qftI n N)ᴴ * (scaleI n N t₁)⁻¹) ≤
      specNorm (dftRes A n 0) / (t₁ * t₂) +
        Real.sqrt ((n : ℝ) - 1) / t₁ * (⨆ m : Fin n, specNorm (dftRes A n (m : ℕ))) +
        Real.sqrt ((n : ℝ) - 1) / t₂ * (⨆ m : Fin n, specNorm (dftRes A n (m : ℕ))) +
        specNorm ((precM A n)⁻¹) := by
  set k0 : Fin n := ⟨0, hn⟩ with hk0
  have hk0iff : ∀ k : Fin n, (k : ℕ) = 0 ↔ k = k0 := by
    intro k; rw [hk0, Fin.ext_iff]
  set S : ℤ → Matrix (Fin N) (Fin N) ℂ := fun m => dftRes A n m with hSdef
  set sup := ⨆ m : Fin n, specNorm (dftRes A n (m : ℕ)) with hsupdef
  set C' := qftI n N * (precM A n)⁻¹ * (qftI n N)ᴴ with hC'def
  have hC' : ∀ p r, C' p r = S ((p.1 : ℤ) - r.1) p.2 r.2 := by
    intro p r
    rw [hC'def, precM_inv A hA]
    exact C_apply A hn p r
  set D1 : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
    Matrix.diagonal (fun p => if (p.1 : ℕ) = 0 then 0 else 1) with hD1
  set X00 := Jm n N k0 * S 0 * (Jm n N k0)ᴴ with hX00
  set X01 := ∑ l ∈ Finset.univ.erase k0, Jm n N k0 * S (-(l : ℤ)) * (Jm n N l)ᴴ with hX01
  set X10 := ∑ k ∈ Finset.univ.erase k0, Jm n N k * S (k : ℤ) * (Jm n N k0)ᴴ with hX10
  set X11 := D1 * C' * D1 with hX11
  -- entries
  have e01 : ∀ p r, X01 p r = if p.1 = k0 ∧ r.1 ≠ k0 then S (-(r.1 : ℤ)) p.2 r.2 else 0 := by
    intro p r
    rw [hX01, Matrix.sum_apply]
    simp only [JXJ_apply]
    by_cases h1 : p.1 = k0
    · by_cases h2 : r.1 = k0
      · rw [if_neg (fun h => h.2 h2)]
        refine Finset.sum_eq_zero (fun l hl => ?_)
        rw [if_neg]
        rintro ⟨-, h⟩
        exact (Finset.ne_of_mem_erase hl) (h ▸ h2)
      · rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single r.1]
        · rw [if_pos ⟨h1, rfl⟩]
        · intro l _ hl
          rw [if_neg (fun h => hl h.2.symm)]
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩) h
    · rw [if_neg (fun h => h1 h.1)]
      exact Finset.sum_eq_zero (fun l _ => if_neg (fun h => h1 h.1))
  have e10 : ∀ p r, X10 p r = if p.1 ≠ k0 ∧ r.1 = k0 then S (p.1 : ℤ) p.2 r.2 else 0 := by
    intro p r
    rw [hX10, Matrix.sum_apply]
    simp only [JXJ_apply]
    by_cases h2 : r.1 = k0
    · by_cases h1 : p.1 = k0
      · rw [if_neg (fun h => h.1 h1)]
        refine Finset.sum_eq_zero (fun k hk => ?_)
        rw [if_neg]
        rintro ⟨h, -⟩
        exact (Finset.ne_of_mem_erase hk) (h ▸ h1)
      · rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single p.1]
        · rw [if_pos ⟨rfl, h2⟩]
        · intro k _ hk
          rw [if_neg (fun h => hk h.1.symm)]
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩) h
    · rw [if_neg (fun h => h2 h.2)]
      exact Finset.sum_eq_zero (fun k _ => if_neg (fun h => h2 h.2))
  -- the decomposition
  have hdecomp : (scaleI n N t₂)⁻¹ * qftI n N * (precM A n)⁻¹ * (qftI n N)ᴴ * (scaleI n N t₁)⁻¹ =
      ((1 / (t₁ * t₂) : ℝ) : ℂ) • X00 + ((1 / t₂ : ℝ) : ℂ) • X01 + ((1 / t₁ : ℝ) : ℂ) • X10 +
        X11 := by
    rw [scaleI_inv t₂ ht₂.ne', scaleI_inv t₁ ht₁.ne']
    have hassoc : ∀ (a b : Fin n × Fin N → ℂ),
        Matrix.diagonal a * qftI n N * (precM A n)⁻¹ * (qftI n N)ᴴ * Matrix.diagonal b =
          Matrix.diagonal a * C' * Matrix.diagonal b := by
      intro a b; rw [hC'def]; simp only [mul_assoc]
    rw [hassoc]
    ext p r
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e01, e10, hX11, hX00,
      JXJ_apply, hD1, Matrix.mul_diagonal, Matrix.diagonal_mul, hC']
    have ht1 : (t₁ : ℂ) ≠ 0 := by exact_mod_cast ht₁.ne'
    have ht2 : (t₂ : ℂ) ≠ 0 := by exact_mod_cast ht₂.ne'
    by_cases hp : p.1 = k0 <;> by_cases hr : r.1 = k0
    · have hp' : (p.1 : ℕ) = 0 := (hk0iff _).mpr hp
      have hr' : (r.1 : ℕ) = 0 := (hk0iff _).mpr hr
      have hdiff : ((p.1 : ℤ) - r.1) = 0 := by omega
      simp only [hp', hr', eq_true hp, eq_true hr, if_true, and_self, not_true_eq_false,
        and_false, if_false, mul_zero, zero_mul, add_zero, ne_eq, false_and, hdiff, Nat.cast_zero, sub_self]
      push_cast
      field_simp
    · have hp' : (p.1 : ℕ) = 0 := (hk0iff _).mpr hp
      have hr' : ¬ (r.1 : ℕ) = 0 := fun h => hr ((hk0iff _).mp h)
      have hdiff : ((p.1 : ℤ) - r.1) = -(r.1 : ℤ) := by omega
      simp only [hp', hr', eq_true hp, eq_false hr, if_true, if_false, and_false, and_true,
        not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add, mul_one, ne_eq, true_and,
        not_true_eq_false, false_and, hdiff, Nat.cast_zero, zero_sub, sub_zero, sub_self]
      push_cast
      field_simp
    · have hp' : ¬ (p.1 : ℕ) = 0 := fun h => hp ((hk0iff _).mp h)
      have hr' : (r.1 : ℕ) = 0 := (hk0iff _).mpr hr
      have hdiff : ((p.1 : ℤ) - r.1) = (p.1 : ℤ) := by omega
      simp only [hp', hr', eq_false hp, eq_true hr, if_true, if_false, and_false, and_true,
        not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add, one_mul, ne_eq, true_and,
        false_and, not_true_eq_false, hdiff, Nat.cast_zero, zero_sub, sub_zero, sub_self]
      push_cast
      field_simp
    · have hp' : ¬ (p.1 : ℕ) = 0 := fun h => hp ((hk0iff _).mp h)
      have hr' : ¬ (r.1 : ℕ) = 0 := fun h => hr ((hk0iff _).mp h)
      simp only [hp', hr', eq_false hp, eq_false hr, if_false, and_false, false_and,
        not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ne_eq,
        and_true, true_and, not_true_eq_false]
  -- norm bounds
  have hbdd : BddAbove (Set.range fun m : Fin n => specNorm (dftRes A n (m : ℕ))) :=
    (Set.finite_range _).bddAbove
  have hsup0 : 0 ≤ sup := le_trans (norm_nonneg _) (le_ciSup hbdd k0)
  have hSm : ∀ m : Fin n, ‖S (m : ℤ)‖ ≤ sup := by
    intro m
    rw [← specNorm_eq]
    exact le_ciSup hbdd m
  have hSneg : ∀ l : Fin n, l ≠ k0 → ‖S (-(l : ℤ))‖ ≤ sup := by
    intro l hl
    have hl0 : (l : ℕ) ≠ 0 := fun h => hl ((hk0iff l).mp h)
    have hlt := l.isLt
    have : S (-(l : ℤ)) = S (((⟨n - l, by omega⟩ : Fin n) : ℕ) : ℤ) := by
      simp only [hSdef]
      rw [← dftRes_add_n A hn (-(l : ℤ))]
      congr 1
      push_cast [Nat.cast_sub hlt.le]
      ring
    rw [this]
    exact hSm _
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard : ((Finset.univ.erase k0).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hn]
    simp
  have h00 : ‖X00‖ ≤ ‖S 0‖ := norm_JXJ_le k0 k0 (S 0)
  have h01 : ‖X01‖ ≤ Real.sqrt ((n : ℝ) - 1) * sup := by
    have hprod : X01 * X01ᴴ = ∑ l ∈ Finset.univ.erase k0,
        (Jm n N k0 * S (-(l : ℤ)) * (Jm n N l)ᴴ) * (Jm n N k0 * S (-(l : ℤ)) * (Jm n N l)ᴴ)ᴴ := by
      rw [hX01, Matrix.conjTranspose_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [Finset.sum_eq_single l]
      · intro l' _ hl'
        have hz : (Jm n N l)ᴴ * Jm n N l' = 0 := by rw [Jm_conj_mul, if_neg (Ne.symm hl')]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc Jm n N k0 * S (-(l : ℤ)) * (Jm n N l)ᴴ *
              (Jm n N l' * ((S (-(l' : ℤ)))ᴴ * (Jm n N k0)ᴴ))
            = Jm n N k0 * S (-(l : ℤ)) * ((Jm n N l)ᴴ * Jm n N l') *
              ((S (-(l' : ℤ)))ᴴ * (Jm n N k0)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]
      · intro h; exact absurd hl h
    have hsq : ‖X01‖ * ‖X01‖ ≤ ((n : ℝ) - 1) * sup ^ 2 := by
      rw [← norm_mul_conj, hprod]
      calc ‖∑ l ∈ Finset.univ.erase k0, (Jm n N k0 * S (-(l : ℤ)) * (Jm n N l)ᴴ) *
            (Jm n N k0 * S (-(l : ℤ)) * (Jm n N l)ᴴ)ᴴ‖
          ≤ ∑ l ∈ Finset.univ.erase k0, ‖(Jm n N k0 * S (-(l : ℤ)) * (Jm n N l)ᴴ) *
            (Jm n N k0 * S (-(l : ℤ)) * (Jm n N l)ᴴ)ᴴ‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.univ.erase k0, sup ^ 2 := by
          refine Finset.sum_le_sum (fun l hl => ?_)
          rw [norm_mul_conj]
          have h1 := norm_JXJ_le k0 l (S (-(l : ℤ)))
          have h2 := hSneg l (Finset.ne_of_mem_erase hl)
          have h3 := norm_nonneg (Jm n N k0 * S (-(l : ℤ)) * (Jm n N l)ᴴ)
          nlinarith
        _ = ((n : ℝ) - 1) * sup ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hx := norm_nonneg X01
    have hsq' : ‖X01‖ ^ 2 ≤ ((n : ℝ) - 1) * sup ^ 2 := by nlinarith
    calc ‖X01‖ ≤ Real.sqrt (((n : ℝ) - 1) * sup ^ 2) :=
          le_trans (le_abs_self _) (Real.abs_le_sqrt hsq')
      _ = Real.sqrt ((n : ℝ) - 1) * sup := by
          rw [Real.sqrt_mul hn1, Real.sqrt_sq hsup0]
  have h10 : ‖X10‖ ≤ Real.sqrt ((n : ℝ) - 1) * sup := by
    have hprod : X10ᴴ * X10 = ∑ k ∈ Finset.univ.erase k0,
        (Jm n N k * S (k : ℤ) * (Jm n N k0)ᴴ)ᴴ * (Jm n N k * S (k : ℤ) * (Jm n N k0)ᴴ) := by
      rw [hX10, Matrix.conjTranspose_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.sum_eq_single k]
      · intro k' _ hk'
        have hz : (Jm n N k)ᴴ * Jm n N k' = 0 := by rw [Jm_conj_mul, if_neg (Ne.symm hk')]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc Jm n N k0 * ((S (k : ℤ))ᴴ * (Jm n N k)ᴴ) * (Jm n N k' * S (k' : ℤ) * (Jm n N k0)ᴴ)
            = Jm n N k0 * (S (k : ℤ))ᴴ * ((Jm n N k)ᴴ * Jm n N k') *
              (S (k' : ℤ) * (Jm n N k0)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]
      · intro h; exact absurd hk h
    have hsq : ‖X10‖ * ‖X10‖ ≤ ((n : ℝ) - 1) * sup ^ 2 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hprod]
      calc ‖∑ k ∈ Finset.univ.erase k0, (Jm n N k * S (k : ℤ) * (Jm n N k0)ᴴ)ᴴ *
            (Jm n N k * S (k : ℤ) * (Jm n N k0)ᴴ)‖
          ≤ ∑ k ∈ Finset.univ.erase k0, ‖(Jm n N k * S (k : ℤ) * (Jm n N k0)ᴴ)ᴴ *
            (Jm n N k * S (k : ℤ) * (Jm n N k0)ᴴ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.univ.erase k0, sup ^ 2 := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Matrix.l2_opNorm_conjTranspose_mul_self]
          have h1 := norm_JXJ_le k k0 (S (k : ℤ))
          have h2 := hSm k
          have h3 := norm_nonneg (Jm n N k * S (k : ℤ) * (Jm n N k0)ᴴ)
          nlinarith
        _ = ((n : ℝ) - 1) * sup ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hx := norm_nonneg X10
    have hsq' : ‖X10‖ ^ 2 ≤ ((n : ℝ) - 1) * sup ^ 2 := by nlinarith
    calc ‖X10‖ ≤ Real.sqrt (((n : ℝ) - 1) * sup ^ 2) :=
          le_trans (le_abs_self _) (Real.abs_le_sqrt hsq')
      _ = Real.sqrt ((n : ℝ) - 1) * sup := by
          rw [Real.sqrt_mul hn1, Real.sqrt_sq hsup0]
  have h11 : ‖X11‖ ≤ ‖(precM A n)⁻¹‖ := by
    have hD1n : ‖D1‖ ≤ 1 := by
      rw [hD1, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun p => ?_)
      split_ifs <;> simp
    have hQ : ‖qftI n N‖ ≤ 1 := norm_le_one_of_conj_mul _ (qft_conj_mul hn)
    have hQh : ‖(qftI n N)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hQ
    have hC'n : ‖C'‖ ≤ ‖(precM A n)⁻¹‖ := by
      rw [hC'def]
      calc ‖qftI n N * (precM A n)⁻¹ * (qftI n N)ᴴ‖
          ≤ ‖qftI n N * (precM A n)⁻¹‖ * ‖(qftI n N)ᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖qftI n N‖ * ‖(precM A n)⁻¹‖) * 1 := by
            apply mul_le_mul (Matrix.l2_opNorm_mul _ _) hQh (norm_nonneg _)
            exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
        _ ≤ (1 * ‖(precM A n)⁻¹‖) * 1 := by gcongr
        _ = ‖(precM A n)⁻¹‖ := by ring
    calc ‖D1 * C' * D1‖ ≤ ‖D1 * C'‖ * ‖D1‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖D1‖ * ‖C'‖) * 1 := by
          apply mul_le_mul (Matrix.l2_opNorm_mul _ _) hD1n (norm_nonneg _)
          exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      _ ≤ (1 * ‖C'‖) * 1 := by gcongr
      _ = ‖C'‖ := by ring
      _ ≤ ‖(precM A n)⁻¹‖ := hC'n
  -- assemble
  rw [specNorm_eq, hdecomp, specNorm_eq, specNorm_eq]
  have hc : ∀ c : ℝ, 0 < c → ∀ X : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ,
      ‖((c : ℝ) : ℂ) • X‖ = c * ‖X‖ := by
    intro c hc X
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hS0 : S 0 = dftRes A n 0 := rfl
  rw [← hS0]
  have ht12 : 0 < t₁ * t₂ := mul_pos ht₁ ht₂
  calc ‖((1 / (t₁ * t₂) : ℝ) : ℂ) • X00 + ((1 / t₂ : ℝ) : ℂ) • X01 + ((1 / t₁ : ℝ) : ℂ) • X10 + X11‖
      ≤ ‖((1 / (t₁ * t₂) : ℝ) : ℂ) • X00‖ + ‖((1 / t₂ : ℝ) : ℂ) • X01‖ +
          ‖((1 / t₁ : ℝ) : ℂ) • X10‖ + ‖X11‖ := by
        refine le_trans (norm_add_le _ _) ?_
        gcongr
        refine le_trans (norm_add_le _ _) ?_
        gcongr
        exact norm_add_le _ _
    _ = 1 / (t₁ * t₂) * ‖X00‖ + 1 / t₂ * ‖X01‖ + 1 / t₁ * ‖X10‖ + ‖X11‖ := by
        rw [hc _ (by positivity), hc _ (by positivity), hc _ (by positivity)]
    _ ≤ 1 / (t₁ * t₂) * ‖S 0‖ + 1 / t₂ * (Real.sqrt ((n : ℝ) - 1) * sup) +
          1 / t₁ * (Real.sqrt ((n : ℝ) - 1) * sup) + ‖(precM A n)⁻¹‖ := by
        gcongr
    _ = ‖S 0‖ / (t₁ * t₂) + Real.sqrt ((n : ℝ) - 1) / t₁ * sup +
          Real.sqrt ((n : ℝ) - 1) / t₂ * sup + ‖(precM A n)⁻¹‖ := by ring
