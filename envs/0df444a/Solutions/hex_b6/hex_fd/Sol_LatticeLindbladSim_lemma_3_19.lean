-- Prove2me | solution 1 for LatticeLindbladSim.lemma_3_19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:31:03.986493+00:00
-- url     : https://prove2.me/submissions/27a4a358-81b9-482b-9ac1-92582c7e26c6

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Definitions.hex_0b.hex_81.Def_LatticeLindbladSim_Compressed

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Matrix
open scoped Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator

open LatticeLindbladSim

namespace L319Aux

variable {S : Type} [Fintype S] [DecidableEq S]

/-! ### Norms and exponential remainders (L2 operator norm) -/

lemma opNorm_eq (X : Matrix S S ℂ) : opNorm X = ‖X‖ := rfl

lemma norm_one_le : ‖(1 : Matrix S S ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

lemma norm_pow_le'' (X : Matrix S S ℂ) (k : ℕ) : ‖X ^ k‖ ≤ ‖X‖ ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact norm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

lemma norm_exp_sub_partial (X : Matrix S S ℂ) (m : ℕ) :
    ‖NormedSpace.exp X - ∑ k ∈ Finset.range m, ((k.factorial : ℂ)⁻¹) • X ^ k‖ ≤
      ‖X‖ ^ m / m.factorial * Real.exp ‖X‖ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have hs' := (hasSum_nat_add_iff' m).mpr hs
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
  have hre : NormedSpace.exp ‖X‖ = Real.exp ‖X‖ := by rw [Real.exp_eq_exp_ℝ]
  rw [hre] at hr
  have hr' := hr.mul_left (‖X‖ ^ m / m.factorial)
  apply hs'.norm_le_of_bounded hr'
  intro k
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  have hX := norm_nonneg X
  have h1 : ((k + m).factorial : ℝ)⁻¹ * ‖X ^ (k + m)‖ ≤ ((k + m).factorial : ℝ)⁻¹ * ‖X‖ ^ (k + m) :=
    mul_le_mul_of_nonneg_left (norm_pow_le'' X _) (by positivity)
  refine h1.trans ?_
  have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add m k
  have hle : ((m.factorial * k.factorial : ℕ) : ℝ) ≤ ((k + m).factorial : ℝ) := by
    rw [add_comm]; exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  push_cast at hle
  have hmf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [pow_add]
  have : ((k + m).factorial : ℝ)⁻¹ ≤ (m.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) hle
  calc ((k + m).factorial : ℝ)⁻¹ * (‖X‖ ^ k * ‖X‖ ^ m)
      ≤ ((m.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) * (‖X‖ ^ k * ‖X‖ ^ m) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = ‖X‖ ^ m / m.factorial * ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) := by ring

lemma norm_exp_le' (X : Matrix S S ℂ) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  have := norm_exp_sub_partial X 0
  simpa using this

lemma norm_exp_sub_one (X : Matrix S S ℂ) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖ := by
  have := norm_exp_sub_partial X 1
  simpa using this

lemma norm_exp_sub_one_sub (X : Matrix S S ℂ) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 / 2 * Real.exp ‖X‖ := by
  have := norm_exp_sub_partial X 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  have e : NormedSpace.exp X - (1 + X) = NormedSpace.exp X - 1 - X := by abel
  rwa [e] at this

/-! ### Functional calculus bounds -/

lemma norm_unitary_le (U : Matrix S S ℂ) (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← Matrix.star_eq_conjTranspose, hU] at h
  have h1 := norm_one_le (S := S)
  rw [h] at h1
  nlinarith [norm_nonneg U]

lemma norm_conj_diag (U : Matrix S S ℂ) (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (v : S → ℂ) (β : ℝ) (hβ : 0 ≤ β) (hv : ∀ k, ‖v k‖ ≤ β) :
    ‖U * diagonal v * star U‖ ≤ β := by
  have hsU : star (star U) * star U = 1 := by rw [star_star]; exact hU2
  calc ‖U * diagonal v * star U‖ ≤ ‖U‖ * ‖diagonal v‖ * ‖star U‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * β * 1 := by
        gcongr
        · exact norm_unitary_le U hU1
        · rw [Matrix.l2_opNorm_diagonal]
          exact pi_norm_le_iff_of_nonneg hβ |>.mpr hv
        · exact norm_unitary_le (star U) hsU
    _ = β := by ring

/-- `‖f(A)‖ ≤ β` when `|f| ≤ β` on the spectrum of the Hermitian `A`. -/
lemma norm_cfc_le (A : Matrix S S ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hf : ∀ k, |f (hA.eigenvalues k)| ≤ β) : ‖cfc f A‖ ≤ β := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply norm_conj_diag _ (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _) _ β hβ
  intro k
  simp only [Function.comp_apply, RCLike.norm_ofReal]
  exact hf k

/-- `‖f(A) - (c₀ + c₁ A)‖ ≤ β` when `|f - c₀ - c₁ x| ≤ β` on the spectrum. -/
lemma norm_cfc_sub_affine_le (A : Matrix S S ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) (c₀ c₁ : ℝ)
    (β : ℝ) (hβ : 0 ≤ β)
    (hf : ∀ k, |f (hA.eigenvalues k) - c₀ - c₁ * hA.eigenvalues k| ≤ β) :
    ‖cfc f A - (c₀ : ℂ) • 1 - (c₁ : ℂ) • A‖ ≤ β := by
  have hU1 : star (hA.eigenvectorUnitary : Matrix S S ℂ) * hA.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self _
  have hU2 : (hA.eigenvectorUnitary : Matrix S S ℂ) * star (hA.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  set U : Matrix S S ℂ := (hA.eigenvectorUnitary : Matrix S S ℂ) with hUdef
  have hAeq : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  set ev := hA.eigenvalues with hev
  have hcfc : cfc f A = U * diagonal (RCLike.ofReal ∘ f ∘ ev) * star U := by
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hone : (1 : Matrix S S ℂ) = U * diagonal (fun _ => (1 : ℂ)) * star U := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU2]
  have e1 : (c₁ : ℂ) • A = (c₁ : ℂ) • (U * diagonal (RCLike.ofReal ∘ ev) * star U) := by
    rw [← hAeq]
  have hdiag : diagonal (fun k => ((f (ev k) - c₀ - c₁ * ev k : ℝ) : ℂ)) =
      diagonal (RCLike.ofReal ∘ f ∘ ev) - (c₀ : ℂ) • diagonal (fun _ => (1 : ℂ)) -
        (c₁ : ℂ) • diagonal (RCLike.ofReal ∘ ev) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_apply]
    · simp [Matrix.diagonal_apply, hij]
  have e : cfc f A - (c₀ : ℂ) • 1 - (c₁ : ℂ) • A =
      U * diagonal (fun k => ((f (ev k) - c₀ - c₁ * ev k : ℝ) : ℂ)) * star U := by
    rw [hcfc, e1, hdiag]
    conv_lhs => rw [hone]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  apply norm_conj_diag _ hU1 hU2 _ β hβ
  intro k
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hf k

lemma eigen_le_norm (A : Matrix S S ℂ) (hA : A.IsHermitian) (k : S) :
    |hA.eigenvalues k| ≤ ‖A‖ := by
  have hU1 : star (hA.eigenvectorUnitary : Matrix S S ℂ) * hA.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self _
  have hU2 : (hA.eigenvectorUnitary : Matrix S S ℂ) * star (hA.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  set U : Matrix S S ℂ := (hA.eigenvectorUnitary : Matrix S S ℂ) with hUdef
  have hAeq : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  set ev := hA.eigenvalues with hev
  have hD : diagonal (RCLike.ofReal ∘ ev) = star U * A * U := by
    symm
    calc star U * A * U = star U * (U * diagonal (RCLike.ofReal ∘ ev) * star U) * U := by
          rw [← hAeq]
      _ = diagonal (RCLike.ofReal ∘ ev) := by
          simp only [Matrix.mul_assoc]
          rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have h1 : ‖diagonal (RCLike.ofReal ∘ ev : S → ℂ)‖ ≤ ‖A‖ := by
    rw [hD]
    have hsU' : star (star U) * star U = 1 := by rw [star_star]; exact hU2
    calc ‖star U * A * U‖ ≤ ‖star U‖ * ‖A‖ * ‖U‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * ‖A‖ * 1 := by
          gcongr
          · exact norm_unitary_le (star U) hsU'
          · exact norm_unitary_le U hU1
      _ = ‖A‖ := by ring
  rw [Matrix.l2_opNorm_diagonal] at h1
  have := (norm_le_pi_norm (RCLike.ofReal ∘ ev : S → ℂ) k).trans h1
  simpa [Real.norm_eq_abs] using this

/-! ### List products -/

lemma list_prod_norm_le {ι : Type} (l : List ι) (G : ι → Matrix S S ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hG : ∀ i ∈ l, ‖G i‖ ≤ c) : ‖(l.map G).prod‖ ≤ c ^ l.length := by
  induction l with
  | nil => simpa using norm_one_le (S := S)
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (hG y (by simp)) (ih (fun i hi => hG i (List.mem_cons_of_mem y hi)))
      (norm_nonneg _) hc

lemma list_prod_sub_le {ι : Type} (l : List ι) (F G : ι → Matrix S S ℂ) (c : ℝ) (hc : 1 ≤ c)
    (hF : ∀ i ∈ l, ‖F i‖ ≤ c) (hG : ∀ i ∈ l, ‖G i‖ ≤ c) :
    ‖(l.map F).prod - (l.map G).prod‖ ≤ c ^ l.length * (l.map fun i => ‖F i - G i‖).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih (fun i hi => hF i (List.mem_cons_of_mem x hi))
      (fun i hi => hG i (List.mem_cons_of_mem x hi))
    have hGl : ‖(l.map G).prod‖ ≤ c ^ l.length :=
      list_prod_norm_le l G c (by linarith) (fun i hi => hG i (List.mem_cons_of_mem x hi))
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    have e : F x * (l.map F).prod - G x * (l.map G).prod =
        F x * ((l.map F).prod - (l.map G).prod) + (F x - G x) * (l.map G).prod := by
      noncomm_ring
    rw [e]
    have hsum_nn : 0 ≤ (l.map fun i => ‖F i - G i‖).sum :=
      List.sum_nonneg (fun z hz => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact norm_nonneg _)
    have hcn : 0 ≤ c ^ l.length := by positivity
    have h2 : 0 ≤ ‖F x - G x‖ := norm_nonneg _
    calc ‖F x * ((l.map F).prod - (l.map G).prod) + (F x - G x) * (l.map G).prod‖
        ≤ ‖F x‖ * ‖(l.map F).prod - (l.map G).prod‖ + ‖F x - G x‖ * ‖(l.map G).prod‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ c * (c ^ l.length * (l.map fun i => ‖F i - G i‖).sum) +
          ‖F x - G x‖ * c ^ l.length := by
          gcongr
          · exact hF x (by simp)
      _ ≤ c * (c ^ l.length * (l.map fun i => ‖F i - G i‖).sum) +
          ‖F x - G x‖ * (c ^ l.length * c) := by
          gcongr
          calc c ^ l.length = c ^ l.length * 1 := (mul_one _).symm
            _ ≤ c ^ l.length * c := mul_le_mul_of_nonneg_left hc hcn
      _ = c ^ (l.length + 1) * (‖F x - G x‖ + (l.map fun i => ‖F i - G i‖).sum) := by
          rw [pow_succ]; ring

lemma one_add_pow_sub_one_le (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : (1 + a) ^ n - 1 ≤ n * a * (1 + a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (1 + a) ^ (n + 1) := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ (1 + a) ^ n := by positivity
    calc (1 + a) ^ (n + 1) - 1 = (1 + a) * ((1 + a) ^ n - 1) + a := by ring
      _ ≤ (1 + a) * (n * a * (1 + a) ^ n) + a * (1 + a) ^ (n + 1) := by
          gcongr
          nlinarith
      _ = ((n + 1 : ℕ) : ℝ) * a * (1 + a) ^ (n + 1) := by push_cast; ring

lemma list_prod_one_add {ι : Type} (l : List ι) (g : ι → Matrix S S ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hg : ∀ i ∈ l, ‖g i‖ ≤ a) :
    ‖(l.map fun i => 1 + g i).prod - 1‖ ≤ (1 + a) ^ l.length - 1 ∧
    ‖(l.map fun i => 1 + g i).prod - 1 - (l.map g).sum‖ ≤
      (l.length * (l.length - 1) / 2 : ℝ) * a ^ 2 * (1 + a) ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hg i (List.mem_cons_of_mem x hi))
    have hx := hg x (by simp)
    set P := (l.map fun i => 1 + g i).prod with hP
    set n := l.length with hn
    have hPn : ‖P‖ ≤ (1 + a) ^ n := by
      have : ‖P‖ ≤ ‖P - 1‖ + ‖(1 : Matrix S S ℂ)‖ := by
        calc ‖P‖ = ‖(P - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith [norm_one_le (S := S)]
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    constructor
    · have e : (1 + g x) * P - 1 = (P - 1) + g x * P := by noncomm_ring
      rw [e]
      calc ‖(P - 1) + g x * P‖ ≤ ‖P - 1‖ + ‖g x‖ * ‖P‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        _ ≤ ((1 + a) ^ n - 1) + a * (1 + a) ^ n := by gcongr
        _ = (1 + a) ^ (n + 1) - 1 := by ring
    · have e : (1 + g x) * P - 1 - (g x + (l.map g).sum) =
          (P - 1 - (l.map g).sum) + g x * (P - 1) := by noncomm_ring
      rw [e]
      have hb := one_add_pow_sub_one_le a ha n
      calc ‖(P - 1 - (l.map g).sum) + g x * (P - 1)‖
          ≤ ‖P - 1 - (l.map g).sum‖ + ‖g x‖ * ‖P - 1‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        _ ≤ (n * (n - 1) / 2 : ℝ) * a ^ 2 * (1 + a) ^ n + a * ((1 + a) ^ n - 1) := by gcongr
        _ ≤ (n * (n - 1) / 2 : ℝ) * a ^ 2 * (1 + a) ^ n + a * (n * a * (1 + a) ^ n) := by gcongr
        _ ≤ (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1) / 2) * a ^ 2 * (1 + a) ^ (n + 1) := by
          have h1 : (1 + a) ^ n ≤ (1 + a) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
          have h0 : 0 ≤ (1 + a) ^ n := by positivity
          push_cast
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have : (n * (n - 1) / 2 : ℝ) * a ^ 2 * (1 + a) ^ n + a * (n * a * (1 + a) ^ n) =
              ((n + 1) * (n + 1 - 1) / 2 : ℝ) * a ^ 2 * (1 + a) ^ n := by ring
          rw [this]
          apply mul_le_mul_of_nonneg_left h1
          have : (0 : ℝ) ≤ (n + 1) * (n + 1 - 1) / 2 := by nlinarith
          positivity

/-! ### One Trotter step -/

lemma cos_rem (x : ℝ) : |Real.cos x - 1 + x ^ 2 / 2| ≤ x ^ 4 / 2 := by
  have h1 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  rw [abs_of_nonneg (by linarith)]
  by_cases hx : |x| ≤ 1
  · have h2 := Real.cos_bound hx
    have h4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [h4] at h2
    have h5 : Real.cos x - (1 - x ^ 2 / 2) ≤ x ^ 4 * (5 / 96) := (abs_le.mp h2).2
    nlinarith [pow_two_nonneg (x ^ 2)]
  · push_neg at hx
    have hx2 : 1 ≤ x ^ 2 := by
      have := sq_abs x
      nlinarith [abs_nonneg x]
    have hc := Real.cos_le_one x
    nlinarith

lemma factor_bound (h L : Matrix S S ℂ) (hh : ‖h‖ ≤ 1) (hL : ‖L‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖NormedSpace.exp ((-Complex.I * (δ : ℂ)) • h) *
        cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) (Lᴴ * L) -
      (1 + ((-Complex.I * (δ : ℂ)) • h - ((δ / 2 : ℝ) : ℂ) • (Lᴴ * L)))‖ ≤
      3 / 2 * δ ^ 2 * Real.exp δ := by
  set X := (-Complex.I * (δ : ℂ)) • h with hX
  set A := Lᴴ * L with hA
  set C := cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) A with hC
  have hAh : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self L
  have hApsd : A.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self L
  have hAn : ‖A‖ ≤ 1 := by
    rw [hA, Matrix.l2_opNorm_conjTranspose_mul_self]; nlinarith [norm_nonneg L]
  have hXn : ‖X‖ ≤ δ := by
    rw [hX, norm_smul]
    have : ‖-Complex.I * (δ : ℂ)‖ = δ := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hδ]
    rw [this]
    nlinarith
  have hev : ∀ k, 0 ≤ hAh.eigenvalues k ∧ hAh.eigenvalues k ≤ 1 := fun k =>
    ⟨hApsd.eigenvalues_nonneg k, (le_abs_self _).trans ((eigen_le_norm A hAh k).trans hAn)⟩
  have hCn : ‖C‖ ≤ 1 := norm_cfc_le A hAh _ 1 zero_le_one (fun k => Real.abs_cos_le_one _)
  have hEC : ‖C - ((1 : ℝ) : ℂ) • 1 - ((-(δ / 2) : ℝ) : ℂ) • A‖ ≤ δ ^ 2 / 2 := by
    apply norm_cfc_sub_affine_le A hAh _ 1 (-(δ / 2)) (δ ^ 2 / 2) (by positivity)
    intro k
    obtain ⟨h0, h1⟩ := hev k
    have hc := cos_rem (Real.sqrt δ * Real.sqrt (hAh.eigenvalues k))
    have hsq : (Real.sqrt δ * Real.sqrt (hAh.eigenvalues k)) ^ 2 = δ * hAh.eigenvalues k := by
      rw [mul_pow, Real.sq_sqrt hδ, Real.sq_sqrt h0]
    have h4 : (Real.sqrt δ * Real.sqrt (hAh.eigenvalues k)) ^ 4 = (δ * hAh.eigenvalues k) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
    rw [hsq, h4] at hc
    have h5 : (δ * hAh.eigenvalues k) ^ 2 ≤ δ ^ 2 := by
      rw [mul_pow]
      have : hAh.eigenvalues k ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg δ]
    have e : Real.cos (Real.sqrt δ * Real.sqrt (hAh.eigenvalues k)) - 1 -
        -(δ / 2) * hAh.eigenvalues k =
        Real.cos (Real.sqrt δ * Real.sqrt (hAh.eigenvalues k)) - 1 +
          δ * hAh.eigenvalues k / 2 := by ring
    rw [e]
    linarith
  set EC := C - ((1 : ℝ) : ℂ) • 1 - ((-(δ / 2) : ℝ) : ℂ) • A with hECdef
  set EX := NormedSpace.exp X - 1 - X with hEXdef
  have hEX : ‖EX‖ ≤ δ ^ 2 / 2 * Real.exp δ := by
    have := norm_exp_sub_one_sub X
    have h1 : ‖X‖ ^ 2 / 2 * Real.exp ‖X‖ ≤ δ ^ 2 / 2 * Real.exp δ := by
      gcongr
    linarith
  have e : NormedSpace.exp X * C - (1 + (X - ((δ / 2 : ℝ) : ℂ) • A)) =
      EC + X * EC - ((δ / 2 : ℝ) : ℂ) • (X * A) + EX * C := by
    simp only [hECdef, hEXdef, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul,
      sub_neg_eq_add, mul_add, mul_sub, sub_mul, add_mul, Matrix.mul_one, Matrix.one_mul,
      mul_smul_comm]
    abel
  rw [e]
  have hA0 := norm_nonneg A
  have hX0 := norm_nonneg X
  have hEC0 := norm_nonneg EC
  have hδ2 : ‖((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖EC + X * EC - ((δ / 2 : ℝ) : ℂ) • (X * A) + EX * C‖
      ≤ ‖EC‖ + ‖X‖ * ‖EC‖ + δ / 2 * (‖X‖ * ‖A‖) + ‖EX‖ * ‖C‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        · rw [norm_smul, hδ2]
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
    _ ≤ δ ^ 2 / 2 + δ * (δ ^ 2 / 2) + δ / 2 * (δ * 1) + δ ^ 2 / 2 * Real.exp δ * 1 := by
        gcongr
    _ ≤ 3 / 2 * δ ^ 2 * Real.exp δ := by
        have hexp : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
        nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) hδ]

/-- The generator `Q = −i ∑ h_j − ½ ∑ L_j† L_j`. -/
noncomputable def Qm {K : ℕ} (h L : Fin K → Matrix S S ℂ) : Matrix S S ℂ :=
  (-Complex.I) • ∑ j, h j - (1 / 2 : ℂ) • ∑ j, (L j)ᴴ * L j

lemma norm_Qm_le {K : ℕ} (h L : Fin K → Matrix S S ℂ) (hh : ∀ j, ‖h j‖ ≤ 1)
    (hL : ∀ j, ‖L j‖ ≤ 1) : ‖Qm h L‖ ≤ 3 / 2 * K := by
  unfold Qm
  have h1 : ‖∑ j, h j‖ ≤ K := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖h j‖ ≤ ∑ _j : Fin K, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hh j)
      _ = K := by simp
  have h2 : ‖∑ j, (L j)ᴴ * L j‖ ≤ K := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖(L j)ᴴ * L j‖ ≤ ∑ _j : Fin K, (1 : ℝ) := Finset.sum_le_sum (fun j _ => by
          rw [Matrix.l2_opNorm_conjTranspose_mul_self]; nlinarith [hL j, norm_nonneg (L j)])
      _ = K := by simp
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith

lemma norm_negI_mul (δ : ℝ) (hδ : 0 ≤ δ) : ‖-Complex.I * (δ : ℂ)‖ = δ := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hδ]

lemma norm_cos_cfc_le (L : Matrix S S ℂ) (δ : ℝ) :
    ‖cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) (Lᴴ * L)‖ ≤ 1 :=
  norm_cfc_le _ (Matrix.isHermitian_conjTranspose_mul_self L) _ 1 zero_le_one
    (fun k => Real.abs_cos_le_one _)

lemma step_bound (K : ℕ) (h L : Fin K → Matrix S S ℂ) (hh : ∀ j, ‖h j‖ ≤ 1)
    (hL : ∀ j, ‖L j‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖((List.ofFn fun j => NormedSpace.exp ((-Complex.I * (δ : ℂ)) • h j) *
        cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) ((L j)ᴴ * L j)).reverse).prod -
      NormedSpace.exp ((δ : ℂ) • Qm h L)‖ ≤ 3 * K ^ 2 * δ ^ 2 * Real.exp (3 * K * δ) := by
  set F : Fin K → Matrix S S ℂ := fun j => NormedSpace.exp ((-Complex.I * (δ : ℂ)) • h j) *
    cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) ((L j)ᴴ * L j) with hF
  set g : Fin K → Matrix S S ℂ := fun j =>
    (-Complex.I * (δ : ℂ)) • h j - ((δ / 2 : ℝ) : ℂ) • ((L j)ᴴ * L j) with hg
  set l := (List.finRange K).reverse with hl
  have hlist : (List.ofFn F).reverse = l.map F := by rw [List.ofFn_eq_map, List.map_reverse]
  have hlen : l.length = K := by simp [hl]
  have hLL : ∀ j, ‖(L j)ᴴ * L j‖ ≤ 1 := fun j => by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]; nlinarith [hL j, norm_nonneg (L j)]
  have hgn : ∀ j, ‖g j‖ ≤ 3 / 2 * δ := by
    intro j
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_negI_mul δ hδ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have := hh j
    have := hLL j
    nlinarith
  have hFn : ∀ j, ‖F j‖ ≤ Real.exp (3 / 2 * δ) := by
    intro j
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖NormedSpace.exp ((-Complex.I * (δ : ℂ)) • h j)‖ ≤ Real.exp δ := by
      refine (norm_exp_le' _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, norm_negI_mul δ hδ]
      nlinarith [hh j, norm_nonneg (h j)]
    have h2 := norm_cos_cfc_le (L j) δ
    calc _ ≤ Real.exp δ * 1 := mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (3 / 2 * δ) := by rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
  have h1g : ∀ j, ‖1 + g j‖ ≤ Real.exp (3 / 2 * δ) := by
    intro j
    calc ‖1 + g j‖ ≤ 1 + 3 / 2 * δ := (norm_add_le _ _).trans (add_le_add norm_one_le (hgn j))
      _ ≤ Real.exp (3 / 2 * δ) := by linarith [Real.add_one_le_exp (3 / 2 * δ)]
  have hT1 : ‖(l.map F).prod - (l.map (fun j => 1 + g j)).prod‖ ≤
      Real.exp (3 / 2 * δ) ^ K * (K * (3 / 2 * δ ^ 2 * Real.exp δ)) := by
    have := list_prod_sub_le l F (fun j => 1 + g j) (Real.exp (3 / 2 * δ))
      (Real.one_le_exp (by positivity)) (fun j _ => hFn j) (fun j _ => h1g j)
    rw [hlen] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc (l.map fun j => ‖F j - (1 + g j)‖).sum
        ≤ (l.map fun _ => 3 / 2 * δ ^ 2 * Real.exp δ).sum := by
          apply List.sum_le_sum
          intro j _
          exact factor_bound (h j) (L j) (hh j) (hL j) δ hδ
      _ = K * (3 / 2 * δ ^ 2 * Real.exp δ) := by
          rw [List.map_const', List.sum_replicate, hlen, nsmul_eq_mul]
  have hT2 := (list_prod_one_add l g (3 / 2 * δ) (by positivity) (fun j _ => hgn j)).2
  rw [hlen] at hT2
  have hG : (l.map g).sum = (δ : ℂ) • Qm h L := by
    rw [hl, List.map_reverse, List.sum_reverse, ← Fin.sum_univ_def]
    simp only [hg, Qm, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_smul]
    congr 2
    · ring
    · push_cast; ring
  have hGn : ‖(δ : ℂ) • Qm h L‖ ≤ 3 / 2 * K * δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    have := norm_Qm_le h L hh hL
    nlinarith
  have hT3 := norm_exp_sub_one_sub ((δ : ℂ) • Qm h L)
  rw [hlist]
  have e : (l.map F).prod - NormedSpace.exp ((δ : ℂ) • Qm h L) =
      ((l.map F).prod - (l.map (fun j => 1 + g j)).prod) +
        ((l.map (fun j => 1 + g j)).prod - 1 - (l.map g).sum) -
        (NormedSpace.exp ((δ : ℂ) • Qm h L) - 1 - (δ : ℂ) • Qm h L) := by
    rw [hG]; abel
  rw [e]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hE1 : Real.exp (3 / 2 * δ) ^ K = Real.exp (3 / 2 * K * δ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hE2 : (1 + 3 / 2 * δ) ^ K ≤ Real.exp (3 / 2 * K * δ) := by
    rw [← hE1]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 / 2 * δ)]) K
  have hE3 : Real.exp ‖(δ : ℂ) • Qm h L‖ ≤ Real.exp (3 / 2 * K * δ) := Real.exp_le_exp.mpr hGn
  have hE4 : Real.exp (3 / 2 * K * δ) ≤ Real.exp (3 * K * δ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖((l.map F).prod - (l.map (fun j => 1 + g j)).prod) +
        ((l.map (fun j => 1 + g j)).prod - 1 - (l.map g).sum) -
        (NormedSpace.exp ((δ : ℂ) • Qm h L) - 1 - (δ : ℂ) • Qm h L)‖
      ≤ Real.exp (3 / 2 * δ) ^ K * (K * (3 / 2 * δ ^ 2 * Real.exp δ)) +
        (K * (K - 1) / 2 : ℝ) * (3 / 2 * δ) ^ 2 * (1 + 3 / 2 * δ) ^ K +
        ‖(δ : ℂ) • Qm h L‖ ^ 2 / 2 * Real.exp ‖(δ : ℂ) • Qm h L‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hT1 hT2)) hT3)
    _ ≤ 3 * K ^ 2 * δ ^ 2 * Real.exp (3 * K * δ) := by
        rcases Nat.eq_zero_or_pos K with hK | hK
        · subst hK
          simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, pow_zero, zero_sub, mul_neg]
          have : ‖(δ : ℂ) • Qm h L‖ = 0 := by
            have := hGn; simp at this; exact le_antisymm (by simpa using hGn) (norm_nonneg _)
          rw [this]; norm_num
        · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
          have hE5 : Real.exp (3 / 2 * K * δ) * Real.exp δ ≤ Real.exp (3 * K * δ) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          have hEpos := Real.exp_pos (3 * K * δ)
          have hGn2 : ‖(δ : ℂ) • Qm h L‖ ^ 2 ≤ (3 / 2 * K * δ) ^ 2 := by
            gcongr
          rw [hE1]
          have hKK : (0 : ℝ) ≤ K * (K - 1) / 2 := by nlinarith
          have t1 : Real.exp (3 / 2 * K * δ) * (K * (3 / 2 * δ ^ 2 * Real.exp δ)) ≤
              K * (3 / 2 * δ ^ 2) * Real.exp (3 * K * δ) := by
            have : Real.exp (3 / 2 * K * δ) * (K * (3 / 2 * δ ^ 2 * Real.exp δ)) =
                K * (3 / 2 * δ ^ 2) * (Real.exp (3 / 2 * K * δ) * Real.exp δ) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hE5 (by positivity)
          have t2 : (K * (K - 1) / 2 : ℝ) * (3 / 2 * δ) ^ 2 * (1 + 3 / 2 * δ) ^ K ≤
              (K * (K - 1) / 2 : ℝ) * (3 / 2 * δ) ^ 2 * Real.exp (3 * K * δ) := by
            exact mul_le_mul_of_nonneg_left (hE2.trans hE4) (by positivity)
          have t3 : ‖(δ : ℂ) • Qm h L‖ ^ 2 / 2 * Real.exp ‖(δ : ℂ) • Qm h L‖ ≤
              (3 / 2 * K * δ) ^ 2 / 2 * Real.exp (3 * K * δ) := by
            have := hE3.trans hE4
            gcongr
          have t4 : K * (3 / 2 * δ ^ 2) * Real.exp (3 * K * δ) +
              (K * (K - 1) / 2 : ℝ) * (3 / 2 * δ) ^ 2 * Real.exp (3 * K * δ) +
              (3 / 2 * K * δ) ^ 2 / 2 * Real.exp (3 * K * δ) ≤
              3 * K ^ 2 * δ ^ 2 * Real.exp (3 * K * δ) := by
            have : K * (3 / 2 * δ ^ 2) + (K * (K - 1) / 2 : ℝ) * (3 / 2 * δ) ^ 2 +
                (3 / 2 * K * δ) ^ 2 / 2 ≤ 3 * K ^ 2 * δ ^ 2 := by
              nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hK1)]
            nlinarith
          linarith

lemma exp_skew_norm_le (h : Matrix S S ℂ) (hh : h.IsHermitian) (δ : ℝ) :
    ‖NormedSpace.exp ((-Complex.I * (δ : ℂ)) • h)‖ ≤ 1 := by
  apply norm_unitary_le
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hh.eq,
    ← Matrix.exp_add_of_commute]
  · have : star (-Complex.I * (δ : ℂ)) • h + (-Complex.I * (δ : ℂ)) • h = 0 := by
      rw [← add_smul]
      have : star (-Complex.I * (δ : ℂ)) + (-Complex.I * (δ : ℂ)) = 0 := by
        simp [Complex.conj_ofReal]
      rw [this, zero_smul]
    rw [this, NormedSpace.exp_zero]
  · exact ((Commute.refl h).smul_left _).smul_right _

lemma step_prod_norm_le (K : ℕ) (h L : Fin K → Matrix S S ℂ) (hherm : ∀ j, (h j).IsHermitian)
    (δ : ℝ) :
    ‖((List.ofFn fun j => NormedSpace.exp ((-Complex.I * (δ : ℂ)) • h j) *
        cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) ((L j)ᴴ * L j)).reverse).prod‖ ≤ 1 := by
  rw [List.ofFn_eq_map, ← List.map_reverse]
  refine (list_prod_norm_le _ _ 1 zero_le_one ?_).trans (by simp)
  intro j _
  refine (norm_mul_le _ _).trans ?_
  have h1 := exp_skew_norm_le (h j) (hherm j) δ
  have h2 := norm_cos_cfc_le (L j) δ
  nlinarith [norm_nonneg (NormedSpace.exp ((-Complex.I * (δ : ℂ)) • h j))]

/-- `e^{sQ}` is a contraction for `s ≥ 0` (via the Trotter limit). -/
lemma contraction (K : ℕ) (h L : Fin K → Matrix S S ℂ) (hh : ∀ j, ‖h j‖ ≤ 1)
    (hherm : ∀ j, (h j).IsHermitian) (hL : ∀ j, ‖L j‖ ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ‖NormedSpace.exp ((s : ℂ) • Qm h L)‖ ≤ 1 := by
  set C := 3 * K ^ 2 * s ^ 2 * Real.exp (3 * K * s) * Real.exp (3 / 2 * K * s) with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ n : ℕ, 0 < n → ‖NormedSpace.exp ((s : ℂ) • Qm h L)‖ ≤ 1 + C / n := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    set δ := s / n with hδdef
    have hδ : 0 ≤ δ := by positivity
    have hδs : δ ≤ s := div_le_self hs hn'
    set A := NormedSpace.exp ((δ : ℂ) • Qm h L) with hA
    set B := ((List.ofFn fun j => NormedSpace.exp ((-Complex.I * (δ : ℂ)) • h j) *
        cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) ((L j)ᴴ * L j)).reverse).prod
      with hB
    have hAB : ‖B - A‖ ≤ 3 * K ^ 2 * δ ^ 2 * Real.exp (3 * K * δ) := step_bound K h L hh hL δ hδ
    have hBn : ‖B‖ ≤ 1 := step_prod_norm_le K h L hherm δ
    have hAn : ‖A‖ ≤ Real.exp (3 / 2 * K * δ) := by
      refine (norm_exp_le' _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
      have := norm_Qm_le h L hh hL
      nlinarith
    have hexp : NormedSpace.exp ((s : ℂ) • Qm h L) = A ^ n := by
      rw [hA, ← Matrix.exp_nsmul]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      rw [hδdef]
      push_cast
      field_simp
    have hc1 : 1 ≤ Real.exp (3 / 2 * K * δ) := Real.one_le_exp (by positivity)
    have hpow : ‖A ^ n - B ^ n‖ ≤ Real.exp (3 / 2 * K * δ) ^ n * (n * ‖A - B‖) := by
      have := list_prod_sub_le (List.replicate n ()) (fun _ => A) (fun _ => B)
        (Real.exp (3 / 2 * K * δ)) hc1 (fun _ _ => hAn) (fun _ _ => hBn.trans hc1)
      simpa [List.prod_replicate, List.map_replicate, List.sum_replicate, nsmul_eq_mul] using this
    have hBpow : ‖B ^ n‖ ≤ 1 := (norm_pow_le'' B n).trans (pow_le_one₀ (norm_nonneg _) hBn)
    rw [hexp]
    have hAB' : ‖A - B‖ ≤ 3 * K ^ 2 * δ ^ 2 * Real.exp (3 * K * δ) := by
      rw [norm_sub_rev]; exact hAB
    have hE : Real.exp (3 / 2 * K * δ) ^ n = Real.exp (3 / 2 * K * s) := by
      rw [← Real.exp_nat_mul, hδdef]
      congr 1
      field_simp
    have hE2 : Real.exp (3 * K * δ) ≤ Real.exp (3 * K * s) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) K])
    have hnd : (n : ℝ) * δ ^ 2 = s ^ 2 / n := by
      rw [hδdef]; field_simp
    calc ‖A ^ n‖ = ‖B ^ n + (A ^ n - B ^ n)‖ := by rw [add_sub_cancel]
      _ ≤ ‖B ^ n‖ + ‖A ^ n - B ^ n‖ := norm_add_le _ _
      _ ≤ 1 + Real.exp (3 / 2 * K * δ) ^ n * (n * (3 * K ^ 2 * δ ^ 2 * Real.exp (3 * K * δ))) := by
          gcongr
          exact hpow.trans (by gcongr)
      _ ≤ 1 + C / n := by
          rw [hE]
          have : Real.exp (3 / 2 * K * s) * (n * (3 * K ^ 2 * δ ^ 2 * Real.exp (3 * K * δ))) =
              3 * K ^ 2 * (n * δ ^ 2) * Real.exp (3 * K * δ) * Real.exp (3 / 2 * K * s) := by ring
          rw [this, hnd, hC]
          have h3 : 3 * (K : ℝ) ^ 2 * (s ^ 2 / n) * Real.exp (3 * K * δ) * Real.exp (3 / 2 * K * s) ≤
              3 * K ^ 2 * (s ^ 2 / n) * Real.exp (3 * K * s) * Real.exp (3 / 2 * K * s) := by
            gcongr
          have h4 : 3 * (K : ℝ) ^ 2 * (s ^ 2 / n) * Real.exp (3 * K * s) * Real.exp (3 / 2 * K * s) =
              3 * K ^ 2 * s ^ 2 * Real.exp (3 * K * s) * Real.exp (3 / 2 * K * s) / n := by ring
          linarith
  by_contra hcon
  push_neg at hcon
  set x := ‖NormedSpace.exp ((s : ℂ) • Qm h L)‖ with hx
  have hx1 : 0 < x - 1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (x - 1))
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hC0 hx1.le) hn
  have hn0 : 0 < n := by exact_mod_cast hnpos
  have h1 := key n hn0
  have h2 : C / n < x - 1 := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hx1] at hn
    linarith
  linarith

/-! ### The structure of `R̃` -/

section Rt

variable {n d : ℕ} (C : CollSetting n d)

/-- `E(m) = e^{m δ Q}`. -/
noncomputable def Ez (m : ℤ) : Op (Sys n d) :=
  NormedSpace.exp ((((m : ℝ) * C.δ : ℝ) : ℂ) • C.Qop)

lemma Ez_add (m₁ m₂ : ℤ) : Ez C (m₁ + m₂) = Ez C m₁ * Ez C m₂ := by
  unfold Ez
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl C.Qop).smul_left _).smul_right _),
    ← add_smul]
  congr 2
  push_cast
  ring

lemma Ez_zero : Ez C 0 = 1 := by
  unfold Ez
  simp

lemma Ez_neg_one_mul_one : Ez C (-1) * Ez C 1 = 1 := by
  rw [← Ez_add]; norm_num [Ez_zero]

lemma Ez_one_mul_neg_one : Ez C 1 * Ez C (-1) = 1 := by
  rw [← Ez_add]; norm_num [Ez_zero]

lemma rtAux_nil (a b : C.Cfg) (prev : ℕ) : C.rtAux a b prev [] = Ez C (C.T0 - prev) := by
  rw [CollSetting.rtAux, Ez]
  congr 1

lemma rtAux_cons (a b : C.Cfg) (prev : ℕ) (x : C.Pos) (xs : List C.Pos) :
    C.rtAux a b prev (x :: xs) =
      C.rtAux a b (x.2.val + 1) xs * Rblk C.δ (C.L x.1) (a x) (b x) * Ez C (x.2.val - prev) := by
  rw [CollSetting.rtAux, Ez]
  congr 4
  push_cast
  ring

/-- The excitation block of one step. -/
noncomputable def Rx (a b : C.Cfg) (x : C.Pos) : Op (Sys n d) := Rblk C.δ (C.L x.1) (a x) (b x)

lemma rtAux_block (a b : C.Cfg) (τ : ℕ) (zs : List C.Pos) :
    ∀ (ys : List C.Pos), ys ≠ [] → (∀ y ∈ ys, y.2.val = τ) → ∀ prev : ℕ,
      C.rtAux a b prev (ys ++ zs) = C.rtAux a b (τ + 1) zs *
        (((ys.reverse.map fun y => Rx C a b y * Ez C (-1)).prod * Ez C 1) * Ez C (τ - prev)) := by
  intro ys
  induction ys with
  | nil => intro h; exact absurd rfl h
  | cons y ys ih =>
    intro _ hτ prev
    have hy : y.2.val = τ := hτ y (by simp)
    rw [List.cons_append, rtAux_cons, hy]
    by_cases hys : ys = []
    · subst hys
      simp only [List.nil_append, List.reverse_cons, List.reverse_nil, List.map_append,
        List.map_cons, List.map_nil, List.prod_append, List.prod_nil, List.prod_cons, one_mul,
        mul_one]
      rw [Rx, Matrix.mul_assoc (Rblk _ _ _ _), Ez_neg_one_mul_one, Matrix.mul_one,
        Matrix.mul_assoc]
    · rw [ih hys (fun z hz => hτ z (List.mem_cons_of_mem y hz)) (τ + 1)]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      have e : ((τ : ℤ) - ((τ + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
      rw [e]
      simp only [Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc (Ez C 1) (Ez C (-1)), Ez_one_mul_neg_one, Matrix.one_mul, Rx,
        ← Matrix.mul_assoc (Ez C (-1)) (Ez C 1), Ez_neg_one_mul_one, Matrix.one_mul]

/-- The excitations of step `τ`, in increasing `j`. -/
def exAt (a b : C.Cfg) (τ : Fin C.T0) : List C.Pos :=
  (List.ofFn fun j : Fin C.K => ((j, τ) : C.Pos)).filter (fun x => a x = 1 ∨ b x = 1)

/-- The step factor of `R̃`. -/
noncomputable def Ut (a b : C.Cfg) (τ : Fin C.T0) : Op (Sys n d) :=
  ((exAt C a b τ).reverse.map fun y => Rx C a b y * Ez C (-1)).prod * Ez C 1

lemma exAt_time (a b : C.Cfg) (τ : Fin C.T0) : ∀ y ∈ exAt C a b τ, y.2 = τ := by
  intro y hy
  unfold exAt at hy
  rw [List.mem_filter, List.mem_ofFn] at hy
  obtain ⟨⟨j, rfl⟩, _⟩ := hy
  rfl

lemma rtAux_steps (a b : C.Cfg) :
    ∀ k τ₀ prev : ℕ, C.T0 - τ₀ = k → τ₀ ≤ C.T0 → prev ≤ τ₀ →
      C.rtAux a b prev (((List.finRange C.T0).drop τ₀).flatMap (exAt C a b)) =
        ((((List.finRange C.T0).drop τ₀).reverse.map (Ut C a b)).prod) * Ez C (τ₀ - prev) := by
  intro k
  induction k with
  | zero =>
    intro τ₀ prev hk hτ hp
    have hτ' : τ₀ = C.T0 := by omega
    subst hτ'
    rw [List.drop_eq_nil_of_le (by simp), List.flatMap_nil, rtAux_nil, List.reverse_nil,
      List.map_nil, List.prod_nil, Matrix.one_mul]
  | succ k ih =>
    intro τ₀ prev hk hτ hp
    have hlt : τ₀ < C.T0 := by omega
    have hd : (List.finRange C.T0).drop τ₀ = ⟨τ₀, hlt⟩ :: (List.finRange C.T0).drop (τ₀ + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp
    rw [hd, List.flatMap_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    by_cases hex : exAt C a b ⟨τ₀, hlt⟩ = []
    · rw [hex, List.nil_append, ih (τ₀ + 1) prev (by omega) (by omega) (by omega)]
      rw [Ut, hex]
      simp only [List.reverse_nil, List.map_nil, List.prod_nil, Matrix.one_mul]
      rw [Matrix.mul_assoc]
      congr 1
      rw [← Ez_add]
      congr 1
      push_cast; ring
    · rw [rtAux_block C a b τ₀ _ _ hex (fun y hy => by rw [exAt_time C a b _ y hy]) prev,
        ih (τ₀ + 1) (τ₀ + 1) (by omega) (by omega) le_rfl]
      have e : ((τ₀ + 1 : ℕ) : ℤ) - ((τ₀ + 1 : ℕ) : ℤ) = 0 := by ring
      rw [e, Ez_zero, Matrix.mul_one, Ut]
      simp only [Matrix.mul_assoc]

/-- The sort key of a position. -/
def key (x : C.Pos) : ℕ := x.2.val * C.K + x.1.val

lemma key_inj (x y : C.Pos) (h : key C x = key C y) : x = y := by
  unfold key at h
  have hx := x.1.isLt
  have hy := y.1.isLt
  have hK : 0 < C.K := by omega
  have h2 : x.2.val = y.2.val := by
    have e1 : (x.2.val * C.K + x.1.val) / C.K = x.2.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hx, zero_add]
    have e2 : (y.2.val * C.K + y.1.val) / C.K = y.2.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hy, zero_add]
    rw [← e1, ← e2, h]
  have h1 : x.1.val = y.1.val := by
    rw [h2] at h; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

lemma mem_flat (a b : C.Cfg) (x : C.Pos) :
    x ∈ (List.finRange C.T0).flatMap (exAt C a b) ↔ (a x = 1 ∨ b x = 1) := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨τ, _, hx⟩
    unfold exAt at hx
    exact (List.mem_filter.mp hx).2 |> of_decide_eq_true
  · intro h
    refine ⟨x.2, List.mem_finRange _, ?_⟩
    unfold exAt
    rw [List.mem_filter, List.mem_ofFn]
    exact ⟨⟨x.1, rfl⟩, decide_eq_true h⟩

lemma nodup_exAt (a b : C.Cfg) (τ : Fin C.T0) : (exAt C a b τ).Nodup := by
  unfold exAt
  apply List.Nodup.filter
  rw [List.nodup_ofFn]
  intro j j' h
  exact (Prod.mk.inj h).1

lemma nodup_flat (a b : C.Cfg) : ((List.finRange C.T0).flatMap (exAt C a b)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun τ _ => nodup_exAt C a b τ, ?_⟩
  apply (List.nodup_finRange C.T0).imp
  intro τ τ' hne x hx hx'
  apply hne
  rw [← exAt_time C a b τ x hx, ← exAt_time C a b τ' x hx']

lemma pairwise_flat (a b : C.Cfg) :
    ((List.finRange C.T0).flatMap (exAt C a b)).Pairwise
      (fun x y => decide (key C x ≤ key C y) = true) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro τ _
    unfold exAt
    apply List.Pairwise.filter
    rw [List.pairwise_ofFn]
    intro j j' hjj'
    rw [decide_eq_true_eq]
    have : j.val < j'.val := hjj'
    show τ.val * C.K + j.val ≤ τ.val * C.K + j'.val
    omega
  · apply (List.pairwise_lt_finRange C.T0).imp
    intro τ τ' hlt x hx y hy
    have hxt := exAt_time C a b τ x hx
    have hyt := exAt_time C a b τ' y hy
    rw [decide_eq_true_eq]
    unfold key
    rw [hxt, hyt]
    have h1 : τ.val + 1 ≤ τ'.val := hlt
    have hx1 := x.1.isLt
    calc τ.val * C.K + x.1.val ≤ τ.val * C.K + C.K := by omega
      _ = (τ.val + 1) * C.K := by ring
      _ ≤ τ'.val * C.K := Nat.mul_le_mul_right _ h1
      _ ≤ τ'.val * C.K + y.1.val := Nat.le_add_right _ _

lemma excList_eq (a b : C.Cfg) : C.excList a b = (List.finRange C.T0).flatMap (exAt C a b) := by
  unfold CollSetting.excList
  apply List.Perm.eq_of_pairwise (le := fun x y => decide (key C x ≤ key C y) = true)
  · intro x y _ _ h1 h2
    exact key_inj C x y (le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))
  · exact List.pairwise_mergeSort (fun x y z h1 h2 => by
      simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
      (fun x y => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
  · exact pairwise_flat C a b
  · refine (List.mergeSort_perm _ _).trans ?_
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (nodup_flat C a b)]
    intro x
    rw [Finset.mem_toList, Finset.mem_filter, mem_flat]
    simp

lemma Rtilde_eq (a b : C.Cfg) :
    C.Rtilde a b = (((List.finRange C.T0).reverse.map (Ut C a b)).prod) := by
  unfold CollSetting.Rtilde
  rw [excList_eq]
  have := rtAux_steps C a b C.T0 0 0 (by simp) (by simp) le_rfl
  simp only [List.drop_zero] at this
  rw [this]
  norm_num [Ez_zero]

end Rt

/-! ### Step comparisons -/

lemma list_prod_norm_le' {ι : Type} (l : List ι) (G : ι → Matrix S S ℂ) (c : ι → ℝ)
    (hc : ∀ i ∈ l, 0 ≤ c i) (hG : ∀ i ∈ l, ‖G i‖ ≤ c i) : ‖(l.map G).prod‖ ≤ (l.map c).prod := by
  induction l with
  | nil => simpa using norm_one_le (S := S)
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    refine (norm_mul_le _ _).trans ?_
    have hl : 0 ≤ (l.map c).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz; exact hc i (List.mem_cons_of_mem y hi))
    exact mul_le_mul (hG y (by simp)) (ih (fun i hi => hc i (List.mem_cons_of_mem y hi))
      (fun i hi => hG i (List.mem_cons_of_mem y hi))) (norm_nonneg _) (hc y (by simp))

lemma list_prod_sub_le' {ι : Type} (l : List ι) (F G : ι → Matrix S S ℂ) (c : ι → ℝ)
    (hc : ∀ i ∈ l, 1 ≤ c i) (hF : ∀ i ∈ l, ‖F i‖ ≤ c i) (hG : ∀ i ∈ l, ‖G i‖ ≤ c i) :
    ‖(l.map F).prod - (l.map G).prod‖ ≤ (l.map c).prod * (l.map fun i => ‖F i - G i‖).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih (fun i hi => hc i (List.mem_cons_of_mem x hi))
      (fun i hi => hF i (List.mem_cons_of_mem x hi)) (fun i hi => hG i (List.mem_cons_of_mem x hi))
    have hGl : ‖(l.map G).prod‖ ≤ (l.map c).prod :=
      list_prod_norm_le' l G c (fun i hi => by linarith [hc i (List.mem_cons_of_mem x hi)])
        (fun i hi => hG i (List.mem_cons_of_mem x hi))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have e : F x * (l.map F).prod - G x * (l.map G).prod =
        F x * ((l.map F).prod - (l.map G).prod) + (F x - G x) * (l.map G).prod := by
      noncomm_ring
    rw [e]
    have hsum_nn : 0 ≤ (l.map fun i => ‖F i - G i‖).sum :=
      List.sum_nonneg (fun z hz => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact norm_nonneg _)
    have hcl : 0 ≤ (l.map c).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      linarith [hc i (List.mem_cons_of_mem x hi)])
    have hcx := hc x (by simp)
    have h2 : 0 ≤ ‖F x - G x‖ := norm_nonneg _
    calc ‖F x * ((l.map F).prod - (l.map G).prod) + (F x - G x) * (l.map G).prod‖
        ≤ ‖F x‖ * ‖(l.map F).prod - (l.map G).prod‖ + ‖F x - G x‖ * ‖(l.map G).prod‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ c x * ((l.map c).prod * (l.map fun i => ‖F i - G i‖).sum) +
          ‖F x - G x‖ * (l.map c).prod := by
          gcongr
          · exact hF x (by simp)
      _ ≤ c x * ((l.map c).prod * (l.map fun i => ‖F i - G i‖).sum) +
          ‖F x - G x‖ * (c x * (l.map c).prod) := by
          gcongr
          calc (l.map c).prod = 1 * (l.map c).prod := (one_mul _).symm
            _ ≤ c x * (l.map c).prod := mul_le_mul_of_nonneg_right hcx hcl
      _ = c x * (l.map c).prod * (‖F x - G x‖ + (l.map fun i => ‖F i - G i‖).sum) := by ring

section Steps

variable {n d : ℕ} (C : CollSetting n d)

lemma norm_Rblk_le (L : Op (Sys n d)) (hL : ‖L‖ ≤ 1) (δ : ℝ) (α β : Fin 2) :
    ‖Rblk δ L α β‖ ≤ 1 := by
  have hsinc : ∀ (A : Op (Sys n d)) (hA : A.IsHermitian),
      ‖cfc (fun x : ℝ => Real.sinc (Real.sqrt δ * Real.sqrt x)) A‖ ≤ 1 := fun A hA =>
    norm_cfc_le A hA _ 1 zero_le_one (fun k => Real.abs_sinc_le_one _)
  have hcos : ∀ (A : Op (Sys n d)) (hA : A.IsHermitian),
      ‖cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) A‖ ≤ 1 := fun A hA =>
    norm_cfc_le A hA _ 1 zero_le_one (fun k => Real.abs_cos_le_one _)
  have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
  unfold Rblk
  fin_cases α <;> fin_cases β <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    one_ne_zero, ↓reduceIte]
  · exact hcos _ (Matrix.isHermitian_conjTranspose_mul_self L)
  · rw [norm_smul, hI, one_mul]
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    have := hsinc _ (Matrix.isHermitian_mul_conjTranspose_self L)
    nlinarith [norm_nonneg L]
  · rw [norm_smul, hI, one_mul]
    refine (norm_mul_le _ _).trans ?_
    have := hsinc _ (Matrix.isHermitian_conjTranspose_mul_self L)
    nlinarith [norm_nonneg L]
  · exact hcos _ (Matrix.isHermitian_mul_conjTranspose_self L)

lemma Qop_eq : C.Qop = Qm C.h C.L := rfl

lemma Ez_one_eq : Ez C 1 = NormedSpace.exp ((C.δ : ℂ) • Qm C.h C.L) := by
  unfold Ez; congr 2; simp [Qop_eq]

lemma Ez_neg_one_eq : Ez C (-1) = NormedSpace.exp ((-(C.δ : ℂ)) • Qm C.h C.L) := by
  unfold Ez; congr 2; push_cast; simp [Qop_eq]

lemma norm_Ez_one (hC : C.Admissible) : ‖Ez C 1‖ ≤ 1 := by
  rw [Ez_one_eq]
  exact contraction C.K C.h C.L (fun j => hC.2.2.2.1 j) hC.2.2.1 (fun j => hC.2.2.2.2 j) C.δ hC.1.le

lemma norm_dQ (hC : C.Admissible) : ‖(C.δ : ℂ) • Qm C.h C.L‖ ≤ 3 / 2 * C.K * C.δ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC.1.le]
  have := norm_Qm_le C.h C.L (fun j => hC.2.2.2.1 j) (fun j => hC.2.2.2.2 j)
  nlinarith [hC.1.le]

lemma norm_Ez_neg_one (hC : C.Admissible) : ‖Ez C (-1)‖ ≤ Real.exp (3 / 2 * C.K * C.δ) := by
  rw [Ez_neg_one_eq]
  refine (norm_exp_le' _).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_smul, norm_neg]
  exact norm_dQ C hC

lemma norm_Ez_one_sub (hC : C.Admissible) :
    ‖Ez C 1 - 1‖ ≤ 3 / 2 * C.K * C.δ * Real.exp (3 / 2 * C.K * C.δ) := by
  rw [Ez_one_eq]
  refine (norm_exp_sub_one _).trans ?_
  have h := norm_dQ C hC
  have h0 : 0 ≤ 3 / 2 * (C.K : ℝ) * C.δ := by have := hC.1.le; positivity
  exact mul_le_mul h (Real.exp_le_exp.mpr h) (Real.exp_pos _).le h0

lemma norm_Ez_neg_one_sub (hC : C.Admissible) :
    ‖Ez C (-1) - 1‖ ≤ 3 / 2 * C.K * C.δ * Real.exp (3 / 2 * C.K * C.δ) := by
  rw [Ez_neg_one_eq]
  refine (norm_exp_sub_one _).trans ?_
  have h : ‖(-(C.δ : ℂ)) • Qm C.h C.L‖ ≤ 3 / 2 * C.K * C.δ := by
    rw [neg_smul, norm_neg]; exact norm_dQ C hC
  have h0 : 0 ≤ 3 / 2 * (C.K : ℝ) * C.δ := by have := hC.1.le; positivity
  exact mul_le_mul h (Real.exp_le_exp.mpr h) (Real.exp_pos _).le h0

/-- The exact step factor of `R`. -/
noncomputable def Uex (a b : C.Cfg) (τ : Fin C.T0) : Op (Sys n d) :=
  ((List.ofFn fun j : Fin C.K => NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) *
    Rblk C.δ (C.L j) (a (j, τ)) (b (j, τ))).reverse).prod

lemma Rab_eq (a b : C.Cfg) : C.Rab a b = (((List.finRange C.T0).reverse.map (Uex C a b)).prod) := by
  unfold CollSetting.Rab Uex
  simp only [List.ofFn_eq_map, List.map_reverse]

lemma norm_fac_le (hC : C.Admissible) (j : Fin C.K) (α β : Fin 2) :
    ‖NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) * Rblk C.δ (C.L j) α β‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  have h1 := exp_skew_norm_le (C.h j) (hC.2.2.1 j) C.δ
  have h2 := norm_Rblk_le (C.L j) (hC.2.2.2.2 j) C.δ α β
  nlinarith [norm_nonneg (NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j))]

lemma norm_Uex_le (hC : C.Admissible) (a b : C.Cfg) (τ : Fin C.T0) : ‖Uex C a b τ‖ ≤ 1 := by
  unfold Uex
  rw [List.ofFn_eq_map, ← List.map_reverse]
  refine (list_prod_norm_le _ _ 1 zero_le_one ?_).trans (by simp)
  intro j _
  exact norm_fac_le C hC j _ _

lemma norm_Ut_le (hC : C.Admissible) (a b : C.Cfg) (τ : Fin C.T0) :
    ‖Ut C a b τ‖ ≤ Real.exp (3 / 2 * C.K * C.δ) ^ (exAt C a b τ).length := by
  unfold Ut
  refine (norm_mul_le _ _).trans ?_
  have h1 : ‖((exAt C a b τ).reverse.map fun y => Rx C a b y * Ez C (-1)).prod‖ ≤
      Real.exp (3 / 2 * C.K * C.δ) ^ (exAt C a b τ).length := by
    have := list_prod_norm_le (exAt C a b τ).reverse (fun y => Rx C a b y * Ez C (-1))
      (Real.exp (3 / 2 * C.K * C.δ)) (Real.exp_pos _).le (fun y _ => by
        refine (norm_mul_le _ _).trans ?_
        have := norm_Rblk_le (C.L y.1) (hC.2.2.2.2 y.1) C.δ (a y) (b y)
        have h2 := norm_Ez_neg_one C hC
        unfold Rx
        nlinarith [norm_nonneg (Ez C (-1)), norm_nonneg (Rblk C.δ (C.L y.1) (a y) (b y))])
    rwa [List.length_reverse] at this
  have h2 := norm_Ez_one C hC
  calc _ ≤ Real.exp (3 / 2 * C.K * C.δ) ^ (exAt C a b τ).length * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

lemma list_filter_map_prod {α : Type} (l : List α) (q : α → Prop) [DecidablePred q]
    (f : α → Op (Sys n d)) :
    ((l.filter q).map f).prod = (l.map fun x => if q x then f x else 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : q x
    · rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.prod_cons, ih,
        List.map_cons, List.prod_cons, if_pos hx]
    · rw [List.filter_cons_of_neg (by simpa using hx), ih, List.map_cons, List.prod_cons,
        if_neg hx, Matrix.one_mul]

lemma excited_or_zero (a b : C.Cfg) (x : C.Pos) (h : ¬ (a x = 1 ∨ b x = 1)) :
    a x = 0 ∧ b x = 0 := by
  push_neg at h
  constructor
  · rcases Fin.exists_fin_two.mp ⟨a x, rfl⟩ with h0 | h1
    · exact h0
    · exact absurd h1 h.1
  · rcases Fin.exists_fin_two.mp ⟨b x, rfl⟩ with h0 | h1
    · exact h0
    · exact absurd h1 h.2

lemma Rblk_zero (L : Op (Sys n d)) (δ : ℝ) :
    Rblk δ L 0 0 = cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) (Lᴴ * L) := by
  simp [Rblk]

lemma step_quiet (hC : C.Admissible) (a b : C.Cfg) (τ : Fin C.T0) (hq : exAt C a b τ = []) :
    ‖Ut C a b τ - Uex C a b τ‖ ≤ 3 * C.K ^ 2 * C.δ ^ 2 * Real.exp (3 * C.K * C.δ) := by
  have hzero : ∀ j : Fin C.K, a (j, τ) = 0 ∧ b (j, τ) = 0 := by
    intro j
    apply excited_or_zero
    intro hx
    have : ((j, τ) : C.Pos) ∈ exAt C a b τ := by
      unfold exAt
      rw [List.mem_filter, List.mem_ofFn]
      exact ⟨⟨j, rfl⟩, decide_eq_true hx⟩
    rw [hq] at this
    exact absurd this (List.not_mem_nil)
  have hU : Ut C a b τ = NormedSpace.exp ((C.δ : ℂ) • Qm C.h C.L) := by
    rw [Ut, hq, List.reverse_nil, List.map_nil, List.prod_nil, Matrix.one_mul, Ez_one_eq]
  have hE : Uex C a b τ = ((List.ofFn fun j => NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) *
      cfc (fun x : ℝ => Real.cos (Real.sqrt C.δ * Real.sqrt x)) ((C.L j)ᴴ * C.L j)).reverse).prod := by
    unfold Uex
    congr 3
    funext j
    rw [(hzero j).1, (hzero j).2, Rblk_zero]
  rw [hU, hE, norm_sub_rev]
  exact step_bound C.K C.h C.L (fun j => hC.2.2.2.1 j) (fun j => hC.2.2.2.2 j) C.δ hC.1.le

lemma norm_cos_cfc_sub_one (L : Op (Sys n d)) (hL : ‖L‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖cfc (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) (Lᴴ * L) - 1‖ ≤ δ / 2 := by
  have hAh : (Lᴴ * L).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self L
  have hApsd : (Lᴴ * L).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self L
  have hAn : ‖Lᴴ * L‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]; nlinarith [norm_nonneg L]
  have h := norm_cfc_sub_affine_le (Lᴴ * L) hAh
    (fun x : ℝ => Real.cos (Real.sqrt δ * Real.sqrt x)) 1 0 (δ / 2) (by positivity) (by
      intro k
      have h0 := hApsd.eigenvalues_nonneg k
      have h1 : hAh.eigenvalues k ≤ 1 := (le_abs_self _).trans ((eigen_le_norm _ hAh k).trans hAn)
      have hc1 := Real.cos_le_one (Real.sqrt δ * Real.sqrt (hAh.eigenvalues k))
      have hc2 : 1 - (Real.sqrt δ * Real.sqrt (hAh.eigenvalues k)) ^ 2 / 2 ≤
          Real.cos (Real.sqrt δ * Real.sqrt (hAh.eigenvalues k)) := Real.one_sub_sq_div_two_le_cos
      have hsq : (Real.sqrt δ * Real.sqrt (hAh.eigenvalues k)) ^ 2 = δ * hAh.eigenvalues k := by
        rw [mul_pow, Real.sq_sqrt hδ, Real.sq_sqrt h0]
      rw [hsq] at hc2
      rw [zero_mul, sub_zero, abs_le]
      constructor <;> nlinarith)
  simpa using h

lemma step_loud (hC : C.Admissible) (a b : C.Cfg) (τ : Fin C.T0) :
    ‖Ut C a b τ - Uex C a b τ‖ ≤
      ((exAt C a b τ).length + 1) * (3 / 2 * C.K * C.δ) *
        Real.exp (3 / 2 * C.K * C.δ * ((exAt C a b τ).length + 1)) +
      C.K * (3 / 2 * C.δ * Real.exp C.δ) := by
  set m := (exAt C a b τ).length with hm
  set e1 := Real.exp (3 / 2 * C.K * C.δ) with he1
  have hδ := hC.1.le
  have he1pos : 0 < e1 := Real.exp_pos _
  have he1one : 1 ≤ e1 := Real.one_le_exp (by positivity)
  set V := (((exAt C a b τ).reverse.map (Rx C a b)).prod) with hV
  -- `V` as a product over all `j`
  have hV' : V = ((List.ofFn fun j : Fin C.K =>
      if (a (j, τ) = 1 ∨ b (j, τ) = 1) then Rx C a b (j, τ) else 1).reverse).prod := by
    rw [hV, exAt, ← List.filter_reverse, list_filter_map_prod, List.map_reverse]
    congr 2
    rw [List.map_ofFn]
    rfl
  -- (i) the exact step versus `V`
  have hi : ‖Uex C a b τ - V‖ ≤ C.K * (3 / 2 * C.δ * Real.exp C.δ) := by
    rw [hV', Uex, List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_reverse, ← List.map_reverse]
    have := list_prod_sub_le (List.finRange C.K).reverse
      (fun j => NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) *
        Rblk C.δ (C.L j) (a (j, τ)) (b (j, τ)))
      (fun j => if (a (j, τ) = 1 ∨ b (j, τ) = 1) then Rx C a b (j, τ) else 1) 1 le_rfl
      (fun j _ => norm_fac_le C hC j _ _)
      (fun j _ => by
        split_ifs
        · exact norm_Rblk_le _ (hC.2.2.2.2 j) _ _ _
        · exact norm_one_le)
    rw [one_pow, one_mul] at this
    refine this.trans ?_
    calc ((List.finRange C.K).reverse.map fun j =>
          ‖NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) *
            Rblk C.δ (C.L j) (a (j, τ)) (b (j, τ)) -
          (if (a (j, τ) = 1 ∨ b (j, τ) = 1) then Rx C a b (j, τ) else 1)‖).sum
        ≤ ((List.finRange C.K).reverse.map fun _ => 3 / 2 * C.δ * Real.exp C.δ).sum := by
          apply List.sum_le_sum
          intro j _
          have hX : ‖(-Complex.I * (C.δ : ℂ)) • C.h j‖ ≤ C.δ := by
            rw [norm_smul, norm_negI_mul C.δ hδ]
            have hh1 : ‖C.h j‖ ≤ 1 := hC.2.2.2.1 j
            nlinarith [mul_le_mul_of_nonneg_left hh1 hδ]
          have hE1 : ‖NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) - 1‖ ≤
              C.δ * Real.exp C.δ := by
            refine (norm_exp_sub_one _).trans ?_
            exact mul_le_mul hX (Real.exp_le_exp.mpr hX) (Real.exp_pos _).le hδ
          have hexp1 : 1 ≤ Real.exp C.δ := Real.one_le_exp hδ
          split_ifs with hx
          · have e : NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) *
                Rblk C.δ (C.L j) (a (j, τ)) (b (j, τ)) - Rx C a b (j, τ) =
                (NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) - 1) * Rx C a b (j, τ) := by
              rw [Rx, Matrix.sub_mul, Matrix.one_mul]
            rw [e]
            refine (norm_mul_le _ _).trans ?_
            have := norm_Rblk_le (C.L (j, τ).1) (hC.2.2.2.2 j) C.δ (a (j, τ)) (b (j, τ))
            unfold Rx
            nlinarith [norm_nonneg (NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) - 1),
              Real.exp_pos C.δ]
          · obtain ⟨ha0, hb0⟩ := excited_or_zero C a b (j, τ) hx
            rw [ha0, hb0, Rblk_zero]
            set Cc := cfc (fun x : ℝ => Real.cos (Real.sqrt C.δ * Real.sqrt x)) ((C.L j)ᴴ * C.L j)
            have e : NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) * Cc - 1 =
                (NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) - 1) * Cc + (Cc - 1) := by
              noncomm_ring
            rw [e]
            have hCn : ‖Cc‖ ≤ 1 := norm_cos_cfc_le (C.L j) C.δ
            have hC1 := norm_cos_cfc_sub_one (C.L j) (hC.2.2.2.2 j) C.δ hδ
            calc ‖(NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) - 1) * Cc + (Cc - 1)‖
                ≤ ‖NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h j) - 1‖ * ‖Cc‖ + ‖Cc - 1‖ :=
                  (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
              _ ≤ C.δ * Real.exp C.δ * 1 + C.δ / 2 := by gcongr
              _ ≤ 3 / 2 * C.δ * Real.exp C.δ := by nlinarith
      _ = C.K * (3 / 2 * C.δ * Real.exp C.δ) := by
          rw [List.map_const', List.sum_replicate, List.length_reverse, List.length_finRange,
            nsmul_eq_mul]
  -- (iii) `Ut` versus `V`
  have hiii : ‖Ut C a b τ - V‖ ≤ (m + 1) * (3 / 2 * C.K * C.δ) * Real.exp (3 / 2 * C.K * C.δ * (m + 1)) := by
    set A := ((exAt C a b τ).reverse.map fun y => Rx C a b y * Ez C (-1)).prod with hA
    have hUt : Ut C a b τ = A * Ez C 1 := rfl
    have e : Ut C a b τ - V = A * (Ez C 1 - 1) + (A - V) := by rw [hUt]; noncomm_ring
    have hAn : ‖A‖ ≤ e1 ^ m := by
      have := list_prod_norm_le (exAt C a b τ).reverse (fun y => Rx C a b y * Ez C (-1)) e1
        he1pos.le (fun y _ => by
          refine (norm_mul_le _ _).trans ?_
          have := norm_Rblk_le (C.L y.1) (hC.2.2.2.2 y.1) C.δ (a y) (b y)
          have h2 := norm_Ez_neg_one C hC
          unfold Rx
          nlinarith [norm_nonneg (Ez C (-1)), norm_nonneg (Rblk C.δ (C.L y.1) (a y) (b y))])
      rwa [List.length_reverse] at this
    have hAV : ‖A - V‖ ≤ e1 ^ m * (m * (3 / 2 * C.K * C.δ * e1)) := by
      have := list_prod_sub_le (exAt C a b τ).reverse (fun y => Rx C a b y * Ez C (-1))
        (Rx C a b) e1 he1one
        (fun y _ => by
          refine (norm_mul_le _ _).trans ?_
          have := norm_Rblk_le (C.L y.1) (hC.2.2.2.2 y.1) C.δ (a y) (b y)
          have h2 := norm_Ez_neg_one C hC
          unfold Rx
          nlinarith [norm_nonneg (Ez C (-1)), norm_nonneg (Rblk C.δ (C.L y.1) (a y) (b y))])
        (fun y _ => (norm_Rblk_le (C.L y.1) (hC.2.2.2.2 y.1) C.δ (a y) (b y)).trans he1one)
      rw [List.length_reverse] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ((exAt C a b τ).reverse.map fun y => ‖Rx C a b y * Ez C (-1) - Rx C a b y‖).sum
          ≤ ((exAt C a b τ).reverse.map fun _ => 3 / 2 * C.K * C.δ * e1).sum := by
            apply List.sum_le_sum
            intro y _
            have e : Rx C a b y * Ez C (-1) - Rx C a b y = Rx C a b y * (Ez C (-1) - 1) := by
              noncomm_ring
            rw [e]
            refine (norm_mul_le _ _).trans ?_
            have h1 := norm_Rblk_le (C.L y.1) (hC.2.2.2.2 y.1) C.δ (a y) (b y)
            have h2 := norm_Ez_neg_one_sub C hC
            unfold Rx
            nlinarith [norm_nonneg (Ez C (-1) - 1), norm_nonneg (Rblk C.δ (C.L y.1) (a y) (b y))]
        _ = m * (3 / 2 * C.K * C.δ * e1) := by
            rw [List.map_const', List.sum_replicate, List.length_reverse, nsmul_eq_mul]
    rw [e]
    have hE1 := norm_Ez_one_sub C hC
    have hpow : e1 ^ m * e1 = Real.exp (3 / 2 * C.K * C.δ * (m + 1)) := by
      rw [he1, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    calc ‖A * (Ez C 1 - 1) + (A - V)‖ ≤ ‖A‖ * ‖Ez C 1 - 1‖ + ‖A - V‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ e1 ^ m * (3 / 2 * C.K * C.δ * e1) + e1 ^ m * (m * (3 / 2 * C.K * C.δ * e1)) := by
          gcongr
      _ = (m + 1) * (3 / 2 * C.K * C.δ) * (e1 ^ m * e1) := by ring
      _ = _ := by rw [hpow]
  calc ‖Ut C a b τ - Uex C a b τ‖ = ‖(Ut C a b τ - V) + (V - Uex C a b τ)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖Ut C a b τ - V‖ + ‖Uex C a b τ - V‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_sub_rev V]
    _ ≤ _ := add_le_add hiii hi

/-- The number of excitations. -/
def qex (a b : C.Cfg) : ℕ := ((List.finRange C.T0).map fun τ => (exAt C a b τ).length).sum

lemma prod_map_pow {ι : Type} (l : List ι) (x : ℝ) (m : ι → ℕ) :
    (l.map fun i => x ^ m i).prod = x ^ (l.map m).sum := by
  induction l with
  | nil => simp
  | cons y l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add]

lemma block_bound (hC : C.Admissible) (a b : C.Cfg) :
    ‖C.Rtilde a b - C.Rab a b‖ ≤ Real.exp (3 / 2 * C.K * C.δ) ^ qex C a b *
      (C.T0 * (3 * C.K ^ 2 * C.δ ^ 2 * Real.exp (3 * C.K * C.δ)) +
        qex C a b * (9 / 2 * C.K * C.δ *
          Real.exp (3 / 2 * C.K * C.δ * (qex C a b + 1) + C.δ))) := by
  set e1 := Real.exp (3 / 2 * C.K * C.δ) with he1
  set q := qex C a b with hq
  have hδ := hC.1.le
  have he1one : 1 ≤ e1 := Real.one_le_exp (by positivity)
  rw [Rtilde_eq, Rab_eq]
  set L := (List.finRange C.T0).reverse with hL
  have hmain := list_prod_sub_le' L (Ut C a b) (Uex C a b) (fun τ => e1 ^ (exAt C a b τ).length)
    (fun τ _ => one_le_pow₀ he1one) (fun τ _ => norm_Ut_le C hC a b τ)
    (fun τ _ => (norm_Uex_le C hC a b τ).trans (one_le_pow₀ he1one))
  refine hmain.trans ?_
  have hprod : (L.map fun τ => e1 ^ (exAt C a b τ).length).prod = e1 ^ q := by
    rw [prod_map_pow, hL, List.map_reverse, List.sum_reverse]
    rfl
  rw [hprod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set A := 3 * C.K ^ 2 * C.δ ^ 2 * Real.exp (3 * C.K * C.δ) with hA
  set B := 9 / 2 * C.K * C.δ * Real.exp (3 / 2 * C.K * C.δ * (q + 1) + C.δ) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hm_le : ∀ τ : Fin C.T0, (exAt C a b τ).length ≤ q := by
    intro τ
    rw [hq, qex]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨τ, List.mem_finRange τ, rfl⟩)
  have hstep : ∀ τ : Fin C.T0, ‖Ut C a b τ - Uex C a b τ‖ ≤ A + (exAt C a b τ).length * B := by
    intro τ
    by_cases hq0 : exAt C a b τ = []
    · have := step_quiet C hC a b τ hq0
      rw [hq0, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
      exact this
    · have hm1 : 1 ≤ (exAt C a b τ).length := List.length_pos_iff.mpr hq0
      have hl := step_loud C hC a b τ
      set m := (exAt C a b τ).length with hm
      have hmq : (m : ℝ) ≤ q := by exact_mod_cast hm_le τ
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hK0 : (0 : ℝ) ≤ C.K := Nat.cast_nonneg _
      have hX1 : Real.exp (3 / 2 * C.K * C.δ * (m + 1)) ≤
          Real.exp (3 / 2 * C.K * C.δ * (q + 1) + C.δ) := by
        apply Real.exp_le_exp.mpr
        have : 3 / 2 * C.K * C.δ * (m + 1) ≤ 3 / 2 * C.K * C.δ * (q + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hX2 : Real.exp C.δ ≤ Real.exp (3 / 2 * C.K * C.δ * (q + 1) + C.δ) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ 3 / 2 * C.K * C.δ * (q + 1) := by positivity
        linarith
      refine hl.trans ?_
      set X := Real.exp (3 / 2 * C.K * C.δ * (q + 1) + C.δ) with hXdef
      have hXpos : 0 < X := Real.exp_pos _
      calc ((m : ℝ) + 1) * (3 / 2 * C.K * C.δ) * Real.exp (3 / 2 * C.K * C.δ * (m + 1)) +
            C.K * (3 / 2 * C.δ * Real.exp C.δ)
          ≤ ((m : ℝ) + 1) * (3 / 2 * C.K * C.δ) * X + C.K * (3 / 2 * C.δ * X) := by
            gcongr
        _ ≤ A + m * B := by
            rw [hB]
            have : ((m : ℝ) + 1) * (3 / 2 * C.K * C.δ) * X + C.K * (3 / 2 * C.δ * X) ≤
                m * (9 / 2 * C.K * C.δ * X) := by
              have hKd : 0 ≤ (C.K : ℝ) * C.δ * X := by positivity
              nlinarith
            linarith
  calc (L.map fun τ => ‖Ut C a b τ - Uex C a b τ‖).sum
      ≤ (L.map fun τ => A + (exAt C a b τ).length * B).sum := List.sum_le_sum (fun τ _ => hstep τ)
    _ = C.T0 * A + q * B := by
        rw [List.sum_map_add, List.map_const', List.sum_replicate, hL, List.length_reverse,
          List.length_finRange, nsmul_eq_mul, List.sum_map_mul_right]
        congr 2
        rw [List.map_reverse, List.sum_reverse, hq, qex, Nat.cast_list_sum, List.map_map]
        rfl

lemma qex_le (a b : C.Cfg) (nc : ℕ) (ha : C.InB nc a) (hb : C.InB nc b) :
    qex C a b ≤ 2 * nc * C.p := by
  have h1 : qex C a b = (Finset.univ.filter fun x : C.Pos => a x = 1 ∨ b x = 1).card := by
    rw [qex, ← List.length_flatMap]
    have hnd := nodup_flat C a b
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    rw [List.mem_toFinset, mem_flat, Finset.mem_filter]
    simp
  have hcount : ∀ c : C.Cfg, C.InB nc c →
      (Finset.univ.filter fun x : C.Pos => c x = 1).card ≤ C.p * nc := by
    intro c hc
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : C.Pos => C.grp x.1)
      (t := Finset.univ) (fun x _ => Finset.mem_univ _)]
    calc ∑ i ∈ (Finset.univ : Finset (Fin C.p)),
          ((Finset.univ.filter fun x : C.Pos => c x = 1).filter fun x => C.grp x.1 = i).card
        ≤ ∑ _i ∈ (Finset.univ : Finset (Fin C.p)), nc := by
          apply Finset.sum_le_sum
          intro i _
          have := hc i
          unfold CollSetting.groupCount at this
          rw [Finset.filter_filter]
          convert this using 3
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_comm
      _ = C.p * nc := by simp
  rw [h1]
  calc (Finset.univ.filter fun x : C.Pos => a x = 1 ∨ b x = 1).card
      ≤ (Finset.univ.filter fun x : C.Pos => a x = 1).card +
        (Finset.univ.filter fun x : C.Pos => b x = 1).card := by
        rw [Finset.filter_or]; exact Finset.card_union_le _ _
    _ ≤ C.p * nc + C.p * nc := add_le_add (hcount a ha) (hcount b hb)
    _ = 2 * nc * C.p := by ring

end Steps

lemma blockdiag_opNorm {κ : Type} [Fintype κ] [DecidableEq κ] (B : κ → Matrix S S ℂ) (β : ℝ)
    (hβ : 0 ≤ β) (hB : ∀ k, ‖B k‖ ≤ β) :
    opNorm (Matrix.of fun (x y : κ × S) => if x.1 = y.1 then B x.1 x.2 y.2 else 0 :
      Matrix (κ × S) (κ × S) ℂ) ≤ β := by
  unfold opNorm
  apply ContinuousLinearMap.opNorm_le_bound _ hβ
  intro v
  obtain ⟨x, rfl⟩ : ∃ x : κ × S → ℂ, v = WithLp.toLp 2 x := ⟨WithLp.ofLp v, rfl⟩
  rw [Matrix.toEuclideanCLM_toLp]
  set M : Matrix (κ × S) (κ × S) ℂ := Matrix.of fun (x y : κ × S) =>
    if x.1 = y.1 then B x.1 x.2 y.2 else 0 with hM
  have hMv : ∀ k s, (M *ᵥ x) (k, s) = (B k *ᵥ fun s' => x (k, s')) s := by
    intro k s
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
      zero_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      apply Finset.sum_eq_zero
      intro s' _
      rw [if_neg (Ne.symm hk')]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsq : ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ (κ × S))‖ ^ 2 ≤
      (β * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (κ × S))‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hk : ‖(WithLp.toLp 2 (B k *ᵥ fun s' => x (k, s')) : EuclideanSpace ℂ S)‖ ≤
        β * ‖(WithLp.toLp 2 (fun s' => x (k, s')) : EuclideanSpace ℂ S)‖ := by
      have h := (Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) (B k)).le_opNorm
        (WithLp.toLp 2 (fun s' => x (k, s')))
      rw [Matrix.toEuclideanCLM_toLp] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact hB k
    have hk2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hk2
    simp only [PiLp.toLp_apply] at hk2 ⊢
    simp only [hMv]
    exact hk2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hsq

end L319Aux


namespace L319Aux

lemma block_final {n d : ℕ} (C : CollSetting n d) (hC : C.Admissible) (nc : ℕ) (hnc : 1 ≤ nc)
    (a b : C.Cfg) (ha : C.InB nc a) (hb : C.InB nc b) :
    ‖C.Rtilde a b - C.Rab a b‖ ≤ Real.exp (12 * C.K * nc * C.p * C.δ) *
      (3 * (C.K : ℝ) ^ 2 * C.t0 * C.δ + 12 * C.K * nc * C.p * C.δ) := by
  have hδ : 0 ≤ C.δ := hC.1.le
  have hK0 : (0 : ℝ) ≤ C.K := Nat.cast_nonneg _
  have hnc0 : (1 : ℝ) ≤ nc := by exact_mod_cast hnc
  have hp0 : (0 : ℝ) ≤ C.p := Nat.cast_nonneg _
  have ht0 : C.t0 = C.T0 * C.δ := rfl
  set u := (C.K : ℝ) * nc * C.p * C.δ with hu
  have hu0 : 0 ≤ u := by positivity
  set β := Real.exp (12 * C.K * nc * C.p * C.δ) *
    (3 * (C.K : ℝ) ^ 2 * C.t0 * C.δ + 12 * C.K * nc * C.p * C.δ) with hβ
  have hβ0 : 0 ≤ β := by rw [hβ, ht0]; positivity
  refine (block_bound C hC a b).trans ?_
  have hq := qex_le C a b nc ha hb
  set q := qex C a b with hqdef
  have hqr : (q : ℝ) ≤ 2 * nc * C.p := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos C.K with hK | hK
  · have hK' : (C.K : ℝ) = 0 := by exact_mod_cast hK
    rw [hK']
    simp only [zero_mul, mul_zero, zero_add, pow_two, mul_zero]
    norm_num
    exact hβ0
  · have hK1 : (1 : ℝ) ≤ C.K := by exact_mod_cast hK
    have hp1 : (1 : ℝ) ≤ C.p := by
      have : 0 < C.p := Fin.pos (C.grp ⟨0, hK⟩)
      exact_mod_cast this
    have hKd : C.K * C.δ ≤ u := by
      rw [hu]
      have : (1 : ℝ) ≤ nc * C.p := by nlinarith
      nlinarith [mul_nonneg hK0 hδ]
    have hdK : C.δ ≤ C.K * C.δ := by nlinarith
    have he1 : Real.exp (3 / 2 * C.K * C.δ) ^ q ≤ Real.exp (3 * u) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have : (q : ℝ) * (3 / 2 * C.K * C.δ) ≤ (2 * nc * C.p) * (3 / 2 * C.K * C.δ) :=
        mul_le_mul_of_nonneg_right hqr (by positivity)
      nlinarith
    have hT : (C.T0 : ℝ) * (3 * C.K ^ 2 * C.δ ^ 2 * Real.exp (3 * C.K * C.δ)) =
        3 * C.K ^ 2 * C.t0 * C.δ * Real.exp (3 * C.K * C.δ) := by rw [ht0]; ring
    have hQ : (q : ℝ) * (9 / 2 * C.K * C.δ * Real.exp (3 / 2 * C.K * C.δ * (q + 1) + C.δ)) ≤
        9 * u * Real.exp (3 * u + 3 / 2 * C.K * C.δ + C.δ) := by
      have hexp : Real.exp (3 / 2 * C.K * C.δ * (q + 1) + C.δ) ≤
          Real.exp (3 * u + 3 / 2 * C.K * C.δ + C.δ) := by
        apply Real.exp_le_exp.mpr
        have : 3 / 2 * C.K * C.δ * q ≤ 3 * u := by
          have := mul_le_mul_of_nonneg_left hqr (by positivity : (0:ℝ) ≤ 3 / 2 * C.K * C.δ)
          nlinarith
        nlinarith
      calc (q : ℝ) * (9 / 2 * C.K * C.δ * Real.exp (3 / 2 * C.K * C.δ * (q + 1) + C.δ))
          ≤ (2 * nc * C.p) * (9 / 2 * C.K * C.δ * Real.exp (3 * u + 3 / 2 * C.K * C.δ + C.δ)) := by
            apply mul_le_mul hqr _ (by positivity) (by positivity)
            gcongr
        _ = 9 * u * Real.exp (3 * u + 3 / 2 * C.K * C.δ + C.δ) := by rw [hu]; ring
    rw [hT]
    have hpos1 : 0 ≤ 3 * (C.K : ℝ) ^ 2 * C.t0 * C.δ * Real.exp (3 * C.K * C.δ) := by
      rw [ht0]; positivity
    have hpos2 : 0 ≤ (q : ℝ) * (9 / 2 * C.K * C.δ *
        Real.exp (3 / 2 * C.K * C.δ * (q + 1) + C.δ)) := by positivity
    calc Real.exp (3 / 2 * C.K * C.δ) ^ q *
          (3 * C.K ^ 2 * C.t0 * C.δ * Real.exp (3 * C.K * C.δ) +
            q * (9 / 2 * C.K * C.δ * Real.exp (3 / 2 * C.K * C.δ * (q + 1) + C.δ)))
        ≤ Real.exp (3 * u) * (3 * C.K ^ 2 * C.t0 * C.δ * Real.exp (3 * C.K * C.δ) +
            9 * u * Real.exp (3 * u + 3 / 2 * C.K * C.δ + C.δ)) := by
          apply mul_le_mul he1 (add_le_add le_rfl hQ) (by positivity) (by positivity)
      _ = 3 * C.K ^ 2 * C.t0 * C.δ * Real.exp (3 * u + 3 * C.K * C.δ) +
            9 * u * Real.exp (6 * u + 3 / 2 * C.K * C.δ + C.δ) := by
          have h1 : Real.exp (3 * u + 3 * C.K * C.δ) = Real.exp (3 * u) * Real.exp (3 * C.K * C.δ) :=
            Real.exp_add _ _
          have h2 : Real.exp (6 * u + 3 / 2 * C.K * C.δ + C.δ) =
              Real.exp (3 * u) * Real.exp (3 * u + 3 / 2 * C.K * C.δ + C.δ) := by
            rw [← Real.exp_add]; ring_nf
          rw [h1, h2]; ring
      _ ≤ 3 * C.K ^ 2 * C.t0 * C.δ * Real.exp (12 * u) + 12 * u * Real.exp (12 * u) := by
          have h1 : Real.exp (3 * u + 3 * C.K * C.δ) ≤ Real.exp (12 * u) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h2 : Real.exp (6 * u + 3 / 2 * C.K * C.δ + C.δ) ≤ Real.exp (12 * u) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h3 : 0 ≤ 3 * (C.K : ℝ) ^ 2 * C.t0 * C.δ := by rw [ht0]; positivity
          have h4 : 0 ≤ Real.exp (12 * u) := (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 hu0]
      _ = β := by
          rw [hβ, hu]
          have : (12 : ℝ) * (C.K * nc * C.p * C.δ) = 12 * C.K * nc * C.p * C.δ := by ring
          rw [this]
          ring

end L319Aux

open L319Aux in
/-- **Lemma 3.19** (arXiv:2609.36203v1, p. 21), corrected: the printed bound `‖W̃ − W‖ ≤ 3K²t₀δ` misses
an excitation-step term. There is a universal constant `C > 0` such that in the setting of
Section 3.5.2, for every cutoff `n_c ≥ 1` (p. 18), the operators `W` (Eq. (87)) and `W̃` (Eqs. (92)–(93), with
`TimeDiff`, `ExType` of Definition 3.18 and `Q = −iH − D`) satisfy
`‖W̃ − W‖ ≤ e^{C K n_c p δ} (3K²t₀δ + C K n_c p δ)`. -/
theorem solution :
    ∃ Cc : ℝ, 0 < Cc ∧
      ∀ (n d : ℕ) (C : CollSetting n d), C.Admissible → ∀ nc : ℕ, 1 ≤ nc →
        opNorm (C.Wtilde nc - C.Wop nc) ≤
          Real.exp (Cc * C.K * nc * C.p * C.δ) *
            (3 * (C.K : ℝ) ^ 2 * C.t0 * C.δ + Cc * C.K * nc * C.p * C.δ) := by
  refine ⟨12, by norm_num, ?_⟩
  intro n d C hC nc hnc
  classical
  have hδ : 0 ≤ C.δ := hC.1.le
  have hK0 : (0 : ℝ) ≤ C.K := Nat.cast_nonneg _
  have hnc0 : (1 : ℝ) ≤ nc := by exact_mod_cast hnc
  have hp0 : (0 : ℝ) ≤ C.p := Nat.cast_nonneg _
  have ht0 : C.t0 = C.T0 * C.δ := rfl
  set u := (C.K : ℝ) * nc * C.p * C.δ with hu
  have hu0 : 0 ≤ u := by positivity
  set β := Real.exp (12 * C.K * nc * C.p * C.δ) *
    (3 * (C.K : ℝ) ^ 2 * C.t0 * C.δ + 12 * C.K * nc * C.p * C.δ) with hβ
  have hβ0 : 0 ≤ β := by rw [hβ, ht0]; positivity
  have hblock : ∀ a b : C.Cfg, C.InB nc a → C.InB nc b → ‖C.Rtilde a b - C.Rab a b‖ ≤ β :=
    fun a b ha hb => block_final C hC nc hnc a b ha hb
  set B : (C.Cfg × C.Cfg) → Op (Sys n d) := fun k =>
    if C.InB nc k.1 ∧ C.InB nc k.2 then C.Rtilde k.2 k.1 - C.Rab k.2 k.1 else 0 with hBdef
  have heq : C.Wtilde nc - C.Wop nc = (Matrix.of fun (x y : (C.Cfg × C.Cfg) × Sys n d) =>
      if x.1 = y.1 then B x.1 x.2 y.2 else 0) := by
    ext x y
    simp only [Matrix.sub_apply, CollSetting.Wtilde, CollSetting.Wop, Matrix.of_apply, hBdef]
    by_cases h1 : x.1 = y.1
    · by_cases h2 : C.InB nc x.1.1 ∧ C.InB nc x.1.2
      · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, Matrix.sub_apply]
      · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]
        simp
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), if_neg h1, sub_zero]
  rw [heq]
  refine blockdiag_opNorm B β hβ0 (fun k => ?_)
  simp only [hBdef]
  split_ifs with hk
  · exact hblock k.2 k.1 hk.2 hk.1
  · rw [norm_zero]; exact hβ0
