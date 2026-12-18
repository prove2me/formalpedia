-- Prove2me | solution 1 for WernerNondistill.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:18:51.763665+00:00
-- url     : https://prove2.me/submissions/feae9500-8736-48c7-b529-f39bc3457da9

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_87.hex_29.Def_WernerNondistill_MapForm
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill
import Definitions.hex_b6.hex_6a.Def_EquivPosMaps_TwoPositive_Basic

open Matrix
open scoped ComplexOrder
open WernerTwoCopy EquivPosMaps.TwoPositive
open WernerNondistill

namespace T31

section expand
variable {κ : Type} [Fintype κ] [DecidableEq κ] {ι : κ → Type} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- Splitting a configuration into its `J`-part and its `Jᶜ`-part. -/
def splitE (J : Finset κ) : (∀ i, ι i) ≃ (∀ i : {i // i ∈ J}, ι i) × (∀ i : {i // i ∉ J}, ι i) where
  toFun a := (fun i => a i, fun i => a i)
  invFun p := merge J p.1 p.2
  left_inv a := by funext i; by_cases h : i ∈ J <;> simp [merge, h]
  right_inv p := by
    ext i
    · simp [merge, i.2]
    · simp [merge, i.2]

lemma sum_split (J : Finset κ) (F : (∀ i, ι i) → ℂ) :
    ∑ a, F a = ∑ z : (∀ i : {i // i ∈ J}, ι i), ∑ x : (∀ i : {i // i ∉ J}, ι i), F (merge J z x) := by
  rw [← (splitE J).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma prod_expand (A B : κ → ℂ) (α : ℂ) :
    ∏ i, (A i + α * B i) = ∑ J : Finset κ, α ^ J.card * ∏ i, (if i ∈ J then B i else A i) := by
  have h1 : ∏ i, (A i + α * B i) = ∏ i, (α * B i + A i) := by
    apply Finset.prod_congr rfl; intro i _; ring
  rw [h1, Finset.prod_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl; intro J _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have : Finset.univ.filter (fun i => i ∉ J) = Finset.univ \ J := by
    ext i; simp
  rw [this]
  ring

lemma ind_merge (J : Finset κ) (z₁ z₂ z₃ z₄ : ∀ i : {i // i ∈ J}, ι i)
    (x₁ x₂ x₃ x₄ : ∀ i : {i // i ∉ J}, ι i) :
    ∏ i, (if i ∈ J then
        (if merge J z₁ x₁ i = merge J z₂ x₂ i ∧ merge J z₃ x₃ i = merge J z₄ x₄ i then (1 : ℂ) else 0)
      else (if merge J z₁ x₁ i = merge J z₃ x₃ i ∧ merge J z₂ x₂ i = merge J z₄ x₄ i then 1 else 0)) =
      (if z₁ = z₂ then 1 else 0) * (if z₃ = z₄ then 1 else 0) * (if x₁ = x₃ then 1 else 0) *
        (if x₂ = x₄ then 1 else 0) := by
  have h : ∀ i, (if i ∈ J then
        (if merge J z₁ x₁ i = merge J z₂ x₂ i ∧ merge J z₃ x₃ i = merge J z₄ x₄ i then (1 : ℂ) else 0)
      else (if merge J z₁ x₁ i = merge J z₃ x₃ i ∧ merge J z₂ x₂ i = merge J z₄ x₄ i then 1 else 0)) =
      (if h : i ∈ J then
        ((if z₁ ⟨i, h⟩ = z₂ ⟨i, h⟩ then (1 : ℂ) else 0) * (if z₃ ⟨i, h⟩ = z₄ ⟨i, h⟩ then 1 else 0))
      else ((if x₁ ⟨i, h⟩ = x₃ ⟨i, h⟩ then 1 else 0) * (if x₂ ⟨i, h⟩ = x₄ ⟨i, h⟩ then 1 else 0))) := by
    intro i
    by_cases hi : i ∈ J
    · simp only [hi, if_true, dif_pos, merge]
      split_ifs <;> simp_all
    · simp only [hi, if_false, dif_neg, not_false_eq_true, merge]
      split_ifs <;> simp_all
  simp only [h]
  rw [Fintype.prod_dite]
  simp only [Finset.prod_mul_distrib, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp only [← funext_iff]
  ring

lemma frob_ptrace (J : Finset κ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    ((frobSq (ptraceJ J C) : ℝ) : ℂ) = ∑ a, ∑ b, ∑ a', ∑ b', star (C a b) * C a' b' *
      ∏ i, (if i ∈ J then (if a i = b i ∧ a' i = b' i then (1 : ℂ) else 0)
        else (if a i = a' i ∧ b i = b' i then 1 else 0)) := by
  simp only [sum_split J]
  simp only [ind_merge]
  -- collapse x₄, z₄, x₃
  have e1 : ∀ (z₁ : ∀ i : {i // i ∈ J}, ι i) (x₁ : ∀ i : {i // i ∉ J}, ι i)
      (z₂ : ∀ i : {i // i ∈ J}, ι i) (x₂ : ∀ i : {i // i ∉ J}, ι i)
      (z₃ : ∀ i : {i // i ∈ J}, ι i),
      ∑ x₃ : (∀ i : {i // i ∉ J}, ι i), ∑ z₄ : (∀ i : {i // i ∈ J}, ι i), ∑ x₄ : (∀ i : {i // i ∉ J}, ι i),
        star (C (merge J z₁ x₁) (merge J z₂ x₂)) * C (merge J z₃ x₃) (merge J z₄ x₄) *
          ((if z₁ = z₂ then 1 else 0) * (if z₃ = z₄ then 1 else 0) * (if x₁ = x₃ then 1 else 0) *
            (if x₂ = x₄ then 1 else 0)) =
      (if z₁ = z₂ then 1 else 0) * (star (C (merge J z₁ x₁) (merge J z₂ x₂)) *
        C (merge J z₃ x₁) (merge J z₃ x₂)) := by
    intro z₁ x₁ z₂ x₂ z₃
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single z₃]
      · rw [Finset.sum_eq_single x₂]
        · simp only [if_true]; ring
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro b _ hb
        apply Finset.sum_eq_zero; intro c _
        simp [Ne.symm hb]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro e _
      simp [Ne.symm hb]
    · simp
  simp only [e1]
  have e2 : ∀ (z₁ : ∀ i : {i // i ∈ J}, ι i) (x₁ : ∀ i : {i // i ∉ J}, ι i),
      ∑ z₂ : (∀ i : {i // i ∈ J}, ι i), ∑ x₂ : (∀ i : {i // i ∉ J}, ι i), ∑ z₃ : (∀ i : {i // i ∈ J}, ι i),
        (if z₁ = z₂ then 1 else 0) * (star (C (merge J z₁ x₁) (merge J z₂ x₂)) *
          C (merge J z₃ x₁) (merge J z₃ x₂)) =
      ∑ x₂ : (∀ i : {i // i ∉ J}, ι i), ∑ z₃ : (∀ i : {i // i ∈ J}, ι i),
        star (C (merge J z₁ x₁) (merge J z₁ x₂)) * C (merge J z₃ x₁) (merge J z₃ x₂) := by
    intro z₁ x₁
    rw [Finset.sum_eq_single z₁]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro e _
      simp [Ne.symm hb]
    · simp
  simp only [e2]
  -- the Frobenius side
  have e3 : ((frobSq (ptraceJ J C) : ℝ) : ℂ) =
      ∑ x : (∀ i : {i // i ∉ J}, ι i), ∑ y : (∀ i : {i // i ∉ J}, ι i), ∑ z : (∀ i : {i // i ∈ J}, ι i),
        ∑ z' : (∀ i : {i // i ∈ J}, ι i),
          star (C (merge J z x) (merge J z y)) * C (merge J z' x) (merge J z' y) := by
    simp only [frobSq, ptraceJ, Matrix.of_apply]
    push_cast
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    simp only [Complex.star_def]
  rw [e3]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, x₁]; rw [Finset.sum_comm]

lemma qForm_expand (α : ℝ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    ((qForm α C : ℝ) : ℂ) = ∑ a, ∑ b, ∑ a', ∑ b', star (C a b) * C a' b' *
      ∏ i, ((if a i = a' i ∧ b i = b' i then (1 : ℂ) else 0) +
        (α : ℂ) * (if a i = b i ∧ a' i = b' i then 1 else 0)) := by
  simp only [prod_expand, Finset.mul_sum]
  unfold qForm
  push_cast
  simp only [frob_ptrace, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a' _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b' _
  apply Finset.sum_congr rfl; intro J _
  ring

end expand

section distill
variable {d k : ℕ}

lemma ptW_apply (α : ℝ) (p q : Fin d × Fin d) :
    partialTransposeB (werner d α) p q = ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ *
      ((if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0) + (α : ℂ) * (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0)) := by
  simp only [partialTransposeB, werner, WernerTwoCopy.flip, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  congr 1
  congr 1
  · by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, eq_comm]
  · by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2, eq_comm]

abbrev pairE : (Fin k → Fin d × Fin d) ≃ (Fin k → Fin d) × (Fin k → Fin d) where
  toFun u := (fun i => (u i).1, fun i => (u i).2)
  invFun p := fun i => (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

lemma expect_eq (α : ℝ) (ψ : (Fin k → Fin d × Fin d) → ℂ) :
    star ψ ⬝ᵥ (kronPow (partialTransposeB (werner d α)) k *ᵥ ψ) =
      ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ ^ k * ((qForm α (coeffMatrix ψ) : ℝ) : ℂ) := by
  rw [qForm_expand]
  simp only [dotProduct, mulVec, kronPow, ptW_apply, Pi.star_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum, Finset.sum_mul]
  rw [← pairE.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [← pairE.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a' _
  apply Finset.sum_congr rfl; intro b' _
  simp only [pairE, Equiv.coe_fn_symm_mk, coeffMatrix]
  ring

lemma distill_iff (hd : 2 ≤ d) (α : ℝ) (hα : -1 ≤ α) :
    NCopyDistillable (werner d α) k ↔
      ∃ C : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ, C.rank ≤ 2 ∧ qForm α C < 0 := by
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) ^ 2 + α * d := by nlinarith
  have hc : ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ ^ k = ((((d : ℝ) ^ 2 + α * d)⁻¹ ^ k : ℝ) : ℂ) := by
    push_cast; ring
  have hre : ∀ q : ℝ, (((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ ^ k * (q : ℂ)).re =
      ((d : ℝ) ^ 2 + α * d)⁻¹ ^ k * q := by
    intro q; rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hck : 0 < ((d : ℝ) ^ 2 + α * d)⁻¹ ^ k := pow_pos (inv_pos.mpr hpos) k
  constructor
  · rintro ⟨ψ, hr, hneg⟩
    refine ⟨coeffMatrix ψ, hr, ?_⟩
    rw [expect_eq, hre] at hneg
    by_contra h
    push_neg at h
    have := mul_nonneg hck.le h
    linarith
  · rintro ⟨C, hr, hq⟩
    refine ⟨fun u => C (fun i => (u i).1) (fun i => (u i).2), ?_, ?_⟩
    · have : coeffMatrix (fun u : Fin k → Fin d × Fin d => C (fun i => (u i).1) (fun i => (u i).2)) = C := by
        ext a b; rfl
      rw [this]; exact hr
    · rw [expect_eq, hre]
      have : coeffMatrix (fun u : Fin k → Fin d × Fin d => C (fun i => (u i).1) (fun i => (u i).2)) = C := by
        ext a b; rfl
      rw [this]
      exact mul_neg_of_pos_of_neg hck hq

end distill

section kpos
variable {d k : ℕ}

/-- The kernel of `Φ_α^{⊗k}`. -/
noncomputable def Kf (α : ℝ) (a b x y : Fin k → Fin d) : ℂ :=
  ∏ i, ((if a i = b i ∧ x i = y i then (1 : ℂ) else 0) + (α : ℂ) * (if a i = x i ∧ b i = y i then 1 else 0))

lemma tpm_apply (α : ℝ) (Y : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) (x y : Fin k → Fin d) :
    tensorPowMap (phiMap α d) k Y x y = ∑ a, ∑ b, Y a b * Kf α a b x y := by
  unfold tensorPowMap Kf
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply,
    Matrix.entryLinearMap_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  congr 1
  apply Finset.prod_congr rfl; intro i _
  have htr : ∀ p q : Fin d, (Matrix.single p q (1 : ℂ)).trace = if p = q then 1 else 0 := by
    intro p q
    by_cases h : p = q
    · subst h; simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace_single_eq_of_ne _ _ _ h, h]
  simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply, htr,
    Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : a i = b i <;> by_cases h2 : x i = y i <;> by_cases h3 : a i = x i <;>
    by_cases h4 : b i = y i <;> simp [h1, h2, h3, h4]

/-- `C = Σ_r w_r v_r^†`. -/
noncomputable def Cvw (v w : Fin 2 × (Fin k → Fin d) → ℂ) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  Matrix.of fun x a => ∑ r, w (r, x) * star (v (r, a))

lemma quadForm (α : ℝ) (X : Matrix (Fin 2 × (Fin k → Fin d)) (Fin 2 × (Fin k → Fin d)) ℂ)
    (w : Fin 2 × (Fin k → Fin d) → ℂ) :
    star w ⬝ᵥ (QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k) X *ᵥ w) =
      ∑ p, star (w p) * ∑ q, (∑ a, ∑ b, X (p.1, a) (q.1, b) * Kf α a b p.2 q.2) * w q := by
  simp only [dotProduct, mulVec, QAlgorithms.idTensorSuperop, Matrix.of_apply, tpm_apply,
    Pi.star_apply]

lemma hKf (α : ℝ) (x a y b : Fin k → Fin d) :
    ∏ i, ((if x i = y i ∧ a i = b i then (1 : ℂ) else 0) + (α : ℂ) * (if x i = a i ∧ y i = b i then 1 else 0)) =
      Kf α a b x y := by
  unfold Kf
  apply Finset.prod_congr rfl; intro i _
  by_cases h1 : x i = y i <;> by_cases h2 : a i = b i <;> by_cases h3 : x i = a i <;>
    by_cases h4 : y i = b i <;> simp [h1, h2, h3, h4, eq_comm]

lemma quad_eq (α : ℝ) (v w : Fin 2 × (Fin k → Fin d) → ℂ) :
    ∑ p, star (w p) * ∑ q, (∑ a, ∑ b, vecMulVec v (star v) (p.1, a) (q.1, b) * Kf α a b p.2 q.2) * w q =
      ((qForm α (Cvw v w) : ℝ) : ℂ) := by
  rw [qForm_expand]
  simp only [hKf]
  simp only [Cvw, Matrix.of_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  simp only [vecMulVec_apply, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  conv_lhs => enter [2, r, 2, x]; rw [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, s]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, s, 2, y]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, s, 2, y, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, y]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, y, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  ring

lemma Kf_star (α : ℝ) (a b x y : Fin k → Fin d) : star (Kf α a b x y) = Kf α a b x y := by
  unfold Kf
  rw [star_prod]
  apply Finset.prod_congr rfl; intro i _
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  split_ifs <;> simp

lemma Kf_swap (α : ℝ) (a b x y : Fin k → Fin d) : Kf α b a x y = Kf α a b y x := by
  unfold Kf
  apply Finset.prod_congr rfl; intro i _
  by_cases h1 : a i = b i <;> by_cases h2 : x i = y i <;> by_cases h3 : b i = x i <;>
    by_cases h4 : a i = y i <;> simp [h1, h2, h3, h4, eq_comm]

lemma ito_apply (α : ℝ) (X : Matrix (Fin 2 × (Fin k → Fin d)) (Fin 2 × (Fin k → Fin d)) ℂ)
    (p q : Fin 2 × (Fin k → Fin d)) :
    QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k) X p q =
      ∑ a, ∑ b, X (p.1, a) (q.1, b) * Kf α a b p.2 q.2 := by
  simp only [QAlgorithms.idTensorSuperop, Matrix.of_apply, tpm_apply]

lemma ito_herm (α : ℝ) (X : Matrix (Fin 2 × (Fin k → Fin d)) (Fin 2 × (Fin k → Fin d)) ℂ)
    (hX : X.IsHermitian) : (QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k) X).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply, ito_apply, ito_apply, star_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [star_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [star_mul', Kf_star, ← Matrix.conjTranspose_apply X, hX.eq, Kf_swap]

lemma ito_add (α : ℝ) (X Y : Matrix (Fin 2 × (Fin k → Fin d)) (Fin 2 × (Fin k → Fin d)) ℂ) :
    QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k) (X + Y) =
      QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k) X +
        QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k) Y := by
  ext p q
  simp only [Matrix.add_apply, ito_apply, add_mul, Finset.sum_add_distrib]

lemma ito_zero (α : ℝ) :
    QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k)
      (0 : Matrix (Fin 2 × (Fin k → Fin d)) (Fin 2 × (Fin k → Fin d)) ℂ) = 0 := by
  ext p q
  simp only [Matrix.zero_apply, ito_apply, zero_mul, Finset.sum_const_zero]

/-- The quadratic form `X ↦ ⟨w, (id ⊗ Φ)(X) w⟩` as an additive map. -/
noncomputable def Fq (α : ℝ) (w : Fin 2 × (Fin k → Fin d) → ℂ) :
    Matrix (Fin 2 × (Fin k → Fin d)) (Fin 2 × (Fin k → Fin d)) ℂ →+ ℂ where
  toFun X := star w ⬝ᵥ (QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k) X *ᵥ w)
  map_zero' := by simp only [ito_zero, Matrix.zero_mulVec, dotProduct_zero]
  map_add' X Y := by simp only [ito_add, Matrix.add_mulVec, dotProduct_add]

lemma Fq_rank1 (α : ℝ) (v w : Fin 2 × (Fin k → Fin d) → ℂ) :
    Fq α w (vecMulVec v (star v)) = ((qForm α (Cvw v w) : ℝ) : ℂ) := by
  show star w ⬝ᵥ _ = _
  rw [quadForm, quad_eq]

lemma Cvw_rank (v w : Fin 2 × (Fin k → Fin d) → ℂ) : (Cvw v w).rank ≤ 2 := by
  have : Cvw v w = (Matrix.of fun x (r : Fin 2) => w (r, x)) * (Matrix.of fun (r : Fin 2) a => star (v (r, a))) := by
    ext x a
    simp [Cvw, Matrix.mul_apply]
  rw [this]
  calc _ ≤ (Matrix.of fun x (r : Fin 2) => w (r, x)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width _
    _ = 2 := by simp

lemma psd_decomp {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    ∃ u : n → n → ℂ, X = ∑ l, vecMulVec (u l) (star (u l)) := by
  have hs := hX.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  refine ⟨fun l i => ((Real.sqrt (hX.1.eigenvalues l) : ℝ) : ℂ) *
    (hX.1.eigenvectorUnitary : Matrix n n ℂ) i l, ?_⟩
  ext i j
  conv_lhs => rw [hs]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, vecMulVec_apply,
    Pi.star_apply, Function.comp_apply, Matrix.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl; intro l _
  rw [star_mul']
  have hst : star (((Real.sqrt (hX.1.eigenvalues l) : ℝ) : ℂ)) = ((Real.sqrt (hX.1.eigenvalues l) : ℝ) : ℂ) := by
    exact Complex.conj_ofReal _
  rw [hst]
  have h1 : ((Real.sqrt (hX.1.eigenvalues l) : ℝ) : ℂ) * ((Real.sqrt (hX.1.eigenvalues l) : ℝ) : ℂ) =
      ((hX.1.eigenvalues l : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg l)]
  calc _ = (hX.1.eigenvectorUnitary : Matrix n n ℂ) i l * ((hX.1.eigenvalues l : ℝ) : ℂ) *
        star ((hX.1.eigenvectorUnitary : Matrix n n ℂ) j l) := by rfl
    _ = _ := by rw [← h1]; ring

lemma sum_fin2 (n : ℕ) (hn : n ≤ 2) (f : Fin n → ℂ) :
    ∑ r : Fin 2, (if h : (r : ℕ) < n then f ⟨r, h⟩ else 0) = ∑ r : Fin n, f r := by
  interval_cases n <;> simp [Fin.sum_univ_two]

lemma rank2_factor (C : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) (hC : C.rank ≤ 2) :
    ∃ v w : Fin 2 × (Fin k → Fin d) → ℂ, C = Cvw v w := by
  set R := LinearMap.range C.mulVecLin with hR
  have hn : Module.finrank ℂ R ≤ 2 := hC
  set b := Module.finBasis ℂ R with hb
  set c : (Fin k → Fin d) → Fin (Module.finrank ℂ R) → ℂ := fun a r =>
    b.repr ⟨C.mulVecLin (Pi.single a 1), LinearMap.mem_range_self _ _⟩ r with hc
  have hcol : ∀ a x, C x a = ∑ r, c a r * (b r : (Fin k → Fin d) → ℂ) x := by
    intro a x
    have h := b.sum_repr ⟨C.mulVecLin (Pi.single a 1), LinearMap.mem_range_self _ _⟩
    have h2 := congrArg (fun y : R => (y : (Fin k → Fin d) → ℂ) x) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    simp only [hc]
    rw [h2]
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨fun p => if h : (p.1 : ℕ) < Module.finrank ℂ R then star (c p.2 ⟨p.1, h⟩) else 0,
    fun p => if h : (p.1 : ℕ) < Module.finrank ℂ R then (b ⟨p.1, h⟩ : (Fin k → Fin d) → ℂ) p.2 else 0, ?_⟩
  ext x a
  simp only [Cvw, Matrix.of_apply]
  rw [hcol a x, ← sum_fin2 _ hn]
  apply Finset.sum_congr rfl; intro r _
  by_cases h : (r : ℕ) < Module.finrank ℂ R
  · simp only [dif_pos h, star_star]; ring
  · simp only [dif_neg h, zero_mul]

lemma kpos_iff (α : ℝ) :
    KPositive 2 (tensorPowMap (phiMap α d) k) ↔
      ∀ C : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ, C.rank ≤ 2 → 0 ≤ qForm α C := by
  constructor
  · intro hK C hC
    obtain ⟨v, w, rfl⟩ := rank2_factor C hC
    have hM := hK _ (Matrix.posSemidef_vecMulVec_self_star v)
    have h := hM.re_dotProduct_nonneg w
    have e : star w ⬝ᵥ (QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k)
        (vecMulVec v (star v)) *ᵥ w) = ((qForm α (Cvw v w) : ℝ) : ℂ) := Fq_rank1 α v w
    rw [e] at h
    simpa using h
  · intro h X hX
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ito_herm α X hX.1)
    intro w
    obtain ⟨u, hu⟩ := psd_decomp X hX
    have e : star w ⬝ᵥ (QAlgorithms.idTensorSuperop (tensorPowMap (phiMap α d) k) X *ᵥ w) =
        Fq α w X := rfl
    rw [e, hu, map_sum]
    simp only [Fq_rank1]
    rw [← Complex.ofReal_sum]
    exact Complex.zero_le_real.mpr (Finset.sum_nonneg (fun l _ => h _ (Cvw_rank _ _)))

end kpos

end T31

open T31

theorem solution (d : ℕ) (hd : 2 ≤ d) :
    (∀ k : ℕ, 1 ≤ k → ∀ α : ℝ, -1 ≤ α → α ≤ 1 →
      (¬ NCopyDistillable (werner d α) k ↔ KPositive 2 (tensorPowMap (phiMap α d) k)) ∧
      (KPositive 2 (tensorPowMap (phiMap α d) k) ↔
        ∀ C : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ, C.rank ≤ 2 → 0 ≤ qForm α C)) ∧
    ((∀ k : ℕ, 1 ≤ k → ∀ C : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ, C.rank ≤ 2 →
        0 ≤ qForm (-1 / 2) C) ↔
      ∀ k : ℕ, 1 ≤ k → KPositive 2 (tensorPowMap (phiMap (-1 / 2) d) k)) := by
  refine ⟨fun k _ α hα1 _ => ⟨?_, kpos_iff α⟩, ?_⟩
  · rw [kpos_iff α, distill_iff hd α hα1]
    push_neg
    rfl
  · constructor
    · intro h k hk
      rw [kpos_iff]
      exact h k hk
    · intro h k hk
      rw [← kpos_iff]
      exact h k hk
