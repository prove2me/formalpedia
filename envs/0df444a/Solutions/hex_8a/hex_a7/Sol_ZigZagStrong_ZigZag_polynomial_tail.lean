-- Prove2me | solution 1 for ZigZagStrong.ZigZag.polynomial_tail
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:11:01.931715+00:00
-- url     : https://prove2.me/submissions/ea705dd9-df6c-41ae-a3a1-1aa02a7acc5c

import Definitions.hex_51.hex_bc.Def_StrongConv
import Definitions.hex_ce.hex_80.Def_ZigZagStrong_ZigZag_Models
import Theorems.hex_3b.hex_06.Thm_StrongConv_isLUB_fullNorm_and_norm_eval_le_fullNorm
import Theorems.hex_03.hex_58.Thm_StrongConv_prob_norm_eval_sModel_ge_le_without_selfAdjoint

section
set_option autoImplicit false
noncomputable section
namespace ZigZagStrong.Dev.PT
open StrongConv Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem tensorOp_apply_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (T : H →L[ℂ] H)
    (x : PiLp 2 (fun _ : Fin n => H)) (a : Fin m) :
    (tensorOp A T x) a = ∑ b, A a b • T (x b) := by
  simp [tensorOp, Pi.single_apply]

theorem tensorOp_one {n : ℕ} : tensorOp (1 : Matrix (Fin n) (Fin n) ℂ) (1 : H →L[ℂ] H) = 1 := by
  ext x : 1
  ext a : 1
  rw [tensorOp_apply_apply]
  simp [Matrix.one_apply]

theorem tensorOp_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    tensorOp (A * B) (1 : H →L[ℂ] H) = tensorOp A 1 * tensorOp B 1 := by
  ext x : 1
  ext a : 1
  rw [ContinuousLinearMap.mul_apply, tensorOp_apply_apply, tensorOp_apply_apply]
  simp only [ContinuousLinearMap.one_apply, Matrix.mul_apply, add_smul, Finset.sum_smul, tensorOp_apply_apply, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem tensorOp_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    tensorOp (A + B) (1 : H →L[ℂ] H) = tensorOp A 1 + tensorOp B 1 := by
  ext x : 1
  ext a : 1
  simp [tensorOp_apply_apply, add_smul, Finset.sum_add_distrib]

theorem tensorOp_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    star (tensorOp A (1 : H →L[ℂ] H)) = tensorOp Aᴴ 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, tensorOp_apply_apply, ContinuousLinearMap.one_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [mul_comm]

def tensorStarHom {n : ℕ} : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ]
    (PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) where
  toFun A := tensorOp A (1 : H →L[ℂ] H)
  map_one' := tensorOp_one
  map_mul' := tensorOp_mul
  map_zero' := by ext x : 1; ext a : 1; simp [tensorOp_apply_apply]
  map_add' := tensorOp_add
  commutes' c := by
    ext x : 1; ext a : 1
    simp [tensorOp_apply_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
  map_star' A := (tensorOp_star A).symm

theorem norm_tensorOp_one_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖tensorOp A (1 : H →L[ℂ] H)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  have := NonUnitalStarAlgHom.norm_apply_le
    ((tensorStarHom (H := H)).comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.toStarAlgHom)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A)
  simpa [tensorStarHom] using this

end ZigZagStrong.Dev.PT
end
end

section
set_option autoImplicit false
noncomputable section
namespace ZigZagStrong.Dev.PT
open StrongConv Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem permOpPerp_coe {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : OnesPerp N) (j : Fin N) :
    ((permOpPerp σ x : OnesPerp N) : EuclideanSpace ℂ (Fin N)) j = (x : EuclideanSpace ℂ (Fin N)) (σ.symm j) := by
  simp [permOpPerp, permOp, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem inner_permOpPerp {N : ℕ} (σ : Equiv.Perm (Fin N)) (x y : OnesPerp N) :
    inner ℂ (permOpPerp σ x) y = inner ℂ x (permOpPerp σ⁻¹ y) := by
  rw [Submodule.coe_inner, Submodule.coe_inner]
  simp only [PiLp.inner_apply, permOpPerp_coe]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Equiv.Perm.inv_def, mul_comm]

theorem star_permOpPerp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    star (permOpPerp σ) = permOpPerp σ⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simpa using inner_permOpPerp σ⁻¹ x y

theorem permOpPerp_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    permOpPerp σ * permOpPerp τ = permOpPerp (σ * τ) := by
  ext x : 1
  apply Subtype.ext
  ext j
  simp [permOpPerp_coe, Equiv.Perm.mul_def]

theorem permOpPerp_one {N : ℕ} : permOpPerp (1 : Equiv.Perm (Fin N)) = 1 := by
  ext x : 1
  apply Subtype.ext
  ext j
  simp [permOpPerp_coe, Equiv.Perm.one_def]

theorem sModel_unitary {d N : ℕ} (σ : Fin d → Equiv.Perm (Fin N)) (i : Fin d) :
    sModel σ i ∈ unitary (OnesPerp N →L[ℂ] OnesPerp N) := by
  constructor
  · show star (permOpPerp (σ i)) * permOpPerp (σ i) = 1
    rw [star_permOpPerp, permOpPerp_mul, inv_mul_cancel, permOpPerp_one]
  · show permOpPerp (σ i) * star (permOpPerp (σ i)) = 1
    rw [star_permOpPerp, permOpPerp_mul, mul_inv_cancel, permOpPerp_one]

theorem norm_tensorOp_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (T : H →L[ℂ] H) :
    ‖tensorOp A T‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
  have h1 : tensorOp A T x = tensorOp A (1 : H →L[ℂ] H) (WithLp.toLp 2 fun b => T (x b)) := by
    ext a : 1
    rw [tensorOp_apply_apply, tensorOp_apply_apply]
    simp
  have h2 : ‖(WithLp.toLp 2 fun b => T (x b) : PiLp 2 (fun _ : Fin D => H))‖ ≤ ‖T‖ * ‖x‖ := by
    have : ‖(WithLp.toLp 2 fun b => T (x b) : PiLp 2 (fun _ : Fin D => H))‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    exact le_of_sq_le_sq this (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [h1]
  have h3 := (tensorOp A (1 : H →L[ℂ] H)).le_opNorm (WithLp.toLp 2 fun b => T (x b) : PiLp 2 (fun _ : Fin D => H))
  have h4 := mul_le_mul (norm_tensorOp_one_le (H := H) A) h2 (norm_nonneg _) (norm_nonneg _)
  rw [← mul_assoc] at h4
  exact h3.trans h4
end ZigZagStrong.Dev.PT
end
end

section
set_option autoImplicit false
noncomputable section
namespace ZigZagStrong.Dev.PT
open StrongConv Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_unitary_le_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ ≤ 1 := by
  have h1 : ‖star U * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
  rw [(Unitary.mem_iff.mp hU).1] at h1
  have h2 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg U]

theorem norm_wordOp_le_one {d : ℕ} (U : Fin d → H →L[ℂ] H) (hU : ∀ i, U i ∈ unitary (H →L[ℂ] H))
    (w : FreeMonoid (Fin d ⊕ Fin d)) : ‖wordOp U w‖ ≤ 1 := by
  unfold wordOp
  have : ∀ l : List (Fin d ⊕ Fin d), ‖(l.map (letterOp U)).prod‖ ≤ 1 := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact ContinuousLinearMap.norm_id_le
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons]
      have ha : ‖letterOp U a‖ ≤ 1 := by
        rcases a with i | i
        · exact norm_unitary_le_one _ (hU i)
        · exact norm_unitary_le_one _ (Unitary.star_mem (hU i))
      calc _ ≤ ‖letterOp U a‖ * ‖(l.map (letterOp U)).prod‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ha ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  exact this _

theorem norm_eval_le_coeff {D d : ℕ} (P : NCPoly D d) (U : Fin d → H →L[ℂ] H)
    (hU : ∀ i, U i ∈ unitary (H →L[ℂ] H)) :
    ‖P.eval U‖ ≤ ∑ w ∈ P.support, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P w)‖ := by
  unfold NCPoly.eval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  calc _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P w)‖ * ‖wordOp U w‖ := norm_tensorOp_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P w)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_wordOp_le_one U hU w) (norm_nonneg _)
    _ = _ := mul_one _

theorem fullNorm_le_coeff {D d : ℕ} (P : NCPoly D d) :
    P.fullNorm ≤ ∑ w ∈ P.support, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P w)‖ := by
  have hL := (isLUB_fullNorm_and_norm_eval_le_fullNorm.{0} P).1
  refine hL.2 ?_
  rintro x ⟨n, U, rfl⟩
  refine norm_eval_le_coeff P _ fun i => ?_
  have hu : (U i : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := (U i).2
  rw [Unitary.mem_iff] at hu ⊢
  obtain ⟨h1, h2⟩ := hu
  constructor
  · rw [← map_star, ← map_mul, h1, map_one]
  · rw [← map_star, ← map_mul, h2, map_one]
end ZigZagStrong.Dev.PT
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.PT
open StrongConv

theorem uniformProb_mono {X : Type*} [Fintype X] {E E' : X → Prop} (h : ∀ x, E x → E' x) :
    uniformProb E ≤ uniformProb E' := by
  classical
  unfold uniformProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx)

theorem uniformProb_eq_zero {X : Type*} [Fintype X] {E : X → Prop} (h : ∀ x, ¬ E x) :
    uniformProb E = 0 := by
  classical
  unfold uniformProb
  simp [h]

end ZigZagStrong.Dev.PT

namespace ZigZagStrong.ZigZag
open Filter MeasureTheory
open scoped BigOperators Topology

theorem chk_polynomial_tail  : ∃ C : ℝ, 0 < C ∧
  ∀ r D : ℕ, 2 ≤ r → ∀ P : StrongConv.NCPoly D r, P.IsSelfAdjoint →
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ε < coefficientNorm P →
    StrongConv.uniformProb (fun σ : Fin r → Equiv.Perm (Fin n) =>
      ‖P.eval (StrongConv.sLimit r)‖ + ε ≤ ‖P.eval (StrongConv.sModel σ)‖) ≤
      C * ((D : ℝ) / n) * (coefficientNorm P * P.degree * Real.log r / ε)^8 *
        Real.log (Real.exp 1 * coefficientNorm P / ε) := by
  obtain ⟨C₀, hC₀⟩ := StrongConv.prob_norm_eval_sModel_ge_le_without_selfAdjoint
  refine ⟨512 * (|C₀| + 1), by positivity, ?_⟩
  intro r D hr P _ n ε hε hεc
  set cn := coefficientNorm P with hcn
  set F := P.fullNorm with hF
  set L := ‖P.eval (StrongConv.sLimit r)‖ with hL
  have hFc : F ≤ cn := ZigZagStrong.Dev.PT.fullNorm_le_coeff P
  have hmodel : ∀ σ : Fin r → Equiv.Perm (Fin n), ‖P.eval (StrongConv.sModel σ)‖ ≤ F := by
    intro σ
    exact (StrongConv.isLUB_fullNorm_and_norm_eval_le_fullNorm.{0} P).2 (StrongConv.OnesPerp n)
      (StrongConv.sModel σ) (fun i => ZigZagStrong.Dev.PT.sModel_unitary σ i)
  have hlogcn : 1 ≤ Real.log (Real.exp 1 * cn / ε) := by
    have hc0 : 0 < cn := hε.trans hεc
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hε]
    nlinarith [Real.exp_pos 1]
  have hrlog : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  have ha : 0 ≤ (D : ℝ) / n := by positivity
  have hcn0 : 0 < cn := hε.trans hεc
  have hnn : 0 ≤ ((D : ℝ) / n) * (cn * P.degree * Real.log r / ε) ^ 8 * Real.log (Real.exp 1 * cn / ε) := by
    have : 0 ≤ cn * P.degree * Real.log r / ε := by positivity
    positivity
  by_cases h : ε / 2 < F - L
  · have hε2 : 0 < ε / 2 := by positivity
    have hs := hC₀ D r P.degree hr P le_rfl (ε / 2) hε2 h n
    have hmono : StrongConv.uniformProb (fun σ : Fin r → Equiv.Perm (Fin n) =>
        L + ε ≤ ‖P.eval (StrongConv.sModel σ)‖) ≤
        StrongConv.uniformProb (fun σ : Fin r → Equiv.Perm (Fin n) =>
        L + ε / 2 ≤ ‖P.eval (StrongConv.sModel σ)‖) :=
      ZigZagStrong.Dev.PT.uniformProb_mono fun σ hσ => by linarith
    refine hmono.trans (hs.trans ?_)
    have hL0 : 0 ≤ L := norm_nonneg _
    have hFpos : 0 < F := by linarith
    -- rewrite the right side in terms of cn
    have hq : (0 : ℝ) ≤ P.degree := Nat.cast_nonneg _
    have hB : F * P.degree * Real.log r / (ε / 2) ≤ 2 * (cn * P.degree * Real.log r / ε) := by
      rw [div_div_eq_mul_div]
      have : F * P.degree * Real.log r * 2 ≤ cn * P.degree * Real.log r * 2 := by gcongr
      calc _ ≤ cn * P.degree * Real.log r * 2 / ε := by gcongr
        _ = _ := by ring
    have hB0 : 0 ≤ F * P.degree * Real.log r / (ε / 2) := by positivity
    have hlog : Real.log (Real.exp 1 * F / (ε / 2)) ≤ 2 * Real.log (Real.exp 1 * cn / ε) := by
      have h1 : Real.exp 1 * F / (ε / 2) ≤ 2 * (Real.exp 1 * cn / ε) := by
        rw [div_div_eq_mul_div]
        calc _ ≤ Real.exp 1 * cn * 2 / ε := by gcongr
          _ = _ := by ring
      have hpos : 0 < Real.exp 1 * F / (ε / 2) := by positivity
      calc _ ≤ Real.log (2 * (Real.exp 1 * cn / ε)) := Real.log_le_log hpos h1
        _ = Real.log 2 + Real.log (Real.exp 1 * cn / ε) := by
            rw [Real.log_mul (by norm_num) (by positivity)]
        _ ≤ _ := by
            have : Real.log 2 ≤ 1 := by
              have := Real.log_two_lt_d9
              linarith
            linarith
    have hlogpos : 0 ≤ Real.log (Real.exp 1 * F / (ε / 2)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hε2]
      have : ε / 2 < F := by linarith
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith
    have hpow : (F * P.degree * Real.log r / (ε / 2)) ^ 8 ≤ (2 * (cn * P.degree * Real.log r / ε)) ^ 8 :=
      pow_le_pow_left₀ hB0 hB 8
    have hC : C₀ ≤ |C₀| := le_abs_self _
    have hX : 0 ≤ (D : ℝ) / n * (F * P.degree * Real.log r / (ε / 2)) ^ 8 * Real.log (Real.exp 1 * F / (ε / 2)) := by
      positivity
    calc C₀ * (D / n) * (F * P.degree * Real.log r / (ε / 2)) ^ 8 * Real.log (Real.exp 1 * F / (ε / 2))
        = C₀ * ((D : ℝ) / n * (F * P.degree * Real.log r / (ε / 2)) ^ 8 * Real.log (Real.exp 1 * F / (ε / 2))) := by ring
      _ ≤ |C₀| * ((D : ℝ) / n * (F * P.degree * Real.log r / (ε / 2)) ^ 8 * Real.log (Real.exp 1 * F / (ε / 2))) :=
          mul_le_mul_of_nonneg_right hC hX
      _ ≤ |C₀| * ((D : ℝ) / n * (2 * (cn * P.degree * Real.log r / ε)) ^ 8 * (2 * Real.log (Real.exp 1 * cn / ε))) := by
          gcongr
      _ = 512 * |C₀| * ((D : ℝ) / n * (cn * P.degree * Real.log r / ε) ^ 8 * Real.log (Real.exp 1 * cn / ε)) := by ring
      _ ≤ 512 * (|C₀| + 1) * ((D : ℝ) / n * (cn * P.degree * Real.log r / ε) ^ 8 * Real.log (Real.exp 1 * cn / ε)) := by
          gcongr; linarith
      _ = _ := by ring
  · rw [ZigZagStrong.Dev.PT.uniformProb_eq_zero]
    · have : 0 ≤ 512 * (|C₀| + 1) * ((D : ℝ) / n * (cn * P.degree * Real.log r / ε) ^ 8 * Real.log (Real.exp 1 * cn / ε)) := by
        positivity
      calc (0:ℝ) ≤ _ := this
        _ = _ := by ring
    · intro σ hσ
      have := hmodel σ
      rw [not_lt] at h
      linarith
end ZigZagStrong.ZigZag
end
end

theorem solution : type_of% @ZigZagStrong.ZigZag.chk_polynomial_tail := @ZigZagStrong.ZigZag.chk_polynomial_tail
