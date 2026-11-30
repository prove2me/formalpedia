-- Prove2me | solution 1 for QMatVecLB.CO2.witness_orth_alg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:09.695022+00:00
-- url     : https://prove2.me/submissions/ddd986f1-a873-4f2a-a0d4-5dab1f9d7911

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core
import Theorems.hex_3f.hex_6d.Thm_QMatVecLB_CO2_path_expansion
import Theorems.hex_13.hex_76.Thm_QMatVecLB_CO2_witness_orth
import Theorems.hex_47.hex_ea.Thm_QMatVecLB_CO2_witness_sq
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false
namespace QMatVecLB.CO2.OA
open QMatVecLB.CO2
lemma exists_unit_orth {n m : ℕ} (hm : m < n) (x : Fin m → RVec n) :
    ∃ ν : Fin n → ℝ, ∑ i, ν i ^ 2 = 1 ∧ ∀ j, ∑ i, ν i * x j i = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v j => ∑ i, v i * x j i
      map_add' := by intro u v; funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c v; funext j; simp [Finset.mul_sum, mul_assoc] }
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hm)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hLv : ∀ j, ∑ i, v i * x j i = 0 := fun j => congrFun hv j
  set s : ℝ := ∑ i, v i ^ 2 with hs
  have hspos : 0 < s := by
    obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    calc (0 : ℝ) < v i0 ^ 2 := by positivity
      _ ≤ s := Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ _)
  refine ⟨fun i => v i / Real.sqrt s, ?_, ?_⟩
  · have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hspos.le
    simp only [div_pow, ← Finset.sum_div, hsq, ← hs]
    exact div_self hspos.ne'
  · intro j
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, hLv j, zero_div]
lemma hardF_proj {n : ℕ} [NeZero n] (α β : ℝ) (A : RMat n) (ν : Fin n → ℝ) (x : RVec n)
    (hx : ∑ i, ν i * x i = 0) :
    hardF α β ((1 - Matrix.vecMulVec ν ν) * A) x = hardF α β A x := by
  unfold hardF
  congr 3
  funext j
  congr 1
  have : ∀ i, ((1 - Matrix.vecMulVec ν ν) * A) i j = A i j - ν i * ∑ l, ν l * A l j := by
    intro i
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, Finset.mul_sum]
  simp only [this, sub_mul, Finset.sum_sub_distrib]
  have : ∑ i, ν i * (∑ l, ν l * A l j) * x i = (∑ l, ν l * A l j) * ∑ i, ν i * x i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [this, hx, mul_zero, sub_zero]
lemma phase_meas {n : ℕ} [NeZero n] (m : ℕ) (ys : Fin m → ℝ) (pts : Fin m → RVec n) :
    Measurable (fun A : RMat n =>
      phaseExp (∑ j, ys j * hardF (hardAlpha n) (hardBeta n) A (pts j))) := by
  unfold phaseExp hardF
  fun_prop
lemma phase_norm (x : ℝ) : ‖phaseExp x‖ = 1 := by
  unfold phaseExp
  exact Complex.norm_exp_ofReal_mul_I _
end QMatVecLB.CO2.OA
open QMatVecLB.CO2 QMatVecLB.CO2.OA
theorem solution {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ} {Y : Type}
    (alg : QueryAlg (FunQuery n k) W Y t) (r : ℕ) (hr : 2 * t * r < n)
    (g : (Fin r → FunQuery n k × W) → ℝ) :
    ∫ A, witness A * ∑ z : Fin r → FunQuery n k × W, (∏ l, outProb alg A (z l)) * g z
      ∂gaussMat n = 0 := by
  obtain ⟨ι, hι, c, pts, ys, hexp⟩ := path_expansion alg r g
  obtain ⟨hqm, hq2i, -⟩ := witness_sq n
  have hqi : Integrable (fun A => witness A) (gaussMat n) := by
    refine Integrable.mono' ((hq2i.add (integrable_const (1 : ℝ))).div_const 2)
      hqm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun A => ?_)
    rw [Real.norm_eq_abs]
    have h := two_mul_le_add_sq |witness A| 1
    rw [sq_abs] at h
    simp only [Pi.add_apply, Pi.pow_apply]
    linarith
  have hqci : Integrable (fun A => (witness A : ℂ)) (gaussMat n) := hqi.ofReal
  have hterm : ∀ i, ∫ A, (witness A : ℂ) *
      phaseExp (∑ j, ys i j * hardF (hardAlpha n) (hardBeta n) A (pts i j)) ∂gaussMat n = 0 := by
    intro i
    obtain ⟨ν, hν, horth⟩ := exists_unit_orth hr (pts i)
    refine witness_orth ν hν _ (phase_meas _ (ys i) (pts i)) ⟨1, fun A => (phase_norm _).le⟩ ?_
    intro A
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hardF_proj _ _ A ν (pts i j) (horth j)]
  have hint : ∀ i, Integrable (fun A => (witness A : ℂ) *
      phaseExp (∑ j, ys i j * hardF (hardAlpha n) (hardBeta n) A (pts i j))) (gaussMat n) := by
    intro i
    refine hqci.mul_bdd (c := 1) (phase_meas _ (ys i) (pts i)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun A => (phase_norm _).le)
  have hC : ((∫ A, witness A * ∑ z : Fin r → FunQuery n k × W, (∏ l, outProb alg A (z l)) * g z
      ∂gaussMat n : ℝ) : ℂ) = 0 := by
    rw [← integral_complex_ofReal]
    have : (fun A => ((witness A * ∑ z : Fin r → FunQuery n k × W,
        (∏ l, outProb alg A (z l)) * g z : ℝ) : ℂ)) = fun A => ∑ i, c i * ((witness A : ℂ) *
          phaseExp (∑ j, ys i j * hardF (hardAlpha n) (hardBeta n) A (pts i j))) := by
      funext A
      rw [Complex.ofReal_mul, hexp A, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [this, integral_finset_sum _ (fun i _ => (hint i).const_mul (c i))]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [integral_const_mul, hterm i, mul_zero]
  exact_mod_cast hC
