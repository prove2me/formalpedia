-- Prove2me | solution 1 for RobustGeneralization.GaussLower.eq2_posterior_swap
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T22:43:16.832615+00:00
-- url     : https://prove2.me/submissions/ece572e2-1a35-4251-b21d-dca23f88654a

import Mathlib
import Definitions.hex_d1.hex_ea.Def_RobustGeneralization_GaussLower_Model
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace RobustGeneralization.GaussLower.EqTwo
open RobustGeneralization.GaussLower

lemma cf {d : ℕ} (t : E d) :
    ∫ x, Complex.exp (((⟪t, x⟫ : ℝ) : ℂ) * Complex.I) ∂(stdGaussian (E d))
      = Complex.exp (((-(‖t‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  have h := charFun_stdGaussian (E := E d) t
  rw [charFun_apply] at h
  simp_rw [real_inner_comm t] at h
  rw [h]; push_cast; ring_nf

lemma gl {d n : ℕ} (a : E d) (c : Fin n → E d) (e : E d) :
    ∫ x, Complex.exp (((⟪a, x.1.1⟫ + ∑ i, ⟪c i, x.1.2 i⟫ + ⟪e, x.2⟫ : ℝ) : ℂ) * Complex.I)
      ∂(((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d)))
      = Complex.exp (((-(‖a‖ ^ 2 + ∑ i, ‖c i‖ ^ 2 + ‖e‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  have h1 : ∀ x : (E d × (Fin n → E d)) × E d,
      Complex.exp (((⟪a, x.1.1⟫ + ∑ i, ⟪c i, x.1.2 i⟫ + ⟪e, x.2⟫ : ℝ) : ℂ) * Complex.I)
      = (Complex.exp (((⟪a, x.1.1⟫ : ℝ) : ℂ) * Complex.I) *
          ∏ i, Complex.exp (((⟪c i, x.1.2 i⟫ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((⟪e, x.2⟫ : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [← Finset.sum_mul]; push_cast; ring
  simp_rw [h1]
  rw [integral_prod_mul (fun p : E d × (Fin n → E d) =>
      Complex.exp (((⟪a, p.1⟫ : ℝ) : ℂ) * Complex.I) *
          ∏ i, Complex.exp (((⟪c i, p.2 i⟫ : ℝ) : ℂ) * Complex.I))
      (fun y : E d => Complex.exp (((⟪e, y⟫ : ℝ) : ℂ) * Complex.I))]
  rw [integral_prod_mul (fun θ : E d => Complex.exp (((⟪a, θ⟫ : ℝ) : ℂ) * Complex.I))
      (fun ε : Fin n → E d => ∏ i, Complex.exp (((⟪c i, ε i⟫ : ℝ) : ℂ) * Complex.I))]
  rw [integral_fintype_prod_eq_prod (fun i (y : E d) =>
      Complex.exp (((⟪c i, y⟫ : ℝ) : ℂ) * Complex.I))]
  simp_rw [cf]
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast
  simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

lemma decomp {d n : ℕ} (L : StrongDual ℝ (E d × (Fin n → E d))) :
    ∃ (a : E d) (b : Fin n → E d), ∀ θ z, L (θ, z) = ⟪a, θ⟫ + ∑ i, ⟪b i, z i⟫ := by
  refine ⟨(InnerProductSpace.toDual ℝ (E d)).symm (L.comp (ContinuousLinearMap.inl ℝ _ _)),
    fun i => (InnerProductSpace.toDual ℝ (E d)).symm
      (L.comp ((ContinuousLinearMap.inr ℝ _ _).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => E d) i))), ?_⟩
  intro θ z
  simp only [InnerProductSpace.toDual_symm_apply]
  have : (θ, z) = (θ, 0) + (0, ∑ i, Pi.single i (z i)) := by
    simp [Finset.univ_sum_single]
  have h2 : ((0 : E d), ∑ i, Pi.single i (z i)) = ∑ i, ((0 : E d), (Pi.single i (z i) : Fin n → E d)) := by
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  conv_lhs => rw [this, map_add, h2, map_sum]
  simp

lemma normid {d n : ℕ} (σ : ℝ) (hσ : 0 < σ) (a : E d) (b : Fin n → E d) :
    ‖a + ∑ i, b i‖ ^ 2 + ∑ i, ‖σ • b i‖ ^ 2 + ‖(0 : E d)‖ ^ 2
      = ‖∑ i, ((σ ^ 2 + n)⁻¹ • a + b i)‖ ^ 2 + ∑ i, ‖σ • ((σ ^ 2 + n)⁻¹ • a + b i)‖ ^ 2
        + ‖(σ / Real.sqrt (σ ^ 2 + n)) • a‖ ^ 2 := by
  have hp : 0 < σ ^ 2 + (n : ℝ) := by positivity
  have hs : (σ / Real.sqrt (σ ^ 2 + n)) ^ 2 = σ ^ 2 / (σ ^ 2 + n) := by
    rw [div_pow, Real.sq_sqrt hp.le]
  generalize hc : (σ ^ 2 + (n : ℝ))⁻¹ = c
  have hcn : c * (σ ^ 2 + n) = 1 := by rw [← hc]; field_simp
  generalize hS : ∑ i, b i = S
  have e1 : ∑ i, ((c • a + b i)) = ((n : ℝ) * c) • a + S := by
    rw [Finset.sum_add_distrib, hS]; simp [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  have e2 : ∀ i, ‖σ • (c • a + b i)‖ ^ 2
      = σ ^ 2 * (c ^ 2 * ‖a‖ ^ 2 + 2 * c * ⟪a, b i⟫ + ‖b i‖ ^ 2) := by
    intro i
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, norm_smul, inner_smul_left,
      mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]; ring
  have e3 : ∑ i, ⟪a, b i⟫ = ⟪a, S⟫ := by rw [← hS, inner_sum]
  have e4 : ∑ i, ‖σ • b i‖ ^ 2 = σ ^ 2 * ∑ i, ‖b i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e5 : ∑ i, ‖σ • (c • a + b i)‖ ^ 2
      = σ ^ 2 * ((n : ℝ) * c ^ 2 * ‖a‖ ^ 2 + 2 * c * ⟪a, S⟫ + ∑ i, ‖b i‖ ^ 2) := by
    simp_rw [e2]
    have h6 : ∑ x, 2 * c * ⟪a, b x⟫ = 2 * c * ⟪a, S⟫ := by rw [← e3, Finset.mul_sum]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, h6]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [e1, e4, e5, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hs, norm_zero]
  simp only [conj_trivial, Real.norm_natCast, Nat.abs_cast]
  rw [← hc]
  field_simp
  ring

variable {d n : ℕ}

def Ψ (σ : ℝ) (θ : E d) (ε : Fin n → E d) : Fin n → E d := fun i => θ + σ • ε i

def Φ1 (σ : ℝ) (x : (E d × (Fin n → E d)) × E d) : E d × (Fin n → E d) :=
  (x.1.1, Ψ σ x.1.1 x.1.2)

noncomputable def Φ2 (σ : ℝ) (x : (E d × (Fin n → E d)) × E d) : E d × (Fin n → E d) :=
  ((σ ^ 2 + n)⁻¹ • ∑ i, Ψ σ x.1.1 x.1.2 i + (σ / Real.sqrt (σ ^ 2 + n)) • x.2, Ψ σ x.1.1 x.1.2)

lemma contΨ (σ : ℝ) : Continuous (fun p : E d × (Fin n → E d) => Ψ σ p.1 p.2) := by
  unfold Ψ; fun_prop

lemma contΦ1 (σ : ℝ) : Continuous (Φ1 (d := d) (n := n) σ) := by
  unfold Φ1 Ψ; fun_prop

lemma contΦ2 (σ : ℝ) : Continuous (Φ2 (d := d) (n := n) σ) := by
  unfold Φ2 Ψ; fun_prop

lemma law_eq (σ : ℝ) (hσ : 0 < σ) :
    (((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d))).map (Φ1 σ) =
    (((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d))).map (Φ2 σ) := by
  apply Measure.ext_of_charFunDual
  ext L
  obtain ⟨a, b, hL⟩ := decomp L
  have hc : Continuous (fun v : E d × (Fin n → E d) => Complex.exp (((L v : ℝ) : ℂ) * Complex.I)) := by
    have := L.continuous; fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_map (contΦ1 σ).measurable.aemeasurable
    hc.aestronglyMeasurable, integral_map (contΦ2 σ).measurable.aemeasurable hc.aestronglyMeasurable]
  have e1 : ∀ x : (E d × (Fin n → E d)) × E d, L (Φ1 σ x) =
      ⟪a + ∑ i, b i, x.1.1⟫ + ∑ i, ⟪σ • b i, x.1.2 i⟫ + ⟪(0 : E d), x.2⟫ := by
    intro x
    simp only [Φ1, Ψ, hL]
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, inner_zero_left,
      Finset.sum_add_distrib, sum_inner, conj_trivial, Finset.mul_sum]
    ring
  have e2 : ∀ x : (E d × (Fin n → E d)) × E d, L (Φ2 σ x) =
      ⟪∑ i, ((σ ^ 2 + n)⁻¹ • a + b i), x.1.1⟫ +
        ∑ i, ⟪σ • ((σ ^ 2 + n)⁻¹ • a + b i), x.1.2 i⟫ + ⟪(σ / Real.sqrt (σ ^ 2 + n)) • a, x.2⟫ := by
    intro x
    simp only [Φ2, Ψ, hL]
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, inner_zero_left,
      Finset.sum_add_distrib, sum_inner, inner_sum, conj_trivial, Finset.mul_sum, mul_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, RCLike.conj_to_real]
    ring
  simp_rw [e1, e2]
  rw [gl, gl]
  congr 2
  rw [normid σ hσ a b]

lemma measΨ (σ : ℝ) : Measurable (fun p : E d × (Fin n → E d) => Ψ σ p.1 p.2) :=
  (contΨ σ).measurable

lemma pi_gv (σ : ℝ) (θ : E d) :
    (Measure.pi fun _ : Fin n => gaussVec θ σ) =
      (Measure.pi fun _ : Fin n => stdGaussian (E d)).map (fun ε => Ψ σ θ ε) := by
  unfold gaussVec
  exact (Measure.pi_map_pi (μ := fun _ : Fin n => stdGaussian (E d))
    (f := fun _ v => θ + σ • v) (fun _ => by fun_prop)).symm

lemma measΨθ (σ : ℝ) (θ : E d) : Measurable (fun ε : Fin n → E d => Ψ σ θ ε) := by
  unfold Ψ; fun_prop

lemma kernel_meas (σ : ℝ) :
    Measurable (fun θ : E d => Measure.pi fun _ : Fin n => gaussVec θ σ) := by
  simp_rw [pi_gv]
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [Measure.map_apply (measΨθ σ _) hs]
  exact measurable_measure_prodMk_left (ν := Measure.pi fun _ : Fin n => stdGaussian (E d))
    (s := (fun p : E d × (Fin n → E d) => Ψ σ p.1 p.2) ⁻¹' s) ((measΨ σ) hs)

theorem main (d n : ℕ) (σ : ℝ) (hσ : 0 < σ)
    (F : E d × (Fin n → E d) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ θ, ∫⁻ z, F (θ, z) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ) ∂(stdGaussian (E d)) =
      ∫⁻ z, ∫⁻ θ, F (θ, z) ∂(posterior z σ) ∂(sampleMarginal d n σ) := by
  have inner : ∀ (θ : E d) (h : (Fin n → E d) → ℝ≥0∞), Measurable h →
      ∫⁻ z, h z ∂(Measure.pi fun _ : Fin n => gaussVec θ σ)
        = ∫⁻ ε, h (Ψ σ θ ε) ∂(Measure.pi fun _ : Fin n => stdGaussian (E d)) := by
    intro θ h hh
    rw [pi_gv, lintegral_map hh (measΨθ σ θ)]
  have hL : ∫⁻ θ, ∫⁻ z, F (θ, z) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ) ∂(stdGaussian (E d))
      = ∫⁻ x, F (Φ1 σ x) ∂(((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d))) := by
    have m1 : Measurable fun x : (E d × (Fin n → E d)) × E d => F (Φ1 σ x) :=
      hF.comp (contΦ1 σ).measurable
    rw [lintegral_prod _ m1.aemeasurable]
    simp only [Φ1, lintegral_const, measure_univ, mul_one]
    have m3 : Measurable (fun x : E d × (Fin n → E d) => F (x.1, Ψ σ x.1 x.2)) :=
      hF.comp (measurable_fst.prodMk (measΨ σ))
    rw [lintegral_prod (fun x : E d × (Fin n → E d) => F (x.1, Ψ σ x.1 x.2)) m3.aemeasurable]
    refine lintegral_congr fun θ => ?_
    exact inner θ (fun z => F (θ, z)) (hF.comp measurable_prodMk_left)
  have hR : ∫⁻ z, ∫⁻ θ, F (θ, z) ∂(posterior z σ) ∂(sampleMarginal d n σ)
      = ∫⁻ x, F (Φ2 σ x) ∂(((stdGaussian (E d)).prod (Measure.pi fun _ : Fin n => stdGaussian (E d))).prod
          (stdGaussian (E d))) := by
    have hpost : ∀ z : Fin n → E d, ∫⁻ θ, F (θ, z) ∂(posterior z σ)
        = ∫⁻ ξ, F ((σ ^ 2 + n)⁻¹ • ∑ i, z i + (σ / Real.sqrt (σ ^ 2 + n)) • ξ, z)
            ∂(stdGaussian (E d)) := by
      intro z
      unfold posterior gaussVec
      rw [lintegral_map (f := fun θ : E d => F (θ, z))
        (g := fun v : E d => (σ ^ 2 + n)⁻¹ • ∑ i, z i + (σ / Real.sqrt (σ ^ 2 + n)) • v)
        (hF.comp measurable_prodMk_right) (by fun_prop)]
    have hg : Measurable fun z : Fin n → E d => ∫⁻ ξ,
        F ((σ ^ 2 + n)⁻¹ • ∑ i, z i + (σ / Real.sqrt (σ ^ 2 + n)) • ξ, z) ∂(stdGaussian (E d)) :=
      Measurable.lintegral_prod_right'
        (f := fun p : (Fin n → E d) × E d =>
          F ((σ ^ 2 + n)⁻¹ • ∑ i, p.1 i + (σ / Real.sqrt (σ ^ 2 + n)) • p.2, p.1))
        (hF.comp (by fun_prop))
    simp_rw [hpost]
    unfold sampleMarginal
    rw [Measure.lintegral_bind (kernel_meas σ).aemeasurable hg.aemeasurable]
    have m2 : Measurable fun x : (E d × (Fin n → E d)) × E d => F (Φ2 σ x) :=
      hF.comp (contΦ2 σ).measurable
    rw [lintegral_prod _ m2.aemeasurable]
    have hh : Measurable fun p : E d × (Fin n → E d) => ∫⁻ ξ, F (Φ2 σ (p, ξ)) ∂(stdGaussian (E d)) :=
      Measurable.lintegral_prod_right' (f := fun x : (E d × (Fin n → E d)) × E d => F (Φ2 σ x))
        m2
    rw [lintegral_prod _ hh.aemeasurable]
    refine lintegral_congr fun θ => ?_
    rw [inner θ _ hg]
    rfl
  rw [hL, hR, ← lintegral_map hF (contΦ1 σ).measurable, ← lintegral_map hF (contΦ2 σ).measurable,
    law_eq σ hσ]

end RobustGeneralization.GaussLower.EqTwo

open RobustGeneralization.GaussLower in
theorem solution (d n : ℕ) (σ : ℝ) (hσ : 0 < σ)
    (F : E d × (Fin n → E d) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ θ, ∫⁻ z, F (θ, z) ∂(Measure.pi fun _ : Fin n => gaussVec θ σ) ∂(stdGaussian (E d)) =
      ∫⁻ z, ∫⁻ θ, F (θ, z) ∂(posterior z σ) ∂(sampleMarginal d n σ) :=
  RobustGeneralization.GaussLower.EqTwo.main d n σ hσ F hF
