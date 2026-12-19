-- Prove2me | solution 1 for UniformKIV.bounded_hilbert_coupling
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:46:07.148399+00:00
-- url     : https://prove2.me/submissions/03d62011-9f50-4884-8478-79c99e462b04
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_81.hex_c7.Thm_UniformKIV_zaitsev_coupling_fixed
import Theorems.hex_d5.hex_6e.Thm_UniformKIV_gaussian_cov_exists
import Theorems.hex_34.hex_b2.Thm_UniformKIV_finite_rank_tail
import Theorems.hex_42.hex_f0.Thm_UniformKIV_bounded_bernstein_tail
import Theorems.hex_de.hex_79.Thm_UniformKIV_gaussian_norm_upper_tail
import Theorems.hex_a3.hex_fe.Thm_UniformKIV_gaussian_sq_norm_eq

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

universe u

namespace UniformKIV.BHC

theorem glue {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X) (hf : Measurable f)
    (π0 : Measure (X × Y)) [IsProbabilityMeasure π0] (h1 : π0.map Prod.fst = P.map f) :
    ∃ π : Measure (Ω × Y), IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧
      π.map Prod.snd = π0.map Prod.snd ∧
      ∀ B : Set (X × Y), MeasurableSet B → π {p | (f p.1, p.2) ∈ B} = π0 B := by
  set κ := π0.condKernel
  refine ⟨P ⊗ₘ (κ.comap f hf), inferInstance, Measure.fst_compProd _ _, ?_, ?_⟩
  · have hB : ∀ B : Set (X × Y), MeasurableSet B →
        (P ⊗ₘ (κ.comap f hf)) {p | (f p.1, p.2) ∈ B} = π0 B := by
      intro B hB
      have hB' : MeasurableSet {p : Ω × Y | (f p.1, p.2) ∈ B} :=
        (hf.comp measurable_fst).prodMk measurable_snd hB
      rw [Measure.compProd_apply hB', ← Measure.lintegral_condKernel_mem hB]
      simp only [Kernel.comap_apply, Set.preimage_setOf_eq, Set.mem_setOf_eq]
      rw [Measure.fst, h1]
      exact (lintegral_map (f := fun x => π0.condKernel x {y | (x, y) ∈ B})
        (Kernel.measurable_kernel_prodMk_left hB) hf).symm
    ext t ht
    rw [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht]
    have := hB (Set.univ ×ˢ t) (MeasurableSet.univ.prod ht)
    simp only [Set.mem_prod, Set.mem_univ, true_and] at this
    rw [show Prod.snd ⁻¹' t = {p : Ω × Y | p.2 ∈ t} from rfl, this, Set.univ_prod]
  · intro B hB
    have hB' : MeasurableSet {p : Ω × Y | (f p.1, p.2) ∈ B} :=
      (hf.comp measurable_fst).prodMk measurable_snd hB
    rw [Measure.compProd_apply hB', ← Measure.lintegral_condKernel_mem hB]
    simp only [Kernel.comap_apply, Set.preimage_setOf_eq, Set.mem_setOf_eq]
    rw [Measure.fst, h1]
    exact (lintegral_map (f := fun x => π0.condKernel x {y | (x, y) ∈ B})
      (Kernel.measurable_kernel_prodMk_left hB) hf).symm

section Outer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outer_apply' (x y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : E × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma quad [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → E)
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P) (h : E) :
    ⟪h, (∫ ω, outer (f ω) (f ω) ∂P) h⟫_ℝ = ∫ ω, ⟪h, f ω⟫_ℝ ^ 2 ∂P := by
  have hint : Integrable (fun ω => outer (f ω) (f ω)) P := by
    have hm : AEStronglyMeasurable (fun ω => outer (f ω) (f ω)) P :=
      continuous_outer.comp_aestronglyMeasurable (hf.prodMk hf)
    refine hf2.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    exact (norm_outer_le _ _).trans (by rw [sq])
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun ω => outer (f ω) (f ω) h) P :=
    (ContinuousLinearMap.apply ℝ E h).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; funext ω
  rw [outer_apply', inner_smul_right, real_inner_comm h (f ω), sq]

end Outer

section Gauss
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F]

lemma gauss_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → H)
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P)
    (ν : Measure H) (hν : IsGaussianWithCov ν (∫ ω, outer (f ω) (f ω) ∂P)) (T : H →L[ℝ] F) :
    IsGaussianWithCov (ν.map T) (∫ ω, outer (T (f ω)) (T (f ω)) ∂P) := by
  haveI := hν.1
  refine ⟨Measure.isProbabilityMeasure_map T.measurable.aemeasurable, fun h => ?_⟩
  have hm : Measurable (fun z : F => ⟪z, h⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  rw [Measure.map_map hm T.measurable]
  have e : (fun z : F => ⟪z, h⟫_ℝ) ∘ T = fun x => ⟪x, (ContinuousLinearMap.adjoint T) h⟫_ℝ := by
    funext x; simp [ContinuousLinearMap.adjoint_inner_right]
  have hTf : AEStronglyMeasurable (fun ω => T (f ω)) P := T.continuous.comp_aestronglyMeasurable hf
  have hTf2 : Integrable (fun ω => ‖T (f ω)‖ ^ 2) P := by
    refine (hf2.const_mul (‖T‖ ^ 2)).mono' (hTf.norm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  rw [e, hν.2, quad P f hf hf2, quad P _ hTf hTf2]
  congr 3; funext ω
  rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

lemma charFun_eq_map (ν : Measure F) (t : F) :
    charFun ν t = charFun (ν.map fun x => ⟪x, t⟫_ℝ) 1 := by
  have hm : Measurable (fun z : F => ⟪z, t⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  rw [charFun_apply, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp

lemma gauss_unique [SecondCountableTopology F] {μ ν : Measure F} {C : F →L[ℝ] F}
    (hμ : IsGaussianWithCov μ C) (hν : IsGaussianWithCov ν C) : μ = ν := by
  haveI := hμ.1; haveI := hν.1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_eq_map μ, charFun_eq_map ν, hμ.2, hν.2]

end Gauss

section Emb
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def projE {k : ℕ} (v : Fin k → H) : H →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => innerSL ℝ (v i))

lemma projE_apply {k : ℕ} (v : Fin k → H) (z : H) (i : Fin k) : projE v z i = ⟪v i, z⟫_ℝ := by
  simp [projE]

lemma norm_projE_sq {k : ℕ} (v : Fin k → H) (z : H) :
    ‖projE v z‖ ^ 2 = ∑ i, ⟪v i, z⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [projE_apply, Real.norm_eq_abs, sq_abs]

lemma norm_projE_le {k : ℕ} {v : Fin k → H} (hv : Orthonormal ℝ v) (z : H) :
    ‖projE v z‖ ≤ ‖z‖ := by
  have h := hv.sum_inner_products_le (x := z) (s := Finset.univ)
  have h2 : ‖projE v z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_projE_sq]
    refine le_of_eq_of_le ?_ h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h2

noncomputable def embL {k : ℕ} (v : Fin k → H) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] H where
  toFun y := ∑ j, y j • v j
  map_add' y y' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.smul_sum, smul_smul]

lemma embL_apply {k : ℕ} (v : Fin k → H) (y : EuclideanSpace ℝ (Fin k)) :
    embL v y = ∑ j, y j • v j := rfl

lemma norm_embL {k : ℕ} {v : Fin k → H} (hv : Orthonormal ℝ v) (y : EuclideanSpace ℝ (Fin k)) :
    ‖embL v y‖ = ‖y‖ := by
  have h1 : ‖embL v y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [embL_apply, ← real_inner_self_eq_norm_sq, hv.inner_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Real.norm_eq_abs, sq]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

end Emb
section Arith

lemma two_lt_log12 : 2 < Real.log 12 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith [Real.exp_pos 1]

lemma logs_basic {M η : ℝ} (hM : 1 ≤ M) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    Real.log 2 ≤ Real.log (M ^ 2 / η) ∧ 2 ≤ Real.log (6 / η) ∧
      Real.log (6 / η) ≤ 4 * Real.log (M ^ 2 / η) ∧ Real.log (3 / η) ≤ Real.log (6 / η) := by
  have hi : 2 ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hA : 1 / η ≤ M ^ 2 / η := div_le_div_of_nonneg_right hM2 hη0.le
  refine ⟨Real.log_le_log (by norm_num) (by linarith), ?_, ?_, ?_⟩
  · refine le_trans two_lt_log12.le (Real.log_le_log (by norm_num) ?_)
    have : 6 / η = 6 * (1 / η) := by ring
    rw [this]; linarith
  · have h1 : 6 / η ≤ (1 / η) ^ 4 := by
      have : 6 / η = 6 * (1 / η) := by ring
      rw [this]
      have h3 : (8 : ℝ) ≤ (1 / η) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hi 3; norm_num at this ⊢; linarith
      nlinarith
    calc Real.log (6 / η) ≤ Real.log ((1 / η) ^ 4) := Real.log_le_log (by positivity) h1
      _ = 4 * Real.log (1 / η) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * Real.log (M ^ 2 / η) := by
        have := Real.log_le_log (by positivity) hA; linarith
  · exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hη0.le)

lemma zarith {Cz cz a M kk sn L η : ℝ} (hCz : 0 < Cz) (hcz : 0 < cz) (ha : 0 < a) (hM : 1 ≤ M)
    (hk0 : 0 ≤ kk) (hkM : kk ≤ M) (hsn : 0 < sn) (hL2 : Real.log 2 ≤ L) (hη : 0 < η)
    (hLdef : L = Real.log (M ^ 2 / η)) :
    Cz * kk ^ 2 * Real.exp (-(cz * (M ^ 2 * a * ((|Real.log (3 * Cz)| / Real.log 2 + 1) * L)
      / (cz * sn)) * sn / (kk ^ 2 * a))) ≤ η / 3 := by
  rcases eq_or_lt_of_le hk0 with h | h
  · rw [← h]; simp; positivity
  set K1 := |Real.log (3 * Cz)| / Real.log 2 + 1 with hK1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL0 : 0 < L := lt_of_lt_of_le hl2 hL2
  have hK1L : |Real.log (3 * Cz)| + L ≤ K1 * L := by
    have e : K1 * L = |Real.log (3 * Cz)| * (L / Real.log 2) + L := by rw [hK1]; ring
    have : 1 ≤ L / Real.log 2 := (one_le_div hl2).2 hL2
    rw [e]; nlinarith [abs_nonneg (Real.log (3 * Cz))]
  have hM0 : 0 < M := by linarith
  have e2 : cz * (M ^ 2 * a * (K1 * L) / (cz * sn)) * sn / (kk ^ 2 * a) =
      M ^ 2 / kk ^ 2 * (K1 * L) := by field_simp
  rw [e2]
  have hMk : 1 ≤ M ^ 2 / kk ^ 2 := by
    rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hk0 hkM 2
  have hKL0 : 0 ≤ K1 * L := by nlinarith [abs_nonneg (Real.log (3 * Cz))]
  have h3 : Real.log (3 * Cz) + L ≤ M ^ 2 / kk ^ 2 * (K1 * L) := by
    nlinarith [le_abs_self (Real.log (3 * Cz))]
  have hexp : Real.exp (-(M ^ 2 / kk ^ 2 * (K1 * L))) ≤ Real.exp (-(Real.log (3 * Cz) + L)) :=
    Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-(Real.log (3 * Cz) + L)) = η / (3 * Cz * M ^ 2) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity), hLdef,
      Real.exp_log (by positivity)]
    field_simp
  rw [e3] at hexp
  calc Cz * kk ^ 2 * Real.exp (-(M ^ 2 / kk ^ 2 * (K1 * L)))
      ≤ Cz * kk ^ 2 * (η / (3 * Cz * M ^ 2)) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = η / 3 * (kk ^ 2 / M ^ 2) := by field_simp
    _ ≤ η / 3 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ hk0 hkM 2
    _ = η / 3 := mul_one _

/-- `√(σ² + ε)·√ℓ ≤ σ√ℓ + aL/sn` for `ε = (aL/sn)²/ℓ`. -/
lemma sarith {σ a L sn ℓ : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) (hL : 0 < L) (hsn : 0 < sn) (hℓ : 0 < ℓ) :
    Real.sqrt (σ ^ 2 + (a * L / sn) ^ 2 / ℓ) * Real.sqrt ℓ ≤ σ * Real.sqrt ℓ + a * L / sn := by
  have hsq : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓ
  have hq : 0 ≤ a * L / sn := by positivity
  have h1 : Real.sqrt (σ ^ 2 + (a * L / sn) ^ 2 / ℓ) ≤ σ + a * L / sn / Real.sqrt ℓ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (a * L / sn) ^ 2 / ℓ = (a * L / sn / Real.sqrt ℓ) ^ 2 := by
      rw [div_pow (a * L / sn), Real.sq_sqrt hℓ.le]
    rw [e]; nlinarith [show 0 ≤ σ * (a * L / sn / Real.sqrt ℓ) by positivity]
  calc Real.sqrt (σ ^ 2 + (a * L / sn) ^ 2 / ℓ) * Real.sqrt ℓ
      ≤ (σ + a * L / sn / Real.sqrt ℓ) * Real.sqrt ℓ := mul_le_mul_of_nonneg_right h1 hsq.le
    _ = σ * Real.sqrt ℓ + a * L / sn := by field_simp

lemma d3arith {s ℓ l3 : ℝ} (hs : 0 ≤ s) (hℓ : 2 ≤ ℓ) (hl3 : l3 ≤ ℓ) :
    Real.sqrt (s ^ 2) + (2 + Real.sqrt (2 * l3)) * s ≤ 4 * s * Real.sqrt ℓ := by
  rw [Real.sqrt_sq hs]
  have h1 : Real.sqrt (2 * l3) ≤ Real.sqrt 2 * Real.sqrt ℓ := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : Real.sqrt 2 ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt hℓ
  have h4 : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5 : 3 + Real.sqrt 2 * Real.sqrt ℓ ≤ 4 * Real.sqrt ℓ := by nlinarith
  nlinarith

lemma farith {σ a M L sn ℓ s δ1 δ2 δ3 K : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) (hM : 1 ≤ M)
    (hL : 0 < L) (hsn : 0 < sn) (hℓL : ℓ ≤ 4 * L) (hK : 0 ≤ K)
    (hs : s * Real.sqrt ℓ ≤ σ * Real.sqrt ℓ + a * L / sn)
    (h1 : δ1 = M ^ 2 * a * (K * L) / sn)
    (h2 : δ2 = 3 * s * Real.sqrt ℓ + 4 * (2 * a) * ℓ / sn)
    (h3 : δ3 ≤ 4 * s * Real.sqrt ℓ) :
    δ1 + δ2 + δ3 ≤ (40 + K) * (Real.sqrt ℓ * σ + a * M ^ 2 * L / sn) := by
  set X := a * M ^ 2 * L / sn with hX
  have hX1 : a * L / sn ≤ X := by
    rw [hX]; apply div_le_div_of_nonneg_right _ hsn.le
    have : 1 ≤ M ^ 2 := one_le_pow₀ hM
    nlinarith [mul_pos ha hL]
  have hX2 : 4 * (2 * a) * ℓ / sn ≤ 32 * X := by
    rw [hX, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hsn.le
    have : 1 ≤ M ^ 2 := one_le_pow₀ hM
    nlinarith [mul_pos ha hL]
  have hX3 : δ1 = K * X := by rw [h1, hX]; ring
  have hX0 : 0 ≤ X := by positivity
  have hsq : 0 ≤ Real.sqrt ℓ * σ := by positivity
  rw [hX3, h2]
  nlinarith [mul_nonneg hK hsq]

end Arith
def ZProp (Cz cz : ℝ) : Prop := ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin m)))
      [IsProbabilityMeasure ρ] (a : ℝ), (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
      ∃ π : Measure ((Fin n → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)),
        IsProbabilityMeasure π ∧
        π.map Prod.fst = Measure.pi (fun _ : Fin n => ρ) ∧
        IsGaussianWithCov (π.map Prod.snd) (∫ x, outer x x ∂ρ) ∧
          (π {p | δ < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}).toReal ≤
            Cz * (m : ℝ) ^ 2 * Real.exp (-(cz * δ * Real.sqrt n / ((m : ℝ) ^ 2 * a)))

section Main
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

lemma bdd_int (ρ : Measure H) [IsProbabilityMeasure ρ] {a : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) :
    Integrable (fun x : H => x) ρ ∧ Integrable (fun x : H => ‖x‖ ^ 2) ρ := by
  refine ⟨(integrable_const a).mono' aestronglyMeasurable_id (ha.mono fun x hx => hx), ?_⟩
  refine (integrable_const (a ^ 2)).mono' (continuous_norm.pow 2).aestronglyMeasurable
    (ha.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

lemma map_bdd (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] (T : H → F) (hT : Continuous T) {a c : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (hc : ∀ x, ‖T x‖ ≤ c * ‖x‖) (hc0 : 0 ≤ c) : ∀ᵐ y ∂(ρ.map T), ‖y‖ ≤ c * a := by
  rw [ae_map_iff hT.measurable.aemeasurable (measurableSet_le measurable_norm measurable_const)]
  exact ha.mono fun x hx => (hc x).trans (mul_le_mul_of_nonneg_left hx hc0)

lemma map_mean (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] (T : H →L[ℝ] F)
    (hi : Integrable (fun x : H => x) ρ) (hmean : ∫ x, x ∂ρ = 0) : ∫ y, y ∂(ρ.map T) = 0 := by
  have e := integral_map (μ := ρ) T.measurable.aemeasurable (f := fun y : F => y)
    aestronglyMeasurable_id
  rw [e, T.integral_comp_comm hi, hmean, map_zero]

lemma map_cov (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] (T : H →L[ℝ] F) :
    ∫ y, outer y y ∂(ρ.map T) = ∫ x, outer (T x) (T x) ∂ρ := by
  have hc : Continuous (fun y : F => outer y y) :=
    continuous_outer.comp (continuous_id.prodMk continuous_id)
  exact integral_map T.measurable.aemeasurable hc.aestronglyMeasurable

lemma pi_map_eq (ρ : Measure H) [IsProbabilityMeasure ρ] {F : Type*} [MeasurableSpace F]
    (T : H → F) (hT : Measurable T) (n : ℕ) :
    (Measure.pi fun _ : Fin n => ρ).map (fun u i => T (u i)) =
      Measure.pi fun _ : Fin n => ρ.map T := by
  haveI : IsProbabilityMeasure (ρ.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  exact Measure.pi_map_pi (fun _ => hT.aemeasurable)

theorem main_pos {Cz cz : ℝ} (hCz : 0 < Cz) (hcz : 0 < cz) (hZ : ZProp Cz cz)
    (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha0 : 0 < a) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (hmean : ∫ x, x ∂ρ = 0) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) :
    ∃ π : Measure ((Fin n → H) × H), IsProbabilityMeasure π ∧
      π.map Prod.fst = Measure.pi (fun _ : Fin n => ρ) ∧
      IsGaussianWithCov (π.map Prod.snd) (∫ x, outer x x ∂ρ) ∧
      (π {p | (40 + (|Real.log (3 * Cz)| / Real.log 2 + 1) / cz) *
          (Real.sqrt (Real.log (6 / η)) * localWidth (∫ x, outer x x ∂ρ) m +
            a * (m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2 / η) / Real.sqrt n) <
          ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}).toReal ≤ η := by
  classical
  obtain ⟨hint1, hint2⟩ := bdd_int ρ ha
  set S0 := ∫ x, outer x x ∂ρ with hS0
  set σm := localWidth S0 m with hσm
  have hσm0 : 0 ≤ σm := Real.sqrt_nonneg _
  set M : ℝ := (m : ℝ) with hMdef
  have hM : (1 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hm
  set sn := Real.sqrt n with hsndef
  have hsn : 0 < sn := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set L := Real.log (M ^ 2 / η) with hLdef
  set ℓ := Real.log (6 / η) with hℓdef
  obtain ⟨hL2, hℓ2, hℓL, hl3⟩ := logs_basic hM hη0 hη1
  have hL0 : 0 < L := lt_of_lt_of_le (Real.log_pos one_lt_two) hL2
  have hℓ0 : 0 < ℓ := by linarith
  set ε := (a * L / sn) ^ 2 / ℓ with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨k, hk, v, hv, htail⟩ := finite_rank_tail ρ a ha m ε hε
  set s' := Real.sqrt (σm ^ 2 + ε) with hs'def
  have hs'0 : 0 ≤ s' := Real.sqrt_nonneg _
  set Lm := projE v with hLmdef
  set Pc : H →L[ℝ] H := (LinearMap.toContinuousLinearMap (embL v)) ∘L Lm with hPcdef
  set Qc : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - Pc with hQcdef
  have hQx : ∀ x, Qc x = x - embL v (Lm x) := fun x => rfl
  have hQx' : ∀ x, Qc x = x - ∑ j, ⟪v j, x⟫_ℝ • v j := by
    intro x; rw [hQx, embL_apply]; simp only [hLmdef, projE_apply]
  have hPn : ∀ x, ‖embL v (Lm x)‖ ≤ ‖x‖ := fun x => by
    rw [norm_embL hv]; exact norm_projE_le hv x
  have hQn : ∀ x, ‖Qc x‖ ≤ 2 * ‖x‖ := fun x => by
    rw [hQx]; linarith [norm_sub_le x (embL v (Lm x)), hPn x]
  have hQ2 : Integrable (fun x : H => ‖Qc x‖ ^ 2) ρ := by
    refine (hint2.const_mul 4).mono' (Qc.continuous.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    have := pow_le_pow_left₀ (norm_nonneg _) (hQn x) 2
    nlinarith
  have hQv0 : ∫ x, ‖Qc x‖ ^ 2 ∂ρ ≤ s' ^ 2 := by
    rw [hs'def, Real.sq_sqrt (by positivity)]
    simp_rw [hQx']; exact htail
  -- the projected law and the Zaitsev coupling
  set ρL := ρ.map Lm with hρL
  haveI : IsProbabilityMeasure ρL := Measure.isProbabilityMeasure_map Lm.measurable.aemeasurable
  have hρLa : ∀ᵐ y ∂ρL, ‖y‖ ≤ 1 * a :=
    map_bdd ρ Lm Lm.continuous ha (fun x => by rw [one_mul]; exact norm_projE_le hv x) zero_le_one
  rw [one_mul] at hρLa
  have hρLm : ∫ y, y ∂ρL = 0 := map_mean ρ Lm hint1 hmean
  set δ1 := M ^ 2 * a * ((|Real.log (3 * Cz)| / Real.log 2 + 1) * L) / (cz * sn) with hδ1
  have hδ1pos : 0 < δ1 := by
    have : 0 < (|Real.log (3 * Cz)| / Real.log 2 + 1) := by
      have := Real.log_pos one_lt_two; positivity
    positivity
  obtain ⟨π0, hπ0p, hπ0f, hπ0g, hπ0t⟩ := hZ k ρL a hρLa hρLm n hn δ1 hδ1pos
  haveI := hπ0p
  rw [map_cov ρ Lm] at hπ0g
  obtain ⟨ν, hν⟩ := gaussian_cov_exists ρ a ha
  haveI := hν.1
  have hνL := gauss_map ρ (fun x => x) aestronglyMeasurable_id hint2 ν hν Lm
  have hsnd : π0.map Prod.snd = ν.map Lm := gauss_unique hπ0g hνL
  -- first gluing
  set f1 : (Fin n → H) → (Fin n → EuclideanSpace ℝ (Fin k)) := fun u i => Lm (u i) with hf1def
  have hf1 : Measurable f1 := measurable_pi_lambda _ fun i => Lm.measurable.comp (measurable_pi_apply i)
  have h1 : π0.map Prod.fst = (Measure.pi fun _ : Fin n => ρ).map f1 := by
    rw [hπ0f, hf1def, pi_map_eq ρ Lm Lm.measurable n]
  obtain ⟨π1, hπ1p, hπ1f, hπ1s, hπ1B⟩ := glue (Measure.pi fun _ : Fin n => ρ) f1 hf1 π0 h1
  haveI := hπ1p
  -- second gluing
  have hj : Measurable (fun z : H => (Lm z, z)) := Lm.measurable.prodMk measurable_id
  set π0' := ν.map (fun z : H => (Lm z, z)) with hπ0'
  haveI : IsProbabilityMeasure π0' := Measure.isProbabilityMeasure_map hj.aemeasurable
  have h2 : π0'.map Prod.fst = π1.map Prod.snd := by
    rw [hπ0', Measure.map_map measurable_fst hj, hπ1s, hsnd]; rfl
  obtain ⟨π2, hπ2p, hπ2f, hπ2s, hπ2B⟩ := glue π1 Prod.snd measurable_snd π0' h2
  haveI := hπ2p
  have hπ2s' : π2.map Prod.snd = ν := by
    rw [hπ2s, hπ0', Measure.map_map measurable_snd hj]; exact Measure.map_id
  have hπ2ff : π2.map (fun q => q.1.1) = Measure.pi fun _ : Fin n => ρ := by
    rw [show (fun q : ((Fin n → H) × EuclideanSpace ℝ (Fin k)) × H => q.1.1) =
      Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst, hπ2f, hπ1f]
  set g : ((Fin n → H) × EuclideanSpace ℝ (Fin k)) × H → (Fin n → H) × H :=
    fun q => (q.1.1, q.2) with hgdef
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine ⟨π2.map g, Measure.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hg]; exact hπ2ff
  · rw [Measure.map_map measurable_snd hg]
    rw [show Prod.snd ∘ g = Prod.snd from rfl, hπ2s']; exact hν
  -- the tail bound
  set K := (|Real.log (3 * Cz)| / Real.log 2 + 1) / cz with hKdef
  have hK : 0 ≤ K := by positivity
  set δ2 := 3 * s' * Real.sqrt (Real.log (2 / (η / 3))) +
    4 * (2 * a) * Real.log (2 / (η / 3)) / Real.sqrt n with hδ2
  set δ3 := Real.sqrt (s' ^ 2) + (2 + Real.sqrt (2 * Real.log (1 / (η / 3)))) * s' with hδ3
  have e6 : 2 / (η / 3) = 6 / η := by field_simp; norm_num
  have e3 : 1 / (η / 3) = 3 / η := by field_simp
  have hsum : δ1 + δ2 + δ3 ≤ (40 + K) * (Real.sqrt ℓ * σm + a * M ^ 2 * L / sn) := by
    refine farith hσm0 ha0 hM hL0 hsn hℓL hK (sarith hσm0 ha0 hL0 hsn hℓ0) ?_ ?_ ?_
    · rw [hδ1, hKdef]; field_simp
    · rw [hδ2, e6]
    · rw [hδ3, e3]; exact d3arith hs'0 hℓ2 hl3
  -- the four events
  set A0 := {q : ((Fin n → H) × EuclideanSpace ℝ (Fin k)) × H | q.1.2 ≠ Lm q.2}
  set A1 := {q : ((Fin n → H) × EuclideanSpace ℝ (Fin k)) × H |
    δ1 < ‖sn⁻¹ • ∑ i, Lm (q.1.1 i) - q.1.2‖}
  set A2 := {q : ((Fin n → H) × EuclideanSpace ℝ (Fin k)) × H |
    δ2 < ‖sn⁻¹ • ∑ i, Qc (q.1.1 i)‖}
  set A3 := {q : ((Fin n → H) × EuclideanSpace ℝ (Fin k)) × H | δ3 < ‖Qc q.2‖}
  set T := {p : (Fin n → H) × H | (40 + K) * (Real.sqrt ℓ * σm + a * M ^ 2 * L / sn) <
    ‖sn⁻¹ • ∑ i, p.1 i - p.2‖} with hTdef
  have hTm : MeasurableSet T := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hincl : g ⁻¹' T ⊆ A0 ∪ A1 ∪ A2 ∪ A3 := by
    intro q hq
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, A0, A1, A2, A3, not_or, not_lt, not_not] at hc
    obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
    have hq' : (40 + K) * (Real.sqrt ℓ * σm + a * M ^ 2 * L / sn) <
        ‖sn⁻¹ • ∑ i, q.1.1 i - q.2‖ := hq
    have hid : sn⁻¹ • ∑ i, q.1.1 i - q.2 =
        embL v (sn⁻¹ • ∑ i, Lm (q.1.1 i) - q.1.2) + sn⁻¹ • ∑ i, Qc (q.1.1 i) - Qc q.2 := by
      rw [hc0]
      simp only [hQx, map_sub, map_smul, map_sum, Finset.sum_sub_distrib, smul_sub]
      abel
    have hb : ‖sn⁻¹ • ∑ i, q.1.1 i - q.2‖ ≤ δ1 + δ2 + δ3 := by
      rw [hid]
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hc2)) hc3
      rw [norm_embL hv]; exact hc1
    linarith
  -- measures of the events
  have hA0 : π2 A0 = 0 := by
    have hB0 : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × H | p.1 ≠ Lm p.2} :=
      (measurableSet_eq_fun measurable_fst (Lm.measurable.comp measurable_snd)).compl
    have := hπ2B _ hB0
    simp only [Set.mem_setOf_eq] at this
    rw [show A0 = {q : ((Fin n → H) × EuclideanSpace ℝ (Fin k)) × H | q.1.2 ≠ Lm q.2} from rfl,
      this, hπ0', Measure.map_apply hj hB0]
    have : (fun z : H => (Lm z, z)) ⁻¹' {p : EuclideanSpace ℝ (Fin k) × H | p.1 ≠ Lm p.2} = ∅ := by
      ext z; simp
    rw [this, measure_empty]
  have hA1 : (π2 A1).toReal ≤ η / 3 := by
    have hB1 : MeasurableSet {p : (Fin n → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) |
        δ1 < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖} :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    have hS1 : MeasurableSet {p : (Fin n → H) × EuclideanSpace ℝ (Fin k) |
        (f1 p.1, p.2) ∈ {p : (Fin n → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) |
        δ1 < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}} :=
      ((hf1.comp measurable_fst).prodMk measurable_snd) hB1
    have e : A1 = Prod.fst ⁻¹' {p : (Fin n → H) × EuclideanSpace ℝ (Fin k) |
        (f1 p.1, p.2) ∈ {p : (Fin n → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) |
        δ1 < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}} := rfl
    rw [e, ← Measure.map_apply measurable_fst hS1, hπ2f, hπ1B _ hB1]
    refine hπ0t.trans ?_
    have hkk : ((k : ℕ) : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hk
    have := zarith hCz hcz ha0 hM (Nat.cast_nonneg k) hkk hsn hL2 hη0 hLdef
    convert this using 4
  have hA2 : (π2 A2).toReal ≤ η / 3 := by
    set ρQ := ρ.map Qc with hρQ
    haveI : IsProbabilityMeasure ρQ := Measure.isProbabilityMeasure_map Qc.measurable.aemeasurable
    have hQa : ∀ᵐ y ∂ρQ, ‖y‖ ≤ 2 * a := map_bdd ρ Qc Qc.continuous ha hQn (by norm_num)
    have hQm : ∫ y, y ∂ρQ = 0 := map_mean ρ Qc hint1 hmean
    have hQv : ∫ y, ‖y‖ ^ 2 ∂ρQ ≤ s' ^ 2 := by
      rw [hρQ, integral_map Qc.measurable.aemeasurable
        (by fun_prop : Continuous fun y : H => ‖y‖ ^ 2).aestronglyMeasurable]
      exact hQv0
    have hB := bounded_bernstein_tail ρQ (2 * a) s' hs'0 hQa hQm hQv n hn (η / 3) (by positivity)
      (by linarith)
    have hS2 : MeasurableSet {w : Fin n → H | δ2 < ‖(Real.sqrt n)⁻¹ • ∑ i, w i‖} :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    have e : A2 = (fun q : ((Fin n → H) × EuclideanSpace ℝ (Fin k)) × H => q.1.1) ⁻¹'
        ((fun u i => Qc (u i)) ⁻¹' {w : Fin n → H | δ2 < ‖(Real.sqrt n)⁻¹ • ∑ i, w i‖}) := rfl
    have hQm' : Measurable (fun (u : Fin n → H) i => Qc (u i)) :=
      measurable_pi_lambda _ fun i => Qc.measurable.comp (measurable_pi_apply i)
    have hmq : Measurable (fun q : ((Fin n → H) × EuclideanSpace ℝ (Fin k)) × H => q.1.1) :=
      measurable_fst.comp measurable_fst
    rw [e, ← Measure.map_apply hmq (hQm' hS2)]
    rw [hπ2ff, ← Measure.map_apply hQm' hS2, pi_map_eq ρ Qc Qc.measurable n]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) hB
    intro w hw
    exact hw
  have hA3 : (π2 A3).toReal ≤ η / 3 := by
    have hνQ := gauss_map ρ (fun x => x) aestronglyMeasurable_id hint2 ν hν Qc
    have hτ : ∫ z, ‖z‖ ^ 2 ∂(ν.map Qc) ≤ s' ^ 2 := by
      rw [gaussian_sq_norm_eq ρ (fun x => Qc x) (Qc.continuous.comp_aestronglyMeasurable
        aestronglyMeasurable_id) hQ2 (ν.map Qc) hνQ]
      exact hQv0
    have hC : ∀ h : H, ⟪h, (∫ x, outer (Qc x) (Qc x) ∂ρ) h⟫_ℝ ≤ s' ^ 2 * ‖h‖ ^ 2 := by
      intro h
      rw [quad ρ (fun x => Qc x) (Qc.continuous.comp_aestronglyMeasurable
        aestronglyMeasurable_id) hQ2]
      have hpt : ∀ x, ⟪h, Qc x⟫_ℝ ^ 2 ≤ ‖h‖ ^ 2 * ‖Qc x‖ ^ 2 := fun x => by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      have hi : Integrable (fun x => ⟪h, Qc x⟫_ℝ ^ 2) ρ := by
        refine (hQ2.const_mul (‖h‖ ^ 2)).mono'
          ((continuous_const.inner Qc.continuous).pow 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_pow, sq_abs]; exact hpt x
      calc ∫ x, ⟪h, Qc x⟫_ℝ ^ 2 ∂ρ ≤ ∫ x, ‖h‖ ^ 2 * ‖Qc x‖ ^ 2 ∂ρ :=
            integral_mono hi (hQ2.const_mul _) hpt
        _ = ‖h‖ ^ 2 * ∫ x, ‖Qc x‖ ^ 2 ∂ρ := integral_const_mul _ _
        _ ≤ ‖h‖ ^ 2 * s' ^ 2 := mul_le_mul_of_nonneg_left hQv0 (by positivity)
        _ = s' ^ 2 * ‖h‖ ^ 2 := mul_comm _ _
    have hU := gaussian_norm_upper_tail (ν.map Qc) _ hνQ s' (s' ^ 2) hs'0 hC hτ (η / 3)
      (by positivity) (by linarith)
    have hS3 : MeasurableSet {z : H | Real.sqrt (s' ^ 2) +
        (2 + Real.sqrt (2 * Real.log (1 / (η / 3)))) * s' < ‖z‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have e : A3 = Prod.snd ⁻¹' (Qc ⁻¹' {z : H | Real.sqrt (s' ^ 2) +
        (2 + Real.sqrt (2 * Real.log (1 / (η / 3)))) * s' < ‖z‖}) := rfl
    rw [e, ← Measure.map_apply measurable_snd (Qc.measurable hS3), hπ2s',
      ← Measure.map_apply Qc.measurable hS3]
    exact hU
  -- union bound
  rw [Measure.map_apply hg hTm]
  calc (π2 (g ⁻¹' T)).toReal ≤ (π2 (A0 ∪ A1 ∪ A2 ∪ A3)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hincl)
    _ ≤ (π2 A0).toReal + (π2 A1).toReal + (π2 A2).toReal + (π2 A3).toReal := by
        simp only [← measureReal_def]
        refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measureReal_union_le _ _
    _ ≤ 0 + η / 3 + η / 3 + η / 3 := by
        rw [hA0, ENNReal.toReal_zero]; linarith
    _ = η := by ring

end Main
section Zero
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

theorem main_zero (C : ℝ) (hC : 0 ≤ C) (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ)
    (ha0 : a ≤ 0) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) (n m : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ π : Measure ((Fin n → H) × H), IsProbabilityMeasure π ∧
      π.map Prod.fst = Measure.pi (fun _ : Fin n => ρ) ∧
      IsGaussianWithCov (π.map Prod.snd) (∫ x, outer x x ∂ρ) ∧
      (π {p | C * (Real.sqrt (Real.log (6 / η)) * localWidth (∫ x, outer x x ∂ρ) m +
            a * (m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2 / η) / Real.sqrt n) <
          ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}).toReal ≤ η := by
  classical
  obtain ⟨x0, hx0⟩ := ha.exists
  have ha00 : a = 0 := le_antisymm ha0 ((norm_nonneg _).trans hx0)
  subst ha00
  have hz : ∀ᵐ x ∂ρ, x = 0 := ha.mono fun x hx => norm_le_zero_iff.1 hx
  obtain ⟨hint1, hint2⟩ := bdd_int ρ ha
  obtain ⟨ν, hν⟩ := gaussian_cov_exists ρ 0 ha
  haveI := hν.1
  refine ⟨(Measure.pi fun _ : Fin n => ρ).prod ν, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]; exact hν
  -- the Gaussian vanishes almost surely
  have hC0 : ∀ h : H, ⟪h, (∫ x, outer x x ∂ρ) h⟫_ℝ ≤ 0 ^ 2 * ‖h‖ ^ 2 := by
    intro h
    have e := quad ρ (fun x => x) aestronglyMeasurable_id hint2 h
    rw [e, integral_eq_zero_of_ae (hz.mono fun x hx => by simp [hx])]; simp
  have hτ : ∫ z, ‖z‖ ^ 2 ∂ν ≤ 0 := by
    rw [gaussian_sq_norm_eq ρ (fun x => x) aestronglyMeasurable_id hint2 ν hν,
      integral_eq_zero_of_ae (hz.mono fun x hx => by simp [hx])]
  have hU := gaussian_norm_upper_tail ν _ hν 0 0 le_rfl hC0 hτ η hη0 (by linarith)
  simp only [Real.sqrt_zero, mul_zero, zero_add] at hU
  -- the sample vanishes almost surely
  set S : Set (Fin n → H) := ⋃ i, (fun u : Fin n → H => u i) ⁻¹' {0}ᶜ with hS
  have hS0 : (Measure.pi fun _ : Fin n => ρ) S = 0 := by
    refine measure_iUnion_null fun i => ?_
    exact Measure.pi_eval_preimage_null _ (ae_iff.1 hz)
  have hthr : 0 ≤ C * (Real.sqrt (Real.log (6 / η)) * localWidth (∫ x, outer x x ∂ρ) m +
      0 * (m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2 / η) / Real.sqrt n) := by
    have : 0 ≤ localWidth (∫ x, outer x x ∂ρ) m := Real.sqrt_nonneg _
    simp only [zero_mul, zero_div, add_zero]; positivity
  have hincl : {p : (Fin n → H) × H | C * (Real.sqrt (Real.log (6 / η)) *
      localWidth (∫ x, outer x x ∂ρ) m + 0 * (m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2 / η) /
      Real.sqrt n) < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖} ⊆
      S ×ˢ Set.univ ∪ Set.univ ×ˢ {z : H | 0 < ‖z‖} := by
    intro p hp
    by_contra hc
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and,
      Set.mem_setOf_eq, not_or, not_lt, hS, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_singleton_iff, not_exists, not_not] at hc
    obtain ⟨h1, h2⟩ := hc
    have hp' : C * (Real.sqrt (Real.log (6 / η)) * localWidth (∫ x, outer x x ∂ρ) m +
        0 * (m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2 / η) / Real.sqrt n) <
        ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖ := hp
    have hz2 : p.2 = 0 := norm_le_zero_iff.1 h2
    have h0 : ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖ = 0 := by simp [h1, hz2]
    linarith
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hincl)) ?_
  refine le_trans (ENNReal.toReal_mono (by finiteness) (measure_union_le _ _)) ?_
  rw [Measure.prod_prod, Measure.prod_prod, hS0, zero_mul, zero_add, measure_univ, one_mul]
  exact hU

end Zero

end UniformKIV.BHC

open UniformKIV.BHC in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
      (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ), (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      ∃ π : Measure ((Fin n → H) × H), IsProbabilityMeasure π ∧
        π.map Prod.fst = Measure.pi (fun _ : Fin n => ρ) ∧
        IsGaussianWithCov (π.map Prod.snd) (∫ x, outer x x ∂ρ) ∧
        (π {p | C * (Real.sqrt (Real.log (6 / η)) * localWidth (∫ x, outer x x ∂ρ) m +
            a * (m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2 / η) / Real.sqrt n) <
          ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}).toReal ≤ η := by
  obtain ⟨Cz, cz, hCz, hcz, hZ⟩ := UniformKIV.zaitsev_coupling_fixed
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨40 + (|Real.log (3 * Cz)| / Real.log 2 + 1) / cz, by positivity, ?_⟩
  intro H _ _ _ _ _ _ ρ _ a ha hmean n m hn hm η hη0 hη1
  rcases le_or_gt a 0 with ha0 | ha0
  · exact main_zero _ (by positivity) ρ a ha0 ha n m η hη0 hη1
  · exact main_pos hCz hcz (fun m ρ _ a h1 h2 n h3 δ hδ => hZ m ρ a h1 h2 n h3 δ hδ) ρ a ha0 ha hmean
      n m hn hm η hη0 hη1
