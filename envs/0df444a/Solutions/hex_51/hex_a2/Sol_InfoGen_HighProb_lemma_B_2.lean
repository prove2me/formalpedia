-- Prove2me | solution 1 for InfoGen.HighProb.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:14:59.191334+00:00
-- url     : https://prove2.me/submissions/8856a71d-553b-4407-8903-22b1f9bae2bc

import Mathlib
import Definitions.hex_61.hex_ee.Def_InfoGen_HighProb_Setting

open MeasureTheory ProbabilityTheory InformationTheory LearnStability.Characterization
open scoped ENNReal NNReal
open InfoGen.HighProb
noncomputable section
open InfoGen.Expected Real
namespace KLTransfer

lemma young (x y : ℝ) (hx : 0 ≤ x) :
    |x*y| ≤ |x*log x| + exp (1*y) + exp (-1*y) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp
    positivity
  have a (s : ℝ) : x*s ≤ x*log x + exp s := by
    have u := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s-log x)) hx
    rw [exp_sub,exp_log h,div_mul_cancel₀ _ h.ne'] at u
    linarith
  rw [one_mul,neg_one_mul]
  exact abs_le.mpr ⟨by linarith [a (-y),le_abs_self (x*log x),exp_pos y],
    by linarith [a y,le_abs_self (x*log x),exp_pos (-y)]⟩

lemma optimize (d v I : ℝ) (hv : 0 ≤ v) (h : ∀ t : ℝ, t*d ≤ I+v*t^2/2) :
    |d| ≤ √(2*v*I) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  rcases hv.eq_or_lt with e|e
  · by_cases hd : d = 0
    · simp [hd,← e]
    have r := h ((I+1)/d)
    rw [div_mul_cancel₀ _ hd, ← e] at r
    linarith
  have r := h (d/v)
  field_simp at r
  nlinarith

lemma transfer {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → ℝ} {v : ℝ≥0}
    (h : HasSubgaussianMGF f v Q) (hK : klDiv P Q ≠ ⊤) :
    Integrable f P ∧ |∫ z, f z ∂P| ≤ √(2*(v:ℝ)*(klDiv P Q).toReal) := by
  obtain ⟨ac,hi⟩ := klDiv_ne_top_iff.mp hK
  have fi : Integrable f P := by
    rw [← integrable_toReal_rnDeriv_mul_iff ac] at hi ⊢
    apply ((hi.abs.add (h.integrable_exp_mul 1)).add (h.integrable_exp_mul (-1))).mono'
    · exact (Measure.measurable_rnDeriv P Q).ennreal_toReal.aestronglyMeasurable.mul
        h.integrable.aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs]
    exact young _ _ ENNReal.toReal_nonneg
  refine ⟨fi, optimize _ _ _ v.coe_nonneg ?_⟩
  intro t
  have he := h.integrable_exp_mul t
  let G := Q.tilted (fun z => t * f z)
  let : IsProbabilityMeasure G := isProbabilityMeasure_tilted he
  have ag : P ≪ G := ac.trans (absolutelyContinuous_tilted he)
  have r := integral_llr_tilted_right ac (fi.const_mul t) he hi
  rw [← toReal_klDiv_of_measure_eq ag (by simp),← toReal_klDiv_of_measure_eq ac (by simp),
    integral_const_mul] at r
  have hm := (Real.log_le_iff_le_exp (integral_exp_pos he)).mpr (h.mgf_le t)
  linarith [show 0 ≤ (klDiv P G).toReal from ENNReal.toReal_nonneg]

end KLTransfer
open KLTransfer
namespace Mixture
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}
lemma push {μ : Measure Z} {F : Z → W} {g : W → ℝ} {v : ℝ≥0}
    (hm : Measurable F) (hg : Measurable g)
    (h : HasSubgaussianMGF (g ∘ F) v μ) : HasSubgaussianMGF g v (μ.map F) := by
  constructor
  · intro t
    rw [integrable_map_measure ((show Measurable (fun z => exp (t*g z)) from (measurable_const.mul hg).exp).aestronglyMeasurable) hm.aemeasurable]
    exact h.integrable_exp_mul t
  · intro t
    rw [mgf_map hm.aemeasurable ((show Measurable (fun z => exp (t*g z)) from (measurable_const.mul hg).exp).aestronglyMeasurable)]
    exact h.mgf_le t

lemma mix (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (f : Z × W → ℝ) (hm : Measurable f) (c : ℝ≥0)
    (hs : ∀ w, HasSubgaussianMGF (fun z => f (z,w)) c μ) :
    HasSubgaussianMGF f c (μ.prod ν) := by
  have hi (t : ℝ) : Integrable (fun p => exp (t*f p)) (μ.prod ν) := by
    have he : Measurable (fun p => exp (t * f p)) := (measurable_const.mul hm).exp
    rw [integrable_prod_iff' he.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun w => (hs w).integrable_exp_mul t),?_⟩
    apply Integrable.of_bound (StronglyMeasurable.integral_prod_left'
      he.stronglyMeasurable.norm).aestronglyMeasurable (exp (c*t^2/2))
    apply ae_of_all
    intro w
    simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    rw [abs_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)]
    exact (hs w).mgf_le t
  refine ⟨hi,fun t => ?_⟩
  unfold mgf
  rw [integral_prod_symm _ (hi t)]
  have he := (integrable_prod_iff' (hi t).aestronglyMeasurable).mp (hi t) |>.2
  simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] at he
  exact (integral_mono he (integrable_const _) (fun w => (hs w).mgf_le t)).trans_eq (by simp)

lemma single (μ : Measure Z) [IsProbabilityMeasure μ] (hn : 0 < n) (f : Z → ℝ)
    (hf : Measurable f) (σ : ℝ≥0) (h : HasSubgaussianMGF (fun z => f z - ∫ v,f v ∂μ) (σ^2) μ) :
    let F := fun s : Fin n → Z => (∑ i, f (s i))/n - ∫ z,f z ∂μ
    HasSubgaussianMGF F (σ^2/n) (sampleLaw μ n) ∧ (∫ s, F s ∂sampleLaw μ n) = 0 := by
  let g := fun z => f z - ∫ v, f v ∂μ
  have hm : Measurable g := hf.sub measurable_const
  have sub (i : Fin n) : HasSubgaussianMGF (fun s : Fin n → Z => g (s i)) (σ^2) (sampleLaw μ n) := by
    have p := measurePreserving_eval (fun _ : Fin n => μ) i
    exact HasSubgaussianMGF.of_map p.measurable.aemeasurable
      (X:=g) (by rw [show Measure.map (fun s : Fin n → Z => s i) (sampleLaw μ n) = μ from p.map_eq]; exact h)
  have a := HasSubgaussianMGF.sum_of_iIndepFun (s:=Finset.univ)
    (iIndepFun_pi (μ:=fun _ : Fin n => μ) (X:=fun _ => g) (fun _ => hm.aemeasurable))
    (c:=fun _ => σ^2) (fun i _ => sub i)
  have eq (s : Fin n → Z) : (∑ i, f (s i))/n - (∫ z,f z ∂μ) =
      (n:ℝ)⁻¹ * ∑ i, g (s i) := by
    simp [g,Finset.sum_sub_distrib]
    field_simp
  simp only [eq]
  constructor
  · convert a.const_mul ((n:ℝ)⁻¹) using 1
    · apply NNReal.eq
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow]
      change (σ:ℝ)^2/n = ((n:ℝ)⁻¹)^2 * ((n:ℝ)*(σ:ℝ)^2)
      field_simp
    · rfl
  · have fi : Integrable f μ := by
      refine (h.integrable.add (integrable_const (∫ v, f v ∂μ))).congr (ae_of_all _ fun z => ?_)
      exact sub_add_cancel _ _
    have ez : (∫ z,g z ∂μ) = 0 := by
      unfold g
      rw [integral_sub fi (integrable_const _)]
      simp
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (sub i).integrable)]
    have ea (i : Fin n) : (∫ s,g (s i) ∂sampleLaw μ n) = 0 :=
      (integral_comp_eval (μ:=fun _ : Fin n => μ) (i:=i) (f:=g) hm.aestronglyMeasurable).trans ez
    simp [ea]
lemma riskMeas (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (empRisk (m:=n) ℓ)) := by
  change Measurable (fun p : (Fin n → Z) × W => (∑ i, ℓ p.2 (p.1 i)) / n)
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))


end Mixture
open Mixture

theorem solution {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    [Countable W] [MeasurableSingletonClass W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) (hℓ0 : ∀ w z, 0 ≤ ℓ w z)
    (σ : ℝ≥0) (hσ : ∀ w, HasSubgaussianMGF (fun z => ℓ w z - risk ℓ μ w) (σ ^ 2) μ)
    (m : ℕ) (hm : 0 < m)
    (η : Kernel (Fin m → Fin n → Z) (W × Fin m × Bool)) [IsMarkovKernel η]
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : InfoGen.Expected.mutualInfo (((Measure.pi (fun _ : Fin m => sampleLaw μ n)) ⊗ₘ η).map
        (fun p => ((fun t => empRiskVec ℓ (p.1 t)), p.2))) ≤ ENNReal.ofReal ε) :
    ∫ p, sgn p.2.2.2 * (empRisk ℓ (p.1 p.2.2.1) p.2.1 - risk ℓ μ p.2.1)
        ∂((Measure.pi (fun _ : Fin m => sampleLaw μ n)) ⊗ₘ η) ≤
      Real.sqrt (2 * (σ : ℝ) ^ 2 * ε / n) := by
  let D := sampleLaw μ n
  have dprob : IsProbabilityMeasure D := by unfold D sampleLaw;infer_instance
  let R := Measure.pi (fun _ : Fin m => D)
  have rp : IsProbabilityMeasure R := by unfold R;infer_instance
  let J := R ⊗ₘ η
  have jp : IsProbabilityMeasure J := by unfold J;infer_instance
  let vec := fun s : Fin m → Fin n → Z => fun t => empRiskVec ℓ (s t)
  let F := fun p : (Fin m → Fin n → Z) × (W × Fin m × Bool) => (vec p.1,p.2)
  have vm : Measurable vec := by
    refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ fun w => ?_)
    change Measurable (fun s : Fin m → Fin n → Z => (∑ j, ℓ w (s i j)) / n)
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun j _ =>
      hℓ.comp (measurable_const.prodMk ((measurable_pi_apply j).comp (measurable_pi_apply i)))
  have fm : Measurable F := (vm.comp measurable_fst).prodMk measurable_snd
  let P := J.map F
  have pp : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map fm.aemeasurable
  have fst : P.fst = R.map vec := by
    change (J.map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst fm]
    change J.map (vec ∘ Prod.fst) = _
    rw [← Measure.map_map vm measurable_fst]
    change (R ⊗ₘ η).fst.map vec = _
    rw [Measure.fst_compProd]
  let g := fun p : (Fin m → W → ℝ) × (W × Fin m × Bool) =>
    sgn p.2.2.2 * (p.1 p.2.2.1 p.2.1 - risk ℓ μ p.2.1)
  have gm : Measurable g := by
    apply measurable_from_prod_countable_left
    rintro ⟨w,i,b⟩
    change Measurable (fun v : Fin m → W → ℝ => sgn b * (v i w - risk ℓ μ w))
    fun_prop
  have sub : HasSubgaussianMGF g (σ^2/n) (P.fst.prod P.snd) := by
    rw [fst]
    have : IsProbabilityMeasure (R.map vec) := Measure.isProbabilityMeasure_map vm.aemeasurable
    apply mix _ _ _ gm
    rintro ⟨w,i,b⟩
    apply Mixture.push vm (gm.comp measurable_prodMk_right)
    let l := fun s : Fin n → Z => empRisk ℓ s w - risk ℓ μ w
    have fixed : HasSubgaussianMGF l (σ^2/n) D :=
      (single μ hn (ℓ w) (hℓ.comp measurable_prodMk_left) σ (hσ w)).1
    have pr := measurePreserving_eval (fun _ : Fin m => D) i
    have sub' : HasSubgaussianMGF (fun s => l (s i)) (σ^2/n) R :=
      HasSubgaussianMGF.of_map pr.measurable.aemeasurable (X:=l) (by rw [pr.map_eq];exact fixed)
    change HasSubgaussianMGF (fun s => sgn b * l (s i)) _ R
    cases b
    · simpa [sgn,Pi.neg_def] using sub'.neg
    · simpa [sgn] using sub'
  have hi : klDiv P (P.fst.prod P.snd) ≤ ENNReal.ofReal ε := hε
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  have r := (transfer sub hfin).2
  rw [show P = J.map F from rfl] at r
  rw [integral_map fm.aemeasurable gm.aestronglyMeasurable] at r
  refine (le_abs_self _).trans (r.trans (Real.sqrt_le_sqrt ?_))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rw [ENNReal.toReal_ofReal hε0] at hreal
  rw [NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast]
  exact (mul_le_mul_of_nonneg_left hreal (show 0 ≤ 2*((σ:ℝ)^2/n) by positivity)).trans_eq (by ring)

end
