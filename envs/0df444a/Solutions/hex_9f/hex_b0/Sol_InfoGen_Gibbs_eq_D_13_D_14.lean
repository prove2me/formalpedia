-- Prove2me | solution 1 for InfoGen.Gibbs.eq_D_13_D_14
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T23:42:25.789924+00:00
-- url     : https://prove2.me/submissions/669cb89b-2df9-410f-b12a-e9e62c847644

import Mathlib
import Definitions.hex_4d.hex_91.Def_InfoGen_Gibbs_Setting

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory
open InfoGen.Gibbs LearnStability.Characterization Real
noncomputable section
namespace FreeEnergy
set_option maxHeartbeats 1000000
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}
lemma bounded {f : W → ℝ} (Q : Measure W) [IsFiniteMeasure Q]
    (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Integrable f Q :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h w).1]; exact (h w).2)

lemma normalization {f : W → ℝ} (Q : Measure W) [IsFiniteMeasure Q]
    (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (β : ℝ) (hβ : 0 < β) :
    Integrable (fun w => exp (-β * f w)) Q := by
  apply bounded Q (measurable_const.mul hm |>.exp)
  exact fun w => ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (h w).1)⟩

lemma point (Q : Measure W) [IsProbabilityMeasure Q] (f : W → ℝ)
    (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (β : ℝ) (hβ : 0 < β) (w : W) (hw : klDiv (Measure.dirac w) Q ≠ ⊤) :
    let G := Q.tilted (fun w => -β * f w)
    klDiv G Q ≠ ⊤ ∧
    (klDiv G Q).toReal = -β * (∫ x, f x ∂G) - log (∫ x, exp (-β * f x) ∂Q) ∧
    (∫ x, f x ∂G) + 1/β * (klDiv G Q).toReal ≤ f w + 1/β * (klDiv (Measure.dirac w) Q).toReal := by
  let g := fun x => -β * f x
  let G := Q.tilted g
  have he : Integrable (fun x => exp (g x)) Q := normalization Q hm h β hβ
  let : IsProbabilityMeasure G := isProbabilityMeasure_tilted he
  have ac : G ≪ Q := tilted_absolutelyContinuous _ _
  have ae : llr G Q =ᵐ[G] fun x => -β * f x - log (∫ x, exp (g x) ∂Q) :=
    ac.ae_le (log_rnDeriv_tilted_left_self he)
  have gi : Integrable g G := (bounded G hm h).const_mul _
  have ii : Integrable (llr G Q) G := (gi.sub (integrable_const _)).congr ae.symm
  have id : (klDiv G Q).toReal = -β * (∫ x, f x ∂G) - log (∫ x, exp (g x) ∂Q) := by
    rw [toReal_klDiv_of_measure_eq ac (by simp),integral_congr_ae ae,
      integral_sub gi (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
  refine ⟨klDiv_ne_top ac ii,id,?_⟩
  obtain ⟨had,hi⟩ := klDiv_ne_top_iff.mp hw
  have hd := had.trans (absolutelyContinuous_tilted he)
  have a := integral_llr_tilted_right had ((bounded (Measure.dirac w) hm h).const_mul (-β)) he hi
  rw [← toReal_klDiv_of_measure_eq hd (by simp),← toReal_klDiv_of_measure_eq had (by simp),
    integral_const_mul,integral_dirac' f w hm.stronglyMeasurable] at a
  change (∫ x, f x ∂G) + 1/β * (klDiv G Q).toReal ≤ _
  rw [id]
  field_simp
  linarith [show 0 ≤ (klDiv (Measure.dirac w) G).toReal from ENNReal.toReal_nonneg]

lemma riskMeas (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (empRisk (m:=n) ℓ)) := by
  change Measurable (fun p : (Fin n → Z) × W => (∑ i, ℓ p.2 (p.1 i)) / n)
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

omit [MeasurableSpace Z] [MeasurableSpace W] in
lemma riskIcc (ℓ : W → Z → ℝ) (h : ∀ w z, ℓ w z ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (s : Fin n → Z) (w : W) :
    empRisk ℓ s w ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => (h w (s i)).1)) (by positivity),?_⟩
  rw [empRisk,div_le_iff₀ (by positivity)]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h w (s i)).2)

end FreeEnergy
open FreeEnergy

theorem solution {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (Q : Measure W) [IsProbabilityMeasure Q]
    (β : ℝ) (hβ : 0 < β) (w : W)
    (hw : klDiv (Measure.dirac w) Q ≠ ⊤) :
    let J := sampleLaw μ n ⊗ₘ gibbsKernel ℓ Q β
    let D := ∫⁻ s, klDiv (gibbsKernel ℓ Q β s) Q ∂(sampleLaw μ n)
    (∫ p, empRisk ℓ p.1 p.2 ∂J) ≤
      (∫ p, empRisk ℓ p.1 p.2 ∂J) + 1 / β * D.toReal ∧
    (∫ p, empRisk ℓ p.1 p.2 ∂J) + 1 / β * D.toReal ≤
      (∫ s, empRisk ℓ s w ∂(sampleLaw μ n)) +
        1 / β * (klDiv (Measure.dirac w) Q).toReal ∧
    D ≠ ⊤ := by
  let P := sampleLaw μ n
  let G : Kernel (Fin n → Z) W := gibbsKernel ℓ Q β
  let F : (Fin n → Z) → W → ℝ := empRisk ℓ
  let H := fun s w => exp (-β * F s w)
  let N := fun s => ∫ x, H s x ∂Q
  let I := fun s => ∫ x, F s x ∂G s
  let K := fun s => klDiv (G s) Q
  have mp : IsProbabilityMeasure P := by unfold P sampleLaw; infer_instance
  have fm : Measurable (Function.uncurry F) := riskMeas ℓ hℓ
  have fb : ∀ s x, F s x ∈ Set.Icc (0:ℝ) 1 := riskIcc ℓ hℓ01 hn
  have ms (s) : Measurable (F s) := fm.comp measurable_prodMk_left
  have mw : Measurable (fun s => F s w) := fm.comp measurable_prodMk_right
  have mh : Measurable (Function.uncurry H) := (measurable_const.mul fm).exp
  have mn : Measurable N := (StronglyMeasurable.integral_prod_right
    (ν:=Q) (f:=H) mh.stronglyMeasurable).measurable
  have kg (s) : G s = Q.tilted (fun x => -β * F s x) := by
    have meas : Measurable (Function.uncurry (fun s x => ENNReal.ofReal (H s x / N s))) :=
      (mh.div (mn.comp measurable_fst)).ennreal_ofReal
    exact Kernel.withDensity_apply (Kernel.const _ Q) meas s
  have gp (s) : IsProbabilityMeasure (G s) := by
    rw [kg]
    exact isProbabilityMeasure_tilted (normalization Q (ms s) (fb s) β hβ)
  have mark : IsMarkovKernel G := ⟨gp⟩
  have pt (s) : K s ≠ ⊤ ∧ (K s).toReal = -β * I s - log (N s) ∧
      I s + 1/β * (K s).toReal ≤ F s w + 1/β * (klDiv (Measure.dirac w) Q).toReal := by
    unfold I K
    rw [kg]
    exact point Q _ (ms s) (fb s) β hβ w hw
  have mI : Measurable I := (StronglyMeasurable.integral_kernel_prod_right
    (κ:=G) (f:=F) fm.stronglyMeasurable).measurable
  have bI (s) : I s ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun x => (fb s x).1),?_⟩
    simpa [I] using integral_mono (bounded (G s) (ms s) (fb s))
      (integrable_const (1:ℝ)) (show F s ≤ fun _ => 1 from fun x => (fb s x).2)
  have iI := bounded P mI bI
  have iW := bounded P mw (fun s => fb s w)
  have mk : Measurable (fun s => (K s).toReal) := by
    simp_rw [fun s => (pt s).2.1]
    exact (measurable_const.mul mI).sub mn.log
  have ik : Integrable (fun s => (K s).toReal) P := by
    apply Integrable.of_bound mk.aestronglyMeasurable (β + (klDiv (Measure.dirac w) Q).toReal)
    apply ae_of_all
    intro s
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    have h := (pt s).2.2
    field_simp at h
    linarith [mul_nonneg hβ.le (bI s).1,mul_le_mul_of_nonneg_left (fb s w).2 hβ.le]
  have kl : (∫⁻ s, K s ∂P) = ENNReal.ofReal (∫ s, (K s).toReal ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal ik (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    simp_rw [fun s => ENNReal.ofReal_toReal (pt s).1]
  have jb : Integrable (Function.uncurry F) (P ⊗ₘ G) :=
    bounded _ fm (fun p => fb p.1 p.2)
  have je : (∫ p, F p.1 p.2 ∂P ⊗ₘ G) = ∫ s, I s ∂P := Measure.integral_compProd jb
  refine ⟨le_add_of_nonneg_right (by positivity),?_,kl.trans_ne ENNReal.ofReal_ne_top⟩
  have a := integral_mono (iI.add (ik.const_mul (1/β)))
    (iW.add (integrable_const (1/β * (klDiv (Measure.dirac w) Q).toReal)))
    (fun s => (pt s).2.2)
  simp only [Pi.add_apply] at a
  rw [integral_add iI (ik.const_mul _),integral_add iW (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at a
  change (∫ p, F p.1 p.2 ∂P ⊗ₘ G) + 1/β * (∫⁻ s, K s ∂P).toReal ≤ _
  rw [je,kl,ENNReal.toReal_ofReal (integral_nonneg (fun _ => ENNReal.toReal_nonneg))]
  exact a

end
