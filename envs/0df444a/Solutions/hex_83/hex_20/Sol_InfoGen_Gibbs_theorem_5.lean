-- Prove2me | solution 1 for InfoGen.Gibbs.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:21:07.438757+00:00
-- url     : https://prove2.me/submissions/20937ede-567e-4acf-8c28-c3d554187492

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
lemma riskMeas (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (empRisk (m:=n) ℓ)) := by
  change Measurable (fun p : (Fin n → Z) × W => (∑ i, ℓ p.2 (p.1 i)) / n)
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))


lemma expCost (Q : Measure W) [IsProbabilityMeasure Q] (f : W → ℝ)
    (hm : Measurable f) (hf : ∀ w, 0 ≤ f w) (β : ℝ) (hβ : 0 < β) :
    Integrable (fun w => exp (-β * f w)) Q := by
  apply bounded Q (measurable_const.mul hm |>.exp)
  exact fun w => ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (hf w))⟩

def cost (Q : Measure W) (f : W → ℝ) (β : ℝ) (P : Measure W) :=
  (∫⁻ w, ENNReal.ofReal (f w) ∂P) + ENNReal.ofReal (1 / β) * klDiv P Q

lemma optimum (Q : Measure W) [IsProbabilityMeasure Q] (f : W → ℝ)
    (hm : Measurable f) (hf : ∀ w, 0 ≤ f w) (β : ℝ) (hβ : 0 < β) :
    let G := Q.tilted (fun x => -β * f x)
    ∀ P : Measure W, IsProbabilityMeasure P →
      cost Q f β G ≤ cost Q f β P ∧ (cost Q f β P ≤ cost Q f β G → P = G) := by
  let g := fun x => -β * f x
  let G := Q.tilted g
  have he : Integrable (fun x => exp (g x)) Q := expCost Q f hm hf β hβ
  have gp : IsProbabilityMeasure G := isProbabilityMeasure_tilted he
  have fi : Integrable f G := by
    apply (integrable_tilted_iff he f).mpr
    simp only [smul_eq_mul]
    apply Integrable.of_bound (((measurable_const.mul hm).exp).mul hm).aestronglyMeasurable (1/β)
    apply ae_of_all
    intro w
    simp only [Pi.mul_apply,g,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (hf w))]
    rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),← mul_div_assoc,mul_one,le_div_iff₀ hβ]
    linarith [Real.add_one_le_exp (β*f w)]
  have ac : G ≪ Q := tilted_absolutelyContinuous _ _
  let N := ∫ x,exp (g x) ∂Q
  have ae : llr G Q =ᵐ[G] fun x => -β * f x - log N := ac.ae_le (log_rnDeriv_tilted_left_self he)
  have ii : Integrable (llr G Q) G := ((fi.const_mul (-β)).sub (integrable_const _)).congr ae.symm
  have pos (P : Measure W) : 0 ≤ᵐ[P] f := ae_of_all _ hf
  have cg : cost Q f β G ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨((hasFiniteIntegral_iff_ofReal (pos G)).mp fi.2).ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (klDiv_ne_top ac ii)⟩
  have per (P : Measure W) [IsProbabilityMeasure P] (hc : cost Q f β P ≠ ⊤) :
      klDiv P G ≠ ⊤ ∧ (klDiv P G).toReal = β * (cost Q f β P).toReal + log N := by
    obtain ⟨left,right⟩ := ENNReal.add_ne_top.mp hc
    have hk : klDiv P Q ≠ ⊤ := fun e => right (ENNReal.mul_eq_top.mpr
      (.inl ⟨(ENNReal.ofReal_pos.mpr (by positivity)).ne',e⟩))
    have fp : Integrable f P :=
      ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (pos P)).mpr (lt_top_iff_ne_top.mpr left)⟩
    obtain ⟨ap,ip⟩ := klDiv_ne_top_iff.mp hk
    have ag : P ≪ G := ap.trans (absolutelyContinuous_tilted he)
    refine ⟨klDiv_ne_top ag (integrable_llr_tilted_right ap (fp.const_mul (-β)) ip he),?_⟩
    have a := integral_llr_tilted_right ap (fp.const_mul (-β)) he ip
    rw [← toReal_klDiv_of_measure_eq ag (by simp),← toReal_klDiv_of_measure_eq ap (by simp),
      integral_const_mul] at a
    rw [a,cost,ENNReal.toReal_add left right,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),← integral_eq_lintegral_of_nonneg_ae (pos P) fp.1]
    unfold N g
    field_simp
    <;> ring
  have gh := (per G cg).2
  rw [klDiv_eq_zero_iff.mpr (rfl : G=G), ENNReal.toReal_zero] at gh
  intro _ P hp
  by_cases hc : cost Q f β P = ⊤
  · rw [hc]
    exact ⟨le_top,fun h => (cg (top_unique h)).elim⟩
  obtain ⟨hk,eq⟩ := per P hc
  rw [← ENNReal.toReal_le_toReal cg hc,← ENNReal.toReal_le_toReal hc cg]
  have nn : 0 ≤ (klDiv P G).toReal := ENNReal.toReal_nonneg
  constructor
  · apply le_of_mul_le_mul_left _ hβ
    linarith
  · intro heq
    apply klDiv_eq_zero_iff.mp
    have hz : (klDiv P G).toReal = 0 := by linarith [mul_le_mul_of_nonneg_left heq hβ.le]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right hk

end FreeEnergy
open FreeEnergy

theorem solution {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ0 : ∀ w z, 0 ≤ ℓ w z)
    (Q : Measure W) [IsProbabilityMeasure Q]
    (β : ℝ) (hβ : 0 < β) :
    IsMarkovKernel (gibbsKernel (n := n) ℓ Q β) ∧
    (∀ s : Fin n → Z, gibbsKernel ℓ Q β s = Q.tilted (fun w => -β * empRisk ℓ s w)) ∧
    (∀ κ : Kernel (Fin n → Z) W, IsMarkovKernel κ →
      relaxedObjective ℓ μ Q β (gibbsKernel (n := n) ℓ Q β) ≤
        relaxedObjective ℓ μ Q β κ) ∧
    (∀ s : Fin n → Z, ∀ P : Measure W, IsProbabilityMeasure P →
      (∫⁻ w, ENNReal.ofReal (empRisk ℓ s w) ∂P) + ENNReal.ofReal (1 / β) * klDiv P Q ≤
        (∫⁻ w, ENNReal.ofReal (empRisk ℓ s w) ∂(gibbsKernel ℓ Q β s)) +
          ENNReal.ofReal (1 / β) * klDiv (gibbsKernel ℓ Q β s) Q →
      P = gibbsKernel ℓ Q β s) := by
  let G : Kernel (Fin n → Z) W := gibbsKernel ℓ Q β
  let F : (Fin n → Z) → W → ℝ := empRisk ℓ
  let H := fun s w => exp (-β * F s w)
  let N := fun s => ∫ x, H s x ∂Q
  have fm : Measurable (Function.uncurry F) := riskMeas ℓ hℓ
  have fb (s) (w) : 0 ≤ F s w := div_nonneg (Finset.sum_nonneg fun i _ => hℓ0 w (s i)) (by positivity)
  have ms (s) : Measurable (F s) := fm.comp measurable_prodMk_left
  have mh : Measurable (Function.uncurry H) := (measurable_const.mul fm).exp
  have mn : Measurable N := (StronglyMeasurable.integral_prod_right
    (ν:=Q) (f:=H) mh.stronglyMeasurable).measurable
  have kg (s) : G s = Q.tilted (fun x => -β * F s x) := by
    have meas : Measurable (Function.uncurry (fun s x => ENNReal.ofReal (H s x / N s))) :=
      (mh.div (mn.comp measurable_fst)).ennreal_ofReal
    exact Kernel.withDensity_apply (Kernel.const _ Q) meas s
  have gp (s) : IsProbabilityMeasure (G s) := by
    rw [kg]
    exact isProbabilityMeasure_tilted (expCost Q (F s) (ms s) (fb s) β hβ)
  have mark : IsMarkovKernel G := ⟨gp⟩
  refine ⟨mark,kg,?_,?_⟩
  · intro κ mκ
    apply lintegral_mono
    intro s
    change cost Q (F s) β (G s) ≤ cost Q (F s) β (κ s)
    rw [kg]
    exact (optimum Q (F s) (ms s) (fb s) β hβ (κ s) (by infer_instance)).1
  · intro s P hp h
    change cost Q (F s) β P ≤ cost Q (F s) β (G s) at h
    change P = G s
    rw [kg] at h ⊢
    exact (optimum Q (F s) (ms s) (fb s) β hβ P hp).2 h

end
