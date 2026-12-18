-- Prove2me | solution 1 for ProphetLDP.ratio_one_agent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:27:01.77328+00:00
-- url     : https://prove2.me/submissions/1ed2a329-0940-4043-a9d6-269f8e6104cd

import Definitions.hex_2e.hex_86.Def_ProphetLDP_L
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
open MeasureTheory ProbabilityTheory ProphetLDP
open scoped NNReal ENNReal

private lemma post_mean {Ω : Type} [MeasurableSpace Ω] (F : Measure ℝ≥0) (hF : IsValueLaw F)
    (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] :
    (∫⁻ p, ENNReal.ofReal (posteriorMean F Q p) ∂(F ⊗ₘ Q)) = mean F := by
  haveI : IsProbabilityMeasure F := hF.1
  let X := fun p : ℝ≥0 × Ω => (p.1 : ℝ)
  have hx : Measurable X := by dsimp [X]; fun_prop
  have h0 : 0 ≤ᵐ[F ⊗ₘ Q] X := ae_of_all _ fun p => p.1.2
  have hmean : (∫⁻ p, ENNReal.ofReal (X p) ∂(F ⊗ₘ Q)) = mean F := by
    rw [Measure.lintegral_compProd (f := fun p => ENNReal.ofReal (X p)) (ENNReal.measurable_ofReal.comp hx)]
    simp [X, mean]
  have hi : Integrable X (F ⊗ₘ Q) := by
    refine ⟨hx.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    convert! hmean.trans_lt hF.2.lt_top using 1
    congr 1
    ext p
    simp [X, Real.enorm_eq_ofReal_abs]
  unfold posteriorMean
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp (condExp_nonneg h0),
    integral_condExp (Measurable.comap_le measurable_snd),
    ofReal_integral_eq_lintegral_ofReal hi h0]
  exact hmean

private lemma constant_private (ε : ℝ) (he : 0 ≤ ε) :
    IsLDP ε (Kernel.const ℝ≥0 (Measure.dirac true)) := by
  refine ⟨inferInstance, fun x x' S _ => ?_⟩
  have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr he)
  simpa [Kernel.const_apply] using mul_le_mul_left h (Measure.dirac true S)

private lemma one_values (ε : ℝ) (he : 0 ≤ ε) (F : Fin 1 → Measure ℝ≥0) (hF : InClass F) :
    W ε F = mean (F 0) ∧ Lε ε F = mean (F 0) := by
  haveI (i : Fin 1) : IsProbabilityMeasure (F i) := (hF i).1
  let Qc := fun (_ : Fin 1) => Kernel.const ℝ≥0 (Measure.dirac true)
  have hc : ∀ i, IsLDP ε (Qc i) := fun _ => constant_private _ he
  have marginal {Ω : Type} [MeasurableSpace Ω] (Q : Fin 1 → Kernel ℝ≥0 Ω) (h : ∀ i, IsLDP ε (Q i)) :
      (∫⁻ ω : Fin 1 → ℝ≥0 × Ω, ((ω 0).1 : ℝ≥0∞) ∂runLaw F Q) = mean (F 0) := by
    haveI (i : Fin 1) : IsMarkovKernel (Q i) := (h i).1
    unfold runLaw
    apply ((measurePreserving_eval (fun i => F i ⊗ₘ Q i) 0).lintegral_comp (measurable_coe_nnreal_ennreal.comp measurable_fst)).trans
    rw [Measure.lintegral_compProd (measurable_coe_nnreal_ennreal.comp measurable_fst)]
    simp [mean]
  have lval {Ω : Type} [MeasurableSpace Ω] (Q : Fin 1 → Kernel ℝ≥0 Ω) (h : ∀ i, IsLDP ε (Q i)) :
      L F Q = mean (F 0) := by
    haveI (i : Fin 1) : IsMarkovKernel (Q i) := (h i).1
    unfold L runLaw
    simp only [iSup_unique, Fin.default_eq_zero]
    have hm : Measurable (posteriorMean (F 0) (Q 0)) :=
      stronglyMeasurable_condExp.measurable.mono (Measurable.comap_le measurable_snd) le_rfl
    exact ((measurePreserving_eval (fun i => F i ⊗ₘ Q i) 0).lintegral_comp
      (ENNReal.measurable_ofReal.comp hm)).trans (post_mean _ (hF 0) _)
  constructor
  · apply le_antisymm
    · unfold W Wvec
      refine iSup_le fun Ω => iSup_le fun m => iSup_le fun Q => iSup_le fun h => iSup_le fun τ => iSup_le fun _ => ?_
      apply le_trans _ (marginal Q h).le
      apply lintegral_mono
      intro ω
      simp [stopped]
      split <;> simp
    · let τ := fun (_ : Fin 1 → ℝ≥0 × Bool) => ((0 : Fin 1) : WithTop (Fin 1))
      have ht : IsStoppingRule (fun i (ω : Fin 1 → ℝ≥0 × Bool) => (ω i).2) τ := by
        intro i
        have : i = 0 := Subsingleton.elim _ _
        simp [τ,this]
      unfold W Wvec
      refine le_iSup_of_le Bool (le_iSup_of_le _ (le_iSup_of_le Qc (le_iSup_of_le hc
        (le_iSup_of_le τ (le_iSup_of_le ht ?_)))))
      rw [← marginal Qc hc]
      simp [stopValue, stopped, τ]
  · unfold Lε
    apply le_antisymm
    · exact iSup_le fun _ => iSup_le fun _ => iSup_le fun Q => iSup_le fun h => (lval Q h).le
    · exact le_iSup_of_le Bool (le_iSup_of_le _ (le_iSup_of_le Qc (le_iSup_of_le hc (lval Qc hc).ge)))

theorem solution (ε : ℝ) (hε : 0 ≤ ε) : ratioInf 1 (W ε) (Lε ε) = 1 := by
  apply le_antisymm
  · let F := fun (_ : Fin 1) => Measure.dirac (1 : ℝ≥0)
    have hf : InClass F := fun _ => ⟨inferInstance, by simp [F]⟩
    obtain ⟨hw,hl⟩ := one_values ε hε F hf
    have hm : mean (F 0) = 1 := by simp [mean,F]
    refine iInf_le_of_le F (iInf_le_of_le hf (iInf_le_of_le (by simp [hl,hm]) ?_))
    simp [hw,hl,hm]
  · refine le_iInf fun F => le_iInf fun hf => le_iInf fun hpos => ?_
    obtain ⟨hw,hl⟩ := one_values ε hε F hf
    rw [hl] at hpos
    simp [hl,hw,ENNReal.div_self hpos (hf 0).2]
