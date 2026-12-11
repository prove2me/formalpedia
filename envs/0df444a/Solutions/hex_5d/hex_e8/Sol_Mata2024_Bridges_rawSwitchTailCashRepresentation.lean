-- Prove2me | solution 1 for Mata2024.Bridges.rawSwitchTailCashRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:40:40.729332+00:00
-- url     : https://prove2.me/submissions/bcbdaec9-0a39-4f2a-8159-72c8ece25138

import Theorems.hex_23.hex_de.Thm_Mata2024_Bridges_rawHazardDiscountEvaluation
import Theorems.hex_52.hex_9f.Thm_Mata2024_Bridges_rawHazardRegulatorCash
import Theorems.hex_27.hex_4d.Thm_Mata2024_Bridges_switchShiftedDiscount
import Theorems.hex_36.hex_33.Thm_Mata2024_Bridges_switchDiscountBound
import Theorems.hex_52.hex_27.Thm_Mata2024_Bridges_stieltjesDiscountedTailSplit
import Theorems.hex_4a.hex_5f.Thm_Mata2024_Bridges_stieltjesTailPolicyMeasure
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (Y : Ω→C×U) (Ξ : Ω→U)
    (O : ℝ≥0×U→E) (hmO : Measurable O)
    (hOld : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      O (t,(Y ω).2) = S.H (S.hold 0 ω+t) ω)
    (hNew : ∀ᵐ ω ∂S.Pmap j, ∀ t,O (t,Ξ ω) = S.H t ω)
    (A : ℝ≥0→Ω→ℝ) (B : ℝ≥0×(C×U)→ℝ) (hmB : Measurable B)
    (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hB : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      B (t,Y ω) = A (S.hold 0 ω+t) ω-leftLim (fun s : ℝ => A s.toNNReal ω) (S.hold 0 ω:ℝ)) :
    ∃ G : C×U→ℝ≥0∞, Measurable G ∧
      (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
        let D (t : ℝ) := ENNReal.ofReal (discount S t.toNNReal ω)
        let T := S.hold 0 ω
        (∫⁻ t,D t ∂pathMeasure (fun t => A t ω)) =
          (∫⁻ t in Ico (0:ℝ) (T:ℝ),ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun t => A t ω)) +
            ENNReal.ofReal (Real.exp (-S.q i*(T:ℝ)))*G (Y ω)) ∧
      (∀ c : C,
        (∀ᵐ ω ∂S.Pmap j, Monotone (fun t => B (t,c,Ξ ω)) ∧ 0 ≤ B (0,c,Ξ ω) ∧
          ∀ t, ContinuousWithinAt (fun s => B (s,c,Ξ ω)) (Ici t) t) →
        (∫⁻ ω,G (c,Ξ ω) ∂S.Pmap j) = switchNPV S j (fun t ω => B (t,c,Ξ ω))) := by
  obtain ⟨a,b,ha,hkBound,hDisc⟩ := Mata2024.Bridges.switchDiscountBound S hS
  haveI : MeasurableSingletonClass E := ⟨fun i => (hS.2.1 {i})⟩
  let k (p : ℝ≥0×(C×U)) := S.q (O (p.1,p.2.2))
  have hk : Measurable k := (measurable_of_countable S.q).comp
    (hmO.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  obtain ⟨G,hmG,hG⟩ := Mata2024.Bridges.rawHazardRegulatorCash k B hk hmB a b ha (fun _ => hkBound _)
  refine ⟨G,hmG,?_,?_⟩
  · filter_upwards [hOld,hA,hB,hDisc i,hS.2.2.2.2.2.2.1 i,
      Mata2024.Bridges.switchShiftedDiscount S hS i] with ω ho hA hB hD hSt hShift
    intro hj
    let T := S.hold 0 ω
    let F (t : ℝ≥0) := A t ω
    let l := leftLim (fun s : ℝ => F s.toNNReal) (T:ℝ)
    let L (t : ℝ≥0) := F (T+t)-l
    let K (s : ℝ) := ENNReal.ofReal (Real.exp (-(∫ v in (0:ℝ)..(s.toNNReal:ℝ),k (v.toNNReal,Y ω))))
    let D (s : ℝ) := ENNReal.ofReal (discount S s.toNNReal ω)
    have hT : 0 < T := (hSt.2.1 0).1
    have H := Mata2024.Bridges.stieltjesTailPolicyMeasure F hA.1 hA.2.1 hA.2.2 T hT
    have eB : (fun t => B (t,Y ω)) = L := funext (hB hj)
    have hK : Measurable K :=
      ENNReal.measurable_ofReal.comp
        ((Mata2024.Bridges.rawHazardDiscountEvaluation k hk).comp
          (measurable_real_toNNReal.prodMk measurable_const))
    let g (t : ℝ) := S.q (S.H t.toNNReal ω)
    have hloc : LocallyIntegrable g volume := by
      apply locallyIntegrable_iff.mpr
      intro I hI
      haveI : IsFiniteMeasure (volume.restrict I) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hI.measure_lt_top⟩
      exact Integrable.of_bound hD.1.aestronglyMeasurable b (ae_of_all _ fun t => by
        have h := hkBound (S.H t.toNNReal ω)
        rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans h.1)]
        exact h.2)
    have hmD : Measurable D := ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((intervalIntegral.continuous_primitive
          (fun s t => intervalIntegrable_iff.mpr (hloc.integrableOn_isCompact isCompact_uIcc |>.mono_set uIoc_subset_uIcc))
          0).neg.measurable.comp (measurable_coe_nnreal_real.comp measurable_real_toNNReal)))
    have hDisc (s : ℝ) (hs : 0 ≤ s) : D ((T:ℝ)+s) = D T*K s := by
      have he : ((T:ℝ)+s).toNNReal = T+s.toNNReal := by
        apply NNReal.coe_injective
        rw [NNReal.coe_add,Real.coe_toNNReal _ (add_nonneg T.coe_nonneg hs),Real.coe_toNNReal _ hs]
      have hKo (t : ℝ) : k (t.toNNReal,Y ω) = S.q (S.H (T+t.toNNReal) ω) := by
        unfold k
        rw [ho hj t.toNNReal]
      unfold D K
      rw [he,hShift.2 s.toNNReal,Real.toNNReal_coe,hShift.1 T le_rfl]
      simp_rw [hKo]
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have he := Mata2024.Bridges.stieltjesDiscountedTailSplit F hA.1 hA.2.1 hA.2.2
      T hT D K hmD hK hDisc
    have hGE := hG (Y ω) (eB ▸ H.1) (by change 0 ≤ (fun t => B (t,Y ω)) 0; rw [eB]; exact H.2.1)
      (eB ▸ H.2.2.1)
    change G (Y ω) = ∫⁻ t,K t ∂pathMeasure (fun s => B (s,Y ω)) at hGE
    rw [eB] at hGE
    change (∫⁻ t,D t ∂pathMeasure F) = _
    rw [he,← hGE]
    congr 1
    · apply setLIntegral_congr_fun measurableSet_Ico
      intro s hs
      have hb₀ : s.toNNReal ≤ T := by rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hs.1]; exact hs.2.le
      change ENNReal.ofReal (discount S s.toNNReal ω) = _
      rw [hShift.1 _ hb₀,Real.coe_toNNReal _ hs.1]
    · change ENNReal.ofReal (discount S (T:ℝ).toNNReal ω)*_ = _
      rw [Real.toNNReal_coe,hShift.1 _ le_rfl]
  · intro c h
    unfold switchNPV
    apply lintegral_congr_ae
    filter_upwards [h,hNew] with ω hp ho
    have H := hG (c,Ξ ω) hp.1 hp.2.1 hp.2.2
    rw [H]
    apply lintegral_congr
    intro t
    change ENNReal.ofReal (Real.exp (-(∫ s in (0:ℝ)..(t.toNNReal:ℝ),S.q (O (s.toNNReal,Ξ ω))))) = _
    simp only [ho,discount]
