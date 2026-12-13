-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedBVStoppedFutureLaw
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:45:37.607648+00:00
-- url     : https://prove2.me/submissions/105a88d7-82b9-4429-a92d-93071d3b7a0d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_7c.hex_9e.Thm_RefractedLevy2010_Bridges_canonicalBVRefractionFamily
import Theorems.hex_b5.hex_29.Thm_RefractedLevy2010_Bridges_rightContinuousProgressive
import Theorems.hex_f3.hex_35.Thm_RefractedLevy2010_Bridges_extendedStoppedFutureProduct
import Theorems.hex_fa.hex_a9.Thm_RefractedLevy2010_Bridges_liftFutureProductToSubtype
import Theorems.hex_e0.hex_b0.Thm_RefractedLevy2010_Bridges_refractedRestartRestrictedLaw
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) :
    ∃ (S : Set (ℝ≥0 → ℝ)) (Q : Measure S) (J : Ω → S)
      (V : ℝ → ℝ≥0 → S → ℝ),
      Measurable J ∧ Q = P.map J ∧
      (∀ ω t, (J ω).1 t = X.X t ω) ∧
      Measurable (fun p : ℝ × ℝ≥0 × S => V p.1 p.2.1 p.2.2) ∧
      (∀ᵐ i ∂Q, ∀ (y : ℝ) (t : ℝ≥0), V y t i = y+i.1 t -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < V y s.toNNReal i then (1 : ℝ) else 0)) ∧
      ∀ (x : ℝ) (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        let B := fun ω => ((T ω).toNNReal,stoppedValue U T ω)
        (P.restrict A).map (fun ω => (B ω,fun s : ℝ≥0 => U ((T ω).toNNReal+s) ω)) =
          (((P.restrict A).map B).prod Q).map
            (fun z : (ℝ≥0 × ℝ) × S => (z.1,fun s : ℝ≥0 => V z.1.2 s z.2)) := by
  letI := X.isProbability
  obtain ⟨S,Q,J,V,hJ,hQ,hJX,hS,hV,hVe⟩ := Bridges.canonicalBVRefractionFamily X δ b hδ hBV
  haveI : IsFiniteMeasure Q := hQ ▸ Measure.isFiniteMeasure_map P J
  refine ⟨S,Q,J,V,hJ,hQ,hJX,hV,hVe,?_⟩
  intro x U hU T hT A hA hAfin
  let μ := P.restrict A
  haveI : IsFiniteMeasure μ := inferInstance
  let τ (ω : Ω) := (T ω).toNNReal
  let B (ω : Ω) := (τ ω,stoppedValue U T ω)
  let Y (ω : Ω) (s : ℝ≥0) := X.X (τ ω+s) ω-X.X (τ ω) ω
  let Jτ (ω : Ω) : S := ⟨Y ω,hS ω (τ ω)⟩
  have hτm : Measurable τ := hT.measurable.ennreal_toNNReal.mono hT.measurableSpace_le le_rfl
  have hX := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hYm : Measurable Y := measurable_pi_lambda _ fun t =>
    (hX.comp ((hτm.add_const t).prodMk measurable_id)).sub
      (hX.comp (hτm.prodMk measurable_id))
  have hJτ : Measurable Jτ := hYm.subtype_mk
  have hB : Measurable[hT.measurableSpace] B := hT.measurable.ennreal_toNNReal.prodMk
    (measurable_stoppedValue (Bridges.rightContinuousProgressive 𝓕 U hU.1 hU.2.1.2.1) hT)
  have hBm : Measurable B := hB.mono hT.measurableSpace_le le_rfl
  have hQY : Q.map (Subtype.val : S → (ℝ≥0 → ℝ)) = P.map (fun ω t => X.X t ω) := by
    rw [hQ,Measure.map_map measurable_subtype_coe hJ]
    congr 1
    funext ω t
    exact hJX ω t
  have hProd := Bridges.extendedStoppedFutureProduct X T hT A hA hAfin B hB
  change μ.map (fun ω => (B ω,(Jτ ω).1)) = (μ.map B).prod (P.map (fun ω t => X.X t ω)) at hProd
  rw [← hQY] at hProd
  have hProd' := Bridges.liftFutureProductToSubtype μ S Q B Jτ hBm hJτ hProd
  have hMarg : μ.map Jτ = ((μ.map B) univ) • Q := by
    have H := congrArg (fun M : Measure ((ℝ≥0 × ℝ) × S) => M.map Prod.snd) hProd'
    rwa [Measure.map_map measurable_snd (hBm.prodMk hJτ),Measure.map_snd_prod] at H
  have hV' : ∀ᵐ i ∂(μ.map Jτ), ∀ (y : ℝ) (t : ℝ≥0), V y t i = y+i.1 t -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < V y s.toNNReal i then (1 : ℝ) else 0) := by
    rw [hMarg]
    exact Measure.smul_absolutelyContinuous.ae_le hVe
  have hRest := Bridges.refractedRestartRestrictedLaw X δ b x hδ.1.le U hU
    μ ((Measure.restrict_le_self (s := A)).absolutelyContinuous) τ Jτ hJτ
    (fun t i => i.1 t) (fun _ _ => rfl) V hV hV'
  let Φ (z : (ℝ≥0 × ℝ) × S) := (z.1,fun s : ℝ≥0 => V z.1.2 s z.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk (measurable_pi_lambda _ fun s =>
    hV.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd)))
  have hAm : MeasurableSet A := hT.measurableSpace_le _ hA
  change μ.map (fun ω => (B ω,fun s : ℝ≥0 => U (τ ω+s) ω)) =
    (((μ.map B).prod Q).map Φ)
  rw [← hProd',Measure.map_map hΦ (hBm.prodMk hJτ)]
  apply Measure.map_congr
  filter_upwards [hRest,ae_restrict_mem hAm (μ := P)] with ω hω hωA
  have hE : T ω = ((τ ω : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal (hAfin ω hωA).ne).symm
  have hBstate : (B ω).2 = U (τ ω) ω := by
    change U (T ω).untopA ω = _
    have he : (T ω).untopA = τ ω := by
      have hE' : (T ω : WithTop ℝ≥0) = (τ ω : WithTop ℝ≥0) := hE
      rw [hE']
      rfl
    rw [he]
  change (B ω,fun s : ℝ≥0 => U (τ ω+s) ω) = (B ω,fun s : ℝ≥0 => V (B ω).2 s (Jτ ω))
  congr 1
  funext s
  rw [hBstate,hω s]
