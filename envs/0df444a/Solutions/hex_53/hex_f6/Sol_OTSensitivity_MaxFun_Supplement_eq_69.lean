-- Prove2me | solution 1 for OTSensitivity.MaxFun.Supplement.eq_69
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:51.255562+00:00
-- url     : https://prove2.me/submissions/94ff0ba9-21f0-4869-8971-92e41cfc64e7

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_99.hex_d2.Def_OTSensitivity_MaxFun_Setting
import Definitions.hex_7c.hex_40.Def_OTSensitivity_MaxFun_Supplement_Entropic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open OTSensitivity
open OTSensitivity.MaxFun
open OTSensitivity.MaxFun.Supplement

/-- (69), p. 36: on a Dirac target the entropic cost is the classical one,
`K_ε(ν, δ_{y'}) = K(ν, δ_{y'}) = ∫ k(y, y') dν(y)`, for every `ε ≥ 0`. -/
theorem solution {𝒴 : Type*} [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : OTSensitivity.MaxFun.IsCost k) (ε : ℝ≥0)
    (ν : Measure 𝒴) [IsProbabilityMeasure ν] (y' : 𝒴) :
    entropicTransportCost k ε ν (Measure.dirac y') =
        RWPI.SqrtLasso.transportCost k ν (Measure.dirac y') ∧
      RWPI.SqrtLasso.transportCost k ν (Measure.dirac y') = ∫⁻ y, k y y' ∂ν := by
        have hkm : Measurable (Function.uncurry k) := hk.1.measurable
        have hiff : ∀ π : Measure (𝒴 × 𝒴),
            (IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = Measure.dirac y') ↔
              π = ν.prod (Measure.dirac y') := by
          intro π
          constructor
          · rintro ⟨hP, h1, h2⟩
            have hae : ∀ᵐ p ∂π, p.2 = y' := by
              have h0 : ∀ᵐ y ∂(π.map Prod.snd), y = y' := by
                rw [h2, ae_dirac_eq]; exact Filter.eventually_pure.2 rfl
              exact ae_of_ae_map measurable_snd.aemeasurable h0
            have hid : π = π.map (fun p => (p.1, y')) := by
              conv_lhs => rw [← Measure.map_id (μ := π)]
              apply Measure.map_congr
              filter_upwards [hae] with p hp
              ext <;> simp [hp]
            rw [Measure.prod_dirac, ← h1, Measure.map_map (by fun_prop) measurable_fst]
            exact hid
          · rintro rfl
            refine ⟨inferInstance, ?_, ?_⟩
            · simp
            · simp
        have hval : ∫⁻ w, k w.1 w.2 ∂(ν.prod (Measure.dirac y')) = ∫⁻ y, k y y' ∂ν := by
          rw [Measure.prod_dirac]
          change ∫⁻ w, Function.uncurry k w ∂(Measure.map (fun x => (x, y')) ν) = _
          exact lintegral_map hkm (by fun_prop : Measurable fun x : 𝒴 => (x, y'))
        have hT : RWPI.SqrtLasso.transportCost k ν (Measure.dirac y') = ∫⁻ y, k y y' ∂ν := by
          unfold RWPI.SqrtLasso.transportCost
          apply le_antisymm
          · rw [← hval]
            exact iInf₂_le (ν.prod (Measure.dirac y')) ((hiff _).2 rfl)
          · refine le_iInf₂ fun π hπ => ?_
            rw [(hiff π).1 hπ, hval]
        have hE : entropicTransportCost k ε ν (Measure.dirac y') = ∫⁻ y, k y y' ∂ν := by
          unfold entropicTransportCost
          apply le_antisymm
          · refine (iInf₂_le (ν.prod (Measure.dirac y')) ((hiff _).2 rfl)).trans ?_
            rw [hval, InformationTheory.klDiv_self, mul_zero, add_zero]
          · refine le_iInf₂ fun π hπ => ?_
            rw [(hiff π).1 hπ, hval]
            exact le_self_add
        exact ⟨hE.trans hT.symm, hT⟩
