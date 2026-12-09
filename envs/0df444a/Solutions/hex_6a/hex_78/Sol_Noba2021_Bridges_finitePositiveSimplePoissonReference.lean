-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveSimplePoissonReference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:39:09.664691+00:00
-- url     : https://prove2.me/submissions/aedd143a-4b1d-4371-b4db-ed878780c175

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_01.hex_40.Thm_simpleSplitMarkedPoissonReferenceV10
import Theorems.hex_d1.hex_18.Thm_Noba2021_Bridges_abstractPoissonPushforward
import Theorems.hex_83.hex_1c.Thm_Noba2021_Bridges_abstractRealPoissonRandomMeasureAdapter
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : ν (Ioi 0)<⊤) :
    let lam := ν.restrict (Ioi 0)
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    let f : ℝ≥0 × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ≥0 => (x:ℝ)) id
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := mΩ
      ∃ (Q : Measure Ω) (hQ : IsProbabilityMeasure Q) (hlam : IsFiniteMeasure lam),
        letI : IsProbabilityMeasure Q := hQ
        letI : IsFiniteMeasure lam := hlam
        ∃ (N : Ω → Measure (ℝ≥0 × ℝ))
          (K : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} Q lam),
          K.N=(fun ω => (N ω).map f) ∧ Measurable N ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q (τ.prod lam) N ∧
          (∀ᵐ ω ∂Q, ∃ A : Set (ℝ≥0 × ℝ),
            (∀ a∈A, 0<a.1 ∧ 0<a.2) ∧ Set.InjOn Prod.fst A ∧
            (∀ s : ℝ≥0, Set.Finite {p : ℝ≥0 × ℝ | p ∈ A ∧ p.1 ≤ s}) ∧
            N ω=Measure.sum (fun a : A => Measure.dirac a.val)) := by
  dsimp only
  let lam : Measure ℝ := ν.restrict (Ioi 0)
  let μ : Measure ℝ := volume.restrict (Ici (0:ℝ))
  let τ : Measure ℝ≥0 := μ.map Real.toNNReal
  let f : ℝ≥0 × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ≥0 => (x:ℝ)) id
  haveI hlam : IsFiniteMeasure lam := ⟨by simpa [lam] using hν⟩
  have hNull : lam (Ioi (0:ℝ))ᶜ = 0 := by
    rw [show lam=ν.restrict (Ioi (0:ℝ)) from rfl, Measure.restrict_apply measurableSet_Ioi.compl,
      compl_inter_self,measure_empty]
  obtain ⟨hτ,Ω,mΩ,Q,hQ,N,hNm,_,_,hK,_,_,_,hpath⟩ :=
    simpleSplitMarkedPoissonReferenceV10 ℝ (0 : Measure ℝ) lam (Ioi 0) measurableSet_Ioi (by simp) hNull
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure Q := hQ
  letI : SigmaFinite τ := hτ
  let A (ω : Ω) := (N ω).restrict (Prod.snd ⁻¹' Ioi 0)
  have hA : Measurable A := Measure.measurable_of_measurable_coe _
    (fun s hs => hK.1.1 s hs)
  have hf1 : Measurable (fun x : ℝ≥0 => (x:ℝ)) := measurable_subtype_coe
  have hf : Measurable f := hf1.prodMap measurable_id
  have hμ : τ.map (fun x : ℝ≥0 => (x:ℝ))=μ := by
    rw [show τ=μ.map Real.toNNReal from rfl,Measure.map_map hf1 measurable_real_toNNReal]
    have hEq : (fun x : ℝ => (Real.toNNReal x:ℝ)) =ᵐ[μ] id :=
      (ae_restrict_mem measurableSet_Ici).mono (fun x hx => Real.coe_toNNReal _ (show 0≤x from hx))
    change μ.map (fun x : ℝ => (Real.toNNReal x:ℝ))=μ
    rw [Measure.map_congr hEq,Measure.map_id]
  have hProd : (τ.prod lam).map f = LevyStochCalc.Poisson.referenceIntensity lam := by
    rw [show f=Prod.map (fun x : ℝ≥0 => (x:ℝ)) id from rfl,← Measure.map_prod_map τ lam hf1 measurable_id,
      hμ,Measure.map_id]
    rfl
  have hK' := Noba2021.Bridges.abstractPoissonPushforward Q (τ.prod lam) A hK f hf
  rw [hProd] at hK'
  obtain ⟨K,hEq⟩ := Noba2021.Bridges.abstractRealPoissonRandomMeasureAdapter Q lam _ hK'
  refine ⟨Ω,mΩ,Q,hQ,hlam,A,K,hEq,hA,hK,?_⟩
  filter_upwards [hpath] with ω ho
  obtain ⟨S,hS,hInj,hFin,hD⟩ := ho
  exact ⟨S,hS,hInj,hFin,hD⟩
