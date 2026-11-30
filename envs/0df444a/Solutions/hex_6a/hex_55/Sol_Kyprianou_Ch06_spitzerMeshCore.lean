-- Prove2me | solution 1 for Kyprianou.Ch06.spitzerMeshCore
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:53:31.887162+00:00
-- url     : https://prove2.me/submissions/184714ae-77b7-4238-93a7-92127fa24a46

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_5b.hex_c4.Thm_Kyprianou_Ch06_meshSignedProbabilityLaws
import Theorems.hex_c0.hex_19.Thm_Kyprianou_Ch06_levySignProbabilityMeasurable
import Theorems.hex_3b.hex_71.Thm_Kyprianou_Ch06_discountedSignSeriesBridge
import Theorems.hex_e6.hex_2d.Thm_Kyprianou_Ch06_discountedSignIntegralEquivalence
import Theorems.hex_c4.hex_7d.Thm_Kyprianou_Ch06_meshPersistenceCriterion
import Theorems.hex_ea.hex_ea.Thm_Kyprianou_Ch06_persistenceSeriesComparison
import Theorems.hex_72.hex_b5.Thm_Kyprianou_Ch06_spitzerMeshIntegralComparison
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A common discrete-to-continuous Spitzer argument for either sign set:
vanishing fixed-time mesh persistence implies divergence, and irregularity
implies finiteness. The second assertion does not require pathwise openness. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (B : Set Real) (hB : B=Ioi 0 ∨ B=Ici 0) :
    let I := ∫⁻ t in Ioo (0:Real) 1,
      ENNReal.ofReal (1/t)*P {w | X t.toNNReal w∈B} ∂volume
    ((∀ d : NNReal, 0<d →
      Tendsto (fun h : NNReal => P {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B})
        (𝓝[>] (0:NNReal)) (𝓝 0)) → I=⊤) ∧
    (¬ IsRegularFor P X 0 B → I<⊤) := by
  dsimp only
  have hBm : MeasurableSet B := hB.elim (fun h => h ▸ measurableSet_Ioi) (fun h => h ▸ measurableSet_Ici)
  have hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t :=
    hX.2.2.2.2.mono fun w hw t => (hw t).1
  let a (t : Real) := P {w | X t.toNNReal w∈B}
  have ha : Measurable a := levySignProbabilityMeasurable P X hX.1 hRC B hBm
  let f (t : Real) := ENNReal.ofReal (Real.exp (-t))*a t
  have hf : Measurable f := (Real.continuous_exp.measurable.comp measurable_id.neg).ennreal_ofReal.mul ha
  let F (h : Real) := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)
  let b (h : Real) := ∑' n : Nat, (Real.exp (-h))^(n+1)/(n+1:Real)*(a ((n+1:Real)*h)).toReal
  obtain ⟨T,hTfin,hT,hBounds⟩ := meshSignedProbabilityLaws P X hX B hB
  have hF (h : Real) (hh : 0<h) : F h=ENNReal.ofReal (b h) :=
    (discountedSignSeriesBridge (fun n => a ((n+1:Real)*h)) (fun _ => prob_le_one) h hh).1
  have hb (h : Real) (hh : 0<h) : (T h.toNNReal).toReal=Real.exp (-b h) := by
    have he := hT h.toNNReal (Real.toNNReal_pos.mpr hh)
    rw [Real.coe_toNNReal _ hh.le] at he
    convert he using 2
    congr 1
    dsimp [b]
    apply tsum_congr
    intro n
    have ht : (((n+1:Real)*h).toNNReal) = ((n+1:Nat):NNReal)*h.toNNReal := by
      rw [Real.toNNReal_mul (by positivity)]
      congr 1
      push_cast
      simpa [Nat.cast_add] using Real.toNNReal_natCast (n+1)
    simp only [a,ht]
  have hPersistence := meshPersistenceCriterion P X B T hBounds
  have hSeries := persistenceSeriesComparison F (fun h => T h.toNNReal) b hF hb (fun h => hTfin _)
  have hIntegral := spitzerMeshIntegralComparison f hf
  have hDiscount := discountedSignIntegralEquivalence a ha (fun _ => prob_le_one)
  constructor
  · intro h
    exact hDiscount.mp (hIntegral.1 (hSeries.1 (hPersistence.1 h)))
  · intro h
    have hfin := hIntegral.2 (hSeries.2 (hPersistence.2 h))
    exact lt_top_iff_ne_top.mpr (fun hi => hfin.ne (hDiscount.mpr hi))
