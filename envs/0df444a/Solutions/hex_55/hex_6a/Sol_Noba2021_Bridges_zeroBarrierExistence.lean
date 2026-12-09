-- Prove2me | solution 1 for Noba2021.Bridges.zeroBarrierExistence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:51:51.895748+00:00
-- url     : https://prove2.me/submissions/37dc7007-ae26-4eb7-8e4a-dce8ae24361a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_77.Thm_Noba2021_Bridges_adaptedBVModification
import Theorems.hex_2c.hex_43.Thm_Noba2021_Bridges_adaptedVariationFromDyadic
import Theorems.hex_48.hex_5a.Thm_Noba2021_Bridges_zeroBarrierVariationPair
import Theorems.hex_bd.hex_71.Thm_Noba2021_Bridges_zeroBarrierPathJordan
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (x : ℝ)
    (hBV : BV M) : ∃ π : Policy Ω, IsBarrier M 0 x π := by
  obtain ⟨Z,hZa,hZ0,hZ,hZe⟩ := Noba2021.Bridges.adaptedBVModification M hBV
  let V (t : ℝ≥0) (ω : Ω) := variationOnFromTo (fun s => Z s ω) univ 0 t
  let L (t : ℝ≥0) (ω : Ω) := (V t ω + Z t ω)/2 + max x 0
  let R (t : ℝ≥0) (ω : Ω) := (V t ω - Z t ω)/2 + max (-x) 0
  let π : Policy Ω := ⟨L,R⟩
  have hb (ω : Ω) := Noba2021.Bridges.zeroBarrierVariationPair (fun t => Z t ω) x
    (congrFun hZ0 ω) (hZ ω).2 (fun t => ((hZ ω).1 t).1)
  have hVm (t : ℝ≥0) : Measurable[F t] (V t) :=
    @Noba2021.Bridges.adaptedVariationFromDyadic Ω (F t) Z t
      (fun ω s => ((hZ ω).1 s).1) (fun s hs => (hZa s).mono (F.mono hs) le_rfl)
  have hP : IsPolicy (P:=P) (F:=F) π := by
    refine ⟨fun t => ?_,fun t => ?_,Eventually.of_forall (fun ω => ?_)⟩
    · change Measurable[F t] (fun ω => (V t ω+Z t ω)/2 + max x 0)
      exact (((hVm t).add (hZa t)).div_const _).add measurable_const
    · change Measurable[F t] (fun ω => (V t ω-Z t ω)/2 + max (-x) 0)
      exact (((hVm t).sub (hZa t)).div_const _).add measurable_const
    · obtain ⟨hl,hr,hl0,hr0,hlc,hrc,_,_⟩ := hb ω
      exact ⟨hl,hr,hl0,hr0,hlc,hrc⟩
  refine ⟨π,hP,?_⟩
  filter_upwards [hZe] with ω hω
  obtain ⟨hl,hr,hl0,hr0,hlc,hrc,hbal,_⟩ := hb ω
  have hz (t : ℝ≥0) : reserve M x π t ω = 0 := by
    change x + M.X t ω - L t ω + R t ω = 0
    rw [← hω t]
    have h : L t ω - R t ω = x+Z t ω := hbal t
    linarith
  have hneg (A : ℝ≥0 → ℝ) (hm : Monotone A) (ha : 0 ≤ A 0)
      (hc : ∀ t, ContinuousWithinAt A (Ici t) t) : pathMeasure A (Iio 0) = 0 := by
    obtain ⟨S,hS0,_,hS⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm ha hc
    rw [← hS]
    exact (Noba2021.Bridges.atomStieltjesBridge S hS0).2
  have he : {t : ℝ | 0 ≤ t ∧ reserve M x π t.toNNReal ω = 0}ᶜ = Iio 0 := by
    ext t
    simp [hz,not_le]
  refine ⟨fun t => by simp [hz],?_,?_,?_⟩
  · rw [he]; exact hneg _ hl hl0 hlc
  · rw [he]; exact hneg _ hr hr0 hrc
  · exact Noba2021.Bridges.zeroBarrierPathJordan (fun s => Z s ω) x
      (congrFun hZ0 ω) (hZ ω).2 (fun t => ((hZ ω).1 t).1)
