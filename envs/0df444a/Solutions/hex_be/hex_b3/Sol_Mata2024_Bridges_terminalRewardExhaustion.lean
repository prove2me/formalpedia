-- Prove2me | solution 1 for Mata2024.Bridges.terminalRewardExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:38:47.361249+00:00
-- url     : https://prove2.me/submissions/8264d522-84ee-47f8-9f93-23241029b614

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (θ x : ℝ) (π : Policy Ω) (hp : Admissible M θ x π)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0)) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ),
        ENNReal.ofReal (Real.exp (-θ*t)*w (reserve M x π t.toNNReal ω)) ∂volume ∂P)
      atTop (𝓝 (∫⁻ ω, ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-θ*t) *
        w (reserve M x π t.toNNReal ω)) ∂volume ∂P)) := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  obtain ⟨Y,hY,hpath⟩ := Noba2021.Bridges.realReserveMeasurableCadlagVersion N π hp.1 x
  let Z (v : Ω×ℝ) := max 0 (Y v)
  have hc : Continuous (fun z : ℝ => w (max 0 z)) :=
    hw.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  let A (p : Ω×ℝ) := ENNReal.ofReal (Real.exp (-θ*p.2)*w (Z p))
  have hm : Measurable A :=
    ENNReal.measurable_ofReal.comp (((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_snd))).mul (hc.measurable.comp hY))
  have hAe : ∀ᵐ ω ∂P, ∀ t ≥ 0, A (ω,t) =
      ENNReal.ofReal (Real.exp (-θ*t)*w (reserve M x π t.toNNReal ω)) := by
    filter_upwards [hpath,hp.2.1] with ω ho hnon
    intro t ht
    dsimp [A,Z]
    rw [ho.1 t ht]
    change ENNReal.ofReal (Real.exp (-θ*t)*w (max 0 (reserve M x π t.toNNReal ω))) = _
    rw [max_eq_right (hnon _)]
  let B (n : ℕ) (ω : Ω) := ∫⁻ t in Icc 0 (n:ℝ), A (ω,t) ∂volume
  let V (ω : Ω) := ∫⁻ t in Ici (0:ℝ), A (ω,t) ∂volume
  have ha (s : Set ℝ) (hs : MeasurableSet s) (h0 : s ⊆ Ici 0) :
      (∫⁻ ω, ∫⁻ t in s, ENNReal.ofReal
        (Real.exp (-θ*t)*w (reserve M x π t.toNNReal ω)) ∂volume ∂P) =
      ∫⁻ ω, ∫⁻ t in s, A (ω,t) ∂volume ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hAe] with ω ho
    apply setLIntegral_congr_fun hs
    intro t ht
    exact (ho t (h0 ht)).symm
  have hAt (n : ℕ) : (∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ),
        ENNReal.ofReal (Real.exp (-θ*t)*w (reserve M x π t.toNNReal ω)) ∂volume ∂P)
       = ∫⁻ ω, B n ω ∂P :=
    ha _ measurableSet_Icc (fun t ht => ht.1)
  simp_rw [hAt,ha _ measurableSet_Ici (subset_rfl : Ici (0:ℝ) ⊆ Ici 0)]
  have hMon (ω : Ω) : Monotone (fun n => B n ω) := by
    intro a b hab
    exact lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc_right (Nat.cast_le.mpr hab)) le_rfl) le_rfl
  have hd : (⋃ n : ℕ, Icc (0:ℝ) (n:ℝ)) = Ici 0 := by
    ext x
    simp only [mem_iUnion,mem_Icc,mem_Ici]
    exact ⟨fun ⟨n,h⟩ => h.1,fun h => let ⟨n,hn⟩ := exists_nat_ge x; ⟨n,h,hn⟩⟩
  have hl (ω : Ω) : Tendsto (fun n => B n ω) atTop (𝓝 (V ω)) := by
    have H := setLIntegral_iUnion_of_directed (μ := volume) (fun t => A (ω,t))
      (show Directed (· ⊆ ·) (fun n : ℕ => Icc (0:ℝ) (n:ℝ)) from fun i j =>
        ⟨max i j,Icc_subset_Icc_right (Nat.cast_le.mpr (le_max_left _ _)),
          Icc_subset_Icc_right (Nat.cast_le.mpr (le_max_right _ _))⟩)
    rw [hd] at H
    change Tendsto (fun n => B n ω) atTop (𝓝 (∫⁻ t in Ici (0:ℝ), A (ω,t) ∂volume))
    rw [H]
    exact tendsto_atTop_iSup (hMon ω)
  exact lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hm.lintegral_prod_right' (ν := volume.restrict (Icc 0 (n:ℝ)))).aemeasurable)
    (Eventually.of_forall hMon) (Eventually.of_forall hl)
