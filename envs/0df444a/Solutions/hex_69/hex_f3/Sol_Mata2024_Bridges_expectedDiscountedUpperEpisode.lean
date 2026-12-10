-- Prove2me | solution 1 for Mata2024.Bridges.expectedDiscountedUpperEpisode
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:13:38.721083+00:00
-- url     : https://prove2.me/submissions/1e23c06f-bf39-4b58-ba00-828ba7142448

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_12.hex_8b.Thm_Mata2024_Bridges_discountedUpperEpisodePathFactor
import Theorems.hex_b7.hex_73.Thm_Mata2024_Bridges_rawDrawdownOccupationFunctional
import Theorems.hex_ba.hex_66.Thm_Mata2024_Bridges_stoppedFutureOccupationFactor
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0<q) (f : ℝ→ℝ) (hf : Measurable f)
    (Z : ℝ≥0→Ω→ℝ) (U D : Ω→WithTop ℝ≥0) (hU : IsStoppingTime F U)
    (hD : let δ (p : ℝ≥0→ℝ) :=
        firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, U ω=(s:WithTop ℝ≥0) →
        let p (u : ℝ≥0) := M.X (s+u) ω-M.X s ω
        D ω=(s:WithTop ℝ≥0)+δ p ∧
        ∀ u : ℝ≥0,(u:WithTop ℝ≥0)<δ p → Z (s+u) ω=a-(LevyExtrema.SBA.runSup p u-p u)) :
    let δ (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    let g (p : ℝ≥0→ℝ) (u : ℝ≥0) := f (a-(LevyExtrema.SBA.runSup p u-p u))
    (∫ ω, ∫ t in Ici (0:ℝ),
        if U ω≤(t.toNNReal:WithTop ℝ≥0) ∧ (t.toNNReal:WithTop ℝ≥0)<D ω
        then Real.exp (-q*t)*f (Z t.toNNReal ω) else 0 ∂volume ∂P) =
      (∫ ω,disc q (U ω) ∂P) *
        (∫ ω,∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<δ (fun u => M.X u ω)
          then Real.exp (-q*t)*g (fun u => M.X u ω) t.toNNReal else 0 ∂volume ∂P) := by
  dsimp only
  let s (ω : Ω) : ℝ≥0 := (U ω).untopD 0
  let δ (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
  let g (p : ℝ≥0→ℝ) (u : ℝ≥0) := f (a-(LevyExtrema.SBA.runSup p u-p u))
  let p (ω : Ω) (u : ℝ≥0) := M.X (s ω+u) ω-M.X (s ω) ω
  obtain ⟨G,hmG,hG⟩ := Mata2024.Bridges.rawDrawdownOccupationFunctional q a f hf
  have he : ∀ᵐ ω ∂P, (∫ t in Ici (0:ℝ),
        if U ω≤(t.toNNReal:WithTop ℝ≥0) ∧ (t.toNNReal:WithTop ℝ≥0)<D ω
        then Real.exp (-q*t)*f (Z t.toNNReal ω) else 0) = disc q (U ω)*G (p ω) := by
    filter_upwards [hD,M.levy.cadlag_ae] with ω ho hp
    have hc := Noba2021.Bridges.cadlagTimeShift (fun t => M.X t ω) hp (s ω)
    have hGω := hG (p ω) hc.1 hc.2
    rw [hGω]
    apply Mata2024.Bridges.discountedUpperEpisodePathFactor q (U ω) (D ω)
      (fun t => f (Z t ω)) (g (p ω)) (δ (p ω))
    intro t ht
    have hs : s ω=t := by unfold s; rw [ht,WithTop.untopD_coe]
    have H := ho t ht
    refine ⟨by simpa only [δ,p,hs] using H.1,?_⟩
    intro u hu
    have hu' := H.2 u (by simpa only [δ,p,hs] using hu)
    simpa only [g,p,hs] using congrArg f hu'
  have hr : ∀ᵐ ω ∂P,G (fun u => M.X u ω) =
      ∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<δ (fun u => M.X u ω)
          then Real.exp (-q*t)*g (fun u => M.X u ω) t.toNNReal else 0 := by
    filter_upwards [M.levy.cadlag_ae] with ω hω
    exact hG (fun u => M.X u ω) hω (congrFun M.levy.start_zero ω)
  rw [integral_congr_ae he,← integral_congr_ae hr]
  exact Mata2024.Bridges.stoppedFutureOccupationFactor M U hU G hmG q hq
