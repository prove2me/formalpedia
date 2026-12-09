-- Prove2me | solution 1 for Noba2021.Bridges.finiteMarkTwoExitRegularityFromRenewal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:42:32.301883+00:00
-- url     : https://prove2.me/submissions/f41568f5-b22f-4689-acb5-cac54a45e4d7

import Theorems.hex_c9.hex_91.Thm_Noba2021_Bridges_killedKernelExpectationRearrangement
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a r : ℝ) (hq : 0<q) (ha : 0<a)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (W U D : ℝ → ℝ)
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hWmon : Monotone W) (hWc : Continuous W)
    (hWneg : ∀ x ≤ 0, W x=0)
    (hU : ContDiffOn ℝ 1 U (Ioo 0 a)) (hD : ContDiffOn ℝ 1 D (Ioo 0 a))
    (hR : ∀ x∈Ioo 0 a,
      (phiUp M q a x=U x+r*(∫ y in Ioo (0:ℝ) a,
        (W x*W (a-y)/W a-W (x-y))*(∫ z,phiUp M q a (y+z) ∂μ) ∂volume)) ∧
      (phiDown M q a x=D x+r*(∫ y in Ioo (0:ℝ) a,
        (W x*W (a-y)/W a-W (x-y))*(∫ z,phiDown M q a (y+z) ∂μ) ∂volume))) :
    ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧ ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) := by
  obtain ⟨hu,hd⟩ := Noba2021.Bridges.exitPayoffsMonotone M q a hq.le
  let f (i : Bool) (x : ℝ) (ω : Ω) :=
    let u := firstAbove (fun t w => x+M.X t w) a ω
    let d := firstBelow (fun t w => x+M.X t w) 0 ω
    if i then (if u<d then disc q u else 0) else (if d<u then disc q d else 0)
  have hB (i : Bool) (x : ℝ) (ω : Ω) : f i x ω∈Icc (0:ℝ) 1 := by
    have H := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
    unfold f
    dsimp only
    split_ifs <;> first | exact H _ | norm_num
  have hI (i : Bool) (x : ℝ) : Integrable (f i x) P := by
    cases i
    · exact (Noba2021.Bridges.exitPayoffIntegrable M q a x hq.le).2
    · exact (Noba2021.Bridges.exitPayoffIntegrable M q a x hq.le).1
  have hV (i : Bool) (x : ℝ) : (∫ ω,f i x ω ∂P)∈Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun ω => (hB i x ω).1),?_⟩
    have hh := integral_mono (hI i x) (integrable_const 1) (fun ω => (hB i x ω).2)
    simpa only [integral_const,probReal_univ,one_smul] using hh
  exact ⟨Noba2021.Bridges.killedKernelExpectationRearrangement μ a r ha
      (phiUp M q a) U W (Or.inl hu) (hV true) hU hW hWmon hWc hWneg (fun x hx => (hR x hx).1),
    Noba2021.Bridges.killedKernelExpectationRearrangement μ a r ha
      (phiDown M q a) D W (Or.inr hd) (hV false) hD hW hWmon hWc hWneg (fun x hx => (hR x hx).2)⟩
