-- Prove2me | solution 1 for identicalStoppedBivariateLawsGiveIdenticalExpectedPositiveJumpCountsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:14:33.679329+00:00
-- url     : https://prove2.me/submissions/5ee9687f-1d2d-4593-99a3-aa7341bd5b8b

import Mathlib
import Theorems.hex_a6.hex_bc.Thm_stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Classical

/-- Equality of the raw stopped law suffices to transport the expected
number of positive-height jump marks. The path validity requirement is
only almost sure on each sample space. -/
theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    (A : Ω → NNReal → WithTop NNReal × WithTop NNReal)
    (B : Γ → NNReal → WithTop NNReal × WithTop NNReal)
    (hA : AEMeasurable A P) (hB : AEMeasurable B Q)
    (hLaw : P.map A = Q.map B)
    (h : NNReal) (At Ah : Set NNReal) (ht : MeasurableSet At) (hh : MeasurableSet Ah)
    (hpos : ∀ z ∈ Ah, 0 < z)
    (hAV : ∀ᵐ w ∂P, Monotone (fun t => (A w t).1) ∧ Monotone (fun t => (A w t).2) ∧
      (∀ s, (A w s).1 = ⨅ r : NNReal, if s < r then (A w r).1 else ⊤) ∧
      (∀ s, (A w s).2 = ⨅ r : NNReal, if s < r then (A w r).2 else ⊤))
    (hBV : ∀ᵐ w ∂Q, Monotone (fun t => (B w t).1) ∧ Monotone (fun t => (B w t).2) ∧
      (∀ s, (B w s).1 = ⨅ r : NNReal, if s < r then (B w r).1 else ⊤) ∧
      (∀ s, (B w s).2 = ⨅ r : NNReal, if s < r then (B w r).2 else ⊤)) :
    let count (p : NNReal → WithTop NNReal × WithTop NNReal) :=
      let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
      let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
      tsum (fun s : NNReal =>
        if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
          (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
          (p s).2.untopD 0 - (yl s).untopD 0 ∈ Ah then (1:ENNReal) else 0)
    (∫⁻ w, count (A w) ∂P) = ∫⁻ w, count (B w) ∂Q := by
  classical
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq NNReal
  have hhD (a b : NNReal) (hab : a < b) : ∃ n, a < d n ∧ d n < b := by
    obtain ⟨z,haz,hzb⟩ := exists_between hab
    obtain ⟨n,hn⟩ := hd.exists_mem_open isOpen_Ioo ⟨z,haz,hzb⟩
    exact ⟨n,hn.1,hn.2⟩
  obtain ⟨test,hm,hTest⟩ := stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
    d d hhD hhD h At Ah ht hh hpos
  dsimp only
  calc
    _ = ∫⁻ w, test (A w) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hAV] with w hw
      exact (hTest (A w) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).symm
    _ = ∫⁻ p, test p ∂(P.map A) := (lintegral_map' hm.aemeasurable hA).symm
    _ = ∫⁻ p, test p ∂(Q.map B) := by rw [hLaw]
    _ = ∫⁻ w, test (B w) ∂Q := lintegral_map' hm.aemeasurable hB
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hBV] with w hw
      exact hTest (B w) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
