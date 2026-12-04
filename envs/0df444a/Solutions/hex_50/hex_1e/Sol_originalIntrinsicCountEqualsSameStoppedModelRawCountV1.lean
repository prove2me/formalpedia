-- Prove2me | solution 1 for originalIntrinsicCountEqualsSameStoppedModelRawCountV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:06:56.594162+00:00
-- url     : https://prove2.me/submissions/c0e7cb57-3acd-46fb-bd29-8f942dad62f3

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Theorems.hex_a6.hex_bc.Thm_stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_94.hex_82.Thm_originalLadderJumpCountEqualsRawStoppedBivariateCountV1
import Theorems.hex_6b.hex_81.Thm_identicalStoppedBivariateLawsGiveIdenticalExpectedPositiveJumpCountsV1

open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open Classical
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Classical

private theorem nullMeasurableNonnegativeIntegralEqualsCompletionV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ENNReal)
    (hf : Measurable (fun w : NullMeasurableSpace Ω P => f w)) :
    (∫⁻ w : Ω, f w ∂P) = ∫⁻ w : NullMeasurableSpace Ω P, f w ∂P.completion := by
  let j : NullMeasurableSpace Ω P → Ω := fun w => w
  have hj : Measurable j := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map j P.completion = P := by
    ext B hB
    rw [Measure.map_apply hj hB]
    rfl
  have hNull : NullMeasurable f P := hf
  have hAE : AEMeasurable f P := hNull.aemeasurable
  let g := hAE.mk f
  have hg : Measurable g := hAE.measurable_mk
  have he : f =ᵐ[P] g := hAE.ae_eq_mk
  have he' : (fun w : NullMeasurableSpace Ω P => f w) =ᵐ[P.completion]
      (fun w : NullMeasurableSpace Ω P => g w) := he
  calc
    (∫⁻ w : Ω, f w ∂P) = ∫⁻ w : Ω, g w ∂P := lintegral_congr_ae he
    _ = ∫⁻ w : NullMeasurableSpace Ω P, g w ∂P.completion := by
      simpa only [hmap] using (lintegral_map hg hj (μ := P.completion))
    _ = ∫⁻ w : NullMeasurableSpace Ω P, f w ∂P.completion := lintegral_congr_ae he'.symm

private theorem rawStoppedPositiveHeightCountIsAEMeasurableV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → NNReal → WithTop NNReal × WithTop NNReal)
    (hA : AEMeasurable A P)
    (h : NNReal) (At Ah : Set NNReal) (ht : MeasurableSet At) (hh : MeasurableSet Ah)
    (hpos : ∀ z ∈ Ah, 0 < z)
    (hAV : ∀ᵐ w ∂P, Monotone (fun t => (A w t).1) ∧ Monotone (fun t => (A w t).2) ∧
      (∀ s, (A w s).1 = ⨅ r : NNReal, if s < r then (A w r).1 else ⊤) ∧
      (∀ s, (A w s).2 = ⨅ r : NNReal, if s < r then (A w r).2 else ⊤)) :
    let count (p : NNReal → WithTop NNReal × WithTop NNReal) :=
      let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
      let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
      tsum (fun s : NNReal =>
        if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
          (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
          (p s).2.untopD 0 - (yl s).untopD 0 ∈ Ah then (1:ENNReal) else 0)
    AEMeasurable (fun w => count (A w)) P := by
  classical
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq NNReal
  have hhD (a b : NNReal) (hab : a < b) : ∃ n, a < d n ∧ d n < b := by
    obtain ⟨z,haz,hzb⟩ := exists_between hab
    obtain ⟨n,hn⟩ := hd.exists_mem_open isOpen_Ioo ⟨z,haz,hzb⟩
    exact ⟨n,hn.1,hn.2⟩
  obtain ⟨test,hm,hTest⟩ := stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
    d d hhD hhD h At Ah ht hh hpos
  dsimp only
  apply (hm.aemeasurable.comp_aemeasurable hA).congr
  filter_upwards [hAV] with w hw
  exact hTest (A w) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (B : Γ → NNReal → WithTop NNReal × WithTop NNReal)
    (hB : AEMeasurable B Q)
    (h : NNReal) (At : Set NNReal) (Ah : Set ℝ)
    (ht : MeasurableSet At) (hh : MeasurableSet Ah) (hpos : ∀ v ∈ Ah, 0 < v)
    (hM : ∀ᵐ w ∂P.completion, (∀ t, 0 ≤ runningMaximum X t w) ∧
      Monotone (fun t => runningMaximum X t w)) :
    let D (w : NullMeasurableSpace Ω P) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let A (w : NullMeasurableSpace Ω P) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let V (p : NNReal → WithTop NNReal × WithTop NNReal) : Prop :=
      Monotone (fun s => (p s).1) ∧ Monotone (fun s => (p s).2) ∧
        (∀ s, (p s).1 = ⨅ r : NNReal, if s < r then (p r).1 else ⊤) ∧
        (∀ s, (p s).2 = ⨅ r : NNReal, if s < r then (p r).2 else ⊤)
    let rawCount (p : NNReal → WithTop NNReal × WithTop NNReal) :=
      let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
      let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
      ∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧
          xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧ (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
          ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈ (fun u : NNReal => (u:ℝ)) ⁻¹' Ah
        then (1:ENNReal) else 0
    let originalCount (w : Ω) :=
      ∑' s : NNReal, if 0 < s ∧ s ≤ h then
        let τ := inverseLocalTime L s w
        let τL := inverseLocalTimeLeft L s w
        if τ ≠ ⊤ ∧ τL ≠ ⊤ ∧
            τ.untopD 0 - τL.untopD 0 ∈ At ∧
            runningMaximum X (τ.untopD 0) w - sSup {a : ℝ | ∃ r : NNReal, r < s ∧
              (inverseLocalTime L r w) ≠ ⊤ ∧
              a = runningMaximum X ((inverseLocalTime L r w).untopD 0) w} ∈ Ah
          then (1:ENNReal) else 0
        else 0
    Measurable A → Measure.map A P.completion = Measure.map B Q →
    (∀ᵐ w ∂P.completion, V (A w)) → (∀ᵐ w ∂Q, V (B w)) →
    (∫⁻ w, originalCount w ∂P) = ∫⁻ w, rawCount (B w) ∂Q := by
  classical
  dsimp only
  intro hA hLaw hVA hVB
  letI : P.completion.IsComplete := Measure.completion.isComplete P
  let D (w : NullMeasurableSpace Ω P) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
  let A (w : NullMeasurableSpace Ω P) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D w then
      (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
    else (⊤,⊤)
  let H : Set NNReal := (fun u : NNReal => (u:ℝ)) ⁻¹' Ah
  let rawCount (p : NNReal → WithTop NNReal × WithTop NNReal) :=
    let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
    let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
    ∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧
        xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧ (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
        ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈ H then (1:ENNReal) else 0
  let originalCount (w : Ω) :=
    ∑' s : NNReal, if 0 < s ∧ s ≤ h then
      let τ := inverseLocalTime L s w
      let τL := inverseLocalTimeLeft L s w
      if τ ≠ ⊤ ∧ τL ≠ ⊤ ∧
          τ.untopD 0 - τL.untopD 0 ∈ At ∧
          runningMaximum X (τ.untopD 0) w - sSup {a : ℝ | ∃ r : NNReal, r < s ∧
            (inverseLocalTime L r w) ≠ ⊤ ∧
            a = runningMaximum X ((inverseLocalTime L r w).untopD 0) w} ∈ Ah
        then (1:ENNReal) else 0
      else 0
  change (∫⁻ w, originalCount w ∂P) = ∫⁻ w, rawCount (B w) ∂Q
  have hH : MeasurableSet H := hh.preimage NNReal.continuous_coe.measurable
  have hHp : ∀ u ∈ H, 0 < u := by
    intro u hu
    exact_mod_cast hpos (u:ℝ) hu
  have hEq : (fun w => rawCount (A w)) =ᵐ[P.completion]
      (fun w : NullMeasurableSpace Ω P => originalCount w) := by
    filter_upwards [hM] with w hw
    exact originalLadderJumpCountEqualsRawStoppedBivariateCountV1 X L w hw.1 hw.2 h At Ah
  have hRealAEM : AEMeasurable (fun w : NullMeasurableSpace Ω P => originalCount w) P.completion :=
    (rawStoppedPositiveHeightCountIsAEMeasurableV1 P.completion A hA.aemeasurable
      h At H ht hH hHp hVA).congr hEq
  have hRealMeas : Measurable (fun w : NullMeasurableSpace Ω P => originalCount w) :=
    aemeasurable_iff_measurable.mp hRealAEM
  calc
    _ = ∫⁻ w : NullMeasurableSpace Ω P, originalCount w ∂P.completion :=
      nullMeasurableNonnegativeIntegralEqualsCompletionV1 P originalCount hRealMeas
    _ = ∫⁻ w, rawCount (A w) ∂P.completion := lintegral_congr_ae hEq.symm
    _ = _ := identicalStoppedBivariateLawsGiveIdenticalExpectedPositiveJumpCountsV1
      P.completion Q A B hA.aemeasurable hB hLaw h At H ht hH hHp hVA hVB
