-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalBivariatePoissonMarkJumpV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:02:44.7203+00:00
-- url     : https://prove2.me/submissions/50cc95d3-a43c-409b-9f31-64a1ceb7ace9

import Theorems.hex_6c.hex_e2.Thm_Kyprianou_Ch05_poissonNullMarkRegionV1
import Theorems.hex_3d.hex_6d.Thm_Kyprianou_Ch05_pointFamilyNullSetNoActiveMarkV1
import Theorems.hex_9b.hex_fa.Thm_Kyprianou_Ch05_pointFamilyWeightedFibreMassV1
import Theorems.hex_c8.hex_14.Thm_Kyprianou_Ch05_pointFamilyWeightedFibreExistsV1
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
import Theorems.hex_5d.hex_78.Thm_Kyprianou_Ch05_canonicalPositivePoissonJumpFibreV1WeightedV1
import Theorems.hex_69.hex_e6.Thm_Kyprianou_Ch05_positivePoissonDistinctActiveTimesV1GenericV1
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hs : Pi ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ = 0)
    (hi : (∫⁻ z, ENNReal.ofReal (min (1 : ℝ) (z.1+z.2)) ∂Pi) < ⊤)
    (d e : ℝ) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q,
      (∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
        let t := (Z i.1 i.2 w).1.toNNReal
        C Prod.fst d t w - Function.leftLim (fun s => C Prod.fst d s w) t = (Z i.1 i.2 w).2.1 ∧
        C Prod.snd e t w - Function.leftLim (fun s => C Prod.snd e s w) t = (Z i.1 i.2 w).2.2) ∧
      (∀ t : NNReal, 0 < t → 0 < C Prod.snd e t w - Function.leftLim (fun s => C Prod.snd e s w) t →
        ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (t : ℝ)) := by
  dsimp only
  have hi1 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.1|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 1 0 zero_le_one le_rfl
  have hi2 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.2|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 0 1 le_rfl zero_le_one
  let B := ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ
  have hB : MeasurableSet B := (measurableSet_Ici.prod measurableSet_Ici).compl
  filter_upwards [canonicalPositivePoissonJumpFibreV1WeightedV1 Prod.fst measurable_fst Q Pi K Z hd hi1 d hd0,
    canonicalPositivePoissonJumpFibreV1WeightedV1 Prod.snd measurable_snd Q Pi K Z hd hi2 e he0,
    positivePoissonDistinctActiveTimesV1GenericV1 Q Pi K Z hd,
    poissonNullMarkRegionV1 Q Pi K Z hd B hB hs] with w hX hY hinj hz
  constructor
  · intro i hai ht
    have hgood := pointFamilyNullSetNoActiveMarkV1 K Z w (univ ×ˢ B) (MeasurableSet.univ.prod hB) hz i hai
    have hpos : (Z i.1 i.2 w).2 ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
      by_contra h
      exact hgood ⟨mem_univ _,h⟩
    have hx := hX _ (Real.toNNReal_pos.mpr ht)
    have hy := hY _ (Real.toNNReal_pos.mpr ht)
    rw [Real.coe_toNNReal _ ht.le,pointFamilyWeightedFibreMassV1 K Z Prod.fst measurable_fst w hinj i hai,
      ENNReal.toReal_ofReal hpos.1] at hx
    rw [Real.coe_toNNReal _ ht.le,pointFamilyWeightedFibreMassV1 K Z Prod.snd measurable_snd w hinj i hai,
      ENNReal.toReal_ofReal hpos.2] at hy
    simpa only [Real.coe_toNNReal _ ht.le] using And.intro hx hy
  · intro t ht hp
    have hy := hY t ht
    have hpos : 0 < (∫⁻ z in {(t : ℝ)} ×ˢ {y : ℝ × ℝ | 0 < y.2},
      ENNReal.ofReal z.2.2 ∂(poissonRandomMeasure K Z w)).toReal := hy ▸ hp
    obtain ⟨i,hai,htime,_⟩ := pointFamilyWeightedFibreExistsV1 K Z Prod.snd measurable_snd w (t : ℝ) hpos
    exact ⟨i,hai,htime⟩
