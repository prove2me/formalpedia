-- Prove2me | solution 1 for EthierKurtz.SMI.canon_condExp_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:42:59.585733+00:00
-- url     : https://prove2.me/submissions/e42fbcff-c4f9-4a99-926e-48524874eb67

import Mathlib
import Theorems.hex_94.hex_78.Thm_EthierKurtz_SMI_condExp_comp_comap

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.ShiftAux

lemma map_shiftN (μ : Measure (ℤ → ℝ))
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (k : ℕ) :
    Measure.map (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) μ = μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (fun (x : ℤ → ℝ) (i : ℤ) => x (i + ((k + 1 : ℕ) : ℤ))) =
        (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) ∘ (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) := by
      ext x i; simp only [Function.comp_apply]; congr 1; push_cast; ring
    have hA : Measurable (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hB : Measurable (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [h1, ← Measure.map_map hA hB, hshift, ih]

lemma comap_past (k : ℕ) (j : ℤ) :
    (⨆ i : {i : ℤ // i ≤ j}, MeasurableSpace.comap (fun x : ℤ → ℝ => x i.val) inferInstance).comap
        (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) =
      ⨆ i : {i : ℤ // i ≤ j + k}, MeasurableSpace.comap (fun x : ℤ → ℝ => x i.val) inferInstance := by
  rw [MeasurableSpace.comap_iSup]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le (⟨i.val + k, by linarith [i.2]⟩ : {i : ℤ // i ≤ j + k}) le_rfl
  · refine iSup_le fun i => ?_
    refine le_iSup_of_le (⟨i.val - k, by linarith [i.2]⟩ : {i : ℤ // i ≤ j}) ?_
    rw [MeasurableSpace.comap_comp]
    apply le_of_eq
    congr 1
    ext x; simp

end EthierKurtz.SMI.ShiftAux

open EthierKurtz.SMI.ShiftAux in
theorem solution (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
    (k : ℕ) (j : ℤ) (g : (ℤ → ℝ) → ℝ) (hg : Integrable g μ) :
    μ[fun x => g (fun i => x (i + k)) |
        ⨆ i : {i : ℤ // i ≤ j + k}, MeasurableSpace.comap (fun x : ℤ → ℝ => x i.val) inferInstance]
      =ᵐ[μ] fun x => (μ[g |
        ⨆ i : {i : ℤ // i ≤ j}, MeasurableSpace.comap (fun x : ℤ → ℝ => x i.val) inferInstance])
          (fun i => x (i + k)) := by
  have hf : Measurable (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hle : (⨆ i : {i : ℤ // i ≤ j}, MeasurableSpace.comap (fun x : ℤ → ℝ => x i.val)
      inferInstance) ≤ (MeasurableSpace.pi : MeasurableSpace (ℤ → ℝ)) :=
    iSup_le fun i => (measurable_pi_apply i.val).comap_le
  have h := EthierKurtz.SMI.condExp_comp_comap μ _ hf μ (map_shiftN μ hshift k) _ hle g hg
  rw [comap_past k j] at h
  exact h
