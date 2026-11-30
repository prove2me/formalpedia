-- Prove2me | solution 1 for Auto.aux_continuous_prismPoint_parameterized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:22.613939+00:00
-- url     : https://prove2.me/submissions/777c320a-8d8f-4500-a68d-3da54604fcb2

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (h : Fin k → Fin 2)
    (i : Fin (n - k + 1)) :
    Continuous (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
      prismPoint hk hkn p.1 p.2 h i) := by
  apply continuous_pi
  intro a
  by_cases ha : a.1 < k
  · by_cases hh : h ⟨a.1, ha⟩ = 0
    · simp only [prismPoint, concatVector, ha, ↓reduceDIte, cubeCorner, hh,
        Fin.isValue, ↓reduceIte]
      exact (continuous_apply (⟨a.1, ha⟩ : Fin k)).comp
        (continuous_fst.comp continuous_fst)
    · simp only [prismPoint, concatVector, ha, ↓reduceDIte, cubeCorner,
        Fin.isValue, hh, ↓reduceIte]
      exact (continuous_apply (⟨a.1, ha⟩ : Fin k)).comp
        (continuous_snd.comp continuous_fst)
  · simp only [prismPoint, concatVector, ha, ↓reduceDIte, eraseVector]
    exact (continuous_apply (i.succAbove ⟨a.1 - k, by omega⟩)).comp continuous_snd
end Auto
