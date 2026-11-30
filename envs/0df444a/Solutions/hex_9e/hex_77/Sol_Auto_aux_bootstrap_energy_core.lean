-- Prove2me | solution 1 for Auto.aux_bootstrap_energy_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:35:03.993649+00:00
-- url     : https://prove2.me/submissions/cd727959-5292-462b-addf-4596f5b7eb1d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_1d.hex_b7.Thm_Auto_aux_bootstrap_ennreal_add_sq_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {J : ℕ} (a : ℤ → ℝ≥0∞)
    (d : ℤ → ℤ → ℝ≥0∞)
    (hd : ∀ u v, d u v ≤ a u + a v) :
    (⨆ ks : {u : Fin (J + 1) → ℤ // StrictMono u},
      ∑ j : Fin J, d (ks.1 j.succ) (ks.1 j.castSucc) ^ 2) ≤
      4 * ⨆ ks : {u : Fin J → ℤ // StrictMono u},
        ∑ j, a (ks.1 j) ^ 2 := by
  apply iSup_le
  rintro ⟨ks, hks⟩
  let lower : {u : Fin J → ℤ // StrictMono u} :=
    ⟨fun j ↦ ks j.castSucc, by
      intro i j hij
      apply hks
      simpa using hij⟩
  let upper : {u : Fin J → ℤ // StrictMono u} :=
    ⟨fun j ↦ ks j.succ, by
      intro i j hij
      apply hks
      simpa using hij⟩
  let R : ℝ≥0∞ := ⨆ qs : {u : Fin J → ℤ // StrictMono u}, ∑ j, a (qs.1 j) ^ 2
  have hLower : (∑ j : Fin J, a (ks j.castSucc) ^ 2) ≤ R := by
    simpa [lower, R] using
      (le_iSup (fun qs : {u : Fin J → ℤ // StrictMono u} ↦
        ∑ j, a (qs.1 j) ^ 2) lower)
  have hUpper : (∑ j : Fin J, a (ks j.succ) ^ 2) ≤ R := by
    simpa [upper, R] using
      (le_iSup (fun qs : {u : Fin J → ℤ // StrictMono u} ↦
        ∑ j, a (qs.1 j) ^ 2) upper)
  calc
    (∑ j : Fin J, d (ks j.succ) (ks j.castSucc) ^ 2) ≤
        ∑ j : Fin J, 2 * (a (ks j.succ) ^ 2 + a (ks j.castSucc) ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        d (ks j.succ) (ks j.castSucc) ^ 2 ≤
            (a (ks j.succ) + a (ks j.castSucc)) ^ 2 := by
              gcongr
              exact hd _ _
        _ ≤ 2 * (a (ks j.succ) ^ 2 + a (ks j.castSucc) ^ 2) :=
          aux_bootstrap_ennreal_add_sq_le _ _
    _ = 2 * (∑ j : Fin J, a (ks j.succ) ^ 2) +
          2 * (∑ j : Fin J, a (ks j.castSucc) ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * R + 2 * R := by gcongr
    _ = 4 * R := by ring
    _ = 4 * ⨆ qs : {u : Fin J → ℤ // StrictMono u},
        ∑ j, a (qs.1 j) ^ 2 := by rfl
end Auto
