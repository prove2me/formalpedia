-- Prove2me | solution 1 for GlobalTheory.DetShiftWeyl.weyl_shift_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:43.060906+00:00
-- url     : https://prove2.me/submissions/750eee6d-3a2b-488c-97be-0eab5a81d084

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
import Theorems.hex_a2.hex_b7.Thm_GlobalTheory_DetShiftWeyl_hw_shift
import Theorems.hex_79.hex_6c.Thm_GlobalTheory_DetShiftWeyl_rowDiv_fullMinor_mul
import Theorems.hex_43.hex_45.Thm_GlobalTheory_DetShiftWeyl_rowDiv_fullMinor_mul_self
import Theorems.hex_f4.hex_ce.Thm_GlobalTheory_DetShiftWeyl_rowDiv_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetShiftWeyl
open MvPolynomial WeylLatticeDuality GlobalTheory.IntegralityCompare
namespace GlobalTheory.DetShiftWeyl
theorem _root_.solution (R : Type) [CommRing R] {m : ℕ} (ν : Fin (m + 1) → ℕ) (c : ℕ) :
    weyl R (m + 1) (m + 1) le_rfl (fun s => ν s + c) ≤
      (weyl R (m + 1) (m + 1) le_rfl ν).map
        (LinearMap.mulLeft R (lpMinor R (r := m + 1) (n := m + 1) (m + 1) le_rfl le_rfl ^ c)) := by
  set S := (weyl R (m + 1) (m + 1) le_rfl ν).map
    (LinearMap.mulLeft R (lpMinor R (r := m + 1) (n := m + 1) (m + 1) le_rfl le_rfl ^ c)) with hS
  have hstab : ∀ (a b : Fin (m + 1)) (k : ℕ) (x : MvPolynomial (Fin (m + 1) × Fin (m + 1)) R), x ∈ S →
      rowDiv R a b k x ∈ S := by
    intro a b k x hx
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hx
    simp only [LinearMap.mulLeft_apply]
    by_cases hab : a = b
    · subst hab
      rw [rowDiv_fullMinor_mul_self]
      refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
      refine Submodule.sum_mem _ fun p _ => ?_
      rw [← nsmul_eq_mul]
      exact Submodule.smul_of_tower_mem _ _ (rowDiv_mem R le_rfl ν a a p.2 g hg)
    · rw [rowDiv_fullMinor_mul R a b hab]
      exact Submodule.mem_map.mpr ⟨_, rowDiv_mem R le_rfl ν a b k g hg, rfl⟩
  unfold weyl
  rw [Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil =>
    refine Submodule.mem_map.mpr ⟨hw R le_rfl ν, Submodule.subset_span ⟨[], rfl⟩, ?_⟩
    simp only [LinearMap.mulLeft_apply, applyWord, List.foldr_nil]
    rw [hw_shift, mul_comm]
  | cons x w ih =>
    exact hstab x.1 x.2.1 x.2.2 _ ih
end GlobalTheory.DetShiftWeyl
