-- Prove2me | solution 2 for GlobalTheory.exists_pow_linearIndependent_of_isFractionRing
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:25:36.494524+00:00
-- url     : https://prove2.me/submissions/4b1f2c7d-0959-4098-893b-154adcbab836

import Definitions.hex_3f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLinearIndependentOfIsFractionRing
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open IntermediateField
open GlobalTheory
theorem _root_.solution (O F : Type) [CommRing O] [Field F]
    [NumberField F] [Algebra O F] [IsFractionRing O F] :
    ∃ α : O, LinearIndependent ℚ (fun i : Fin (Module.finrank ℚ F) => algebraMap O F (α ^ (i : ℕ)))  := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ F
  obtain ⟨x, y, hy, he⟩ := IsFractionRing.div_surjective (A := O) θ
  set a := algebraMap O F x
  set b := algebraMap O F y
  haveI : Finite (IntermediateField ℚ F) := Field.finite_intermediateField_of_exists_primitive_element ℚ F ⟨θ, hθ⟩
  obtain ⟨m, m', hmm, heq⟩ : ∃ m m' : ℤ, m ≠ m' ∧ IntermediateField.adjoin ℚ {a + (m:F) * b} = IntermediateField.adjoin ℚ {a + (m':F) * b} :=
    Finite.exists_ne_map_eq_of_infinite (fun m : ℤ => IntermediateField.adjoin ℚ ({a + (m:F) * b} : Set F))
  set L := IntermediateField.adjoin ℚ ({a + (m:F) * b} : Set F) with hL
  have h1 : a + (m:F) * b ∈ L := IntermediateField.mem_adjoin_simple_self ℚ _
  have h2 : a + (m':F) * b ∈ L := by
    rw [heq]; exact IntermediateField.mem_adjoin_simple_self ℚ _
  have hbL : b ∈ L := by
    have hd : ((m:F) - m') ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hmm
    have : b = ((a + (m:F) * b) - (a + (m':F) * b)) * ((m:F) - m')⁻¹ := by
      field_simp; ring
    rw [this]
    exact L.mul_mem (L.sub_mem h1 h2) (L.inv_mem (L.sub_mem (intCast_mem L m) (intCast_mem L m')))
  have haL : a ∈ L := by
    have : a = (a + (m:F) * b) - (m:F) * b := by ring
    rw [this]
    exact L.sub_mem h1 (L.mul_mem (intCast_mem L m) hbL)
  have htop : L = ⊤ := by
    rw [eq_top_iff, ← hθ, IntermediateField.adjoin_simple_le_iff, ← he]
    exact L.div_mem haL hbL
  set α : O := x + (m:O) * y with hα
  have hαF : algebraMap O F α = a + (m:F) * b := by
    simp [hα, a, b]
  refine ⟨α, ?_⟩
  have hint : IsIntegral ℚ (a + (m:F) * b) := IsIntegral.of_finite ℚ _
  have hdeg : (minpoly ℚ (a + (m:F) * b)).natDegree = Module.finrank ℚ F := by
    rw [← IntermediateField.adjoin.finrank hint, ← hL, htop, IntermediateField.finrank_top']
  have := linearIndependent_pow (K := ℚ) (a + (m:F) * b)
  rw [← hαF] at this hdeg
  simp only [map_pow]
  rw [← hdeg]
  exact this
