-- Prove2me | solution 1 for GlobalTheory.HWL.Coord.norm_Lg_le_of_max
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:22:29.943542+00:00
-- url     : https://prove2.me/submissions/30389416-4a50-4dfe-8804-982556fb040b

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Theorems.hex_7b.hex_7c.Thm_GlobalTheory_HWL_Coord_Lg_mul
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_HWL_Coord_Lg_neg
import Theorems.hex_bc.hex_75.Thm_GlobalTheory_HWL_Coord_Lg_pow
import Theorems.hex_f4.hex_7b.Thm_GlobalTheory_HWL_Coord_dvd_pow_sub_one
import Theorems.hex_3e.hex_03.Thm_GlobalTheory_HWL_Coord_mem_of_norm_Lg_lt
import Theorems.hex_6d.hex_78.Thm_GlobalTheory_HWL_Coord_norm_Lg
import Theorems.hex_c7.hex_3c.Thm_GlobalTheory_HWL_Coord_norm_le_iff_dvd
import Theorems.hex_61.hex_42.Thm_GlobalTheory_HWL_Coord_two_adic_cases
import Theorems.hex_c1.hex_98.Thm_GlobalTheory_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
variable {S : Subgroup ℤ_[l]ˣ} {s d : ℕ}
theorem solution (hS : ∀ u : ℤ_[l]ˣ, (l : ℤ_[l]) ^ s ∣ (u : ℤ_[l]) - 1 → u ∈ S)
    (hd0 : d ≠ 0) (hd : ∀ z ∈ S, (∃ k : ℕ, 0 < k ∧ z ^ k = 1) → z ^ d = 1) {a : ℤ_[l]ˣ} (ha : a ∈ S)
    (hmax : ∀ b ∈ S, ‖((b ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1‖ ≤ ‖((a ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1‖)
    {b : ℤ_[l]ˣ} (hb : b ∈ S) : ‖large₂ b‖ ≤ ‖large₂ a‖ := by
  have main : ∀ j : ℕ, 1 ≤ j → (l = 2 → 2 ≤ j) →
      (l : ℤ_[l]) ^ j ∣ ((a ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1 → ‖large₂ b‖ ≤ ‖large₂ a‖ := by
    intro j h1 h2 hj
    rw [← norm_le_iff_dvd] at hj
    have h3 := hmax b hb
    rw [← norm_Lg h1 h2 _ hj, ← norm_Lg h1 h2 _ ((hmax b hb).trans hj), Lg_pow, Lg_pow, norm_mul,
      norm_mul] at h3
    have h4 : 0 < ‖(d : ℚ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast hd0)
    exact le_of_mul_le_mul_left h3 h4
  by_cases h : l = 2
  swap
  · exact main 1 le_rfl (fun h' => absurd h' h) (by rw [pow_one]; exact dvd_pow_sub_one hS hd ha)
  by_cases h4 : (l : ℤ_[l]) ^ 2 ∣ ((a ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1
  · exact main 2 (by norm_num) (fun _ => le_rfl) h4
  have hdv : ∀ u : ℤ_[l]ˣ, (l : ℤ_[l]) ^ 2 ∣ (u : ℤ_[l]) - 1 →
      (l : ℤ_[l]) ^ 2 ∣ ((u ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1 := by
    intro u hu
    have := sub_dvd_pow_sub_pow (u : ℤ_[l]) 1 d
    rw [one_pow] at this
    exact hu.trans this
  have ha' := (two_adic_cases h a).resolve_left fun h' => h4 (hdv a h')
  by_contra hlt
  rw [not_le] at hlt
  have hna : -a ∈ S := by
    rcases two_adic_cases h b with hb' | hb'
    · exact mem_of_norm_Lg_lt (by norm_num) (fun _ => le_rfl) hS hb hb' ha' (by rwa [Lg_neg])
    · refine mem_of_norm_Lg_lt (by norm_num) (fun _ => le_rfl) hS (S.mul_mem hb ha) ?_ ha' ?_
      · have e : ((b * a : ℤ_[l]ˣ) : ℤ_[l]) - 1 = (((-b : ℤ_[l]ˣ) : ℤ_[l]) - 1) * ((-a : ℤ_[l]ˣ) : ℤ_[l]) +
            (((-a : ℤ_[l]ˣ) : ℤ_[l]) - 1) := by
          simp only [Units.val_mul, Units.val_neg]; ring
        rw [e]
        exact dvd_add (hb'.mul_right _) ha'
      · rw [Lg_neg, Lg_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne']
        exact lt_max_of_lt_left hlt
  have hm1 : (-1 : ℤ_[l]ˣ) ∈ S := by
    have := S.mul_mem hna (S.inv_mem ha)
    rwa [neg_mul, mul_inv_cancel] at this
  have h5 := hd _ hm1 ⟨2, by norm_num, by simp⟩
  have h6 := hdv _ ha'
  rw [neg_pow, h5, one_mul] at h6
  exact h4 h6
