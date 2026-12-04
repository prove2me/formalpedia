-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.good_part_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:01.742148+00:00
-- url     : https://prove2.me/submissions/c73a4bb4-2977-4cc3-bb1a-abc3535886dc

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_22.hex_7f.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_good_part_abstract_holds
import Theorems.hex_51.hex_c6.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_eval_monic_sum_C_mul_X_pow
import Theorems.hex_36.hex_3b.Thm_Formalism_CohomologicalDescent_Symmetrization_coefficient_operators_hold
import Theorems.hex_9f.hex_b7.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : GoodPart := by
  intro K R P M I _ _ _ _ _ _ _ _ EM hEM n Mt χ h3a htop w good hbad
  obtain ⟨c, hc1, -, hc3, -⟩ := coefficient_operators_hold K K R P M EM hEM n
  have hχ : ∀ τ a, ∀ y ∈ Mt τ, c a y = χ τ a • y := by
    intro τ a y hy
    obtain ⟨z', rfl⟩ := toSym_surjective (k := K) y
    rw [hc1, h3a τ a z' hy]
  have hr := good_part_abstract_holds K _ I n c Mt χ hχ htop w
  constructor
  · intro z
    have h1 : toSym K (AA K EM n w z) ∈ LinearMap.range
        (w ^ n • (1 : Module.End K (Sym (R × P) n → M)) + ∑ a : Fin n, w ^ a.val • c a) := by
      rw [hc3]; exact LinearMap.mem_range_self _ _
    rw [hr] at h1
    refine (iSup₂_le fun τ hτ => ?_ : _ ≤ ⨆ τ ∈ good, Mt τ) h1
    have hg : τ ∈ good := by
      by_contra hg
      exact hτ (by rw [← eval_monic_sum_C_mul_X_pow]; exact hbad τ hg)
    exact le_iSup₂_of_le τ hg le_rfl
  · intro hgood y hy
    have h1 : y ∈ LinearMap.range
        (w ^ n • (1 : Module.End K (Sym (R × P) n → M)) + ∑ a : Fin n, w ^ a.val • c a) := by
      rw [hr]
      refine (iSup₂_le fun τ hτ => ?_ : (⨆ τ ∈ good, Mt τ) ≤ _) hy
      exact le_iSup₂_of_le (f := fun τ (_ : τ ∈ {τ : I | w ^ n + ∑ a : Fin n, χ τ a * w ^ a.val ≠ 0}) => Mt τ) τ
        (by have := hgood τ hτ; rwa [eval_monic_sum_C_mul_X_pow] at this) le_rfl
    obtain ⟨y', rfl⟩ := h1
    obtain ⟨z, rfl⟩ := toSym_surjective (k := K) y'
    exact ⟨z, (hc3 w z).symm⟩
end Formalism.CohomologicalDescent.BinaryFormsExample
