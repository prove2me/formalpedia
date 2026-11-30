-- Prove2me | solution 1 for GlobalTheory.Sieg.Gal.hasQ_tprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:16:08.420546+00:00
-- url     : https://prove2.me/submissions/5d551508-5fe9-4aa5-bbc7-8be382d5c0c3

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_77.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasQExpansionModularForm
import Definitions.hex_28.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevel
import Theorems.hex_31.hex_d0.Thm_GlobalTheory_Sieg_Gal_finite_fiber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model GlobalTheory.Sieg.Hol PowerSeries
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Gal
local notation "𝕢" => Function.Periodic.qParam
variable {σ : ℂ ≃+* ℂ} {h : ℝ} {f f' g g' : ℍ → ℂ}
namespace GlobalTheory.Sieg.Gal
theorem _root_.solution (hh : 0 < h) {e : ℕ → ℕ} (he : ∀ m, m ≤ e m) (w : ℂ) :
    HasQExpansion h (fun τ => ∏' m, (1 + 𝕢 h τ ^ e m * w))
      (PowerSeries.mk fun n => ∑ s ∈ (Finset.range (n + 1)).powerset with ∑ m ∈ s, e m = n, w ^ s.card) := by
  intro τ
  set Q := 𝕢 h τ with hQ
  have hq : ‖Q‖ < 1 := Function.Periodic.norm_qParam_lt_one hh τ.im_pos
  have hs : Summable fun m => ‖Q ^ e m * w‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right ‖w‖)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hq.le (he m)) (norm_nonneg _)
  have h1 := summable_finsetProd_of_summable_norm hs
  have h2 := h1.hasSum
  rw [← tprod_one_add h1] at h2
  have h3 := HasSum.tsum_fiberwise h2 (fun s => ∑ m ∈ s, e m)
  convert! h3 using 1
  funext n
  have e1 : (fun s : Finset ℕ => ∑ m ∈ s, e m) ⁻¹' {n} =
      (((Finset.range (n + 1)).powerset.filter fun s => ∑ m ∈ s, e m = n : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun hs => ⟨finite_fiber he n hs, hs⟩, fun hs => hs.2⟩
  rw [e1, Finset.tsum_subtype' _ (fun s : Finset ℕ => ∏ i ∈ s, Q ^ e i * w), coeff_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_filter.mp hs).2, Finset.prod_const, mul_comm]
end GlobalTheory.Sieg.Gal
