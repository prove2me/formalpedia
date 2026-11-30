-- Prove2me | solution 1 for GroundTheory.BlockD.exists_pos_bounds_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:42:21.177262+00:00
-- url     : https://prove2.me/submissions/fdcb0003-2ff0-421e-8915-025391853806

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_be.hex_c3.Def_GroundTheory_IdeleRoots_ClassicalIdeles_ExistsPosBoundsOfIsCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GroundTheory GroundTheory.BlockD
noncomputable section
namespace GroundTheory.BlockD
theorem _root_.solution {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ x ∈ S, lo ≤ f x ∧ f x ≤ hi := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C', hC'⟩ := hS.exists_bound_of_continuousOn
    (hf.inv₀ fun x => (hpos x).ne').continuousOn
  refine ⟨(max C' 1)⁻¹, max C 1, inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _)),
    lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ⟨?_, ?_⟩⟩
  · apply inv_le_of_inv_le₀ (hpos x)
    have h := hC' x hx
    rw [Real.norm_eq_abs] at h
    exact ((le_abs_self _).trans h).trans (le_max_left _ _)
  · have h := hC x hx
    rw [Real.norm_eq_abs] at h
    exact ((le_abs_self _).trans h).trans (le_max_left _ _)
end GroundTheory.BlockD
