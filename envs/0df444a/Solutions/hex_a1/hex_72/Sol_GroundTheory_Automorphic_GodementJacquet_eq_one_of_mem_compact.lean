-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.eq_one_of_mem_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:10:39.952247+00:00
-- url     : https://prove2.me/submissions/724eee54-d10c-4694-bb53-b92beda37b59

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Measure Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {G : Type*} [Group G] [TopologicalSpace G] (χ : G →* ℝ≥0)
    (hχ : Continuous χ) {K : Subgroup G} (hK : IsCompact (K : Set G)) {k : G} (hk : k ∈ K) :
    χ k = 1 := by
  obtain ⟨B, hB⟩ := (hK.image hχ).bddAbove
  have hbd : ∀ x ∈ K, χ x ≤ B := fun x hx => hB ⟨x, hx, rfl⟩
  have key : ∀ x ∈ K, ¬ 1 < χ x := fun x hx h1 => by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B h1
    rw [← map_pow] at hN
    exact (hbd _ (K.pow_mem hx N)).not_gt hN
  have hne : χ k ≠ 0 := by
    intro h0
    have := map_mul_eq_one χ (mul_inv_cancel k)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  rcases lt_trichotomy (χ k) 1 with h | h | h
  · exfalso
    refine key k⁻¹ (K.inv_mem hk) ?_
    rw [map_inv]
    exact one_lt_inv₀ (pos_iff_ne_zero.2 hne) |>.2 h
  · exact h
  · exact absurd h (key k hk)
end GroundTheory.Automorphic.GodementJacquet
