-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.Model.isFrobeniusLift_iff_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:18.168142+00:00
-- url     : https://prove2.me/submissions/2d1d31ba-193a-4224-ad38-b3086f8c1590

import Mathlib
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB
import Theorems.hex_dd.hex_bc.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_card_residue_field_model
import Theorems.hex_09.hex_98.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_mem_integral_closure_iff_norm
import Theorems.hex_2f.hex_a3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_mem_maximal_ideal_closure_iff_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime] (m : Model K p)
variable {m}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
namespace Model
theorem _root_.solution [IsNonarchimedeanLocalField K] {φ} (hφ : m.IsGalIso φ)
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : IsFrobeniusLift K g ↔ IsFrob p m.K' (φ g) := by
  constructor
  · intro h y hy
    have h1 := h (m.E.symm y) ((m.mem_integral_closure_iff_norm _).2 (by rwa [RingEquiv.apply_symm_apply]))
    rw [m.mem_maximal_ideal_closure_iff_norm, map_sub, map_pow, ← hφ, RingEquiv.apply_symm_apply, m.card_residue_field_model] at h1
    exact h1
  · intro h x hx
    have h1 := h (m.E x) ((m.mem_integral_closure_iff_norm _).1 hx)
    rw [m.mem_maximal_ideal_closure_iff_norm, map_sub, map_pow, ← hφ, m.card_residue_field_model]
    exact h1
end Model
end ReciprocityTheory.DiscreteGroups.LocalClassField
