-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_ne_zero_forall_mem_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:41:17.068306+00:00
-- url     : https://prove2.me/submissions/8b07148e-2359-457a-a769-85e1728db821

import Mathlib
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_69.hex_93.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCount
import Theorems.hex_e5.hex_b8.Thm_GroundTheory_ProfCoh_exists_card_eq_prime_pow_of_nsmul
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel
namespace GroundTheory.ProfCoh
theorem _root_.solution {k G : Type*} [CommRing k] [Group G] {l : ℕ} [Fact l.Prime]
    (M : Rep k G) [Finite M] [Nontrivial M] (hl : ∀ m : M, l • m = 0) (W T : Subgroup G)
    (hT : ∀ g ∈ T, ∀ m : M, M.ρ g m = m) (hW : ∀ g ∈ W, ∃ n : ℕ, g ^ l ^ n ∈ T) :
    ∃ m : M, m ≠ 0 ∧ ∀ g ∈ W, M.ρ g m = m := by
  let H := W.map (Representation.asGroupHom M.ρ)
  have hH : IsPGroup l H := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨n, hn⟩ := hW g hg
    refine ⟨n, Subtype.ext (Units.ext (LinearMap.ext fun a => ?_))⟩
    simp only [SubmonoidClass.coe_pow, Subgroup.coe_one, Units.val_one, Module.End.one_apply]
    rw [← map_pow, Representation.asGroupHom_apply, hT _ hn]
  obtain ⟨d, hd⟩ := exists_card_eq_prime_pow_of_nsmul hl
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h1 := (Finite.one_lt_card_iff_nontrivial (α := M)).2 inferInstance
    rw [hd, pow_zero] at h1
    exact lt_irrefl _ h1
  have hcard : l ∣ Nat.card M := hd ▸ dvd_pow_self l hd0
  have h0 : (0 : M) ∈ MulAction.fixedPoints H M := fun h => by
    show (h : (M →ₗ[k] M)ˣ) • (0 : M) = 0
    exact smul_zero _
  obtain ⟨b, hb, hb0⟩ := hH.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hcard h0
  exact ⟨b, hb0.symm, fun g hg => hb ⟨_, g, hg, rfl⟩⟩
end GroundTheory.ProfCoh
