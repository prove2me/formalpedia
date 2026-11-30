-- Prove2me | solution 1 for KStar.Ram.splitsFor_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:36.735115+00:00
-- url     : https://prove2.me/submissions/cf410709-f77a-4b4f-8799-0dbcbf1e687c

import Definitions.hex_de.hex_e0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_IsImagQuad
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
private lemma inertia_le_decomp : inertiaUnits N l ≤ decompUnits N l := by
  intro u hu
  unfold inertiaUnits at hu
  unfold decompUnits
  rw [MonoidHom.mem_ker] at hu
  rw [Subgroup.mem_comap, hu]
  exact Subgroup.one_mem _
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
namespace KStar.Ram
theorem _root_.solution (ψ : DirichletCharacter ℂ N) :
    inertiaUnits N l ≤ decompUnits N l ∧
      (SplitsFor l ψ ↔ ∀ u ∈ decompUnits N l, ψ (u : ZMod N) = 1) := by
  refine ⟨inertia_le_decomp l, ?_⟩
  unfold SplitsFor
  rw [← mem_subgroupOfPrimitiveMapToOne_iff]
  simp only [subgroupOfPrimitiveMapToOne, Subgroup.mem_map, mem_annihilator_iff,
    Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨χ, hχ, rfl⟩ u hu
    unfold decompUnits at hu
    rw [Subgroup.mem_comap] at hu
    obtain ⟨k, hk⟩ := hu
    have h1 : MulChar.toUnitHom χ (ZMod.unitOfCoprime l
        (Nat.coprime_ordCompl (Fact.out : l.Prime) (NeZero.ne N))) = 1 := by
      rw [Units.ext_iff, MulChar.coe_toUnitHom, hχ, Units.val_one]
    rw [← MulChar.coe_toUnitHom, changeLevel_toUnitHom, MonoidHom.comp_apply, ← hk]
    simp only [map_zpow, h1, one_zpow, Units.val_one]
  · intro h
    have hf : ψ.FactorsThrough (ordCompl[l] N) := by
      rw [factorsThrough_iff_ker_unitsMap (Nat.ordCompl_dvd N l)]
      intro u hu
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
      exact h u (inertia_le_decomp l hu)
    obtain ⟨hd, χ, rfl⟩ := hf
    refine ⟨χ, ?_, rfl⟩
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime l
        (Nat.coprime_ordCompl (Fact.out : l.Prime) (NeZero.ne N)))
    have hmem : u ∈ decompUnits N l := by
      unfold decompUnits
      rw [Subgroup.mem_comap, hu]
      exact Subgroup.mem_zpowers _
    have := h u hmem
    rw [← MulChar.coe_toUnitHom, changeLevel_toUnitHom, MonoidHom.comp_apply, hu,
      MulChar.coe_toUnitHom] at this
    exact this
end KStar.Ram
