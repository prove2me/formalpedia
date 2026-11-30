-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.finite_codim_one_zero_set_and_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:55:28.678658+00:00
-- url     : https://prove2.me/submissions/783a8e87-85b0-47ba-a0b6-466930725119

import Mathlib
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled
import Theorems.hex_8a.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_finite_primeSpectrum_height_one
import Theorems.hex_cc.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_primeSpectrum_height_one_le
import Theorems.hex_03.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ringKrullDim_stalk_fromSpec
import Theorems.hex_cc.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fromSpec_notMem_basicOpen_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution :
    ∀ (Z : Scheme.{0}) [IsIntegral Z] [IsNoetherian Z] (ϖ : Γ(Z, ⊤)), ϖ ≠ 0 →
      {x : Z | x ∉ Z.basicOpen ϖ ∧ ringKrullDim (Z.presheaf.stalk x) = 1}.Finite ∧
      ∀ y : Z, y ∉ Z.basicOpen ϖ →
        ∃ x : Z, x ∉ Z.basicOpen ϖ ∧ ringKrullDim (Z.presheaf.stalk x) = 1 ∧
          y ∈ closure {x} := by
  intro Z _ _ ϖ hϖ
  have hex : ∀ y : Z, ∃ U : Z.Opens, IsAffineOpen U ∧ y ∈ U := fun y => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact ⟨U, hU, hy⟩
  choose U hU hyU using hex
  have hne : ∀ y, Nonempty (U y) := fun y => ⟨⟨y, hyU y⟩⟩
  have hnoeth : ∀ y, IsNoetherianRing Γ(Z, U y) := fun y =>
    IsLocallyNoetherian.component_noetherian ⟨U y, hU y⟩
  have hres : ∀ y, Z.presheaf.map (homOfLE (le_top : U y ≤ ⊤)).op ϖ ≠ 0 := fun y h =>
    hϖ (map_injective_of_isIntegral Z (homOfLE (le_top : U y ≤ ⊤)) (h.trans (map_zero _).symm))
  constructor
  · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y : Z => (U y : Set Z))
      (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hyU y⟩)
    refine (t.finite_toSet.biUnion (fun y _ =>
      (finite_primeSpectrum_height_one (hres y)).image (hU y).fromSpec)).subset ?_
    rintro x ⟨hx, hx1⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    rw [← (hU y).range_fromSpec] at hxy
    obtain ⟨P, rfl⟩ := hxy
    refine ⟨P, ⟨(fromSpec_notMem_basicOpen_iff (hU y) ϖ P).mp hx, ?_⟩, rfl⟩
    rw [ringKrullDim_stalk_fromSpec (hU y) P] at hx1
    exact_mod_cast hx1
  · intro y hy
    have hy' : y ∈ Set.range (hU y).fromSpec := by
      rw [(hU y).range_fromSpec]; exact hyU y
    obtain ⟨P, hP⟩ := hy'
    obtain ⟨Q, hQ, hQ1, hQP⟩ := exists_primeSpectrum_height_one_le (hres y) P
      ((fromSpec_notMem_basicOpen_iff (hU y) ϖ P).mp (by rw [hP]; exact hy))
    refine ⟨(hU y).fromSpec Q, (fromSpec_notMem_basicOpen_iff (hU y) ϖ Q).mpr hQ, ?_, ?_⟩
    · rw [ringKrullDim_stalk_fromSpec (hU y) Q, hQ1]; rfl
    · have := ((PrimeSpectrum.le_iff_specializes Q P).mp hQP).map (hU y).fromSpec.continuous
      rw [hP] at this
      exact specializes_iff_mem_closure.mp this
end GlobalTheory.CompanionTheory.Ar.Flat
