-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.exists_adjoin_eq_of_natDegree_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:49:33.473622+00:00
-- url     : https://prove2.me/submissions/ccfa67d9-fa1b-410a-9ffd-ca0588c5fe9c

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution {F E : Type} [Field F] [Field E] [CharZero F] [Algebra F E]
    (L : IntermediateField F E) (B : ℕ) (key : ∀ y ∈ L, IsIntegral F y ∧ (minpoly F y).natDegree ≤ B) :
    ∃ x ∈ L, L ≤ F⟮x⟯ := by
  have hbound : ∀ y ∈ L, Module.finrank F F⟮y⟯ ≤ B := by
    intro y hy
    rw [adjoin.finrank (key y hy).1]
    exact (key y hy).2
  let D : Set ℕ := {d | ∃ y ∈ L, Module.finrank F F⟮y⟯ = d}
  have hDne : D.Nonempty := ⟨_, 0, L.zero_mem, rfl⟩
  have hDbdd : BddAbove D := ⟨B, by rintro d ⟨y, hy, rfl⟩; exact hbound y hy⟩
  obtain ⟨x, hxL, hxmax⟩ := Nat.sSup_mem hDne hDbdd
  have hle : ∀ y ∈ L, Module.finrank F F⟮y⟯ ≤ Module.finrank F F⟮x⟯ := by
    intro y hy
    rw [hxmax]
    exact le_csSup hDbdd ⟨y, hy, rfl⟩
  refine ⟨x, hxL, ?_⟩
  intro y hy
  have hx := key x hxL
  have hy' := key y hy
  haveI : FiniteDimensional F F⟮x, y⟯ := finiteDimensional_adjoin (by
    rintro z (rfl | rfl)
    · exact hx.1
    · exact hy'.1)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F F⟮x, y⟯
  have hz : F⟮(α : E)⟯ = F⟮x, y⟯ := by
    simpa only [lift_adjoin_simple, lift_top] using congr_arg lift hα
  have hKL : F⟮x, y⟯ ≤ L := by
    rw [adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact hxL
    · exact hy
  have hxK : F⟮x⟯ ≤ F⟮x, y⟯ := adjoin_simple_le_iff.2 (subset_adjoin F _ (by simp))
  have heq : F⟮x⟯ = F⟮x, y⟯ := by
    apply eq_of_le_of_finrank_le hxK
    rw [← hz]
    exact hle _ (hKL α.2)
  rw [heq]
  exact subset_adjoin F _ (by simp)
end GlobalTheory.KZ.ES.RootGal
