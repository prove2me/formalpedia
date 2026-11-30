-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.card_lubinTateTorsion_ltPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:07:27.363554+00:00
-- url     : https://prove2.me/submissions/203c0c27-f3bd-4e90-9606-96763bf9e906

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_e8.hex_f2.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_monic
import Theorems.hex_f5.hex_8e.Thm_GroundTheory_LocalField_FormalGroup_valuation_lt_one_of_aeval_ltPolyIter_eq_zero
import Theorems.hex_a6.hex_3f.Thm_GroundTheory_LocalField_FormalGroup_separable_ltPolyIter
import Theorems.hex_0b.hex_9f.Thm_GroundTheory_LocalField_FormalGroup_mem_lubinTateTorsion_ltPoly_iff
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π}
variable [IsSepClosed Ω]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (n : ℕ) :
    Nat.card (lubinTateTorsion Ω (hπ := hπ) (isLubinTateSeries_ltPoly π) n) =
      Nat.card 𝓀[K] ^ n := by
  classical
  set p := (ltPolyIter π n).map (algebraMap 𝒪[K] K)
  have hp0 : p ≠ 0 := ((ltPolyIter_monic π n).1.map _).ne_zero
  have hsep : p.Separable := separable_ltPolyIter hπ n
  have hcard : Fintype.card (p.rootSet Ω) = Nat.card 𝓀[K] ^ n := by
    rw [card_rootSet_eq_natDegree hsep (IsSepClosed.splits_codomain p hsep),
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K),
      (ltPolyIter_monic π n).2]
  rw [← hcard, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1.val, ?_⟩) ⟨?_, ?_⟩)
  · rw [mem_rootSet' (p := p)]
    exact ⟨Polynomial.map_ne_zero hp0, (mem_lubinTateTorsion_ltPoly_iff n x.1).mp x.2⟩
  · intro x y h
    exact Subtype.ext (IdealPoint.ext (by simpa using congrArg Subtype.val h))
  · rintro ⟨z, hz⟩
    rw [mem_rootSet' (p := p)] at hz
    refine ⟨⟨IdealPoint.mk z (valuation_lt_one_of_aeval_ltPolyIter_eq_zero hπ n hz.2), ?_⟩, rfl⟩
    exact (mem_lubinTateTorsion_ltPoly_iff n _).mpr hz.2
end GroundTheory.LocalField.FormalGroup
