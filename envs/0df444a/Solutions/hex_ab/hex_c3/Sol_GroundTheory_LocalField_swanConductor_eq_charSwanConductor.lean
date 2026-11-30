-- Prove2me | solution 1 for GroundTheory.LocalField.swanConductor_eq_charSwanConductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:36:22.846666+00:00
-- url     : https://prove2.me/submissions/0672936a-9e51-444c-a7cd-2044188fbbcb

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_69.hex_82.Thm_GroundTheory_LocalField_codim_invariants_eq
import Theorems.hex_92.hex_7c.Thm_GroundTheory_LocalField_card_aut_eq_card_lowerRamificationGroup_zero_mul
import Theorems.hex_f2.hex_eb.Thm_GroundTheory_LocalField_artinConductor_eq_charArtinConductor
import Theorems.hex_2d.hex_8c.Thm_GroundTheory_LocalField_artinConductor_eq_codim_add_swanConductor
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_2d.hex_b8.Thm_GroundTheory_LocalField_residueDegree_pos
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GroundTheory.LocalField
theorem _root_.solution [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    (swanConductor ρ : ℂ) = charSwanConductor K L ρ.character := by
  classical
  have hG0 : (Nat.card (lowerRamificationGroup K L 0) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hf : (residueDegree K L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (residueDegree_pos K L).ne'
  have hcard : (Nat.card (L ≃ₐ[K] L) : ℂ) =
      Nat.card (lowerRamificationGroup K L 0) * residueDegree K L := by
    exact_mod_cast card_aut_eq_card_lowerRamificationGroup_zero_mul
  have hsub : ∑ σ : L ≃ₐ[K] L,
      (if σ ∈ lowerRamificationGroup K L 0 then ρ.character σ else 0) =
        ∑ h : lowerRamificationGroup K L 0, ρ.character h := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have hc := codim_invariants_eq (ρ.comp (lowerRamificationGroup K L 0).subtype)
  have hc' : ∑ h : lowerRamificationGroup K L 0,
      (Representation.character (ρ.comp (lowerRamificationGroup K L 0).subtype) 1 -
        Representation.character (ρ.comp (lowerRamificationGroup K L 0).subtype) h) =
      Nat.card (lowerRamificationGroup K L 0) * ρ.character 1 -
        ∑ h : lowerRamificationGroup K L 0, ρ.character h := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    rfl
  have hsplit := artinConductor_eq_codim_add_swanConductor ρ
  have hswan : (swanConductor ρ : ℂ) = (artinConductor ρ : ℂ) -
      ((finrank ℂ V - finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L 0).subtype)) : ℕ)
        : ℂ) := by
    rw [hsplit]
    push_cast
    ring
  have hsum : ∑ σ : L ≃ₐ[K] L, ρ.character σ * (swanCharacter K L σ : ℂ) =
      ∑ σ : L ≃ₐ[K] L, ρ.character σ * (artinCharacter K L σ : ℂ) -
        (Nat.card (L ≃ₐ[K] L) * ρ.character 1 -
          residueDegree K L * ∑ h : lowerRamificationGroup K L 0, ρ.character h) := by
    have hpt : ∀ σ : L ≃ₐ[K] L, ρ.character σ * (swanCharacter K L σ : ℂ) =
        ρ.character σ * artinCharacter K L σ -
          ((if σ = 1 then (Nat.card (L ≃ₐ[K] L) : ℂ) * ρ.character 1 else 0) -
            residueDegree K L *
              (if σ ∈ lowerRamificationGroup K L 0 then ρ.character σ else 0)) := by
      intro σ
      simp only [swanCharacter]
      push_cast
      split_ifs with h1 h2 <;> (try subst h1) <;> ring
    rw [Finset.sum_congr rfl fun σ _ ↦ hpt σ, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), ← Finset.mul_sum, hsub]
  rw [hswan, artinConductor_eq_charArtinConductor, hc, hc', charSwanConductor, charArtinConductor,
    hsum, hcard]
  field_simp
end GroundTheory.LocalField
