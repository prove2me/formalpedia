-- Prove2me | solution 1 for GroundTheory.LocalField.artinConductor_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:28.762275+00:00
-- url     : https://prove2.me/submissions/0e4027da-5288-4f6c-aeb9-5baf3d1891c1

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_19.hex_87.Thm_GroundTheory_LocalField_swanConductor_nonneg
import Theorems.hex_2d.hex_8c.Thm_GroundTheory_LocalField_artinConductor_eq_codim_add_swanConductor
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_e8.hex_d0.Thm_GroundTheory_LocalField_lowerRamificationGroup_antitone
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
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
theorem _root_.solution (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    artinConductor ρ = 0 ↔ ∀ σ ∈ lowerRamificationGroup K L 0, ρ σ = 1 := by
  constructor
  · intro h
    rw [artinConductor_eq_codim_add_swanConductor] at h
    have hs := swanConductor_nonneg ρ
    have hc : ((finrank ℂ V -
        finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L 0).subtype)) : ℕ) : ℚ) = 0 := by
      have := Nat.cast_nonneg (α := ℚ) (finrank ℂ V -
        finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L 0).subtype)))
      linarith
    have hle : finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L 0).subtype)) ≤
        finrank ℂ V := Submodule.finrank_le _
    have htop : invariants (ρ.comp (lowerRamificationGroup K L 0).subtype) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Nat.cast_eq_zero] at hc; omega)
    intro σ hσ
    ext v
    have hv : v ∈ invariants (ρ.comp (lowerRamificationGroup K L 0).subtype) := htop ▸ trivial
    exact hv ⟨σ, hσ⟩
  · intro h
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    have htop : invariants (ρ.comp (lowerRamificationGroup K L i).subtype) = ⊤ := by
      ext v
      simp only [Submodule.mem_top, iff_true, mem_invariants]
      intro g
      have hg : (g : L ≃ₐ[K] L) ∈ lowerRamificationGroup K L 0 :=
        lowerRamificationGroup_antitone K L (by omega) g.2
      simp [h _ hg]
    rw [htop, finrank_top, Nat.sub_self]
    simp
end GroundTheory.LocalField
