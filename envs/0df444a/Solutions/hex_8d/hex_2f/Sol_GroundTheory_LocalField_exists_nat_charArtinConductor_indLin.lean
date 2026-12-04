-- Prove2me | solution 1 for GroundTheory.LocalField.exists_nat_charArtinConductor_indLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:58:53.174213+00:00
-- url     : https://prove2.me/submissions/c2cd30c7-3137-4e13-8a85-441bab06e738

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d8.hex_27.Thm_GroundTheory_LocalField_exists_nat_charArtinConductor_inducedFun
import Theorems.hex_04.hex_0d.Thm_GroundTheory_LocalField_indFun_comp_toMonoidHom
import Theorems.hex_fc.hex_25.Thm_GroundTheory_LocalField_inducedFun_eq_indFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution (H : Subgroup (L ≃ₐ[K] L)) (l : H →* ℂˣ) :
    ∃ n : ℕ, charArtinConductor K L (indLin H l) = n := by
  set M := IntermediateField.fixedField H
  let e : H ≃* (L ≃ₐ[M] L) :=
    (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField H).symm).trans
      (IntermediateField.fixingSubgroupEquiv M)
  have hcomp : H.subtype.comp e.symm.toMonoidHom = AlgEquiv.restrictScalarsHom K := by
    ext σ x
    rfl
  obtain ⟨n, hn⟩ := exists_nat_charArtinConductor_inducedFun M (l.comp e.symm.toMonoidHom)
  refine ⟨n, ?_⟩
  rw [← hn, inducedFun_eq_indFun, ← hcomp, indLin]
  congr 1
  convert (indFun_comp_toMonoidHom H.subtype e.symm (fun h ↦ (l h : ℂ))).symm
  rfl
end GroundTheory.LocalField
