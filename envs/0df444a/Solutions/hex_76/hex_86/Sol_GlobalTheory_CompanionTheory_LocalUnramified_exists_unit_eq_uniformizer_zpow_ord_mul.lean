-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalUnramified.exists_unit_eq_uniformizer_zpow_ord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:25.379141+00:00
-- url     : https://prove2.me/submissions/5ce5b1bf-7e9f-4858-92d6-f5b17f09f805

import Mathlib
import Definitions.hex_70.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SummableUnitBounds_SBoundOf
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Theorems.hex_03.hex_e2.Thm_GroundTheory_LocalField_unitsEquivIntProd_fst
import Theorems.hex_96.hex_5c.Thm_GroundTheory_LocalField_unitsEquivIntProd_symm_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalUnramified
namespace GlobalTheory.CompanionTheory.LocalUnramified
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (a : Fˣ) :
    ∃ u : 𝒪[F]ˣ, (a : F) = (GLnLocal.uniformizer F : F) ^ ord (a : F) * ((u : 𝒪[F]) : F) := by
  have hϖ := irreducible_uniformizer F
  refine ⟨(unitsEquivIntProd hϖ a).2, ?_⟩
  have hx : a = unitsOfIntProd hϖ (unitsEquivIntProd hϖ a) := by
    rw [← unitsEquivIntProd_symm_apply, MulEquiv.symm_apply_apply]
  have h := coe_unitsOfIntProd hϖ (unitsEquivIntProd hϖ a).1 (unitsEquivIntProd hϖ a).2
  rw [Prod.mk.eta, ← hx, unitsEquivIntProd_fst hϖ a, toAdd_ofAdd] at h
  exact h
end GlobalTheory.CompanionTheory.LocalUnramified
