-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertRw.nsg_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:21:03.083578+00:00
-- url     : https://prove2.me/submissions/9537ecc2-5168-4f98-87f4-7c4d465e24df

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
import Theorems.hex_19.hex_e7.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_nsg_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertRw
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open Ad3.K.GL2LocalData (nsg rW)
variable {F : Type} [Field F] {E : Type} [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SphTheta.InertRw
theorem _root_.solution (hm : ∀ x y : F, x ≠ 0 → y ≠ 0 → nsg E (x * y) = nsg E x * nsg E y)
    (hs : ∀ x : F, x ≠ 0 → nsg E x * nsg E x = 1) {x : F} (hx : x ≠ 0) :
    nsg E x⁻¹ = nsg E x := by
  have h1 : nsg E x⁻¹ * nsg E x = 1 := by
    rw [← hm _ _ (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, nsg_one]
  calc nsg E x⁻¹ = nsg E x⁻¹ * (nsg E x * nsg E x) := by rw [hs x hx, mul_one]
    _ = nsg E x := by rw [← mul_assoc, h1, one_mul]
end GlobalTheory.CompanionTheory.SphTheta.InertRw
