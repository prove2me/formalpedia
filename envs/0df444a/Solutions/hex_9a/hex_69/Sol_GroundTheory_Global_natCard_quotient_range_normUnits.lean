-- Prove2me | solution 1 for GroundTheory.Global.natCard_quotient_range_normUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:22:23.107703+00:00
-- url     : https://prove2.me/submissions/53c88a6d-e5b4-4b9b-adf0-60153300ef7e

import Mathlib
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Theorems.hex_ba.hex_0e.Thm_GroundTheory_Global_ker_normResidueSymbol
import Theorems.hex_f4.hex_d4.Thm_GroundTheory_Global_normResidueSymbol_surjective
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal WithZero
open scoped Pointwise
noncomputable section
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [CharZero k] {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra k M] [ValuativeExtension k M] [FiniteDimensional k M]
  [IsGalois k M] [IsMulCommutative (M ≃ₐ[k] M)]
omit [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension k M]
namespace GroundTheory.Global
theorem _root_.solution :
    Nat.card (kˣ ⧸ (normUnits k M).range) = Module.finrank k M := by
  have e : kˣ ⧸ (normUnits k M).range ≃* (M ≃ₐ[k] M) :=
    (QuotientGroup.quotientMulEquivOfEq ker_normResidueSymbol.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ normResidueSymbol_surjective)
  rw [Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank]
end GroundTheory.Global
