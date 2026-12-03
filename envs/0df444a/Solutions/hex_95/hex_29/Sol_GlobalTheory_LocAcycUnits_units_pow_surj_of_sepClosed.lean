-- Prove2me | solution 1 for GlobalTheory.LocAcycUnits.units_pow_surj_of_sepClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:31:45.780293+00:00
-- url     : https://prove2.me/submissions/b5d50c57-462b-4992-a4e0-d820622da0a1

import Mathlib
import Definitions.hex_6c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationStrictHenselianEqConstMulUnitStatement
import Definitions.hex_20.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitPowEq
import Definitions.hex_74.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationPowSurj
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_UnitPowerExistence_exists_unit_pow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.LocAcycUnits
open Polynomial
namespace GlobalTheory.LocAcycUnits
theorem _root_.solution (O : Type) [CommRing O] [HenselianLocalRing O]
    [IsSepClosed (ResidueField O)] (q : ℕ) (hq : IsUnit (q : O)) (hq0 : 0 < q) (w : Oˣ) :
    ∃ v : Oˣ, v ^ q = w := by
  first
  | exact @_root_.GlobalTheory.UnitPowerExistence.exists_unit_pow_eq
  | exact _root_.GlobalTheory.UnitPowerExistence.exists_unit_pow_eq
  | (apply _root_.GlobalTheory.UnitPowerExistence.exists_unit_pow_eq <;> assumption)
  | (intros; apply _root_.GlobalTheory.UnitPowerExistence.exists_unit_pow_eq <;> assumption)
  | (intros; apply @_root_.GlobalTheory.UnitPowerExistence.exists_unit_pow_eq <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.UnitPowerExistence.exists_unit_pow_eq ..)
end GlobalTheory.LocAcycUnits
