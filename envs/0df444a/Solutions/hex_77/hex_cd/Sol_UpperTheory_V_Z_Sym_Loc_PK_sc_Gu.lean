-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.sc_Gu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:49:13.545514+00:00
-- url     : https://prove2.me/submissions/bfbf2703-2e8d-4edb-bd53-103926fb1021

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_03.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsFixPOrderPowIffLeAndAssocPow
import Definitions.hex_1b.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsUnitSmulOrderOfMemGs
import Definitions.hex_cd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrderLevelInjectiveOfSmulEq
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_NcardUnitTranslatesOrderEqRelIndex
import Definitions.hex_cb.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_FixMlIff
import Theorems.hex_4c.hex_b7.Thm_UpperTheory_V_Z_Sym_Loc_PS_sc_val
import Theorems.hex_01.hex_b5.Thm_UpperTheory_V_Z_Sym_Loc_algebraMap_etau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PK
theorem _root_.solution {v : Oˣ} {s : Kˣ} (h : algebraMap O K v = s) : PS.sc τ s ∈ Gu O τ := by
  have hs' : algebraMap O K ((v⁻¹ : Oˣ) : O) = ((s⁻¹ : Kˣ) : K) := by
    rw [Units.val_inv_eq_inv_val s, ← h]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, Units.inv_mul, map_one]
  change IsIntegral O ((PS.sc τ s : (Etau K τ)ˣ) : Etau K τ) ∧
    IsIntegral O (((PS.sc τ s)⁻¹ : (Etau K τ)ˣ) : Etau K τ)
  constructor
  · rw [PS.sc_val, ← h, ← algebraMap_etau]
    exact isIntegral_algebraMap
  · rw [← map_inv, PS.sc_val, ← hs', ← algebraMap_etau]
    exact isIntegral_algebraMap
end UpperTheory.V.Z.Sym.Loc.PK
