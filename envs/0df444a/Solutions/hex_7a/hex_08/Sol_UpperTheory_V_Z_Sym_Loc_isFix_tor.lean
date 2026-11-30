-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.isFix_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:30:39.720277+00:00
-- url     : https://prove2.me/submissions/02ef8548-df9a-4c40-b269-24448b923c4a

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Theorems.hex_20.hex_f7.Thm_UpperTheory_V_Z_Sym_Loc_sigL_ofE
import Theorems.hex_27.hex_4d.Thm_UpperTheory_V_Z_Sym_Loc_ofE_mul
import Theorems.hex_cd.hex_87.Thm_UpperTheory_V_Z_Sym_Loc_ofE_one
import Theorems.hex_6c.hex_91.Thm_UpperTheory_V_Z_Sym_Loc_ofE_star
import Theorems.hex_04.hex_90.Thm_UpperTheory_V_Z_Sym_Loc_quo_mul_star
import Theorems.hex_a3.hex_90.Thm_UpperTheory_V_Z_Sym_Loc_isFix_mulE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (c : K) (d m : EL Δ τ) (z : (Etau K τ)ˣ) (S : Set (Sp Δ τ)) : IsFix O c d m (tor Δ z '' S) ↔ IsFix O c d m S := by
  have h : ofE Δ (quo z) * star (ofE Δ (quo z)) = 1 := by rw [← ofE_star, ← ofE_mul, quo_mul_star, ofE_one]
  let Y : (EL Δ τ)ˣ := Units.mkOfMulEqOne _ _ h
  have := isFix_mulE (O := O) c d m Y S
  rw [show sigL (Y : EL Δ τ) = Y from sigL_ofE _, mul_assoc d, Units.mul_inv, mul_one, mul_assoc m,
    show (Y : EL Δ τ) * star (Y : EL Δ τ) = 1 from h, mul_one] at this
  exact this
end UpperTheory.V.Z.Sym.Loc
