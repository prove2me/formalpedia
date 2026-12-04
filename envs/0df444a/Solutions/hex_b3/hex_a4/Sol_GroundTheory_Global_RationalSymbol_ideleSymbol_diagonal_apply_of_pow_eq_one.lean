-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.ideleSymbol_diagonal_apply_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:17:35.279811+00:00
-- url     : https://prove2.me/submissions/ced3b60f-fec1-4440-90d7-cbe6822caeb8

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Theorems.hex_7b.hex_59.Thm_GroundTheory_Global_RationalSymbol_prime_placeOf
import Theorems.hex_ce.hex_8f.Thm_GroundTheory_Global_RationalSymbol_apply_eq_of_pow_eq_one_of_forall_prime_pow
import Theorems.hex_12.hex_52.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_diagonal_apply_of_pow_eq_one_of_prime_pow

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
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (a : ℚˣ) {n : ℕ} (hn : n ≠ 0) {ζ : L}
    (hζ : ζ ^ n = 1) : ideleSymbol ℚ L (diagonal ℚ a) ζ = ζ :=
  apply_eq_of_pow_eq_one_of_forall_prime_pow _ (fun p k hp ξ hξ ↦ by
    exact ideleSymbol_diagonal_apply_of_pow_eq_one_of_prime_pow L a (placeOf ⟨p, hp⟩) (n := k)
      (by rw [prime_placeOf ⟨p, hp⟩]; exact hξ)) hn hζ
end GroundTheory.Global.RationalSymbol
