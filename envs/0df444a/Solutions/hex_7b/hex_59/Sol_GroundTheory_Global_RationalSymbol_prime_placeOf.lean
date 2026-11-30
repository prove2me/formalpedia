-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.prime_placeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:41:47.922712+00:00
-- url     : https://prove2.me/submissions/a84cfe65-1d01-4a6a-bc33-29a2b78ac26a

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal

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
theorem _root_.solution (p : Nat.Primes) : prime (placeOf p) = p :=
  congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)
end GroundTheory.Global.RationalSymbol
