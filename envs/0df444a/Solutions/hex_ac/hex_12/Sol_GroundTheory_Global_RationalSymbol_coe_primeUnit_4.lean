-- Prove2me | solution 4 for GroundTheory.Global.RationalSymbol.coe_primeUnit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:09:01.395291+00:00
-- url     : https://prove2.me/submissions/702110c9-fb0a-42e4-9f70-2b19553e0d98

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
theorem solution {v v' : HeightOneSpectrum (𝓞 ℚ)} (h : v ≠ v') :
    ((primeUnit h : ℤ_[prime v]ˣ) : ℤ_[prime v]) = (prime v' : ℤ_[prime v]) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold prime; first | rfl | simp_all | ring | omega | grind | aesop)
