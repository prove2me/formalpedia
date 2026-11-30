-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.toPadicInt_unitPart_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:20.151462+00:00
-- url     : https://prove2.me/submissions/d6f331f8-15e6-440e-ac5b-b598b07bf4d9

import Mathlib
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Definitions.hex_c7.hex_e9.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalCyclotomic
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Theorems.hex_71.hex_ea.Thm_GroundTheory_Global_RationalIdeles_ideleClassGroupEquiv_mk
import Theorems.hex_6d.hex_e3.Thm_GroundTheory_Global_RationalSymbol_toPadicInt_unitPart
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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.RationalSymbol
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
attribute [local instance] galCommGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (y : RationalIdeles.positiveSubgroup) (v : HeightOneSpectrum (𝓞 ℚ)) :
    toPadicInt (prime v) (unitPart (IdeleClassGroup.mk ℚ (y : IdeleGroup ℚ)) : ℤ̂) =
      ((unitAt y v : ℤ_[prime v]ˣ) : ℤ_[prime v]) := by
  have h := toPadicInt_unitPart (IdeleClassGroup.mk ℚ (y : IdeleGroup ℚ))
    (Rat.HeightOneSpectrum.primesEquiv v)
  rw [RationalIdeles.ideleClassGroupEquiv_mk] at h
  refine h.trans ?_
  change RationalIdeles.integersRingEquiv (fun v ↦ (((RationalIdeles.positiveSubgroupEquiv y).2 v :
    (v.adicCompletionIntegers ℚ)ˣ) : v.adicCompletionIntegers ℚ))
      (Rat.HeightOneSpectrum.primesEquiv v) = _
  exact Equiv.piCongrLeft_apply_apply (P := fun p : Nat.Primes ↦ ℤ_[p])
    (e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
    (fun v' ↦ (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v').toAlgEquiv.toRingEquiv
      (((RationalIdeles.positiveSubgroupEquiv y).2 v' : (v'.adicCompletionIntegers ℚ)ˣ) :
        v'.adicCompletionIntegers ℚ)) v
end GroundTheory.Global.RationalSymbol
