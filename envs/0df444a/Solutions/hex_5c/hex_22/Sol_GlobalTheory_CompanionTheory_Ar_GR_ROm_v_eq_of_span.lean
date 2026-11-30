-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.ROm.v_eq_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:26:27.451543+00:00
-- url     : https://prove2.me/submissions/c6bb8e5e-30c3-485a-8b3d-5b8d7aae68f0

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d9.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusChainCarry
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_cc.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalCharacter
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_f3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalCharacterIdealPowers
import Definitions.hex_1f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusPowersStatement
import Definitions.hex_36.hex_39.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusProduct
import Theorems.hex_d6.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_GR_ROm_v_le_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.ROm
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
  {F : Type} [Field F]
namespace GlobalTheory.CompanionTheory.Ar.GR.ROm
theorem _root_.solution (hv : v.Integers R) {a b : R} (h : Ideal.span {a} = Ideal.span {b}) :
    v (algebraMap R C a) = v (algebraMap R C b) :=
  le_antisymm (v_le_of_mem hv (h ▸ Ideal.mem_span_singleton_self a))
    (v_le_of_mem hv (h ▸ Ideal.mem_span_singleton_self b))
end GlobalTheory.CompanionTheory.Ar.GR.ROm
