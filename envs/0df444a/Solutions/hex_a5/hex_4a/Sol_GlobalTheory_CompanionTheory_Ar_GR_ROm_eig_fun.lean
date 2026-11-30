-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.ROm.eig_fun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:19:40.15178+00:00
-- url     : https://prove2.me/submissions/3b49715e-f1be-4aee-a3c5-95cef46c5664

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
variable [Fintype F] [DecidableEq F]
omit [Fintype F] [DecidableEq F]
namespace GlobalTheory.CompanionTheory.Ar.GR.ROm
theorem _root_.solution (χ : MulChar F R) (r : R) (a x : F) :
    algebraMap R C (r * χ (a • x)) = algebraMap R C (χ a) * algebraMap R C (r * χ x) := by
  simp only [smul_eq_mul, map_mul]; ring
end GlobalTheory.CompanionTheory.Ar.GR.ROm
