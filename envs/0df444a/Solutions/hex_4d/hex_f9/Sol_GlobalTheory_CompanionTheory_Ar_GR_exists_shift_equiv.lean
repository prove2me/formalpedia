-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.exists_shift_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:42:51.403533+00:00
-- url     : https://prove2.me/submissions/9798555f-c157-4a66-ab6b-30398422c1f4

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_48.hex_40.Def_ReciprocityTheory_DualLattices_ImportsAlt
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_be.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGeneratesStatement
import Definitions.hex_04.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussSumValuationTeichmullerStatement
import Definitions.hex_fa.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalCharacterIdealPowersStatement
import Definitions.hex_6d.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualHopfOrderGaussSumStatement
import Definitions.hex_e0.hex_9d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraFurther
import Definitions.hex_b7.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSplitIdempotentConjugation
import Theorems.hex_c8.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_main
import Theorems.hex_71.hex_8f.Thm_UpperTheory_Reformulated_B_AddCharacterCount_main
import Theorems.hex_39.hex_2d.Thm_UpperTheory_Reformulated_B_Yde4_main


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR
namespace GlobalTheory.CompanionTheory.Ar.GR
theorem _root_.solution {C F : Type} [Field C] [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F C) (hψ : ψ ≠ 1) :
    ∃ e : F ≃ AddChar F C, (∀ h h', e (h + h') = e h * e h') ∧ ∀ h a, e h a = ψ (h * a) :=
  _root_.UpperTheory.Reformulated.B.AddCharacterCount.main ψ hψ
end GlobalTheory.CompanionTheory.Ar.GR
