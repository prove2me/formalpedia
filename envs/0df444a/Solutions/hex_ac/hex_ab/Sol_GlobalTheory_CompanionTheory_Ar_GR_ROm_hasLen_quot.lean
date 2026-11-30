-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.ROm.hasLen_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:11.001405+00:00
-- url     : https://prove2.me/submissions/a0636ce4-8c45-4c4b-9b83-90768b9a479c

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
namespace GlobalTheory.CompanionTheory.Ar.GR.ROm
theorem _root_.solution {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
    (v : Valuation C NNReal) {M : Type} [AddCommGroup M] [Module R M] (φ : R →ₗ[R] M)
    (hφ : Function.Surjective φ) (δ : R) (hk : LinearMap.ker φ = Ideal.span {δ}) :
    HasLen v R M (v (algebraMap R C δ)) := by
  refine ⟨1, fun _ => δ, ⟨?_⟩, by simp⟩
  exact ((φ.quotKerEquivOfSurjective hφ).symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
    (LinearEquiv.funUnique (Fin 1) R (R ⧸ Ideal.span {δ})).symm
end GlobalTheory.CompanionTheory.Ar.GR.ROm
