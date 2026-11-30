-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrowthOfInvariants.finite_quot_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:30:16.033647+00:00
-- url     : https://prove2.me/submissions/a0bf6eab-5f89-4802-aaa6-24f17284e1ed

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Theorems.hex_40.hex_b0.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_card_quot_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrowthOfInvariants
namespace GlobalTheory.CompanionTheory.GrowthOfInvariants
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] {ϖ : O} (hϖ : ϖ ≠ 0)
    (hq : Finite (O ⧸ Ideal.span {ϖ})) (n : ℕ) : Finite (O ⧸ Ideal.span {ϖ ^ n}) := by
  have hpos : Nat.card (O ⧸ Ideal.span {ϖ}) ≠ 0 := Nat.card_pos.ne'
  exact Nat.finite_of_card_ne_zero (by rw [card_quot_pow ϖ hϖ n]; exact pow_ne_zero n hpos)
end GlobalTheory.CompanionTheory.GrowthOfInvariants
