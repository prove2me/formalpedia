-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.CobDetect.exists_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:42:08.074297+00:00
-- url     : https://prove2.me/submissions/141b3983-0f5d-4aba-a604-34f4a61a3b31

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_64.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMore
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_3b.hex_19.Thm_UpperTheory_Reformulated_B_DYdc6_main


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.CobDetect
open CategoryTheory
namespace GlobalTheory.CompanionTheory.LocDual.CobDetect
theorem _root_.solution {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (f : ∀ n, X (n + 1) → X n) : ∃ x : ∀ n, X n, ∀ n, f n (x (n + 1)) = x n :=
  _root_.UpperTheory.Reformulated.B.DYdc6.main f
end GlobalTheory.CompanionTheory.LocDual.CobDetect
