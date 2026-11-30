-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:59:33.229845+00:00
-- url     : https://prove2.me/submissions/3584627b-1989-4f83-8ee5-5aad9f83213d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_59.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfInvPiModXiPowBoundedDenominator
import Theorems.hex_cc.hex_91.Thm_GlobalTheory_CompanionTheory_InertiaEigenvalues_LPow_l_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertiaEigenvalues GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow
namespace GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (k n M : ℕ), 1 ≤ M → k ≤ (l - 1) * n → ((l : ℕ) : Ainf l) ^ (n + M - 1) ∈ Ideal.span {AI.π₁ ^ k, AI.ξ ^ M} :=
  fun l _ P AI k n M hM hk => l_pow_mem l P AI k n M hM hk
end GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow
