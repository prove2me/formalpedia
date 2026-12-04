-- Prove2me | solution 1 for GlobalTheory.T.teichmullerEpsilonRoot_pow_sub_zeta_exp_mem_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:48.096131+00:00
-- url     : https://prove2.me/submissions/4c7b7495-0888-4167-830b-8a5af60c7d1a

import Mathlib
import Definitions.hex_75.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootPowSubZetaExpMemFiltration
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootPowSubZetaExpMemFiltrationStatement
import Theorems.hex_18.hex_e9.Thm_GlobalTheory_ExpImage_epsT_pow_taylor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ s m M : ℕ, io AI (epsT AI s ^ m) - oB P (P.ζQ s ^ m) * ∑ j ∈ Finset.range M, qB P (((m : ℚ_[l]) / (l : ℚ_[l]) ^ s) ^ j / (j.factorial : ℚ_[l])) * tD P ^ j ∈ FilB P (M : ℤ) := by
  first | exact @GlobalTheory.ExpImage.epsT_pow_taylor | exact GlobalTheory.ExpImage.epsT_pow_taylor | (intros; apply GlobalTheory.ExpImage.epsT_pow_taylor <;> assumption)
end _root_.GlobalTheory.T
