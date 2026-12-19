-- Prove2me | solution 2 for GlobalTheory.T.coboundary_bcris_of_dualExponential_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T07:03:22.443794+00:00
-- url     : https://prove2.me/submissions/e7a2cd12-5880-411c-8819-87f3e9fe4fca

import Mathlib
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZero
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZeroStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_9d.Thm_GlobalTheory_KerExpCrys_cob_cris_of_expStar_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7), adm2 D → ArchimedeanSignatureMatching D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ), Lev l s → ∀ (e : ℕ) (z : GQ l → ℚ_[l]), ExpStar D.loc (Gj K s) e z 0 → ∃ x : (D.loc l).R.B, ∀ σ ∈ Gj K s, algebraMap ℚ_[l] (D.loc l).R.B (z σ) = (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) • (D.loc l).actQ σ x - x := by
  first | exact @GlobalTheory.KerExpCrys.cob_cris_of_expStar_zero | exact GlobalTheory.KerExpCrys.cob_cris_of_expStar_zero | (intros; apply GlobalTheory.KerExpCrys.cob_cris_of_expStar_zero <;> assumption)
end _root_.GlobalTheory.T
