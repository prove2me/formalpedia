-- Prove2me | solution 1 for GlobalTheory.T.exists_galois_elem_cyclotomic_period_not_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:25:40.353211+00:00
-- url     : https://prove2.me/submissions/d0e01efd-7417-4f77-b932-de732aaffb22

import Mathlib
import Definitions.hex_69.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElemCyclotomicPeriodNotRootOfUnity
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElemCyclotomicPeriodNotRootOfUnityStatement
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_BKLim_exists_isZ_not_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), ∃ (g : ↥(GK K)) (z : ℂ_[l]), IsZ bk g z ∧ ∀ i : ℕ, 1 ≤ i → z ^ i ≠ 1 := by
  first | exact @GlobalTheory.BKLim.exists_isZ_not_root | exact GlobalTheory.BKLim.exists_isZ_not_root | (intros; apply GlobalTheory.BKLim.exists_isZ_not_root <;> assumption)
end _root_.GlobalTheory.T
