-- Prove2me | solution 1 for GlobalTheory.T.isPotentiallySemistable_of_semistable_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T23:25:58.482496+00:00
-- url     : https://prove2.me/submissions/f49ce955-4ae6-48b6-9bee-12f348edbf4f

import Mathlib
import Definitions.hex_dd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPotentiallySemistableOfSemistableRestrict
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_a8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPotentiallySemistableOfSemistableRestrictStatement
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_PMon_isPst_of_isSst_resTo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (K K' : FinExt l) (hK : K.1 ≤ K'.1) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V), IsSst P (resTo ρ hK) → IsPst P ρ := by
  first | exact @GlobalTheory.PMon.isPst_of_isSst_resTo | exact GlobalTheory.PMon.isPst_of_isSst_resTo | (intros; apply GlobalTheory.PMon.isPst_of_isSst_resTo <;> assumption)
end _root_.GlobalTheory.T
