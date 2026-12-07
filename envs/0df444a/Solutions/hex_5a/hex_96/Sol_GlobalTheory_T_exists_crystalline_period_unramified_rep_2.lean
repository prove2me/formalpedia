-- Prove2me | solution 2 for GlobalTheory.T.exists_crystalline_period_unramified_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:50.919655+00:00
-- url     : https://prove2.me/submissions/581d984c-2da8-4f6a-bbb3-bfb581b1415e

import Mathlib
import Definitions.hex_42.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePeriodUnramifiedRep
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_85.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePeriodUnramifiedRepStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_82.hex_5e.Thm_GlobalTheory_UnrPer_exists_period_unramified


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (r : ℕ) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)), IsRat r ρ → (∀ g ∈ IK K, ρ g = 1) → (∀ g i j, ‖(((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l) - (1 : Matrix n n (Om l)) i j‖ < 1) → ∃ Q : GL n P.R.B, ∀ g : ↥(GK K), (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) * (Q : Matrix n n P.R.B).map (P.actQ (g : GQ l)) = Q := by
  first | exact @GlobalTheory.UnrPer.exists_period_unramified | exact GlobalTheory.UnrPer.exists_period_unramified | (intros; apply GlobalTheory.UnrPer.exists_period_unramified <;> assumption)
end _root_.GlobalTheory.T
