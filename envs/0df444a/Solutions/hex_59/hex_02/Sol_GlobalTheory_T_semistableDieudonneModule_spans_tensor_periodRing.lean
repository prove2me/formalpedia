-- Prove2me | solution 1 for GlobalTheory.T.semistableDieudonneModule_spans_tensor_periodRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:44:54.479515+00:00
-- url     : https://prove2.me/submissions/81696750-5198-4cba-9cb9-5a24a2005061

import Mathlib
import Definitions.hex_30.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableDieudonneModuleSpansTensorPeriodRing
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_57.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableDieudonneModuleSpansTensorPeriodRingStatement
import Theorems.hex_f2.hex_5d.Thm_GlobalTheory_Pst_Dst_spans_tensor_Bst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V), IsSst P ρ → ∀ v : V, ∃ (k : ℕ) (a : Fin k → Bst P) (x : Fin k → V ⊗[ℚ_[l]] Bst P), (∀ i, x i ∈ Dst P ρ) ∧ v ⊗ₜ[ℚ_[l]] (1 : Bst P) = ∑ i, onB P ℚ_[l] V (LinearMap.mulLeft ℚ_[l] (a i)) (x i) := by
  first | exact @GlobalTheory.Pst.Dst_spans_tensor_Bst | exact GlobalTheory.Pst.Dst_spans_tensor_Bst | (intros; apply GlobalTheory.Pst.Dst_spans_tensor_Bst <;> assumption)
end _root_.GlobalTheory.T
