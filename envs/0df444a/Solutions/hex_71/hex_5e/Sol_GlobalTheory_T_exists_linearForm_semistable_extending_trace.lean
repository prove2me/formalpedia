-- Prove2me | solution 1 for GlobalTheory.T.exists_linearForm_semistable_extending_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:31.603807+00:00
-- url     : https://prove2.me/submissions/98b127ac-4faa-4cd7-83a8-4b959fb5830e

import Mathlib
import Definitions.hex_29.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableLinearFormOnConstants
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_4d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableLinearFormOnConstantsStatement
import Theorems.hex_0e.hex_c5.Thm_GlobalTheory_PMon_exists_phiSt_invariant_nondegenerate_linearForm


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l), ∃ lam : Bst P →ₗ[ℚ_[l]] ℚ_[l], (∀ c : ↥(K0 K), lam (phiSt P (Polynomial.C (algebraMap ↥(K0 K) P.R.B c))) = lam (Polynomial.C (algebraMap ↥(K0 K) P.R.B c))) ∧ ∀ c : ↥(K0 K), (∀ c' : ↥(K0 K), lam (Polynomial.C (algebraMap ↥(K0 K) P.R.B c') * Polynomial.C (algebraMap ↥(K0 K) P.R.B c)) = 0) → c = 0 := by
  first | exact @GlobalTheory.PMon.exists_phiSt_invariant_nondegenerate_linearForm | exact GlobalTheory.PMon.exists_phiSt_invariant_nondegenerate_linearForm | (intros; apply GlobalTheory.PMon.exists_phiSt_invariant_nondegenerate_linearForm <;> assumption)
end _root_.GlobalTheory.T
