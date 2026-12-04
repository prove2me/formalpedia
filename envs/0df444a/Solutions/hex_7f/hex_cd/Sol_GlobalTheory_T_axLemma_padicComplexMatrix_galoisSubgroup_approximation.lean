-- Prove2me | solution 1 for GlobalTheory.T.axLemma_padicComplexMatrix_galoisSubgroup_approximation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:59.636484+00:00
-- url     : https://prove2.me/submissions/12642bfd-8113-41b5-a61c-dbd1aaede662

import Mathlib
import Definitions.hex_09.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaPadicComplexMatrixGaloisSubgroupApproxima
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_8f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaPadicComplexMatrixGaloisSubgroupApproximaStatement
import Theorems.hex_fe.hex_6a.Thm_GlobalTheory_AxLemma_ax_lemma_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] , ∃ c : ℝ, 0 < c ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (H : Subgroup ↥(GK K)) (Y : Matrix n n ℂ_[l]) (r : ℝ), 0 < r → (∀ g ∈ H, ∀ i j, ‖(Y.map (Formalism.Per.σC (g : GQ l)) - Y) i j‖ ≤ r) → ∃ Z : Matrix n n ℂ_[l], (∀ g ∈ H, Z.map (Formalism.Per.σC (g : GQ l)) = Z) ∧ ∀ i j, ‖(Y - Z) i j‖ ≤ c * r := by
  first | exact @GlobalTheory.AxLemma.ax_lemma_matrix | exact GlobalTheory.AxLemma.ax_lemma_matrix | (intros; apply GlobalTheory.AxLemma.ax_lemma_matrix <;> assumption)
end _root_.GlobalTheory.T
