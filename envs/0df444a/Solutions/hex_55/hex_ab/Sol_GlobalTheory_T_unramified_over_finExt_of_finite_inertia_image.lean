-- Prove2me | solution 1 for GlobalTheory.T.unramified_over_finExt_of_finite_inertia_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:39.710162+00:00
-- url     : https://prove2.me/submissions/ef441494-cb17-4b36-91a3-f6654cd670a2

import Mathlib
import Definitions.hex_be.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOverFinExtOfFiniteInertiaImage
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_3f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOverFinExtOfFiniteInertiaImageStatement
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_PMon_unr_of_finite_inertia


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (r : ℕ) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)), IsRat r ρ → (ρ '' (IK K : Set ↥(GK K))).Finite → ∃ (K' : FinExt l) (hK : K.1 ≤ K'.1), (∀ g ∈ IK K', ρ ⟨g, GK_le hK g.2⟩ = 1) ∧ ∀ (g : ↥(GK K')) i j, ‖(((ρ ⟨g, GK_le hK g.2⟩ : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l) - (1 : Matrix n n (Om l)) i j‖ < 1 := by
  first | exact @GlobalTheory.PMon.unr_of_finite_inertia | exact GlobalTheory.PMon.unr_of_finite_inertia | (intros; apply GlobalTheory.PMon.unr_of_finite_inertia <;> assumption)
end _root_.GlobalTheory.T
