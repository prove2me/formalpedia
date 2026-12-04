-- Prove2me | solution 1 for GlobalTheory.T.derived_action_smooth_vector_real_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:15:11.29058+00:00
-- url     : https://prove2.me/submissions/451990b7-5cd5-4eec-8cd3-fcfc61c5bea1

import Mathlib
import Definitions.hex_e8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivedActionSmoothVectorRealLinear
import Mathlib
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_99.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivedActionSmoothVectorRealLinearStatement
import Theorems.hex_59.hex_5c.Thm_GlobalTheory_SmVecLinear_dRep_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (P G : Matrix (Fin n) (Fin n) ℂ), IsUnit P → Pᴴ * Formalism.REAL.Jm ε * P = G → IsURepOn (UJset ε) σ → ∀ w ∈ smSub G (trRep σ P), (∀ X ∈ lieG G, ∀ Y ∈ lieG G, dRep (trRep σ P) (X + Y) w = dRep (trRep σ P) X w + dRep (trRep σ P) Y w) ∧ ∀ (a : ℝ), ∀ X ∈ lieG G, dRep (trRep σ P) (a • X) w = (a : ℂ) • dRep (trRep σ P) X w := by
  first | exact @GlobalTheory.SmVecLinear.dRep_linear | exact GlobalTheory.SmVecLinear.dRep_linear | (intros; apply GlobalTheory.SmVecLinear.dRep_linear <;> assumption)
end _root_.GlobalTheory.T
