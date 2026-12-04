-- Prove2me | solution 1 for GlobalTheory.SmVec.norm_gard_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:01:15.408511+00:00
-- url     : https://prove2.me/submissions/ae02e114-7df9-4582-9993-5636a8b6eefd

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmVec
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {ε : Fin n → Bool} {P : Matrix (Fin n) (Fin n) ℂ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SmVec
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (φ : Matrix (Fin n) (Fin n) ℂ → ℝ) (w : H) :
    ‖gard ε σ φ w‖ ≤ (∫ g : Formalism.REAL.UJ ε, |φ (umat g)| ∂(Formalism.REAL.muG ε)) * ‖w‖ := by
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← MeasureTheory.integral_mul_const]
  congr 1
  funext g
  rw [norm_smul, hσ.2.1 _ g.2, Real.norm_eq_abs]
end GlobalTheory.SmVec
