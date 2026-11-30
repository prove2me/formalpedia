-- Prove2me | solution 1 for GlobalTheory.EmbHeight.exists_opNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:19:59.280881+00:00
-- url     : https://prove2.me/submissions/22159a29-5e53-4fe8-8670-e74c0a8dff5b

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator
namespace GlobalTheory.EmbHeight
theorem _root_.solution (J : Matrix n m ℂ) (P : Matrix m n ℂ) (K : Matrix n n ℂ) :
    ∃ c : ℝ≥0, ∀ (x : Matrix m m ℂ) (h : ℝ≥0), 1 ≤ h → opNorm x ≤ h → opNorm (J * x * P + K) ≤ c * h := by
  refine ⟨‖J‖₊ * ‖P‖₊ + ‖K‖₊, fun x h h1 hx => ?_⟩
  have hx' : ‖x‖₊ ≤ h := hx
  calc opNorm (J * x * P + K) = ‖J * x * P + K‖₊ := rfl
    _ ≤ ‖J * x * P‖₊ + ‖K‖₊ := nnnorm_add_le _ _
    _ ≤ ‖J‖₊ * ‖x‖₊ * ‖P‖₊ + ‖K‖₊ := by
        gcongr
        exact (Matrix.l2_opNNNorm_mul _ _).trans (by gcongr; exact Matrix.l2_opNNNorm_mul _ _)
    _ ≤ ‖J‖₊ * h * ‖P‖₊ + ‖K‖₊ * h := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) h1
    _ = (‖J‖₊ * ‖P‖₊ + ‖K‖₊) * h := by ring
end GlobalTheory.EmbHeight
