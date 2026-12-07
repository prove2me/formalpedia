-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBA.re_real_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:56:25.99108+00:00
-- url     : https://prove2.me/submissions/aca37e11-6256-4b58-8e85-97f39c8526dc

import Definitions.hex_3f.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtNonneg
import Definitions.hex_a5.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBA
open Formalism.FourierDecayAlt
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
theorem solution {W : Type} (c : ℝ) (Ws : Finset W) (p : W → ℝ) (N : W → ℂ) :
    ((c : ℂ) * ∑ w ∈ Ws, (p w : ℂ) * N w).re = c * ∑ w ∈ Ws, p w * (N w).re := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
