-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.right_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:36:58.365153+00:00
-- url     : https://prove2.me/submissions/34676fa0-cc15-4ffd-a069-095935322e25

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_b5.hex_a4.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_eq_sum_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {δ : ℕ → ℤ} {X : A} (hX : Supp d.κ δ X) {ρ : M.Ty P} (h : ∀ τ, ¬ Off δ τ ρ) :
    Pj d.κ ρ * X = 0 := by
  rw [eq_sum_right d.κ (Pj d.κ ρ * X)]
  exact Finset.sum_eq_zero fun σ _ => hX σ ρ (h σ)
end Formalism.FourierDecayAlt.P.NFx4.SX
