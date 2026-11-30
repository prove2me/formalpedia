-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.lhsO_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:26:25.911412+00:00
-- url     : https://prove2.me/submissions/4a04337c-1d3c-4def-8dce-80e50f2f10ad

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_dc.hex_96.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_catM_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
namespace Formalism.L2.PairingIndexBounds.Ent.BidetPairing
theorem _root_.solution (A : Type) [CommRing A] (n : ℕ) (μ : Fin n → ℕ) (c : ℕ) (x x' : Fin n → ℕ → A)
    (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n) (hx : ∀ a i, i < n → x a i = x' a i) :
    lhsO A n μ c x I = lhsO A n μ c x' I := by
  unfold lhsO
  have : hvO (fun a i => C (x a i)) (yV A n) c (fun k => colH μ k.val) =
      hvO (fun a i => C (x' a i)) (yV A n) c (fun k => colH μ k.val) := by
    unfold hvO
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [catM_congr _ _ _ (fun a i => C (x' a i)) fun a i hi => by rw [hx a i hi]]
  rw [this]
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
