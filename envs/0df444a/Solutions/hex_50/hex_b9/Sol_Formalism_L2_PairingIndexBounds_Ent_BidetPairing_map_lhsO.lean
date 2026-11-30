-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.map_lhsO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:26:26.667906+00:00
-- url     : https://prove2.me/submissions/9c396f99-0a57-4994-b7fc-55d04af91d58

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_50.hex_7a.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_bidet__b8843e2cb82b
import Theorems.hex_ec.hex_8e.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hvO__a58ab57cb5b8
import Theorems.hex_3b.hex_78.Thm_Formalism_L2_G_Model_TS_Top_fockRMap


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
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
namespace Formalism.L2.PairingIndexBounds.Ent.BidetPairing
theorem _root_.solution {n : ℕ} (μ : Fin n → ℕ) (c : ℕ) (x : Fin n → ℕ → A)
    (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n) :
    f (lhsO A n μ c x I) = lhsO B n μ c (fun a i => f (x a i)) I := by
  unfold lhsO
  rw [← Top.fockRMap, map_hvO', map_bidet']
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
