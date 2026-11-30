-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.map_rhsO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:28:29.823459+00:00
-- url     : https://prove2.me/submissions/7e6e7def-2c6a-425d-b164-8cdfae26687d

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_c1.hex_8f.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_hw__7470850dd84f
import Theorems.hex_fa.hex_46.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_unitM__2cbd161a208a
import Theorems.hex_3b.hex_78.Thm_Formalism_L2_G_Model_TS_Top_fockRMap
import Theorems.hex_98.hex_57.Thm_Formalism_L2_G_Pend_map_catM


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
    f (rhsO A n μ c x I) = rhsO B n μ c (fun a i => f (x a i)) I := by
  unfold rhsO
  rw [map_mul, map_prod, ← Top.fockRMap, map_hw']
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_catM, map_unitM']
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
