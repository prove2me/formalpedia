-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.supp_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:56:55.089129+00:00
-- url     : https://prove2.me/submissions/5a05d42c-e88b-428c-87d4-f5829cfed30f

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_0a.hex_e2.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_add
import Theorems.hex_6c.hex_ae.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_neg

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
variable {P : M.Par}
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {δ : ℕ → ℤ} {X Y : A} (hX : Supp κ δ X) (hY : Supp κ δ Y) : Supp κ δ (X - Y) := by
  rw [sub_eq_add_neg]; exact supp_add κ hX (supp_neg κ hY)
end Formalism.FourierDecayAlt.P.NFx4.SX
