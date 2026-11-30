-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.pair_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:36.408766+00:00
-- url     : https://prove2.me/submissions/5bfc6b42-5a08-423c-97f5-6965de942e0f

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Theorems.hex_b1.hex_b2.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_sum_C_mul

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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] [CharZero Kc]
namespace Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
theorem _root_.solution (hB : XB) (hG : XG) (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (φ : Frm X j La La') (P : DA X Kc j)
    (f : MvPowerSeries (X.ZA j) Kc) (T' : XspC (X.Pj (j + 1)) Kc) (κ : Kc) (Ist : X.ColCh j) (i0 : X.Pl → ℕ) (xK : X.FrI j → Kc)
    (h : ∀ d0 : X.ZA j → Kc, fockR (evD X Kc j (fun y => ∑ z, bc Kc φ z y * d0 z) P) T' =
      κ * eval d0 (map (eval₂Hom (Int.castRingHom Kc) xK) (X.PI j Ist i0))) :
    fockR (pairD X Kc j P (linSub (bc Kc φ) f)) T' = κ * eval xK (applyD (X.PI j Ist i0) f) := by
  have : Infinite Kc := CharZero.infinite Kc
  have h1 := hB p X Kc j La La' φ P f (fockL T') (C κ * map (eval₂Hom (Int.castRingHom Kc) xK) (X.PI j Ist i0))
    (fun d0 => by rw [map_mul, eval_C]; exact (h d0).symm)
  rw [sum_C_mul, hG] at h1
  exact h1
end Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
