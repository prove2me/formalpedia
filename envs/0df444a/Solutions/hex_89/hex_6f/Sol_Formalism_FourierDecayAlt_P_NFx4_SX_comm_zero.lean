-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.comm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:51:53.244057+00:00
-- url     : https://prove2.me/submissions/13024928-9d09-45c8-90cf-3928c6a3439a

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_a3.hex_2d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rtt_ent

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
theorem _root_.solution (hS : Wd.IsStart d.QQ (M.qC P)) (σ ρ : M.Ty P) (u v : ℂ) :
    Pj d.κ σ * (d.QQ u 1 0 * d.QQ v 1 0 - d.QQ v 1 0 * d.QQ u 1 0) * Pj d.κ ρ = 0 ∨ u - v = 1 := by
  by_cases h : u - v = 1
  · exact Or.inr h
  · left
    have e := rtt_ent d hS u v 1 0 1 0
    have e2 : (u - v - 1) • (d.QQ u 1 0 * d.QQ v 1 0 - d.QQ v 1 0 * d.QQ u 1 0) = 0 := by
      rw [sub_smul, e, one_smul, sub_self]
    have e3 : d.QQ u 1 0 * d.QQ v 1 0 - d.QQ v 1 0 * d.QQ u 1 0 = 0 := by
      rcases smul_eq_zero.1 e2 with h' | h'
      · exact absurd (by linear_combination h') h
      · exact h'
    rw [e3, mul_zero, zero_mul]
end Formalism.FourierDecayAlt.P.NFx4.SX
