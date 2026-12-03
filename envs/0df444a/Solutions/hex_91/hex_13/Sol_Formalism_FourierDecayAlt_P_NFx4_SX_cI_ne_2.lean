-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.cI_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:04:24.832585+00:00
-- url     : https://prove2.me/submissions/6c1f4686-0be7-4d93-a4a0-50de6df84673

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_4e.hex_f5.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xC_ne
import Theorems.hex_70.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx6_xC_ne
import Theorems.hex_36.hex_b4.Thm_Formalism_FourierDecayAlt_P_Mx9_xC_ne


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
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (ρ : M.Ty P) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ((a * Complex.I : ℂ) - b * Complex.I) * M.xC P ρ (a * Complex.I) * M.xC P ρ (b * Complex.I) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ (xC_ne ρ _ (by simpa using ha))) (xC_ne ρ _ (by simpa using hb))
  rw [← sub_mul]; refine mul_ne_zero ?_ Complex.I_ne_zero
  exact_mod_cast sub_ne_zero.2 hab
end Formalism.FourierDecayAlt.P.NFx4.SX
