-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.dvd_of_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:44:54.578798+00:00
-- url     : https://prove2.me/submissions/bd77bbc0-69a6-46fd-81fd-09e790301df2

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_f4.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MulRing
import Theorems.hex_7f.hex_08.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_gcd_one
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
namespace Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
theorem _root_.solution {a : ℕ} {b c : ℤ} {d : ℕ} (hOK : CmOK a b c d) (y : ℤ)
    (hb : (a : ℤ) ∣ y * b) (hc : (a : ℤ) ∣ y * c) : (a : ℤ) ∣ y := by
  have e1 := Int.gcd_eq_gcd_ab b c
  have e2 := Int.gcd_eq_gcd_ab (a : ℤ) (Int.gcd b c : ℤ)
  rw [gcd_one hOK] at e2
  set u := Int.gcdA b c
  set v := Int.gcdB b c
  set u' := Int.gcdA (a : ℤ) (Int.gcd b c : ℤ)
  set v' := Int.gcdB (a : ℤ) (Int.gcd b c : ℤ)
  have hy : y = (a : ℤ) * (y * u') + (y * b) * (u * v') + (y * c) * (v * v') := by
    push_cast at e2
    linear_combination y * e2 + y * v' * e1
  rw [hy]
  exact dvd_add (dvd_add (dvd_mul_right _ _) (hb.mul_right _)) (hc.mul_right _)
end Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
