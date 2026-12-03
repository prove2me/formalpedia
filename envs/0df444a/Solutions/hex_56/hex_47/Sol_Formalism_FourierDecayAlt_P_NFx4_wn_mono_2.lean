-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.wn_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:05:41.169299+00:00
-- url     : https://prove2.me/submissions/ef7ff4fa-dd24-4f71-a960-47524e4158b6

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_18.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx4_iter_dZb_cmono
import Theorems.hex_02.hex_85.Thm_Formalism_FourierDecayAlt_P_NFx4_iter_dZ_cmono
import Theorems.hex_31.hex_95.Thm_Formalism_FourierDecayAlt_P_NFx4_mono_self
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (ζ0 : ℂ) (j l a b : ℕ) :
    wn a b (mono ζ0 j l) ζ0 = if (a, b) = (j, l) then ((j.factorial * l.factorial : ℕ) : ℂ) else 0 := by
  have e : mono ζ0 j l = fun x => 1 * mono ζ0 j l x := by funext x; ring
  rw [wn, e, iter_dZb_cmono, iter_dZ_cmono]
  beta_reduce
  rw [mono_self]
  by_cases hab : (a, b) = (j, l)
  · simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    simp [Nat.descFactorial_self, mul_comm]
  · rw [if_neg hab]
    simp only [Prod.mk.injEq, not_and_or] at hab
    have h : (l.descFactorial b : ℂ) * (j.descFactorial a : ℂ) * (if j - a = 0 ∧ l - b = 0 then 1 else 0) = 0 := by
      rcases hab with ha | hb
      · rcases Nat.lt_or_gt_of_ne ha with ha | ha
        · rw [if_neg (by omega)]; ring
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr ha]; simp
      · rcases Nat.lt_or_gt_of_ne hb with hb | hb
        · rw [if_neg (by omega)]; ring
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hb]; simp
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
end Formalism.FourierDecayAlt.P.NFx4
