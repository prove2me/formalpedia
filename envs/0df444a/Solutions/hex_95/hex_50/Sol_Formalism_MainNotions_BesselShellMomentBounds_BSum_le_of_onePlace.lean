-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.BSum_le_of_onePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:37:39.908135+00:00
-- url     : https://prove2.me/submissions/c91082f0-3704-4fb3-82c1-b3c1a769a5b5

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_56.hex_4a.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_second_bound_64
import Theorems.hex_da.hex_77.Thm_Formalism_MainNotions_BesselShellMomentBounds_WLoc_nonneg
import Theorems.hex_22.hex_dd.Thm_Formalism_MainNotions_BesselShellMomentBounds_normWt_rpow
import Theorems.hex_f8.hex_f3.Thm_Formalism_MainNotions_BesselShellMomentBounds_term_le
import Theorems.hex_b6.hex_2e.Thm_Formalism_MainNotions_BesselShellMomentBounds_b_ge_of_StdHyp0
import Theorems.hex_c5.hex_ee.Thm_Formalism_MainNotions_BesselShellMomentBounds_arith_B
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution {Ch Cg dist CK p : ℝ} {P : ∀ (T T' : ℕ) (b : ℝ), BData D Ch Cg T T' b dist → Prop}
    {A e : ℕ} (hCg : 2 ≤ Cg) (he : 1 ≤ e) (hO : OnePlace D Ch Cg dist P A CK e p)
    (T T' : ℕ) (b : ℝ) (X : BData D Ch Cg T T' b dist) (hP : P T T' b X) :
    BSumRot D X (fun γ => normWt D T T' γ ^ p) ≤
      ENNReal.ofReal (Real.exp ((CK + 6) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e * (Fintype.card D.what₂.Tau : ℝ) *
        Real.log b)) * jSqG D X := by
  let v0 : D.what₂.Tau := D.eTau.symm 1
  obtain ⟨hk, -, -, -, -, hStd, -, -⟩ := X.hL v0
  have hb2 : 2 ≤ b := by
    have h1 := b_ge_of_StdHyp0 hk hStd.to0
    have h2 : (1 : ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * D.R.rS + D.R.k + 1))
    nlinarith
  have hka : (0 : ℝ) < kaRe D := hStd.2.2.2.1
  have hone : (kaRe D / kaRe D) ^ (2 * D.R.rS) = 1 := by rw [div_self hka.ne', one_pow]
  have hT1 : 1 ≤ T := by
    have := hStd.2.2.2.2.2.2.1
    rw [hone, mul_one, (X.hT v0).1] at this
    exact_mod_cast this
  have hT1' : 1 ≤ T' := by
    have := hStd.2.2.2.2.2.2.2.1
    rw [hone, mul_one, (X.hT v0).2] at this
    exact_mod_cast this
  have h1 : BSumRot D X (fun γ => normWt D T T' γ ^ p) ≤
      ∑' γ : {γ : Point D.host.E (D.R.rS + 1) // IsBPt D T T' γ}, ENNReal.ofReal (wPt D γ.1)⁻¹ *
        (ENNReal.ofReal ((b ^ (CK * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e)) ^ Fintype.card D.what₂.Tau) * jSqG D X) := by
    unfold BSumRot
    refine ENNReal.tsum_le_tsum fun γ => ?_
    have hW : (fun γ => normWt D T T' γ ^ p) γ.1 = ∏ v, WLoc D T T' v γ.1 ^ p := normWt_rpow D T T' γ.1 p
    rw [hW]
    exact term_le (Real.rpow_nonneg (by linarith) _) X γ.1 γ.2 _
      (fun v => Real.rpow_nonneg (WLoc_nonneg D T T' v γ.1) _) (fun v => hO T T' b X hP γ.1 γ.2 v)
  rw [ENNReal.tsum_mul_right] at h1
  refine h1.trans ?_
  refine (mul_le_mul' (theorem_B_second_bound_64 D T T' hT1 hT1') le_rfl).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (arith_B D.R.rS _ e he hb2)) le_rfl
end Formalism.MainNotions.BesselShellMomentBounds
