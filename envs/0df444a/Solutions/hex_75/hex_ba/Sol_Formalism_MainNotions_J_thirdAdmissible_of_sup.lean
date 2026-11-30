-- Prove2me | solution 1 for Formalism.MainNotions.J.thirdAdmissible_of_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:38.627162+00:00
-- url     : https://prove2.me/submissions/d561d6f4-bb74-4ac2-996c-22e2784c1951

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Theorems.hex_a8.hex_86.Thm_Formalism_MainNotions_J_scale_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : placeRankTwoOne.Loc D X) (Cn C1 cL CG C : ℝ)
    (h1 : flipTwoThree.Conclusion1 D Cn C1 large₂.sc.x) (hN : NumsL D large₂ Cn cL) (hCl : ∀ u, flipTwoThree.ClsTie D u)
    (hG : FactDGam D CG) (hsup : placeRankTwoOne.ThetaSupBound D large₂ X Lc C)
    (hcL : 1 ≤ cL) (hCG : 0 ≤ CG) (hC : max C1 0 * cL ≤ C) (hC' : 2 * CG ≤ C) :
    placeRankTwoOne.adm3 D large₂ X Lc C := by
  have hsc := scale_pos large₂.sc
  have hL0 : 0 < large₂.sc.L := hsc.2.1
  have hL1 : 1 ≤ large₂.sc.L := Real.one_le_rpow large₂.sc.one_lt_alt.le large₂.sc.eps_pos.le
  have hcL0 : 0 ≤ cL := by linarith
  have hf2 : 2 ≤ 2 * D.R.ord := le_trans D.R.two_le_m D.R.m_le_f
  have hf : (2 : ℝ) ≤ D.R.f := by
    show (2 : ℝ) ≤ ((2 * D.R.ord : ℕ) : ℝ)
    exact_mod_cast hf2
  have hfN : (D.R.f : ℝ) ≤ D.R.N D.R.m := by
    have : 2 * D.R.ord ≤ D.R.k + D.R.m * (D.R.t + 1) := le_trans D.R.f_le_k (Nat.le_add_right _ _)
    show ((2 * D.R.ord : ℕ) : ℝ) ≤ ((D.R.k + D.R.m * (D.R.t + 1) : ℕ) : ℝ)
    exact_mod_cast this
  have hF0 : (0 : ℝ) < D.R.f := by linarith
  have hN0 : (0 : ℝ) < D.R.N D.R.m := by linarith
  unfold placeRankTwoOne.adm3
  refine ⟨hsup, ?_, ?_⟩
  · intro u i hi
    have h1' := (h1 u _ _ _ _ _ (hN u) (hCl u)).1 i hi
    have eT : flipTwoThree.Tu D u = (D.mem u).A.T := rfl
    rw [eT] at h1'
    have hlT : 0 ≤ Real.log ((D.mem u).A.T : ℝ) := Real.log_natCast_nonneg _
    have hlg : 0 ≤ Real.log ((D.host.g 0 : ℝ) * D.host.g 1) := by
      have := Real.log_natCast_nonneg (D.host.g 0 * D.host.g 1)
      push_cast at this
      exact this
    have hM1 : C1 ≤ max C1 0 := le_max_left _ _
    have hM0 : 0 ≤ max C1 0 := le_max_right _ _
    have q1 : C1 * cL ≤ C := le_trans (mul_le_mul_of_nonneg_right hM1 hcL0) hC
    have q2 : C1 ≤ C := by have := mul_le_mul_of_nonneg_left hcL hM0; linarith
    have hN2 : (0 : ℝ) ≤ (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 := mul_nonneg hF0.le (sq_nonneg _)
    have e1 := mul_nonneg (sub_nonneg.mpr q1) (mul_nonneg hN2 hL0.le)
    have e2 := mul_nonneg (sub_nonneg.mpr q2) (mul_nonneg hN2 (add_nonneg hlT hlg))
    have hX : Real.log (Fintype.card ((D.mem u).C.cls i) : ℝ) ≤
        C * D.R.f * placeRankTwoOne.NN D ^ 2 * (large₂.sc.L + Real.log ((D.mem u).A.T : ℝ) +
          Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) := by
      rw [show placeRankTwoOne.NN D = (D.R.N D.R.m : ℝ) from rfl]
      linarith
    rcases Nat.eq_zero_or_pos (Fintype.card ((D.mem u).C.cls i)) with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact (Real.exp_pos _).le
    · calc (Fintype.card ((D.mem u).C.cls i) : ℝ)
          = Real.exp (Real.log (Fintype.card ((D.mem u).C.cls i) : ℝ)) :=
            (Real.exp_log (by exact_mod_cast hpos)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hX
  · intro u i c hi
    have hdpos := (D.mem u).C.DGam_pos
    have hle : Nat.card ((D.mem u).C.stab i c) ≤ (D.mem u).C.DGam :=
      Nat.le_of_dvd hdpos ((D.mem u).C.dvd_DGam i hi c)
    have hGu := hG u
    have hlog : Real.log ((D.R.f : ℝ) * D.R.N D.R.m) ≤ 2 * (D.R.N D.R.m : ℝ) * large₂.sc.L := by
      rw [Real.log_mul hF0.ne' hN0.ne']
      have a1 := Real.log_le_sub_one_of_pos hF0
      have a2 := Real.log_le_sub_one_of_pos hN0
      have a3 := mul_le_mul_of_nonneg_left hL1 hN0.le
      linarith
    have hY : Real.log ((D.mem u).C.DGam : ℝ) ≤ C * D.R.f * placeRankTwoOne.NN D ^ 2 * large₂.sc.L := by
      rw [show placeRankTwoOne.NN D = (D.R.N D.R.m : ℝ) from rfl]
      have b1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg (mul_nonneg hCG hF0.le) hN0.le)
      have b2 := mul_nonneg (sub_nonneg.mpr hC') (mul_nonneg (mul_nonneg hF0.le (sq_nonneg (D.R.N D.R.m : ℝ))) hL0.le)
      linarith
    calc (Nat.card ((D.mem u).C.stab i c) : ℝ) ≤ ((D.mem u).C.DGam : ℝ) := by exact_mod_cast hle
      _ = Real.exp (Real.log ((D.mem u).C.DGam : ℝ)) := (Real.exp_log (by exact_mod_cast hdpos)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hY
end Formalism.MainNotions.J
