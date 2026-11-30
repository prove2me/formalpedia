-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.lA_lt_lStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:36:45.14436+00:00
-- url     : https://prove2.me/submissions/ead8375b-7305-40c5-8d9f-0421ddfa99d4

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_66.hex_ac.Thm_Formalism_MainNotions_TwistedPlaces_xC_le_U
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U
import Theorems.hex_65.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_x_le_U
import Theorems.hex_47.hex_89.Thm_Formalism_MainNotions_TwistedPlaces_Den_le_U
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_49.Thm_Formalism_MainNotions_TwistedPlaces_m_le_f
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
private theorem sc_b_ge_const_mul_Ub_pow_eighteen : 4 * 10 ^ 6 * (C + 1) ^ 2 * Ub L C ^ 18 ≤ L.sc.b := by
  have hx1 : (1:ℝ) ≤ L.sc.x := le_trans (by norm_num) hL.x100
  have hx0 : (0:ℝ) < L.sc.x := by linarith
  have hA : (C + 1) ^ 2 ≤ (C + 1) ^ 3 := by nlinarith [mul_nonneg (sq_nonneg (C + 1)) hC.le]
  have hx2 : 4 * 10 ^ 6 * (C + 1) ^ 2 ≤ L.sc.x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hL.x100 hx0.le, hL.xK, hA, sq_nonneg (C + 1)]
  have hxp : L.sc.x ^ 2 ≤ L.sc.x ^ (2 * C + 4) := by
    rw [← Real.rpow_two L.sc.x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hUb : Ub L C ^ 18 = L.sc.x ^ ((C + 2) * 18) * Real.exp (18 * L.sc.x ^ (L.sc.eps / 4)) := by
    unfold Ub
    rw [mul_pow, ← Real.rpow_mul_natCast hx0.le, ← Real.exp_nat_mul]
    norm_num
  have hkey := hL.ex
  have hsplit1 : L.sc.x ^ (20 * C + 40) = L.sc.x ^ ((C + 2) * 18) * L.sc.x ^ (2 * C + 4) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hsplit2 : Real.exp (20 * L.sc.x ^ (L.sc.eps / 4)) =
      Real.exp (18 * L.sc.x ^ (L.sc.eps / 4)) * Real.exp (2 * L.sc.x ^ (L.sc.eps / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit1, hsplit2] at hkey
  have h1 : (1:ℝ) ≤ L.sc.x ^ (C + 2) := Real.one_le_rpow hx1 (by linarith)
  have hE2 : (1:ℝ) ≤ Real.exp (2 * L.sc.x ^ (L.sc.eps / 4)) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
  have hP : 0 ≤ L.sc.x ^ ((C + 2) * 18) := Real.rpow_nonneg hx0.le _
  have hQ : 0 ≤ Real.exp (18 * L.sc.x ^ (L.sc.eps / 4)) := (Real.exp_pos _).le
  have hR : 4 * 10 ^ 6 * (C + 1) ^ 2 ≤ L.sc.x ^ (2 * C + 4) := le_trans hx2 hxp
  have hX0 : 0 ≤ Real.exp (L.sc.x ^ (L.sc.eps / 3)) := (Real.exp_pos _).le
  show 4 * 10 ^ 6 * (C + 1) ^ 2 * Ub L C ^ 18 ≤ Real.exp (L.sc.x ^ L.sc.eps)
  rw [hUb]
  calc 4 * 10 ^ 6 * (C + 1) ^ 2 * (L.sc.x ^ ((C + 2) * 18) * Real.exp (18 * L.sc.x ^ (L.sc.eps / 4)))
      ≤ L.sc.x ^ (2 * C + 4) * (L.sc.x ^ ((C + 2) * 18) * Real.exp (18 * L.sc.x ^ (L.sc.eps / 4))) :=
        mul_le_mul_of_nonneg_right hR (mul_nonneg hP hQ)
    _ ≤ L.sc.x ^ (2 * C + 4) * (L.sc.x ^ ((C + 2) * 18) * Real.exp (18 * L.sc.x ^ (L.sc.eps / 4))) *
          Real.exp (2 * L.sc.x ^ (L.sc.eps / 4)) :=
        le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hx0.le _) (mul_nonneg hP hQ)) hE2
    _ = L.sc.x ^ ((C + 2) * 18) * L.sc.x ^ (2 * C + 4) *
          (Real.exp (18 * L.sc.x ^ (L.sc.eps / 4)) * Real.exp (2 * L.sc.x ^ (L.sc.eps / 4))) := by ring
    _ ≤ Real.exp (L.sc.x ^ (L.sc.eps / 3)) := hkey
    _ ≤ L.sc.x ^ (C + 2) * Real.exp (L.sc.x ^ (L.sc.eps / 3)) := le_mul_of_one_le_left hX0 h1
    _ ≤ Real.exp (L.sc.x ^ L.sc.eps) := hL.Xb
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Point
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Point
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions
end Formalism.MainNotions.TwistedPlaces
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : lA L < lStar L := by
  have hP' := hPar
  unfold ParametersPolynomiallyBounded at hP'
  obtain ⟨-, -, hk, -, -, hde, -, -⟩ := hP'
  have hU1 := one_le_U L hC P hPar hL
  have hxU := x_le_U L hC P hPar hL
  have hCU := xC_le_U L hC P hPar hL
  have hDen := Den_le_U L hC P hPar hL
  have hb := sc_b_ge_const_mul_Ub_pow_eighteen L hC P hPar hL
  have hx1 : (1:ℝ) ≤ L.sc.x := le_trans (by norm_num) hL.x100
  have hx0 : (0:ℝ) < L.sc.x := by linarith
  have hxe : L.sc.x ^ L.sc.eps ≤ Ub L C := by
    have h : L.sc.x ^ L.sc.eps ≤ L.sc.x ^ (1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [L.sc.eps_lt])
    rw [Real.rpow_one] at h; exact le_trans h hxU
  have hxe0 : 0 < L.sc.x ^ L.sc.eps := Real.rpow_pos_of_pos hx0 _
  have hxe0' : 0 ≤ L.sc.x ^ L.sc.eps := hxe0.le
  have hinv : L.sc.x ^ (-L.sc.eps) * L.sc.x ^ L.sc.eps = 1 := by
    rw [← Real.rpow_add hx0]; simp
  have hde1 : 1 ≤ L.de2 * L.sc.x ^ L.sc.eps := by
    nlinarith [mul_le_mul_of_nonneg_right hde hxe0.le]
  have hm2 : (2:ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hde0 : 0 < L.de2 := L.thickDensity_pos
  have hk0 : (0:ℝ) ≤ D.R.k := by positivity
  have hkU : (D.R.k : ℝ) ≤ Ub L C := le_trans hk hCU
  have hU0 : (0:ℝ) ≤ Ub L C := by linarith
  have hA : lA L ≤ Ub L C ^ 3 := by
    show (D.R.k : ℝ) * L.sc.x ^ L.sc.eps / ((D.R.m : ℝ) * L.de2) ≤ Ub L C ^ 3
    rw [div_le_iff₀ (by positivity)]
    have h1 : (D.R.k : ℝ) * L.sc.x ^ L.sc.eps * L.sc.x ^ L.sc.eps ≤ Ub L C ^ 3 := by
      calc (D.R.k : ℝ) * L.sc.x ^ L.sc.eps * L.sc.x ^ L.sc.eps ≤ Ub L C * Ub L C * Ub L C := by
            gcongr <;> first | assumption | positivity | linarith
        _ = Ub L C ^ 3 := by ring
    nlinarith [mul_le_mul_of_nonneg_right h1 hde0.le,
      mul_le_mul_of_nonneg_left hde1 (mul_nonneg hk0 hxe0.le),
      mul_le_mul_of_nonneg_left hm2 (mul_nonneg (pow_nonneg hU0 3) hde0.le),
      mul_nonneg (pow_nonneg hU0 3) hde0.le]
  have hDen0 : 0 < Den L := by
    have hn1 : (1:ℝ) ≤ D.R.n := by
      have h1 := D.R.two_le_m
      have h2 := D.R.m_le_f
      have : 1 ≤ D.R.n := by show 1 ≤ D.R.ord; omega
      exact_mod_cast this
    have hk1 : (1:ℝ) ≤ D.R.k := by
      have h1 := D.R.m_add_three_le_k
      have : 1 ≤ D.R.k := by omega
      exact_mod_cast this
    have hS0 := L.Sc_pos
    have ht0 : (0:ℝ) ≤ D.R.t := by positivity
    have hLg0 : 0 ≤ large₂ L := by show 0 ≤ L.sc.x ^ L.sc.eps; exact hxe0'
    have hA0 : 0 ≤ (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * large₂ L ^ 2 := by
      positivity
    have hB0 : 0 < (D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + large₂ L) :=
      mul_pos (mul_pos (by linarith) (pow_pos (by linarith) 2)) (by linarith)
    unfold Den; linarith
  have hLs : lStar L = (D.R.m : ℝ) * L.sc.b / Den L := rfl
  have hlow : Ub L C ^ 3 < lStar L := by
    rw [hLs, lt_div_iff₀ hDen0]
    have h1C : (1:ℝ) ≤ (C + 1) ^ 2 := by nlinarith
    have hU18 : 0 < Ub L C ^ 18 := pow_pos (by linarith) 18
    have h1018 : Ub L C ^ 10 ≤ Ub L C ^ 18 := pow_le_pow_right₀ hU1 (by norm_num)
    have hb0 : 0 ≤ L.sc.b := le_trans (by positivity) hb
    nlinarith [mul_le_mul_of_nonneg_left hDen (pow_nonneg hU0 3),
      mul_le_mul_of_nonneg_right h1C hU18.le, mul_le_mul_of_nonneg_right hm2 hb0]
  exact lt_of_le_of_lt hA hlow
end Formalism.MainNotions.TwistedPlaces
