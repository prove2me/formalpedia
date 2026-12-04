-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiTorsion.norm_pi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:26:37.343732+00:00
-- url     : https://prove2.me/submissions/07305a36-7eb4-4dab-9fc1-fdadda866d41

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Theorems.hex_3f.hex_42.Thm_Formalism_L2_AlgTh_XiTorsion_norm_natCast_eq
import Theorems.hex_0c.hex_ef.Thm_Formalism_L2_AlgTh_XiTorsion_norm_intCast_le
import Theorems.hex_31.hex_d9.Thm_Formalism_L2_AlgTh_XiTorsion_dvd_of_norm_intCast_lt
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_64.hex_2b.Thm_Formalism_InvariantFactorPaths_G7_DividedPowerNorms_norm_p_lt_one
import Theorems.hex_da.hex_7a.Thm_Formalism_InvariantFactorPaths_G7_LemOne_norm_p_lt_one
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_c6.hex_f0.Thm_Formalism_L2_Th1_GD_norm_p_lt_one
import Theorems.hex_db.hex_27.Thm_Formalism_LT_ExpP_norm_natCast_eq
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe


section
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv qOf
  dualLat)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace XiTorsion
section General
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end General
section Norms
variable {p : ℕ} [Fact p.Prime]
private theorem norm_two_omegaK_sub_one_and_norm_omegaK_le (dK : ℕ) (hp2 : p ≠ 2) (hpd : ¬ p ∣ dK) (ι : ℂ ≃+* ℂ_[p]) :
    ‖ι (2 * omegaK dK - 1)‖ = 1 ∧ ‖ι (omegaK dK)‖ ≤ 1 := by
  haveI := PadicComplex.isUltrametricDist p
  have hp : p.Prime := Fact.out
  have hone : ∀ d : ℕ, ¬ p ∣ d → ‖(d : ℂ_[p])‖ = 1 := by
    intro d hd
    have h1 : ‖((d : ℤ) : ℂ_[p])‖ ≤ 1 := norm_intCast_le (d : ℤ)
    have h2 : ¬ ‖((d : ℤ) : ℂ_[p])‖ < 1 := fun h => hd (Int.natCast_dvd_natCast.mp (dvd_of_norm_intCast_lt _ h))
    push_cast at h1 h2
    exact le_antisymm h1 (not_lt.mp h2)
  have hsq : (2 * omegaK dK - 1) ^ 2 = -(dK : ℂ) := by
    have h1 : 2 * omegaK dK - 1 = Complex.I * ((Real.sqrt dK : ℝ) : ℂ) := by unfold omegaK; ring
    rw [h1, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  have hn : ‖ι (2 * omegaK dK - 1)‖ = 1 := by
    have h : ‖ι (2 * omegaK dK - 1)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← map_pow, hsq, map_neg, map_natCast, norm_neg, hone dK hpd]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have h2 : ‖(2 : ℂ_[p])‖ = 1 := by
    have h := hone 2 (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact_mod_cast h
  refine ⟨hn, ?_⟩
  have e : (2 : ℂ_[p]) * ι (omegaK dK) = ι (2 * omegaK dK - 1) + 1 := by
    rw [map_sub, map_mul, map_one, map_ofNat]
    ring
  have h3 : ‖(2 : ℂ_[p]) * ι (omegaK dK)‖ ≤ 1 := by
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [hn, norm_one, max_self])
  rwa [norm_mul, h2, one_mul] at h3
private theorem norm_int_add_int_mul_omegaK_le_one (dK : ℕ) (hp2 : p ≠ 2) (hpd : ¬ p ∣ dK) (ι : ℂ ≃+* ℂ_[p]) (a b : ℤ) :
    ‖ι ((a : ℂ) + b * omegaK dK)‖ ≤ 1 := by
  haveI := PadicComplex.isUltrametricDist p
  have hw := (norm_two_omegaK_sub_one_and_norm_omegaK_le dK hp2 hpd ι).2
  rw [map_add, map_mul, map_intCast, map_intCast]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_intCast_le a) ?_)
  rw [norm_mul]
  exact mul_le_one₀ (norm_intCast_le b) (norm_nonneg _) hw
end Norms
end XiTorsion
end Formalism.L2.AlgTh
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv qOf
  dualLat)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.AlgTh.XiTorsion
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.AlgTh.XiTorsion
theorem _root_.solution (dK : ℕ) (hp2 : p ≠ 2) (hpd : ¬ p ∣ dK) (ι : ℂ ≃+* ℂ_[p]) (π : ℂ) (hq : IsQInt dK π)
    (hpp : π * conj π = p) (hlt : ‖ι (conj π)‖ < 1) : ‖ι π‖ = 1 := by
  haveI := PadicComplex.isUltrametricDist p
  have hp : p.Prime := Fact.out
  obtain ⟨hn, -⟩ := norm_two_omegaK_sub_one_and_norm_omegaK_le dK hp2 hpd ι
  obtain ⟨m, n, hπ⟩ := hq
  have hc : conj (omegaK dK) = 1 - omegaK dK := by
    rw [omegaK, map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have hconj : conj π = ((m + n : ℤ) : ℂ) + ((-n : ℤ) : ℂ) * omegaK dK := by
    rw [hπ]
    simp only [map_add, map_mul, map_intCast, hc]
    push_cast
    ring
  have hsub : ∀ x y : ℂ_[p], ‖x - y‖ ≤ max ‖x‖ ‖y‖ := fun x y => by
    rw [sub_eq_add_neg, ← norm_neg y]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hle : ‖ι π‖ ≤ 1 := by rw [hπ]; exact norm_int_add_int_mul_omegaK_le_one dK hp2 hpd ι m n
  rcases hle.lt_or_eq with hlt' | heq
  · exfalso
    have hsum : ι π + ι (conj π) = ((2 * m + n : ℤ) : ℂ_[p]) := by
      rw [← map_add, hconj, hπ, show (m : ℂ) + n * omegaK dK + (((m + n : ℤ) : ℂ) + ((-n : ℤ) : ℂ) * omegaK dK) =
        ((2 * m + n : ℤ) : ℂ) by push_cast; ring, map_intCast]
    have hd1 : (p : ℤ) ∣ 2 * m + n := dvd_of_norm_intCast_lt _ (by
      rw [← hsum]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt' hlt))
    have hdiff : ι π - ι (conj π) = (n : ℂ_[p]) * ι (2 * omegaK dK - 1) := by
      rw [← map_sub, hconj, hπ, show (m : ℂ) + n * omegaK dK - (((m + n : ℤ) : ℂ) + ((-n : ℤ) : ℂ) * omegaK dK) =
        (n : ℂ) * (2 * omegaK dK - 1) by push_cast; ring, map_mul, map_intCast]
    have hd2 : (p : ℤ) ∣ n := dvd_of_norm_intCast_lt _ (by
      have h := (hsub _ _).trans_lt (max_lt hlt' hlt)
      rw [hdiff, norm_mul, hn, mul_one] at h
      exact h)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hd3 : (p : ℤ) ∣ 2 * m := by
      have h := dvd_sub hd1 hd2
      simpa using h
    have hdm : (p : ℤ) ∣ m := (hpZ.dvd_or_dvd hd3).resolve_left (fun h => hp2 (by
      have h' : p ∣ 2 := by exact_mod_cast h
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'))
    obtain ⟨m', rfl⟩ := hdm
    obtain ⟨n', rfl⟩ := hd2
    have e1 : π = (p : ℂ) * ((m' : ℂ) + n' * omegaK dK) := by rw [hπ]; push_cast; ring
    have e2 : conj π = (p : ℂ) * (((m' + n' : ℤ) : ℂ) + ((-n' : ℤ) : ℂ) * omegaK dK) := by
      rw [e1, map_mul, map_natCast]
      simp only [map_add, map_mul, map_intCast, hc]
      push_cast
      ring
    have hA : ‖ι π‖ ≤ ‖(p : ℂ_[p])‖ := by
      rw [e1, map_mul, map_natCast, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_add_int_mul_omegaK_le_one dK hp2 hpd ι m' n')
    have hB : ‖ι (conj π)‖ ≤ ‖(p : ℂ_[p])‖ := by
      rw [e2, map_mul, map_natCast, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_add_int_mul_omegaK_le_one dK hp2 hpd ι _ _)
    have hprod : ‖ι π‖ * ‖ι (conj π)‖ = ‖(p : ℂ_[p])‖ := by
      rw [← norm_mul, ← map_mul, hpp, map_natCast]
    have hp1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [norm_natCast_eq]
      exact Padic.norm_p_lt_one
    have hp0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hm := mul_le_mul hA hB (norm_nonneg _) (norm_nonneg _)
    nlinarith
  · exact heq
end Formalism.L2.AlgTh.XiTorsion
