-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.halfForm_int_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:31:41.654083+00:00
-- url     : https://prove2.me/submissions/21755cf6-b972-40bc-aca4-3829db4302f8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Theorems.hex_07.hex_10.Thm_Formalism_MainNotions_WeightFamilies_halfForm_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
namespace Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
section Cusp
variable (D : D7) {n : ℕ}
end Cusp
section Half
variable {E : Type} [Field E] [NumberField E] {cj : E → E} {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
end Half
private theorem isIntegral_one_add_sqrt_neg_div_two {E : Type} [Field E] [NumberField E] (s : E) (d : ℕ) (k : ℤ)
    (hs : s ^ 2 = -(d : E)) (hk : (d : ℤ) + 1 = 4 * k) : IsIntegral ℤ ((1 + s) / 2) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C k, ?_, ?_⟩
  · first
    | monicity!
    | monicity
  · have h4 : (4 : E) * (k : E) = (d : E) + 1 := by exact_mod_cast hk.symm
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    try simp only [algebraMap_int_eq, eq_intCast]
    linear_combination (1 / 4 : E) * hs + (1 / 4 : E) * h4
attribute [instance] Prov.fKO Prov.nfKO Prov.acgC Prov.modC Prov.fdC Prov.modOC Prov.towC
  Prov.acgF Prov.modF
section Derived
variable {D : D7} (X : Prov D)
end Derived
section Statements
variable {D : D7}
end Statements
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm)
end Family
section FamilyK
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm)
end FamilyK
end Formalism.MainNotions.WeightFamilies
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
namespace Formalism.MainNotions.WeightFamilies
theorem _root_.solution (D : D7) {Y : Type} [AddCommGroup Y] [Module (𝓞 D.host.E) Y]
    (β : ModuliIntegralCharts.SymB (fun x : D.host.E => D.host.conj x) Y)
    (hβ : ∀ a b, ∃ z : ℤ, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a b = z) (y : Y) :
    ∃ z : ℤ, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) y y / 2 = z := by
  have h16 : D.host.d % 16 = 7 := D.host.hyp.2.2.2.1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (D.host.d : ℤ) + 1 = 4 * k := ⟨((D.host.d : ℤ) + 1) / 4, by omega⟩
  set s := D.host.sqd with hs_def
  have hs : s ^ 2 = -(D.host.d : D.host.E) := D.host.sqd_sq

  have hcs : D.host.conj s = -s := by
    apply D.host.φ₀.injective
    rw [emb_conj, map_neg]
    have hw : (D.host.φ₀ s) ^ 2 = -(D.host.d : ℂ) := by
      rw [← map_pow, hs, map_neg, map_natCast]
    set w := D.host.φ₀ s
    have hre : w.re * w.re - w.im * w.im = -(D.host.d : ℝ) := by
      have h := congrArg Complex.re hw
      first
      | rwa [pow_two, Complex.mul_re, Complex.neg_re, Complex.natCast_re] at h
      | simpa [pow_two] using h
    have him : w.re * w.im + w.im * w.re = 0 := by
      have h := congrArg Complex.im hw
      first
      | rwa [pow_two, Complex.mul_im, Complex.neg_im, Complex.natCast_im, neg_zero] at h
      | simpa [pow_two] using h
    have hdpos : (0 : ℝ) < (D.host.d : ℝ) := by
      have h : 0 < D.host.d := by omega
      exact_mod_cast h
    have h0 : w.re = 0 := by
      by_contra hne
      have him' : w.im = 0 := by
        have h : w.re * w.im = 0 := by linarith
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hne
        · exact h
      rw [him'] at hre
      nlinarith [mul_self_nonneg w.re]
    apply Complex.ext <;> simp [h0]

  have hint : IsIntegral ℤ ((1 + s) / 2) := isIntegral_one_add_sqrt_neg_div_two s D.host.d k hs hk
  let c : 𝓞 D.host.E := ⟨(1 + s) / 2, hint⟩
  have hc : ((1 - c : 𝓞 D.host.E) : D.host.E) = (fun x : D.host.E => D.host.conj x) (c : D.host.E) := by
    show (1 : D.host.E) - (1 + s) / 2 = D.host.conj ((1 + s) / 2)
    rw [map_div₀, map_add, map_one, hcs, map_ofNat]
    ring
  exact halfForm_int β c (1 - c) hc (add_sub_cancel c 1) hβ y
end Formalism.MainNotions.WeightFamilies
