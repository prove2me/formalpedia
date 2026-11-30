-- Prove2me | solution 1 for Formalism.L2.Pj.efQ_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:06.998526+00:00
-- url     : https://prove2.me/submissions/e07dc463-293a-4650-8ea2-66fc5ee48cc4

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_ea.hex_07.Thm_Formalism_L2_Pj_conj_mem_AA
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_a8.hex_21.Thm_Formalism_L2_Pj_dual_eq
import Theorems.hex_2e.hex_3f.Thm_Formalism_L2_Pj_riesz
import Theorems.hex_ff.hex_7f.Thm_Formalism_L2_Pj_isUnit_end
import Theorems.hex_38.hex_40.Thm_Formalism_L2_Pj_isLoc
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarModuleHost
namespace Formalism.L2.Pj
theorem _root_.solution (hP : Formalism.BasicNotions.FactPrincipalDatum) (D : D7) (j : ℕ) (hI : DatInt D j)
    (f : latW D j →ₗ[ℤ] ℤ) : ∃ x : latW D j, intForm (efQ D j) hI x = f := by
  have := isLoc hP D j
  have hξ := cmHost_imaginaryGenerator_ne_zero hP D
  have hAA := AA_ne_zero hP D
  let lam : (D.sp.W j).V →ₗ[𝓞 D.host.E] D.host.E :=
    IsLocalizedModule.lift (nonZeroDivisors (𝓞 D.host.E)) (latW D j).subtype (phiOf D j f) (fun s => isUnit_end s)
  let lamE : (D.sp.W j).V →ₗ[D.host.E] D.host.E :=
    D.host.xi0⁻¹ • lam.extendScalarsOfIsLocalization (nonZeroDivisors (𝓞 D.host.E)) D.host.E
  obtain ⟨x, hx⟩ := riesz (D.sp.W j) lamE
  have hxy : ∀ y : latW D j, D.host.xi0 * (D.sp.W j).hT x y = zOf D j f y := by
    intro y
    rw [hx]
    simp only [lamE, LinearMap.smul_apply, LinearMap.extendScalarsOfIsLocalization_apply', smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hξ, one_mul]
    exact IsLocalizedModule.lift_apply _ _ _ _ y
  have h3 : ∀ y (hy : y ∈ latW D j), (D.sp.W j).hT x y ∈ D.host.AA * D.host.AAbar := by
    intro y hy
    have hz : zOf D j f ⟨y, hy⟩ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
      rw [mem_dual (@one_ne_zero (FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) _ _ _)]
      intro a ha
      rw [mem_one_iff] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [Algebra.traceForm_apply, zOf_spec]
      exact ⟨_, eq_intCast (algebraMap ℤ ℚ) _⟩
    rw [← dual_eq hP D, ← hxy ⟨y, hy⟩] at hz
    have h4 := mul_mem_mul (mem_spanSingleton_self (nonZeroDivisors (𝓞 D.host.E)) D.host.xi0⁻¹) hz
    have e1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) D.host.xi0⁻¹ *
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) D.host.xi0 * D.host.AA * D.host.AAbar) =
        D.host.AA * D.host.AAbar := by
      rw [mul_assoc, ← mul_assoc, spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hξ, spanSingleton_one, one_mul]
    rw [e1, ← mul_assoc, inv_mul_cancel₀ hξ, one_mul] at h4
    exact h4
  have h5 : ∀ y0 ∈ (D.sp.W j).L0, (D.sp.W j).hT x y0 ∈ D.host.AAbar := by
    intro y0 hy0
    have hle : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) ((D.sp.W j).hT x y0) * D.host.AA ≤
        D.host.AA * D.host.AAbar := by
      rw [spanSingleton_mul_le_iff]
      intro b hb
      have := h3 (b • y0) (Submodule.subset_span ⟨b, hb, y0, hy0, rfl⟩)
      rw [map_smul, smul_eq_mul] at this
      have e : (D.sp.W j).hT x y0 * b = b * (D.sp.W j).hT x y0 := mul_comm _ _
      rw [e]; exact this
    have hle2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) ((D.sp.W j).hT x y0) ≤ D.host.AAbar := by
      calc FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) ((D.sp.W j).hT x y0)
          = D.host.AA⁻¹ * (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.host.E)) ((D.sp.W j).hT x y0) * D.host.AA) := by
            rw [mul_comm _ D.host.AA, ← mul_assoc, inv_mul_cancel₀ hAA, one_mul]
        _ ≤ D.host.AA⁻¹ * (D.host.AA * D.host.AAbar) := CovariantClass.elim D.host.AA⁻¹ hle
        _ = D.host.AAbar := by rw [← mul_assoc, inv_mul_cancel₀ hAA, one_mul]
    exact hle2 (mem_spanSingleton_self _ _)
  have h6 : ∀ c ∈ D.host.AA⁻¹, c • x ∈ (D.sp.W j).L0 := by
    intro c hc
    rw [← (D.sp.W j).baseLattice_isUnimodular]
    simp only [Formalism.HermitianLatticesTheory.dual, Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap]
    intro y0 hy0
    show (D.sp.W j).hT y0 (c • x) ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)
    have hs : star ((D.sp.W j).hT x y0) = D.host.conj ((D.sp.W j).hT x y0) := bridge_star_holds D.R D.host _
    rw [map_smul, smul_eq_mul, ← LinearMap.isSymm_def.1 (D.sp.W j).herm x y0, starRingEnd_apply, hs]
    have hm := mul_mem_mul hc (conj_mem_AA D (h5 y0 hy0))
    rw [inv_mul_cancel₀ hAA, mem_one_iff] at hm
    exact Submodule.mem_one.2 hm
  have h7 : ∀ e ∈ D.host.AA * D.host.AA⁻¹, e • x ∈ latW D j := by
    intro e he
    refine FractionalIdeal.mul_induction_on (C := fun e => e • x ∈ latW D j) he (fun a ha c hc => ?_) (fun u w hu hw => ?_)
    · show (a * c) • x ∈ latW D j
      rw [mul_smul]; exact Submodule.subset_span ⟨a, ha, c • x, h6 c hc, rfl⟩
    · show (u + w) • x ∈ latW D j
      rw [add_smul]; exact add_mem hu hw
  have hxmem : x ∈ latW D j := by
    have := h7 1 (by rw [mul_inv_cancel₀ hAA]; exact one_mem_one _)
    rwa [one_smul] at this
  refine ⟨⟨x, hxmem⟩, LinearMap.ext fun y => Int.cast_injective (α := ℚ) ?_⟩
  refine (intForm_cast (efQ D j) hI ⟨x, hxmem⟩ y).trans ?_
  show Algebra.trace ℚ D.host.E (D.host.xi0 * (D.sp.W j).hT x y) = _
  have := zOf_spec D j f y 1
  rw [map_one, mul_one, one_smul] at this
  rw [hxy y, this]
end Formalism.L2.Pj
