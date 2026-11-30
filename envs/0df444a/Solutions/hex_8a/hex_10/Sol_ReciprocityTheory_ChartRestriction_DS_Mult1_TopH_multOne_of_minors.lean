-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.multOne_of_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:41:16.254278+00:00
-- url     : https://prove2.me/submissions/dcba0916-5492-4be3-8e67-51c190c07d11

import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Definitions.hex_a2.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntIntegrableOf
import Theorems.hex_70.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beInt_add_left
import Theorems.hex_0e.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beInt_smul_left
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (X : SigData k r)
    (hH : ∀ u ∈ Vfl X, ∀ u' ∈ Vfl X, ∀ η ξ : Wp, ⟪ξ, beOp D X u u' η⟫_ℂ = ⟪beOp D X u' u ξ, η⟫_ℂ)
    (hP : ∀ u ∈ Vfl X, ∀ ξ : Wp, 0 ≤ (⟪ξ, beOp D X u u ξ⟫_ℂ).re)
    (hInt : ∀ u ∈ Vfl X, ∀ u' ∈ Vfl X, Integrable (beInt D X u u') (D.μW.prod D.μN))
    (hEq : ∀ u ∈ Vfl X, ∀ u' ∈ Vfl X, ∀ h ∈ UWset k r D.z, ∀ m ∈ Nset k r,
        beOp D X (X.σ (m * h) u) u' = psiD D m • (D.π h).comp (beOp D X u u'))
    (hM : MinorsOn D X) : ∃ l : X.Hs → Wp, IsMultOneMap D X l := by
  have hre : ∀ u ∈ Vfl X, ∀ ξ : Wp, ⟪ξ, beOp D X u u ξ⟫_ℂ = ((⟪ξ, beOp D X u u ξ⟫_ℂ).re : ℂ) := by
    intro u hu ξ
    have h1 := hH u hu u hu ξ ξ
    have h2 : starRingEnd ℂ ⟪ξ, beOp D X u u ξ⟫_ℂ = ⟪ξ, beOp D X u u ξ⟫_ℂ := by
      rw [inner_conj_symm]; exact h1.symm
    exact (Complex.conj_eq_iff_re.mp h2).symm
  by_cases h0 : ∃ v₀ ∈ Vfl X, ∃ ξ₀ : Wp, 0 < (⟪ξ₀, beOp D X v₀ v₀ ξ₀⟫_ℂ).re
  · obtain ⟨v₀, hv₀, ξ₀, hpos⟩ := h0
    set κ₀ : ℝ := (⟪ξ₀, beOp D X v₀ v₀ ξ₀⟫_ℂ).re with hκ₀
    set c : ℂ := (((Real.sqrt κ₀)⁻¹ : ℝ) : ℂ) with hc
    refine ⟨fun u => c • beOp D X u v₀ ξ₀, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu v hv
      have : beOp D X (u + v) v₀ = beOp D X u v₀ + beOp D X v v₀ := by
        unfold beOp
        simp_rw [beInt_add_left]
        exact integral_add (hInt u hu v₀ hv₀) (hInt v hv v₀ hv₀)
      simp only [this, _root_.add_apply, smul_add]
    · intro a u hu
      have : beOp D X (a • u) v₀ = a • beOp D X u v₀ := by
        unfold beOp
        simp_rw [beInt_smul_left]
        exact integral_smul a _
      simp only [this, _root_.smul_apply]
      rw [smul_comm]
    · intro h hh m hm u hu
      simp only [hEq u hu v₀ hv₀ h hh m hm, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, map_smul]
      rw [smul_comm]
    · intro u hu u' hu'
      ext η'
      apply ext_inner_left ℂ
      intro η
      simp only [rk1, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
        inner_smul_left]
      rw [← hH v₀ hv₀ u' hu' η' ξ₀]
      have hmin := hM u hu u' hu' v₀ hv₀ v₀ hv₀ η η' ξ₀ ξ₀
      rw [hre v₀ hv₀ ξ₀] at hmin
      have hcc : starRingEnd ℂ c * c = ((κ₀⁻¹ : ℝ) : ℂ) := by
        rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        rw [← mul_inv, Real.mul_self_sqrt hpos.le]
      have hk : ((κ₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      calc ⟪η, beOp D X u u' η'⟫_ℂ
          = (starRingEnd ℂ c * c) * (⟪η, beOp D X u u' η'⟫_ℂ * (κ₀ : ℂ)) := by
            rw [hcc, Complex.ofReal_inv]; field_simp
        _ = _ := by rw [hmin]; ring
  · push Not at h0
    have hz : ∀ u ∈ Vfl X, ∀ ξ : Wp, ⟪ξ, beOp D X u u ξ⟫_ℂ = 0 := by
      intro u hu ξ
      rw [hre u hu ξ]
      have := le_antisymm (h0 u hu ξ) (hP u hu ξ)
      simp [this]
    refine ⟨fun _ => 0, ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩, ?_⟩
    intro u hu u' hu'
    ext η'
    apply ext_inner_left ℂ
    intro η
    have hm := hM u hu u' hu' u' hu' u hu η η' η' η
    rw [hz u hu η, zero_mul] at hm
    have hc : ⟪η', beOp D X u' u η⟫_ℂ = starRingEnd ℂ ⟪η, beOp D X u u' η'⟫_ℂ := by
      rw [hH u' hu' u hu η η', inner_conj_symm]
    rw [hc, Complex.mul_conj] at hm
    have h3 : Complex.normSq ⟪η, beOp D X u u' η'⟫_ℂ = 0 := by exact_mod_cast hm
    rw [Complex.normSq_eq_zero.mp h3]
    simp [rk1]
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
