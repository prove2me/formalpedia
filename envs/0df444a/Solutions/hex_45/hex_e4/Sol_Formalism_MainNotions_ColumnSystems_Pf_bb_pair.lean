-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.bb_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:30.154064+00:00
-- url     : https://prove2.me/submissions/ae11b968-d5c1-4b84-a03b-345d8349d227

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_8e.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MemIntPolOfCoeff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ed.hex_a8.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_coe_addVal
import Theorems.hex_f1.hex_c5.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_pow
import Theorems.hex_61.hex_c5.Thm_Formalism_MainNotions_G_GLWeightTheory_ramification_index_ne_zero
import Theorems.hex_eb.hex_aa.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_add_ge_min
import Theorems.hex_c1.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_algebraMap_eq_alt
import Theorems.hex_2d.hex_8c.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_mul_alt
import Theorems.hex_74.hex_44.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_nonneg_iff_integral
import Theorems.hex_e6.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_zero_alt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
private theorem padicValNat_le_vK_natCast {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
    (S : UniformizedDVR p O) (m : ℕ) : (((padicValNat p m : ℚ)) : WithTop ℚ) ≤ vK p (m : KK O) := by
  obtain ⟨r, hr⟩ := pow_padicValNat_dvd (p := p) (n := m)
  have hp0 : (p : O) ≠ 0 := S.p_ne
  have hcast : (m : KK O) = algebraMap O (KK O) ((p : O) ^ padicValNat p m) * algebraMap O (KK O) (r : O) := by
    conv_lhs => rw [hr]
    simp [map_pow, map_natCast]
  have hr0 : 0 ≤ vK p (algebraMap O (KK O) (r : O)) := (GLWeightTheory.valuation_nonneg_iff_integral S _).2 ⟨_, rfl⟩
  have hE : ramE p O = GLWeightTheory.dvrOrderNat (p : O) := by
    unfold ramE
    rw [← GLWeightTheory.dvr_order_coe_addVal hp0]
    rfl
  have hE0 := GLWeightTheory.ramification_index_ne_zero S
  rw [hcast, GLWeightTheory.valuation_mul_alt, GLWeightTheory.valuation_algebraMap_eq_alt p _ (pow_ne_zero _ hp0), GLWeightTheory.dvr_order_pow hp0]
  have hq : (((padicValNat p m * GLWeightTheory.dvrOrderNat (p : O) : ℕ) : ℚ) / (ramE p O : ℚ)) = (padicValNat p m : ℚ) := by
    rw [hE] at hE0 ⊢
    have : ((GLWeightTheory.dvrOrderNat (p : O) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hE0
    push_cast
    field_simp
  rw [hq]
  exact le_add_of_nonneg_right hr0
private theorem vK_coeff_add_half_padicVal_nonneg_of_bbSpec {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
    (S : UniformizedDVR p O) {σ : Type} (sp : ℕ) (u : MvPolynomial σ (KK O)) (hu : u ∈ bbSpec O p σ sp)
    (μ : σ →₀ ℕ) :
    0 ≤ vK p (u.coeff μ) +
      ((((padicValNat p (expFact μ) : ℚ) / 2 + (padicValNat p sp : ℚ) / 2 : ℚ)) : WithTop ℚ) := by
  classical
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, c, hc, rfl⟩ := hx
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      exact hc
    · rw [GLWeightTheory.valuation_zero_alt]
      simp
  | zero =>
    rw [MvPolynomial.coeff_zero, GLWeightTheory.valuation_zero_alt]
    simp
  | add x y _ _ hx hy =>
    rw [MvPolynomial.coeff_add]
    calc (0 : WithTop ℚ) ≤ min (vK p (x.coeff μ) + _) (vK p (y.coeff μ) + _) := le_min hx hy
      _ = min (vK p (x.coeff μ)) (vK p (y.coeff μ)) + _ := (min_add_add_right _ _ _)
      _ ≤ _ := add_le_add (GLWeightTheory.valuation_add_ge_min _ _ _) le_rfl
  | smul a x _ hx =>
    rw [MvPolynomial.coeff_smul, Algebra.smul_def, GLWeightTheory.valuation_mul_alt, add_assoc]
    exact add_nonneg ((GLWeightTheory.valuation_nonneg_iff_integral S _).2 ⟨a, rfl⟩) hx
end Formalism.MainNotions.ColumnSystems.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} (S : UniformizedDVR p O)
    (h2 : S.w ^ 2 = (p : O)) {σ : Type} (sp : ℕ) (u u' : MvPolynomial σ (KK O)) (hu : u ∈ bbSpec O p σ sp)
    (hu' : u' ∈ bbSpec O p σ sp) (μ : σ →₀ ℕ) :
    ∃ y : O, u.coeff μ * u'.coeff μ * ((expFact μ : KK O) * (sp : KK O)) = algebraMap O (KK O) y := by
  have hA := vK_coeff_add_half_padicVal_nonneg_of_bbSpec S sp u hu μ
  have hB := vK_coeff_add_half_padicVal_nonneg_of_bbSpec S sp u' hu' μ
  have h1 := padicValNat_le_vK_natCast S (expFact μ)
  have h2 := padicValNat_le_vK_natCast S sp
  rw [← GLWeightTheory.valuation_nonneg_iff_integral S, GLWeightTheory.valuation_mul_alt, GLWeightTheory.valuation_mul_alt, GLWeightTheory.valuation_mul_alt]
  set T : ℚ := (padicValNat p (expFact μ) : ℚ) / 2 + (padicValNat p sp : ℚ) / 2
  have hT : (T : WithTop ℚ) + T = ((padicValNat p (expFact μ) : ℚ) : WithTop ℚ) + ((padicValNat p sp : ℚ) : WithTop ℚ) := by
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    congr 1
    simp only [T]
    ring
  calc (0 : WithTop ℚ) ≤ (vK p (u.coeff μ) + T) + (vK p (u'.coeff μ) + T) := add_nonneg hA hB
    _ = vK p (u.coeff μ) + vK p (u'.coeff μ) + ((T : WithTop ℚ) + T) := by ac_rfl
    _ ≤ _ := by
      rw [hT]
      exact add_le_add le_rfl (add_le_add h1 h2)
end Formalism.MainNotions.ColumnSystems.Pf
