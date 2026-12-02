-- Prove2me | solution 1 for GlobalTheory.GaugeSquare.unfold_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:50:10.32401+00:00
-- url     : https://prove2.me/submissions/21793424-336e-48ec-9bbd-8ae09cf0b069

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath
import Theorems.hex_c0.hex_79.Thm_GlobalTheory_GaugeSquare_leftInv
import Theorems.hex_46.hex_7a.Thm_GlobalTheory_GaugeSquare_emb_apply
import Theorems.hex_81.hex_e7.Thm_GlobalTheory_GaugeSquare_pair_eq
import Theorems.hex_8a.hex_e9.Thm_GlobalTheory_GaugeSquare_emb_surj
import Theorems.hex_b9.hex_19.Thm_GlobalTheory_GaugeSquare_exists_sec
import Theorems.hex_99.hex_28.Thm_GlobalTheory_GaugeSquare_meas_avg
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_GaugeEx_TsProd_exists_sec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeSquare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E}
namespace GlobalTheory.GaugeSquare
theorem _root_.solution [FiniteDimensional F E] {d : ℕ} {bb : Module.Basis (Fin d) F E} {s : StdMeas bb}
    {M : ℕ} {J : Matrix (Fin (M + 1 + 1)) (Fin (M + 1 + 1)) E} {x : Fin 1 → Fin (M + 1 + 1) → E}
    {a : F} {B : Matrix (Fin (M + 1 + 1)) (Fin (M + 1)) E} {J₁ : Matrix (Fin (M + 1)) (Fin (M + 1)) E}
    {y : Fin 1 → Fin (M + 1) → E} {b : F} {C : Matrix (Fin (M + 1)) (Fin M) E}
    {J₀ : Matrix (Fin M) (Fin M) E} (h₁ : StepData σ J x a B J₁)
    {e : Hstab (AF F) σ J x ≃* HA (AF F) σ J₁} {e' : Hstab (AF F) σ J₁ y ≃* HA (AF F) σ J₀}
    (he : ∀ g : Hstab (AF F) σ J x, FrameRelR (AF F) σ J J₁ B (g : HA (AF F) σ J) (e g))
    (he' : ∀ g : Hstab (AF F) σ J₁ y, FrameRelR (AF F) σ J₁ J₀ C (g : HA (AF F) σ J₁) (e' g))
    (ce : Continuous e.symm) (ce' : Continuous e'.symm)
    {μ₀ : Measure (HA (AF F) σ J₀)} [μ₀.IsHaarMeasure] {μ₁ : Measure (HA (AF F) σ J₁)}
    {τ : Measure (HA (AF F) σ J)}
    (r' : StepRel s σ J₁ y b C J₀ μ₁ μ₀) (r : StepRel s σ J x a B J₁ τ μ₁)
    {ν : Measure (Fin 1 → Fin (M + 1 + 1) → AF F ⊗[F] E)}
    {ν' : Measure (Fin 1 → Fin (M + 1) → AF F ⊗[F] E)}
    (hν : IsStdX s σ J a ν) (hν' : IsStdX s σ J₁ b ν')
    (oν : OnOrbit (AF F) σ J x ν) (oν' : OnOrbit (AF F) σ J₁ y ν')
    {N : Measure (Fin 2 → Fin (M + 1 + 1) → AF F ⊗[F] E)} (hN : TwoStep (AF F) σ J x B ν ν' N)
    {f : HA (AF F) σ J → ℝ≥0∞} (hf : Measurable f)
    {t : (Fin 2 → Fin (M + 1 + 1) → AF F ⊗[F] E) → HA (AF F) σ J} (ht : Measurable t)
    (hs : ∀ Y, (∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) ![x 0, B *ᵥ y 0] = Y) →
      t Y • ratTup (F := F) (AF F) ![x 0, B *ᵥ y 0] = Y) :
    ∫⁻ g, f g ∂τ = ∫⁻ X, ∫⁻ h, f (t X * emb (AF F) e e' h) ∂μ₀ ∂N := by
  obtain ⟨L, hL⟩ := leftInv h₁
  obtain ⟨u, hu⟩ := exists_sec (σ := σ) (AF F) J x
  obtain ⟨u', hu'⟩ := exists_sec (σ := σ) (AF F) J₁ y
  have c1 : Continuous fun g : HA (AF F) σ J₁ => (e.symm g : HA (AF F) σ J) :=
    continuous_subtype_val.comp ce
  have c2 : Continuous fun g : HA (AF F) σ J₀ => (e'.symm g : HA (AF F) σ J₁) :=
    continuous_subtype_val.comp ce'
  have cι : Continuous (emb (AF F) e e') := c1.comp c2
  rw [hN _ (meas_avg μ₀ cι hf ht) u hu, r ν hν e he f hf u hu]
  refine lintegral_congr_ae ?_
  have a1 : ∀ᵐ z ∂ν, ∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) x = z := ae_iff.2 oν
  have a2 : ∀ᵐ z ∂ν', ∃ g : HA (AF F) σ J₁, g • ratTup (F := F) (AF F) y = z := ae_iff.2 oν'
  filter_upwards [a1] with z hz
  have m1 : Measurable fun h' : Hstab (AF F) σ J x => f (u z * (h' : HA (AF F) σ J)) :=
    hf.comp (measurable_subtype_coe.const_mul _)
  have m2 : Measurable fun g : HA (AF F) σ J₁ => f (u z * (e.symm g : HA (AF F) σ J)) :=
    hf.comp (c1.measurable.const_mul _)
  rw [lintegral_map m1 ce.measurable, r' ν' hν' e' he' _ m2 u' hu']
  refine lintegral_congr_ae ?_
  filter_upwards [a2] with z' hz'
  have m3 : Measurable fun h' : Hstab (AF F) σ J₁ y =>
      f (u z * (e.symm (u' z' * (h' : HA (AF F) σ J₁)) : HA (AF F) σ J)) :=
    m2.comp (measurable_subtype_coe.const_mul _)
  rw [lintegral_map m3 ce'.measurable]
  have hp : pairOf (AF F) σ J B z (u z) z' =
      (u z * (e.symm (u' z') : HA (AF F) σ J)) • ratTup (F := F) (AF F) ![x 0, B *ᵥ y 0] := by
    rw [← pair_eq he, hu z hz, hu' z' hz']
  set g := u z * (e.symm (u' z') : HA (AF F) σ J) with hg
  have h3 := hs _ ⟨g, hp.symm⟩
  obtain ⟨h₀, hh₀⟩ := emb_surj (e' := e') hL he (g⁻¹ * t (pairOf (AF F) σ J B z (u z) z'))
    (by rw [mul_smul, h3, hp, inv_smul_smul])
  have h4 : t (pairOf (AF F) σ J B z (u z) z') = g * emb (AF F) e e' h₀ := by
    rw [hh₀, mul_inv_cancel_left]
  rw [h4, ← lintegral_mul_left_eq_self _ h₀]
  refine lintegral_congr fun h => ?_
  simp only [hg, emb_apply, map_mul, Subgroup.coe_mul, mul_assoc]
end GlobalTheory.GaugeSquare
