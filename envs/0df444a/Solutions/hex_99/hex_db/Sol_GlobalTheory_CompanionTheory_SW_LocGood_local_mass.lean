-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.LocGood.local_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:32:13.446304+00:00
-- url     : https://prove2.me/submissions/7a4ff8bf-5e23-435d-8c3b-a22ce74a4993

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_d4.hex_50.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContinuousDensitiesEqOfIntegralsOnCompacts
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_e9.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresTransitivityStatement
import Definitions.hex_48.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContinuousHermScal
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_de.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzeroStatement
import Definitions.hex_76.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EtaleAwayQuotientEqLocalization
import Definitions.hex_65.hex_14.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_MeasurableCoordinateMapsTensorStatement
import Definitions.hex_7f.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlaces
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Theorems.hex_56.hex_26.Thm_GlobalTheory_CompanionTheory_SW_LocGood_isOpen_ball_sub
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_CompanionTheory_SW_HermTop_herm_top
import Theorems.hex_59.hex_32.Thm_GlobalTheory_CompanionTheory_SW_eq_of_setLIntegral_compact_eq
import Theorems.hex_1f.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_hermScal_main
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_64.hex_f0.Thm_GlobalTheory_T_completion_is_local_ring
import Theorems.hex_2b.hex_21.Thm_GlobalTheory_T_coordinate_haar_measure
import Theorems.hex_22.hex_1a.Thm_GlobalTheory_T_gram_fiber_integral_isContDensityOn
import Theorems.hex_c5.hex_03.Thm_GlobalTheory_T_local_lattice_compact_open_unit_volume
import Theorems.hex_be.hex_e5.Thm_GlobalTheory_T_measurable_coordinate_maps_tensor
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.LocGood
namespace GlobalTheory.CompanionTheory.SW.LocGood
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E)
    (hJ : IsHermND σ J) (d : ℕ) (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
    (Bv : Matrix (Fin M × Fin d) (Fin M × Fin d) (Fv F v))
    (hform : ∀ x y : Fin M → Fv F v ⊗[F] E,
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (hR (Fv F v) σ J x y) =
        (fun p : Fin M × Fin d => (Algebra.TensorProduct.basis (Fv F v) b).repr (x p.1) p.2) ⬝ᵥ
          (Bv *ᵥ fun p : Fin M × Fin d => (Algebra.TensorProduct.basis (Fv F v) b).repr (y p.1) p.2))
    (lam : Measure (Fv F v)) (hlam : IsStdV v lam)
    (m : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E))
    (hm : IsGramFib (Fv F v) σ J 1 (coordW (Fv F v) b lam 1 M) (coordHerm (Fv F v) σ b lam 1) m)
    (s : Fv F v) (hs0 : s ≠ 0) (D : ℝ≥0)
    (hD : ∀ A : Set (Fv F v), MeasurableSet A → A ⊆ {z | Valued.v (z - s) < Valued.v s} →
      (Measure.pi fun _ : Fin M × Fin d => lam)
        {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (Bv *ᵥ x)) ∈ A} =
        (D : ℝ≥0∞) * lam A) :
    (m (hermScal (Fv F v) σ s) (latV b v)).toReal = D := by
  classical
  have hloc : IsLocR (Fv F v) := GlobalTheory.T.completion_is_local_ring F v
  haveI : BorelSpace (Fv F v) := ⟨rfl⟩
  haveI : IsTopologicalRing (Fv F v) := hloc.1
  haveI : LocallyCompactSpace (Fv F v) := hloc.2.1
  haveI : SecondCountableTopology (Fv F v) := hloc.2.2.1
  haveI : T2Space (Fv F v) := hloc.2.2.2.1
  haveI := hlam.1
  obtain ⟨-, -, -, hT2K, -, -, -, hBorW, -, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hCM (Fv F v)
  haveI := hT2K
  obtain ⟨-, hW, hH⟩ := GlobalTheory.T.coordinate_haar_measure F E σ hCM (Fv F v) d b lam hlam.1
  obtain ⟨hLc, hLo, -, -⟩ := GlobalTheory.T.local_lattice_compact_open_unit_volume F E σ hCM d b 1 M v
  obtain ⟨hSh, hSl, hSm⟩ := GlobalTheory.CompanionTheory.SW.hermScal_main F E σ hCM (Fv F v) d b
  obtain ⟨-, -, -, hHB, hG⟩ := GlobalTheory.CompanionTheory.SW.HermTop.herm_top F E σ hCM (Fv F v) 1
  obtain ⟨g, -, hgram⟩ := hG M J hJ
  obtain ⟨hcm, hcmap⟩ := GlobalTheory.T.measurable_coordinate_maps_tensor F E σ hCM (Fv F v) d b M lam hlam.1
  haveI : BorelSpace (Fin 1 → Fin M → Fv F v ⊗[F] E) := hBorW 1 M
  haveI : BorelSpace (HermR (Fv F v) σ 1) := hHB
  have hLm : MeasurableSet (latV (M := M) (n := 1) b v) := hLo.measurableSet
  obtain ⟨c, hcdef⟩ : ∃ c : (Fin 1 → Fin M → Fv F v ⊗[F] E) → (Fin M × Fin d → Fv F v),
      c = fun X p => (Algebra.TensorProduct.basis (Fv F v) b).repr (X 0 p.1) p.2 := ⟨_, rfl⟩
  rw [← hcdef] at hcm hcmap
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin 1 → Fin M → Fv F v ⊗[F] E) → ℂ,
      φ = (latV b v).indicator (fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have hcl : IsClopen (latV (M := M) (n := 1) b v) := ⟨hLc.isClosed, hLo⟩
  have hφc : Continuous φ := by
    rw [hφ]
    exact Continuous.indicator (fun a ha => by
      rw [hcl.frontier_eq] at ha; exact absurd ha (Set.notMem_empty a)) continuous_const
  have hφs : HasCompactSupport φ := by
    rw [hφ]
    exact HasCompactSupport.intro hLc (fun x hx => Set.indicator_of_notMem hx _)
  obtain ⟨⟨hgc, hgi⟩, -⟩ := GlobalTheory.T.gram_fiber_integral_isContDensityOn F E σ hCM M J hJ (Fv F v) hloc 1
    (coordW (Fv F v) b lam 1 M) (coordHerm (Fv F v) σ b lam 1) m (hW 1 M) (hH 1) hm φ hφc hφs
  have hval : ∀ T, ∫ X, φ X ∂(m T) = (((m T (latV b v)).toReal : ℝ) : ℂ) := fun T => by
    rw [hφ, integral_indicator_const (1 : ℂ) hLm]
    simp [Measure.real]
  have hinj : Function.Injective (hermScal (Fv F v) σ) := hSh.injective
  have hEmb : MeasurableEmbedding (hermScal (Fv F v) σ) :=
    (hSh.homeomorph _).isClosedEmbedding.measurableEmbedding
  have hunit : ∀ z ∈ {z : Fv F v | Valued.v (z - s) < Valued.v s},
      hermScal (Fv F v) σ z ∈
        {S : HermR (Fv F v) σ 1 | IsUnit (S : Matrix (Fin 1) (Fin 1) (Fv F v ⊗[F] E)).det} := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have hu : IsUnit (algebraMap (Fv F v) (Fv F v ⊗[F] E) z) := (IsUnit.mk0 z hz0).map _
    show IsUnit (Matrix.det _)
    rw [Matrix.det_fin_one]
    simpa [hermScal, Algebra.TensorProduct.algebraMap_apply] using hu
  have hcont : ContinuousOn (fun z => (m (hermScal (Fv F v) σ z) (latV b v)).toReal)
      {z : Fv F v | Valued.v (z - s) < Valued.v s} := by
    have h1 := hgc.comp hSh.continuous.continuousOn hunit
    have h2 := Complex.continuous_re.comp_continuousOn h1
    refine h2.congr fun z _ => ?_
    simp [hval]
  have hkey : ∀ C : Set (Fv F v), IsCompact C → C ⊆ {z | Valued.v (z - s) < Valued.v s} →
      ∫ z in C, (m (hermScal (Fv F v) σ z) (latV b v)).toReal ∂lam = ((D : ℝ≥0∞) * lam C).toReal := by
    intro C hC hCB
    have hCm : MeasurableSet C := hC.measurableSet
    have hsub : hermScal (Fv F v) σ '' C ⊆
        {S : HermR (Fv F v) σ 1 | IsUnit (S : Matrix (Fin 1) (Fin 1) (Fv F v ⊗[F] E)).det} := by
      rintro _ ⟨z, hz, rfl⟩
      exact hunit z (hCB hz)
    have e : ∫ X in gramR (Fv F v) σ J ⁻¹' (Subtype.val '' (hermScal (Fv F v) σ '' C)), φ X
          ∂(coordW (Fv F v) b lam 1 M) =
        ∫ T in hermScal (Fv F v) σ '' C, ∫ X, φ X ∂(m T) ∂(coordHerm (Fv F v) σ b lam 1) :=
      hgi _ (hC.image hSh.continuous) hsub
    have hO : MeasurableSet (v.adicCompletionIntegers F : Set (Fv F v)) :=
      (Valued.isOpen_valuationSubring _).measurableSet
    have hTm : MeasurableSet {x : Fin M × Fin d → Fv F v |
        (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (Bv *ᵥ x)) ∈ C} := by
      have h1 : MeasurableSet {x : Fin M × Fin d → Fv F v |
          ∀ i, x i ∈ v.adicCompletionIntegers F} := by
        have : {x : Fin M × Fin d → Fv F v | ∀ i, x i ∈ v.adicCompletionIntegers F} =
            ⋂ i, (fun x : Fin M × Fin d → Fv F v => x i) ⁻¹'
              (v.adicCompletionIntegers F : Set (Fv F v)) := by
          ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun i => measurable_pi_apply i hO
      have hq : Continuous fun x : Fin M × Fin d → Fv F v =>
          (2 : Fv F v)⁻¹ * (x ⬝ᵥ (Bv *ᵥ x)) :=
        continuous_const.mul (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
      exact h1.inter (hq.measurable hC.isClosed.measurableSet)
    have hset : (gramR (Fv F v) σ J ⁻¹' (Subtype.val '' (hermScal (Fv F v) σ '' C))) ∩ latV b v =
        c ⁻¹' {x : Fin M × Fin d → Fv F v |
          (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (Bv *ᵥ x)) ∈ C} := by
      ext X
      have hgX := hgram X
      have hQ : hermScal (Fv F v) σ ((2 : Fv F v)⁻¹ * (c X ⬝ᵥ (Bv *ᵥ c X))) = g X := by
        have h1 := hSl (g X)
        have h2 : ((g X : HermR (Fv F v) σ 1) : Matrix (Fin 1) (Fin 1) (Fv F v ⊗[F] E)) 0 0 =
            hR (Fv F v) σ J (X 0) (X 0) := by
          rw [← hgX]; rfl
        have h3 : algebraMap F (Fv F v) (1 / 2) = (2 : Fv F v)⁻¹ := by
          rw [one_div, map_inv₀, map_ofNat]
        rw [h2, hform, h3] at h1
        rw [hcdef]
        exact h1
      constructor
      · rintro ⟨⟨T, ⟨z, hz, rfl⟩, hT⟩, hL⟩
        refine ⟨fun p => ?_, ?_⟩
        · rw [hcdef]; exact hL 0 p.1 p.2
        · have h1 : hermScal (Fv F v) σ z = g X := Subtype.ext (hT.trans hgX)
          rw [← hinj (h1.trans hQ.symm)]
          exact hz
      · rintro ⟨hi, hq⟩
        refine ⟨⟨g X, ⟨_, hq, hQ⟩, hgX.symm⟩, fun a i k => ?_⟩
        obtain rfl : a = 0 := Subsingleton.elim _ _
        have := hi (i, k)
        rw [hcdef] at this
        exact this
    have hmass : coordW (Fv F v) b lam 1 M
        ((gramR (Fv F v) σ J ⁻¹' (Subtype.val '' (hermScal (Fv F v) σ '' C))) ∩ latV b v) =
        (D : ℝ≥0∞) * lam C := by
      rw [hset, ← Measure.map_apply hcm hTm, hcmap]
      exact hD C hCm hCB
    rw [hφ, setIntegral_indicator hLm, setIntegral_const, ← hφ, ← hSm lam hlam.1,
      hEmb.setIntegral_map, Set.preimage_image_eq _ hinj] at e
    simp_rw [hval] at e
    rw [integral_complex_ofReal, Measure.real, hmass, Complex.real_smul, mul_one] at e
    exact (Complex.ofReal_injective e).symm
  have hsmem : s ∈ {z : Fv F v | Valued.v (z - s) < Valued.v s} := by
    simpa [zero_lt_iff] using hs0
  have hfin := GlobalTheory.CompanionTheory.SW.eq_of_setLIntegral_compact_eq (Fv F v) lam _ (isOpen_ball_sub v s)
    (fun z => ENNReal.ofReal (m (hermScal (Fv F v) σ z) (latV b v)).toReal)
    (fun _ => (D : ℝ≥0∞)) (ENNReal.continuous_ofReal.comp_continuousOn hcont) continuousOn_const
    (fun C hC hCB => by
      have hint : IntegrableOn (fun z => (m (hermScal (Fv F v) σ z) (latV b v)).toReal) C lam :=
        (hcont.mono hCB).integrableOn_compact hC
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg), hkey C hC hCB,
        ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hC.measure_lt_top.ne),
        setLIntegral_const])
    s hsmem
  have := congrArg ENNReal.toReal hfin
  simpa [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] using this
end GlobalTheory.CompanionTheory.SW.LocGood
