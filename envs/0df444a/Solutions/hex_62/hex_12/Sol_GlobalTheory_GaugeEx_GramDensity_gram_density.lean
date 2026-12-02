-- Prove2me | solution 1 for GlobalTheory.GaugeEx.GramDensity.gram_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:40:29.900158+00:00
-- url     : https://prove2.me/submissions/7257f94c-1956-4e17-ba78-feea9fc90647

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_94.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LrActScalar
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetConsColNeZero
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompacts
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_4a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonal
import Theorems.hex_68.hex_3c.Thm_GlobalTheory_GaugeEx_GramDensity_lintegral_tup_two
import Theorems.hex_cb.hex_c5.Thm_GlobalTheory_GaugeEx_GramDensity_continuousOn_integral_param
import Theorems.hex_23.hex_1b.Thm_GlobalTheory_GaugeEx_GramDensity_continuousOn_ringInverse
import Theorems.hex_54.hex_c8.Thm_GlobalTheory_GaugeEx_GramDensity_exists_root
import Theorems.hex_ab.hex_76.Thm_GlobalTheory_GaugeEx_GramDensity_continuous_psi
import Theorems.hex_17.hex_9e.Thm_GlobalTheory_GaugeEx_GramDensity_psi_inv
import Theorems.hex_5f.hex_5d.Thm_GlobalTheory_GaugeEx_GramDensity_psi_one
import Theorems.hex_32.hex_c7.Thm_GlobalTheory_GaugeEx_GramDensity_continuous_pairOf
import Theorems.hex_99.hex_f6.Thm_GlobalTheory_GaugeEx_GramDensity_twoStep_param
import Theorems.hex_e2.hex_ff.Thm_GlobalTheory_GaugeEx_GramDensity_continuous_alg
import Theorems.hex_4e.hex_8e.Thm_GlobalTheory_GaugeEx_GramDensity_measurable_wt
import Theorems.hex_26.hex_b4.Thm_GlobalTheory_GaugeEx_GramDensity_continuousOn_wt
import Theorems.hex_65.hex_81.Thm_GlobalTheory_GaugeEx_GramDensity_wt_one
import Theorems.hex_f4.hex_16.Thm_GlobalTheory_GaugeEx_GramDensity_inner_integral
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_16.hex_2d.Thm_GlobalTheory_FrameStep_frameStep
import Theorems.hex_0a.hex_c4.Thm_GlobalTheory_GaugeEx_FibBasic_fibAt_basic
import Theorems.hex_0c.hex_a8.Thm_GlobalTheory_GaugeEx_GramPair_gram_pair
import Theorems.hex_13.hex_b8.Thm_GlobalTheory_GaugeEx_Polar_polar
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_GaugeEx_modu_basic
import Theorems.hex_fd.hex_2f.Thm_GlobalTheory_GaugeEx_nice_tensor
import Theorems.hex_b8.hex_ae.Thm_GlobalTheory_GaugeEx_twoStep_finite_on_compacts
import Theorems.hex_0f.hex_e2.Thm_GlobalTheory_T_fibreMeasure_invariant_supported_orbit_ne_zero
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
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramDensity
set_option maxHeartbeats 1600000
namespace GlobalTheory.GaugeEx.GramDensity
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R], Nice R → ∀ (M : ℕ) (J : Matrix (Fin (M + 1)) (Fin (M + 1)) E) (x : Fin 1 → Fin (M + 1) → E) (a : F) (B : Matrix (Fin (M + 1)) (Fin M) E) (J' : Matrix (Fin M) (Fin M) E) (y : Fin 1 → Fin M → E) (c : F) (lam : Measure (R ⊗[F] E)) (ν : Measure R) (m : Measure (Fin 1 → Fin (M + 1) → R ⊗[F] E)) (m' : Measure (Fin 1 → Fin M → R ⊗[F] E)) (N : Measure (Fin 2 → Fin (M + 1) → R ⊗[F] E)), StepData σ J x a B J' → c ≠ 0 → hE σ J' (y 0) (y 0) = algebraMap F E c → lam.IsAddHaarMeasure → ν.IsAddHaarMeasure → FibAt R σ J (tupMeas lam 1 (M + 1)) ν (algebraMap F R a) m → FibAt R σ J' (tupMeas lam 1 M) ν (algebraMap F R c) m' → TwoStep R σ J x B m m' N → ∀ φ : (Fin 2 → Fin (M + 1) → R ⊗[F] E) → ℝ, Continuous φ → HasCompactSupport φ → (∀ X, 0 ≤ φ X) → ∃ (U : Set (R × (R ⊗[F] E) × R)) (D : R × (R ⊗[F] E) × R → ℝ), IsOpen U ∧ (algebraMap F R a, 0, algebraMap F R c) ∈ U ∧ ContinuousOn D U ∧ (∀ t ∈ U, 0 ≤ D t) ∧ (∀ S ⊆ U, MeasurableSet S → ∫⁻ X in gram3 R σ J ⁻¹' S, ENNReal.ofReal (φ X) ∂(tupMeas lam 2 (M + 1)) = ∫⁻ t in S, ENNReal.ofReal (D t) ∂(ν.prod (lam.prod ν))) ∧ D (algebraMap F R a, 0, algebraMap F R c) = (modu (R ⊗[F] E) (inclR R ((consCol x B).det / algebraMap F E a)) : ℝ) * ∫ X, φ X ∂N := by
  intro F E _ _ _ _ _ σ hσ R _ _ _ _ _ _ _ _ _ hR M J x a B J' y₀ c lam ν m m' N hst hc hy₀ hl hν hm hm'
    hN φ hφ hφs hφ0
  classical
  have hα : IsUnit (algebraMap F R a) := (IsUnit.mk0 a hst.2.1).map _
  have hγ : IsUnit (algebraMap F R c) := (IsUnit.mk0 c hc).map _
  obtain ⟨W₁, ρ₁, hW₁, hαW, -, hρ₁c, hρ₁1, hρ₁⟩ := exists_root hR hα
  obtain ⟨W₂, ρ₂, hW₂, hγW, hρ₂m, hρ₂c, hρ₂1, hρ₂⟩ := exists_root hR hγ
  obtain ⟨hgc, n, hnc, hn0, hn⟩ := GramPair.gram_pair F E σ hσ R M J x a B J' hst
  have horb := (GlobalTheory.T.fibreMeasure_invariant_supported_orbit_ne_zero F E σ hσ R hR _ J x a lam ν m hst.1 hst.2.1 hst.2.2.1 hl hν hm).2.1
  have hinv' := (GlobalTheory.T.fibreMeasure_invariant_supported_orbit_ne_zero F E σ hσ R hR _ J' y₀ c lam ν m' hst.2.2.2.2.2 hc hy₀ hl hν hm').1
  haveI hfm := (FibBasic.fibAt_basic F E σ R hR _ J _ ν _ m hν hα hm).2.1
  haveI hfm' := (FibBasic.fibAt_basic F E σ R hR _ J' _ ν _ m' hν hγ hm').2.1
  haveI hfN := twoStep_finite_on_compacts F E σ hσ R hR M J x a B J' m m' N hst horb hfm hfm' hinv' hN
  have hdet := (GlobalTheory.FrameStep.frameStep F E σ hσ R M J x a B J' hst).1
  have hι := continuous_alg (F := F) (E := E) R
  have hri := continuousOn_ringInverse hR.2.2.1
  set α := algebraMap F R a with hαdef
  set γ := algebraMap F R c with hγdef
  set u : R → (R ⊗[F] E) := fun b => algebraMap R (R ⊗[F] E) (Ring.inverse (ρ₁ b * α)) with hudef
  have hu : ∀ b ∈ W₁, algebraMap R (R ⊗[F] E) (ρ₁ b * α) * u b = 1 := fun b hb => by
    rw [hudef, ← map_mul, Ring.mul_inverse_cancel _ ((hρ₁ b hb).1.mul hα), map_one]
  have huc : ContinuousOn u W₁ :=
    hι.comp_continuousOn (hri.comp (hρ₁c.mul continuousOn_const) fun b hb => (hρ₁ b hb).1.mul hα)
  set e : R × (R ⊗[F] E) × R → R := fun T => T.2.2 - n (u T.1 * T.2.1) with hedef
  have htc : ContinuousOn (fun T : R × (R ⊗[F] E) × R => u T.1 * T.2.1) (Prod.fst ⁻¹' W₁) :=
    (huc.comp continuousOn_fst fun T hT => hT).mul (by fun_prop)
  have hec : ContinuousOn e (Prod.fst ⁻¹' W₁) :=
    ContinuousOn.sub (by fun_prop) (hnc.comp_continuousOn htc)
  have he0 : e (α, 0, γ) = γ := by simp [hedef, hn0]
  have hU₀ : IsOpen (Prod.fst ⁻¹' W₁ ∩ e ⁻¹' W₂) :=
    hec.isOpen_inter_preimage (hW₁.preimage continuous_fst) hW₂
  obtain ⟨C, hC, hbase, hCU⟩ := exists_compact_subset hU₀ (x := (α, 0, γ))
    ⟨hαW, by rw [Set.mem_preimage, he0]; exact hγW⟩
  have hC1 : C ⊆ Prod.fst ⁻¹' W₁ := fun T hT => (hCU hT).1
  have hr₁ : ContinuousOn (fun T : R × (R ⊗[F] E) × R => ρ₁ T.1) C :=
    hρ₁c.comp continuousOn_fst fun T hT => hC1 hT
  have hr₂ : ContinuousOn (fun T : R × (R ⊗[F] E) × R => ρ₂ (e T)) C :=
    hρ₂c.comp (hec.mono hC1) fun T hT => (hCU hT).2
  have hu₁ : ∀ T ∈ C, IsUnit (ρ₁ T.1) := fun T hT => (hρ₁ _ (hC1 hT)).1
  have hu₂ : ∀ T ∈ C, IsUnit (ρ₂ (e T)) := fun T hT => (hρ₂ _ (hCU hT).2).1
  have hpsi : ∀ A : R × (R ⊗[F] E) × R → (R ⊗[F] E) × (R ⊗[F] E) × (R ⊗[F] E), ContinuousOn A C → ContinuousOn
      (Function.uncurry fun T (X : Fin 2 → Fin (M + 1) → (R ⊗[F] E)) => psi (A T).1 (A T).2.1 (A T).2.2 X)
      (C ×ˢ Set.univ) := fun A hA =>
    continuous_psi.comp_continuousOn
      ((hA.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  have hk₁ := hι.comp_continuousOn (hri.comp hr₁ hu₁)
  have hk₂ := hι.comp_continuousOn (hri.comp hr₂ hu₂)
  obtain ⟨hIc, hIi⟩ := continuousOn_integral_param N hC
    (fun T X => psi (algebraMap R (R ⊗[F] E) (ρ₁ T.1)) (u T.1 * T.2.1) (algebraMap R (R ⊗[F] E) (ρ₂ (e T))) X)
    (fun T X => psi (algebraMap R (R ⊗[F] E) (Ring.inverse (ρ₁ T.1)))
      (-(algebraMap R (R ⊗[F] E) (Ring.inverse (ρ₂ (e T))) * (u T.1 * T.2.1) * algebraMap R (R ⊗[F] E) (Ring.inverse (ρ₁ T.1))))
      (algebraMap R (R ⊗[F] E) (Ring.inverse (ρ₂ (e T)))) X)
    (hpsi _ ((hι.comp_continuousOn hr₁).prodMk ((htc.mono hC1).prodMk (hι.comp_continuousOn hr₂))))
    (hpsi _ (hk₁.prodMk (((hk₂.mul (htc.mono hC1)).mul hk₁).neg.prodMk hk₂)))
    (fun T hT X => psi_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ (hu₁ T hT), map_one])
      (by rw [← map_mul, Ring.inverse_mul_cancel _ (hu₂ T hT), map_one]) X) φ hφ hφs
  set p₀ : ℝ≥0 := modu (R ⊗[F] E) (inclR R (consCol x B).det) with hp₀
  set w : R × (R ⊗[F] E) × R → ℝ≥0 := fun T =>
    wt F E R (M + 1) (ρ₁ T.1) * (p₀ * (modu (R ⊗[F] E) (u T.1) * wt F E R M (ρ₂ (e T)))) with hwdef
  have hwc : ContinuousOn w C :=
    ((continuousOn_wt R hR _).comp hr₁ hu₁).mul (continuousOn_const.mul
      ((((modu_basic (R ⊗[F] E)).2.2.2 (nice_tensor F E R hR).2.2).comp
        (huc.comp continuousOn_fst fun T hT => hC1 hT)
        fun T hT => IsUnit.of_mul_eq_one_right _ (hu _ (hC1 hT))).mul
        ((continuousOn_wt R hR _).comp hr₂ hu₂)))
  have hDc : ContinuousOn (fun T => (w T : ℝ) *
      ∫ X, φ (psi (algebraMap R (R ⊗[F] E) (ρ₁ T.1)) (u T.1 * T.2.1) (algebraMap R (R ⊗[F] E) (ρ₂ (e T))) X) ∂N) C :=
    (NNReal.continuous_coe.comp_continuousOn hwc).mul hIc
  refine ⟨interior C, _, isOpen_interior, hbase, hDc.mono interior_subset,
    fun T _ => mul_nonneg (w T).2 (integral_nonneg fun X => hφ0 _), fun S hSC hS => ?_, ?_⟩
  · have hSC' : S ⊆ C := hSC.trans interior_subset
    have hφm : Measurable fun X => ENNReal.ofReal (φ X) := hφ.measurable.ennreal_ofReal
    have hFi := hφm.indicator (hgc.measurable hS)
    have hc2 : Continuous fun p : (Fin 1 → Fin (M + 1) → (R ⊗[F] E)) × (Fin (M + 1) → (R ⊗[F] E)) => ![p.1 0, p.2] := by
      refine continuous_pi fun a => ?_
      fin_cases a
      · have h0 : Continuous fun p : (Fin 1 → Fin (M + 1) → (R ⊗[F] E)) × (Fin (M + 1) → (R ⊗[F] E)) => p.1 0 :=
          (continuous_apply 0).comp continuous_fst
        exact h0
      · exact continuous_snd
    obtain ⟨s, hs⟩ : ∃ s, IsSec R σ J x s :=
      ⟨fun y => if h : ∃ g : HA R σ J, g • ratTup (F := F) R x = y then h.choose else 1,
        fun y h => by simp only [dif_pos h]; exact h.choose_spec⟩
    rw [← lintegral_indicator (hgc.measurable hS), lintegral_tup_two lam _ _ hFi,
      Polar.polar F E σ R hR _ J lam ν α m hl hν hα hm W₁ ρ₁ hW₁.measurableSet hρ₁
        (fun y => ∫⁻ z, (gram3 R σ J ⁻¹' S).indicator (fun X => ENNReal.ofReal (φ X)) ![y 0, z]
          ∂(Measure.pi fun _ => lam))
        (hFi.comp hc2.measurable).lintegral_prod_right' ?_,
      ← lintegral_indicator hS, lintegral_prod _ ((aemeasurable_indicator_iff hS).2
        ((hDc.mono hSC').aemeasurable hS).ennreal_ofReal),
      ← lintegral_indicator hW₁.measurableSet]
    · refine lintegral_congr fun b => ?_
      by_cases hb : b ∈ W₁
      swap
      · rw [Set.indicator_of_notMem hb]
        refine ((lintegral_congr fun p => ?_).trans lintegral_zero).symm
        exact Set.indicator_of_notMem (fun h => hb (hC1 (hSC' h))) _
      rw [Set.indicator_of_mem hb]
      set K : ((R ⊗[F] E) × R) × (Fin 2 → Fin (M + 1) → (R ⊗[F] E)) → ℝ≥0∞ := fun p =>
        S.indicator 1 (b, p.1.1, p.1.2) * (wt F E R M (ρ₂ (p.1.2 - n (u b * p.1.1))) : ℝ≥0∞) *
          ENNReal.ofReal (φ (psi (algebraMap R (R ⊗[F] E) (ρ₁ b)) (u b * p.1.1) (algebraMap R (R ⊗[F] E) (ρ₂ (p.1.2 - n (u b * p.1.1)))) p.2))
        with hKdef
      have hem : Measurable fun p : ((R ⊗[F] E) × R) × (Fin 2 → Fin (M + 1) → (R ⊗[F] E)) =>
          ρ₂ (p.1.2 - n (u b * p.1.1)) := hρ₂m.comp (Continuous.measurable (by fun_prop))
      have hK : Measurable K :=
        (((measurable_one.indicator hS).comp (measurable_const.prodMk measurable_fst)).mul
          ((measurable_wt R hR M).comp hem).coe_nnreal_ennreal).mul
          (hφm.comp (continuous_psi.measurable.comp ((measurable_const.prodMk
            ((measurable_fst.fst.const_mul (u b)).prodMk (hι.measurable.comp hem))).prodMk
            measurable_snd)))
      have h1 : ∀ᵐ y ∂m, ∫⁻ z, (gram3 R σ J ⁻¹' S).indicator (fun X => ENNReal.ofReal (φ X))
          ![algebraMap R (R ⊗[F] E) (ρ₁ b) • y 0, z] ∂(Measure.pi fun _ => lam) = (p₀ : ℝ≥0∞) * ((modu (R ⊗[F] E) (u b) : ℝ≥0∞) *
            ∫⁻ t, ∫⁻ y', K (t, pairOf R σ J B y (s y) y') ∂m' ∂(lam.prod ν)) := by
        have h0 : ∀ᵐ y ∂m, ∃ g : HA R σ J, g • ratTup (F := F) R x = y := horb
        refine h0.mono fun y hy => ?_
        rw [inner_integral σ R hσ hR hst hl hν hγ hm' hgc hn hW₂.measurableSet hρ₂ _ hφm hS (ρ₁ b) b
          (hρ₁ b hb).2 (u b) (hu b hb) (fun t d h => (hCU (hSC' h)).2) (s y) y (hs y hy),
          lintegral_prod (fun t => ∫⁻ y', K (t, pairOf R σ J B y (s y) y') ∂m')
            (hK.comp (measurable_fst.prodMk ((continuous_pairOf σ R J B y (s y)).measurable.comp
              measurable_snd))).lintegral_prod_right'.aemeasurable]
      refine (congrArg (_ * ·) (lintegral_congr_ae h1)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        twoStep_param σ R hN (lam.prod ν) K hK s hs, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_congr fun p => ?_
      by_cases hp : (b, p) ∈ S
      · have hp' : (b, p.1, p.2) ∈ S := hp
        rw [Set.indicator_of_mem hp, ENNReal.ofReal_mul (NNReal.coe_nonneg (w (b, p))), ENNReal.ofReal_coe_nnreal,
          ofReal_integral_eq_lintegral_ofReal (hIi _ (hSC' hp)) (ae_of_all _ fun X => hφ0 _)]
        simp only [hKdef, Set.indicator_of_mem hp', Pi.one_apply, one_mul]
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        simp only [hwdef, hedef, wt, ENNReal.coe_mul, mul_assoc]
      · have hp' : (b, p.1, p.2) ∉ S := hp
        rw [Set.indicator_of_notMem hp]
        simp [hKdef, Set.indicator_of_notMem hp']
    · intro y hy
      refine (lintegral_congr fun z => ?_).trans lintegral_zero
      refine Set.indicator_of_notMem (fun h => hy ?_) _
      have h1 : gram3 R σ J ![y 0, z] ∈ S := h
      exact hC1 (hSC' h1)
  · have ha : (algebraMap F E a) ≠ 0 := by simpa using hst.2.1
    have hia : inclR R (algebraMap F E a) = algebraMap R (R ⊗[F] E) α := by
      rw [hαdef, ← IsScalarTower.algebraMap_apply]
      exact (Algebra.TensorProduct.includeRight : E →ₐ[F] (R ⊗[F] E)).commutes a
    have huα : u α = inclR R (algebraMap F E a)⁻¹ := by
      have h1 := hu α hαW
      rw [hρ₁1, one_mul, ← hia] at h1
      rw [← one_mul (u α), ← map_one (inclR R), ← inv_mul_cancel₀ ha, map_mul, mul_assoc, h1, mul_one]
    simp only [hwdef, he0, hρ₁1, hρ₂1, wt_one, map_one, mul_zero, psi_one, one_mul, mul_one, huα]
    rw [div_eq_mul_inv, map_mul, (modu_basic (R ⊗[F] E)).2.1 _ _ ((IsUnit.mk0 _ hdet).map _)
      ((IsUnit.mk0 _ (inv_ne_zero ha)).map _)]
end GlobalTheory.GaugeEx.GramDensity
