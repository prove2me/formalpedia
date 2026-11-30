-- Prove2me | solution 1 for PositivityTheory.jumpWindows.ConjugationOnUnits.good_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:24:08.598765+00:00
-- url     : https://prove2.me/submissions/1d38a59f-5fd2-4d97-978b-51ec3c8c5941

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
import Theorems.hex_57.hex_44.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_contDiff_mulI
import Theorems.hex_3f.hex_78.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_isOpen_units
import Theorems.hex_ca.hex_48.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_isUnit_oneI
import Theorems.hex_42.hex_5c.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_orb_eq
import Theorems.hex_aa.hex_51.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_opI_mul
import Theorems.hex_ba.hex_0c.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_contDiff_smul_of_on
import Theorems.hex_d6.hex_61.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_contDiffOn_cut
import Theorems.hex_92.hex_a5.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_hasFDerivAt_orb_mul
import Theorems.hex_81.hex_1f.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_integrable_ch
import Theorems.hex_f1.hex_07.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_hasFDerivAt_FT_param
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddHaarMeasure] (β : V →L[ℝ] V →L[ℝ] ℝ)
namespace PositivityTheory.jumpWindows.ConjugationOnUnits
theorem _root_.solution (hS4 : S4) (hβ : ∀ y, (∀ x, β x y = 0) → y = 0)
    (hD : ∀ v, SmV ρ v → ∃ D : LieI ι a →L[ℝ] X, HasFDerivAt (orb ρ v) D (oneI ι a) ∧ ∀ Z, SmV ρ (D Z))
    {O : Set V} (hO : IsOpen O) {σ τ : V → LieI ι a} (hσ : ContDiffOn ℝ ∞ σ O)
    (hτ : ContDiffOn ℝ ∞ τ O) (hστ : ∀ x ∈ O, Matrix.of (σ x) * Matrix.of (τ x) = 1)
    {𝒢 : Submodule ℂ (V → X)}
    (h𝒢 : ∀ (η : V → ℂ) (w : X), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ O → SmV ρ w →
      FT μ β (fun x => η x • orb ρ w (σ x)) ∈ 𝒢)
    {η : V → ℂ} {w : X} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηO : tsupport η ⊆ O)
    (hw : SmV ρ w) : Good ρ 𝒢 (FT μ β (fun x => η x • orb ρ w (σ x))) := by
  have hσu : ∀ x ∈ O, IsUnit (Matrix.of (σ x)) := fun x hx =>
    ⟨⟨_, _, hστ x hx, mul_eq_one_comm.1 (hστ x hx)⟩, rfl⟩
  have hη0 : ∀ x ∉ O, η x = 0 := fun x hx =>
    (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hηO h)).eq_of_nhds
  have hF : ∀ (θ : V → ℂ) (v : X), ContDiff ℝ ∞ θ → tsupport θ ⊆ O → SmV ρ v →
      ContDiff ℝ ∞ (fun x => θ x • orb ρ v (σ x)) := fun θ v hθ hθO hv =>
    contDiff_smul_of_on hO hθ hθO
      ((show ContDiffOn ℝ ∞ (orb ρ v) {M | IsUnit (Matrix.of M)} from hv).comp hσ fun x hx => hσu x hx)
  have hFc : ∀ (θ : V → ℂ) (v : X), HasCompactSupport θ →
      HasCompactSupport (fun x => θ x • orb ρ v (σ x)) :=
    fun θ v h => h.smul_right
  obtain ⟨hGc, hGr⟩ := hS4 V μ β hβ X _ (hF η w hη hηO hw) (hFc η w hηc)
  obtain ⟨Dw, hDw, hDwS⟩ := hD w hw
  set b := Module.finBasis ℝ (LieI ι a)
  set coef : V → LieI ι a → Fin (Module.finrank ℝ (LieI ι a)) → ℂ :=
    fun x Z i => (Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap (b.coord i))) (conjL (τ x) (σ x) Z)
    with hcoef
  have hcoefC : ∀ Z i, ContDiffOn ℝ ∞ (fun x => coef x Z i) O := by
    intro Z i
    have h0 : ContDiffOn ℝ ∞ (fun x => mulI Z (σ x)) O :=
      ContDiff.comp_contDiffOn (g := fun p : LieI ι a × LieI ι a => mulI p.1 p.2)
        (f := fun x => (Z, σ x)) contDiff_mulI (contDiffOn_const.prodMk hσ)
    have h1 : ContDiffOn ℝ ∞ (fun x => conjL (τ x) (σ x) Z) O :=
      ContDiff.comp_contDiffOn (g := fun p : LieI ι a × LieI ι a => mulI p.1 p.2)
        (f := fun x => (τ x, mulI Z (σ x))) contDiff_mulI (hτ.prodMk h0)
    exact ContDiff.comp_contDiffOn
      (g := ⇑(Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap (b.coord i))))
      (f := fun x => conjL (τ x) (σ x) Z) (ContinuousLinearMap.contDiff _) h1
  have hηi : ∀ Z i, ContDiff ℝ ∞ (fun x => η x * coef x Z i) := fun Z i =>
    contDiff_smul_of_on hO hη hηO (hcoefC Z i)
  have hηic : ∀ Z i, HasCompactSupport (fun x => η x * coef x Z i) := fun Z i => hηc.mul_right
  have hηiO : ∀ Z i, tsupport (fun x => η x * coef x Z i) ⊆ O := fun Z i =>
    (tsupport_mul_subset_left).trans hηO
  refine ⟨hGc, hGr, fun Z => ∑ i, FT μ β (fun x => (η x * coef x Z i) • orb ρ (Dw (b i)) (σ x)),
    fun Z => Submodule.sum_mem _ fun i _ => h𝒢 _ _ (hηi Z i) (hηic Z i) (hηiO Z i) (hDwS _),
    fun y => ?_⟩
  set Ψ : LieI ι a × V → X := fun q => η q.2 • orb ρ w (mulI q.1 (σ q.2)) with hΨ
  set Lx : V → LieI ι a →L[ℝ] X :=
    fun x => η x • ((opI ρ (σ x)).restrictScalars ℝ).comp (Dw.comp (conjL (τ x) (σ x))) with hLx
  have hL : ∀ x, HasFDerivAt (fun p => Ψ (p, x)) (Lx x) (oneI ι a) := by
    intro x
    by_cases hx : x ∈ O
    · exact (hasFDerivAt_orb_mul hDw (hστ x hx)).const_smul (η x)
    · have e : (fun p => Ψ (p, x)) = fun _ => 0 := by funext p; simp [hΨ, hη0 x hx]
      rw [e]
      simp only [hLx, hη0 x hx, zero_smul]
      exact hasFDerivAt_const _ _
  have hΨ0 : ∀ p ∈ {M : LieI ι a | IsUnit (Matrix.of M)}, ∀ x ∉ tsupport η, Ψ (p, x) = 0 := by
    intro p _ x hx
    simp [hΨ, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨D', hD', hder⟩ := hasFDerivAt_FT_param μ β y isOpen_units hηc
    ((contDiffOn_cut ρ hO hη hηO hσ hσu hw).of_le (by simp)) hΨ0 isUnit_oneI Lx hL
  refine ⟨D', fun Z => ?_, ?_⟩
  · have key : ∀ x, Lx x Z = ∑ i, (η x * coef x Z i) • orb ρ (Dw (b i)) (σ x) := by
      intro x
      simp only [hLx, hcoef, ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply,
        LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', orb_eq]
      conv_lhs => rw [← b.sum_repr (conjL (τ x) (σ x) Z)]
      simp only [map_sum, map_smul, ContinuousLinearMap.map_smul_of_tower, Finset.smul_sum, mul_smul,
        Complex.coe_smul, Module.Basis.coord_apply]
    rw [hD']
    beta_reduce
    rw [Finset.sum_apply]
    unfold FT
    rw [← integral_finsetSum _ fun i _ => integrable_ch μ β
      ((hF _ _ (hηi Z i) (hηiO Z i) (hDwS _)).continuous) (hFc _ _ (hηic Z i)) y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [key, Finset.smul_sum]
  · have e : orb ρ (FT μ β (fun x => η x • orb ρ w (σ x)) y) =
        fun p => FT μ β (fun x => Ψ (p, x)) y := by
      funext M
      rw [orb_eq]
      unfold FT
      rw [← ContinuousLinearMap.integral_comp_comm _
        (integrable_ch μ β (hF η w hη hηO hw).continuous (hFc η w hηc) y)]
      congr 1
      funext x
      simp only [map_smul, hΨ, orb_eq, opI_mul]
    rw [e]
    exact hder
end PositivityTheory.jumpWindows.ConjugationOnUnits
