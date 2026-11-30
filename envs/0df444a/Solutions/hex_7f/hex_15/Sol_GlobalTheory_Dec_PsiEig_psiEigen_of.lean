-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.psiEigen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:24.759031+00:00
-- url     : https://prove2.me/submissions/39121e29-7483-482d-9da7-8cc0fc44c402

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_6c.hex_1c.Thm_GlobalTheory_Dec_PsiEig_LocAn_smooth
import Theorems.hex_2e.hex_8a.Thm_GlobalTheory_Dec_PsiEig_LocAn_add
import Theorems.hex_74.hex_de.Thm_GlobalTheory_Dec_PsiEig_LocAn_const_mul
import Theorems.hex_c3.hex_61.Thm_GlobalTheory_Dec_PsiEig_LocAn_gelf
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_Dec_PsiEig_LocAn_eq_zero
import Theorems.hex_2f.hex_b0.Thm_GlobalTheory_Dec_PsiEig_analyticOn_leadingMinorPowerProduct_triple
import Theorems.hex_78.hex_1d.Thm_GlobalTheory_Dec_PsiEig_analytic_Dw
import Theorems.hex_58.hex_3d.Thm_GlobalTheory_Dec_PsiEig_rholW_eq
import Theorems.hex_f7.hex_ae.Thm_GlobalTheory_Dec_PsiEig_pk_mem
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_Dec_PsiEig_integrable_slice
import Theorems.hex_7b.hex_cf.Thm_GlobalTheory_Dec_PsiEig_eword_intK
import Theorems.hex_ed.hex_1b.Thm_GlobalTheory_Dec_PsiEig_continuous_tau
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_Dec_PsiEig_inner_ps
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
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
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
section Linfty
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace
end Linfty
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
private theorem eventually_nhds_one_inUJ_of_eventually_umat {ε : Fin n → Bool} {P : Matrix (Fin n) (Fin n) ℂ → Prop}
    (h : ∀ᶠ g : Formalism.REAL.UJ ε in 𝓝 1, P (umat g)) : ∀ᶠ z in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), inUJ ε z → P z := by
  have hind : Topology.IsInducing (fun g : Formalism.REAL.UJ ε => Units.embedProduct (Matrix (Fin n) (Fin n) ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)) :=
    Units.isEmbedding_embedProduct.isInducing.comp Topology.IsInducing.subtypeVal
  rw [hind.nhds_eq_comap] at h
  obtain ⟨O, hO, hOS⟩ := Filter.mem_comap.1 h
  have hφ : Continuous (fun z : Matrix (Fin n) (Fin n) ℂ => (z, MulOpposite.op (Formalism.REAL.Jm ε * zᴴ * Formalism.REAL.Jm ε))) :=
    continuous_id.prodMk (MulOpposite.continuous_op.comp
      ((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const))
  have h1 : (fun z : Matrix (Fin n) (Fin n) ℂ => (z, MulOpposite.op (Formalism.REAL.Jm ε * zᴴ * Formalism.REAL.Jm ε))) 1 =
      Units.embedProduct (Matrix (Fin n) (Fin n) ℂ) ((1 : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
    simp [Formalism.REAL.Jm_mul_self]
  have hO' : O ∈ 𝓝 ((fun z : Matrix (Fin n) (Fin n) ℂ => (z, MulOpposite.op (Formalism.REAL.Jm ε * zᴴ * Formalism.REAL.Jm ε))) 1) := by
    rw [h1]; exact hO
  filter_upwards [hφ.continuousAt.preimage_mem_nhds hO'] with z hz hzJ
  have hz' : zᴴ * Formalism.REAL.Jm ε * z = Formalism.REAL.Jm ε := hzJ
  have hl : Formalism.REAL.Jm ε * zᴴ * Formalism.REAL.Jm ε * z = 1 := by
    calc Formalism.REAL.Jm ε * zᴴ * Formalism.REAL.Jm ε * z = Formalism.REAL.Jm ε * (zᴴ * Formalism.REAL.Jm ε * z) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hz', Formalism.REAL.Jm_mul_self]
  have hr : z * (Formalism.REAL.Jm ε * zᴴ * Formalism.REAL.Jm ε) = 1 := mul_eq_one_comm.1 hl
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨z, Formalism.REAL.Jm ε * zᴴ * Formalism.REAL.Jm ε, hr, hl⟩
  let g : Formalism.REAL.UJ ε := ⟨u, hzJ⟩
  exact hOS (show Units.embedProduct (Matrix (Fin n) (Fin n) ℂ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) ∈ O from hz)
end GlobalTheory.Dec.PsiEig
end
end

set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Dec.PsiEig
theorem _root_.solution (h1 : PhiEigen) (h2 : PsLocal) (h3 : PsiAnalytic) : PsiEigen := by
  intro n ε lam W _ _ τ w hlam htau u v
  set f : Matrix (Fin n) (Fin n) ℂ → ℂ := fun g => ⟪u, Psi ε lam τ w g v⟫_ℂ with hf
  have hLoc : LocAn ε f := by
    intro g hg
    obtain ⟨F, hF, hev⟩ := h3 n ε lam W τ w hlam htau u v g hg
    exact ⟨F, hF, hev⟩
  have hsm : SmoothOnG ε f := hLoc.smooth
  refine ⟨hsm, ?_⟩
  unfold IsZEigen
  refine ⟨hsm, fun m g hg => ?_⟩
  set c0 : ℂ := gelfVal (fun a => -(lam a : ℂ)) (m + 1) with hc0
  have hD : LocAn ε (fun g => gelf ε m f g + (-c0) * f g) := (hLoc.gelf m).add (hLoc.const_mul (-c0))
  suffices hz : ∀ᶠ z in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), inUJ ε z → gelf ε m f z + (-c0) * f z = 0 by
    have := hD.eq_zero hz hg
    linear_combination this
  have hloc := eventually_nhds_one_inUJ_of_eventually_umat (P := fun z => z ∈ U1 ε ∧ Psi ε lam τ w z = ps ε lam τ w z)
    (h2 n ε lam W τ w hlam htau)
  set cK : KG ε → ℂ := fun k =>
    (Module.finrank ℂ W : ℂ) * (⟪τ (toMK k) w, v⟫_ℂ * ⟪u, τ (toMK k) w⟫_ℂ) with hcK_def
  set G0 : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) × Matrix (Fin n) (Fin n) ℂ → ℂ := fun x => Phi lam (x.1.1 * x.2 * x.1.2) with hG0_def
  have hT := continuous_tau htau w
  have hcK : Continuous cK := continuous_const.mul ((hT.inner continuous_const).mul (continuous_const.inner hT))
  have hG0 : AnalyticOnNhd ℂ G0 (Om3 n) := analyticOn_leadingMinorPowerProduct_triple lam
  have hbase : ∀ᶠ y in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), inUJ ε y → y ∈ U1 ε ∧ f y = intK cK G0 y := by
    filter_upwards [hloc] with y hy hyJ
    obtain ⟨hU, hPs⟩ := hy hyJ
    refine ⟨hU, ?_⟩
    show ⟪u, Psi ε lam τ w y v⟫_ℂ = _
    rw [hPs]
    exact inner_ps lam htau u v hU
  have hw : ∀ a : Fin (m + 1) → Fin n, ∀ᶠ y in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), inUJ ε y →
      y ∈ U1 ε ∧ Eword ε (cycWord a) f y = intK cK (Dw (cycWord a) G0) y :=
    fun a => eword_intK hcK hG0 hbase _
  filter_upwards [Filter.eventually_all.2 hw, hbase] with y hy hyb hyJ
  obtain ⟨hU, hfy⟩ := hyb hyJ
  show ∑ a, Eword ε (cycWord a) f y + (-c0) * f y = 0
  rw [Finset.sum_congr rfl fun a _ => (hy a hyJ).2, hfy]
  simp only [intK]
  rw [← integral_finsetSum _ (fun a _ => integrable_slice hcK (analytic_Dw hG0 _) hU)]
  have key : ∀ k : KG ε, ∑ a : Fin (m + 1) → Fin n, Dw (cycWord a) G0 (pk k, y) * cK k =
      c0 * (G0 (pk k, y) * cK k) := by
    intro k
    rw [← Finset.sum_mul]
    have e1 : ∀ a : Fin (m + 1) → Fin n, Dw (cycWord a) G0 (pk k, y) =
        RholW (cycWord a) (fun y' => G0 (pk k, y')) y := fun a =>
      (rholW_eq hG0 (pk k) (cycWord a) y (pk_mem hU k)).symm
    simp only [e1]
    have e2 := h1 n lam hlam (toMK k) y (Units.isUnit _) (pk_mem hU k) m
    have e3 : ∑ a : Fin (m + 1) → Fin n, RholW (cycWord a) (fun y' => G0 (pk k, y')) y =
        gelfH m (fun y' => Phi lam ((toMK k)⁻¹ * y' * toMK k)) y := rfl
    rw [e3, e2]
    simp only [hG0_def, pk]
    ring
  simp only [key]
  rw [integral_const_mul]
  ring
end GlobalTheory.Dec.PsiEig
