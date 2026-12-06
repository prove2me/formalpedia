-- Prove2me | solution 1 for GlobalTheory.LiftBoundCpt.degLift_of_xiExists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:51:46.851151+00:00
-- url     : https://prove2.me/submissions/a6434314-11d6-43cf-b54b-6078624ebb81

import Mathlib
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_95.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegLift
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_XiExistsOfBesselXiIntegrable
import Definitions.hex_88.hex_36.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableWeightNormSq
import Definitions.hex_a0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LiftBoundOfCompactPositivity
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ac.hex_1b.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_ptSize_append
import Theorems.hex_27.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_sf_RC
import Theorems.hex_21.hex_da.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_ae_goodL
import Theorems.hex_12.hex_d2.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_ae_goodR
import Theorems.hex_7d.hex_2e.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_ae_inSS
import Theorems.hex_da.hex_72.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_aestronglyMeasurable_germ_integrand
import Theorems.hex_e9.hex_99.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_bumpG_le_one
import Theorems.hex_90.hex_69.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_bumpG_nonneg
import Theorems.hex_05.hex_c1.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_bump_int
import Theorems.hex_33.hex_e3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_V
import Theorems.hex_06.hex_2d.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_X
import Theorems.hex_f9.hex_63.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_fl_aesm
import Theorems.hex_ce.hex_87.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_fl_split
import Theorems.hex_2d.hex_d5.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gamma_xi_split
import Theorems.hex_ee.hex_df.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_goodL_pt
import Theorems.hex_cb.hex_d2.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_kr_eq_int
import Theorems.hex_cc.hex_30.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_norm_ellL
import Theorems.hex_de.hex_42.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_norm_fl_le
import Theorems.hex_f8.hex_7e.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_norm_psiStar
import Theorems.hex_6e.hex_22.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_normal_form_left_hypothesis
import Theorems.hex_0d.hex_38.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_psi_right_action_comm
import Theorems.hex_8b.hex_b3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_psi_right_equivariant
import Theorems.hex_aa.hex_5a.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_right_measure_preserving
import Theorems.hex_6f.hex_7c.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_sgs_mem
import Theorems.hex_e6.hex_d0.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_slice_bound
import Theorems.hex_cd.hex_96.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_slice_int_cont
import Theorems.hex_4b.hex_15.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_splitE_mp
import Theorems.hex_55.hex_15.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_sxL_mem
import Theorems.hex_e8.hex_f3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniReduction_leftFubini_of_core
import Theorems.hex_46.hex_88.Thm_Formalism_FourierDecayAlt_P_PBG_liftDegAll_of
import Theorems.hex_ea.hex_e5.Thm_Formalism_FourierDecayAlt_P_PBG_lst_full
import Theorems.hex_c5.hex_b3.Thm_Formalism_FourierDecayAlt_P_PBG_lst_succ
import Theorems.hex_46.hex_82.Thm_Formalism_FourierDecayAlt_P_PBG_nice_vec_of_cpt
import Theorems.hex_c4.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBG_right_average_smooth_comm
import Theorems.hex_f7.hex_59.Thm_Formalism_FourierDecayAlt_P_PBG_slicePolyAll
import Theorems.hex_aa.hex_4d.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_krI_aesm
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_a5.hex_aa.Thm_Formalism_FourierDecayAlt_P_Ux3_block_index_first_val
import Theorems.hex_ed.hex_56.Thm_Formalism_FourierDecayAlt_P_Ux3_block_index_last_val
import Theorems.hex_f4.hex_7b.Thm_Formalism_FourierDecayAlt_P_Ux3_block_index_middle_val
import Theorems.hex_cf.hex_90.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_apply
import Theorems.hex_b5.hex_33.Thm_Formalism_FourierDecayAlt_P_extract_K_bound
import Theorems.hex_44.hex_93.Thm_Formalism_FourierDecayAlt_P_hat_z_minimum_degree
import Theorems.hex_47.hex_20.Thm_Formalism_FourierDecayAlt_P_slice_compact_support_coefficient
import Theorems.hex_33.hex_39.Thm_GlobalTheory_LiftBoundCpt_lift_pairing_poly
import Theorems.hex_d9.hex_79.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_V__8a9ca2d9ff53
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.Dx2.MN
variable {k ρ : ℕ}
end Formalism.FourierDecayAlt.P.Dx2.MN
end
end
end
section
noncomputable section
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
end Formalism.FourierDecayAlt.P.Dx2.Tower
end
end
end
section
noncomputable section
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
end Formalism.FourierDecayAlt.P.Dx2.Tower
end
end
end
section
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section main
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem core_main (hGS : GaXiSplit) (hPR : PsiRight) (hPA : PsiRnAct) (hPM : PsiMuP) (hRMP : RightMP)
    (hp : 1 ≤ p) (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (hd : ∀ i, d i ≠ 0)
    (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k (p + ρ) Wp Wq) (hz' : B0.z' = liftVec k p ρ Bj.z')
    (hπ' : ∀ y : B.Mat k ρ, Bj.π' y = B0.π' (U.embG k p ρ y)) (hW' : Bj.μW' Set.univ = 1)
    (hW0' : B0.μW' = Bj.μW'.map (Formalism.FourierDecayAlt.P.PBM.levMt p ρ rfl)) (hNj : Bj.μN = D.muN k ρ)
    (hN0 : B0.μN = D.muN k (p + ρ))
    (g : B.Mat k ρ) (hg : g ∈ JF.Om k ρ Bj.z Bj.z') (H : B.Mat k (p + ρ) → (Wq →L[ℂ] Wp))
    (hHc : ContinuousOn H {x | x ∈ B.GV k (p + ρ) ∧ U.DjU k p ρ x ≠ 0}) (R : ℝ)
    (hR : ∀ x ∈ B.GV k (p + ρ), H x ≠ 0 → B.gN x ≤ R)
    (hM1 : AEStronglyMeasurable (FL Bj (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') σ d H g)
      (Bj.μSS.prod (U.muXi k p 0 ρ σ)))
    (hM2 : AEStronglyMeasurable (fun q : XL k p ρ σ × XR k p ρ =>
      KrI B0 H (sxL Bj σ q.1 * U.mMap k p ρ (U.hMat σ d) g) (PsiR q.2)) ((muL Bj σ).prod (muR Bj)))
    (hM3 : ∀ x, GoodL Bj σ x →
      AEStronglyMeasurable (KrI B0 H (sxL Bj σ x * U.mMap k p ρ (U.hMat σ d) g)) (B0.μW'.prod B0.μN))
    (hM4 : ∀ γ ∈ B.GV k ρ, Continuous (fun ξ : U.Xi k p 0 ρ σ =>
      U.psiStar k ρ σ (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') ξ • H (U.gaXi k ρ σ d ξ (fun a => a.elim0) γ))) :
    Integrable (fun x => ellL Bj σ x (PBG.Kr B0 H (sxL Bj σ x * U.mMap k p ρ (U.hMat σ d) g))) (muL Bj σ) ∧
    B.JF Bj (U.PhiFun (s := 0) k ρ σ d (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') H (fun a => a.elim0)) g =
      ∫ x, ellL Bj σ x (PBG.Kr B0 H (sxL Bj σ x * U.mMap k p ρ (U.hMat σ d) g)) ∂(muL Bj σ) := by
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bj.haarW
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bj.haarN
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bj.haarW'
  have := Formalism.FourierDecayAlt.P.Dx2.SplitF.sf_RC (k := k) p ρ
  have : SigmaFinite Bj.μSS := by unfold B.RealPlaceData.μSS; infer_instance
  have : SigmaFinite (U.muXi k p 0 ρ σ) := by unfold U.muXi U.muXiH; infer_instance
  have : SigmaFinite (muL Bj σ) := by unfold muL; infer_instance
  have : SigmaFinite (muR (p := p) Bj) := by unfold muR; infer_instance
  have : BorelSpace ((Fin 0 → Fin p → ℂ) × (Fin p → Fin 0 → ℂ)) := Prod.borelSpace
  have : BorelSpace ((U.LW σ → ℂ) × (G.UT p → ℂ)) := Prod.borelSpace
  have : BorelSpace (U.XiH p 0 σ) := Prod.borelSpace
  have : BorelSpace (U.RC k p ρ × U.RC k p ρ) := Prod.borelSpace
  have : BorelSpace (U.Xi k p 0 ρ σ) := Prod.borelSpace
  set x1 := U.mMap k p ρ (U.hMat σ d) g with hx1
  set F := FL Bj (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') σ d H g with hF
  obtain ⟨M, C, R', hM0, hball, hb⟩ := slice_bound hp σ d hd H hHc R hR
  have hgG : g ∈ B.GV k ρ := hg.1
  have hSS := ae_inSS Bj

  have hS1 : ∀ γ ∈ B.GV k ρ, Integrable (fun ξ : U.Xi k p 0 ρ σ =>
      U.psiStar k ρ σ (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') ξ • H (U.gaXi k ρ σ d ξ (fun a => a.elim0) γ))
      (U.muXi k p 0 ρ σ) := by
    intro γ hγ
    refine hball.mono' (hM4 γ hγ).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [norm_smul, norm_psiStar, one_mul]
    refine (hb ξ _ γ hγ).trans ?_
    have h1 := bumpG_le_one R' γ
    have h2 : 0 ≤ M * (Metric.closedBall (0 : U.Xi k p 0 ρ σ) C).indicator (fun _ => (1 : ℝ)) ξ :=
      mul_nonneg hM0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    nlinarith [bumpG_nonneg R' γ]

  have hbi : Integrable (fun q : B.SS k ρ × U.Xi k p 0 ρ σ => bumpG R' (B.sgs q.1 g) *
      (M * (Metric.closedBall (0 : U.Xi k p 0 ρ σ) C).indicator (fun _ => (1 : ℝ)) q.2))
      (Bj.μSS.prod (U.muXi k p 0 ρ σ)) := (bump_int Bj hg R').mul_prod hball
  have hFi : Integrable F (Bj.μSS.prod (U.muXi k p 0 ρ σ)) := by
    refine hbi.mono' hM1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hSS] with q hq
    refine (norm_fl_le Bj _ _ σ d H g q hq).trans ((hb q.2 _ _ (sgs_mem Bj hq hgG)).trans (le_of_eq ?_))
    ring

  have hL : B.JF Bj (U.PhiFun (s := 0) k ρ σ d (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') H (fun a => a.elim0)) g =
      ∫ q, F q ∂(Bj.μSS.prod (U.muXi k p 0 ρ σ)) := by
    rw [integral_prod F hFi]
    show ∫ P, JF.integrand Bj _ g P ∂Bj.μSS = _
    refine integral_congr_ae ?_
    filter_upwards [hSS] with P hP
    have hI := hS1 _ (sgs_mem Bj hP hgG)
    set L : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp) := JF.xiP Bj P •
      ((ContinuousLinearMap.compL ℂ Wq Wp Wp (Bj.π (Matrix.of P.1.1))).comp
        ((ContinuousLinearMap.compL ℂ Wq Wq Wp).flip (Bj.π' (Matrix.of P.2.1)⁻¹))) with hLdef
    have e1 : ∀ ξ, F (P, ξ) = L (U.psiStar k ρ σ (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') ξ •
        H (U.gaXi k ρ σ d ξ (fun a => a.elim0) (B.sgs P g))) := fun ξ => rfl
    simp_rw [e1]
    rw [L.integral_comp_comm hI]
    rfl

  have hmp := splitE_mp Bj σ
  have hS4 : ∫ q, F q ∂(Bj.μSS.prod (U.muXi k p 0 ρ σ)) =
      ∫ z, F ((splitE σ).symm z) ∂((muL Bj σ).prod (muR Bj)) :=
    ((hmp.symm (splitE σ)).integral_comp' F).symm

  have hgood : ∀ᵐ z ∂((muL Bj σ).prod (muR (p := p) Bj)), GoodL Bj σ z.1 ∧ GoodR Bj z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_goodL Bj σ),
      Measure.quasiMeasurePreserving_snd.ae (ae_goodR (p := p) Bj)] with z a b
    exact ⟨a, b⟩
  set GRl : XL k p ρ σ × XR k p ρ → (Wq →L[ℂ] Wp) := fun z => ellL Bj σ z.1 (KrI B0 H (sxL Bj σ z.1 * x1) (PsiR z.2))
    with hGRl
  set GR0 : XL k p ρ σ × XR k p ρ → (Wq →L[ℂ] Wp) := fun z => KrI B0 H (sxL Bj σ z.1 * x1) (PsiR z.2) with hGR0
  have hS5 : (fun z => F ((splitE σ).symm z)) =ᵐ[(muL Bj σ).prod (muR Bj)] GRl := by
    filter_upwards [hgood] with z hz
    obtain ⟨x, y⟩ := z
    exact fl_split hGS hPR hPA hPM Bj B0 hz' hπ' σ d H g x y hz.1 hz.2

  have hFi' : Integrable (fun z => F ((splitE σ).symm z)) ((muL Bj σ).prod (muR Bj)) :=
    ((hmp.symm (splitE σ)).integrable_comp_emb (splitE σ).symm.measurableEmbedding).2 hFi
  have hGRli : Integrable GRl ((muL Bj σ).prod (muR Bj)) := hFi'.congr hS5
  have hGR0i : Integrable GR0 ((muL Bj σ).prod (muR Bj)) := by
    refine hGRli.norm.mono' hM2 ?_
    filter_upwards [hgood] with z hz
    rw [hGRl, hGR0]
    simp only
    rw [norm_ellL Bj σ z.1 hz.1]

  have hRM := hRMP k p ρ Bj.z' Bj.μW' B0.μW' Bj.haarW' hW' hW0'
  have hmap : (muR (p := p) Bj).map PsiR = B0.μW'.prod B0.μN := by
    rw [hN0]
    unfold muR
    rw [hNj]
    exact hRM.map_eq
  have hPm : Measurable (PsiR (k := k) (p := p) (ρ := ρ)) := hRM.measurable
  have hS7 : ∀ x, GoodL Bj σ x → PBG.Kr B0 H (sxL Bj σ x * x1) = ∫ y, GR0 (x, y) ∂(muR Bj) := by
    intro x hx
    have hA : AEStronglyMeasurable (KrI B0 H (sxL Bj σ x * x1)) ((muR (p := p) Bj).map PsiR) := by
      rw [hmap]; exact hM3 x hx
    rw [kr_eq_int, ← hmap, integral_map hPm.aemeasurable hA]

  have hS8 : ∀ᵐ x ∂(muL Bj σ), ellL Bj σ x (PBG.Kr B0 H (sxL Bj σ x * x1)) = ∫ y, GRl (x, y) ∂(muR Bj) := by
    filter_upwards [ae_goodL Bj σ, hGR0i.prod_right_ae] with x hx hxi
    rw [hS7 x hx, ← (ellL Bj σ x).integral_comp_comm hxi]
  refine ⟨hGRli.integral_prod_left.congr (hS8.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae hS8, ← integral_prod GRl hGRli, ← integral_congr_ae hS5, ← hS4, ← hL]
end main
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
end
end
section
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
theorem eI_X' (a : ℕ) (ha : a < p) (h : a < p + ρ) :
    eI k (p + ρ) ⟨a, h⟩ = U.eB k p ρ (Sum.inl (Sum.inl ⟨a, ha⟩)) := by
  ext
  simp only [U.eB, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, Equiv.refl_apply, Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd, eI]
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
end
end
section
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
theorem liftVec_eB (u : Fin (2 * ρ + k + 1) → ℂ) (x : U.Ix k p ρ) :
    liftVec k p ρ u (U.eB k p ρ x) = Sum.elim (Sum.elim (fun _ => 0) u) (fun _ => 0) x := by
  rcases x with (a | b) | c
  · have ha := a.isLt
    simp only [liftVec, Sum.elim_inl]
    rw [dif_neg]
    simp only [U.eB, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, Equiv.refl_apply, Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd, eI]
    omega
  · have hb := b.isLt
    simp only [liftVec, Sum.elim_inl, Sum.elim_inr]
    rw [dif_pos]
    · congr 1
      ext
      simp only [U.eB, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, Equiv.refl_apply, Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd, eI]
      omega
    · simp only [U.eB, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, Equiv.refl_apply, Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd, eI]
      omega
  · have hc := c.isLt
    simp only [liftVec, Sum.elim_inr]
    rw [dif_neg]
    simp only [U.eB, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, Equiv.refl_apply, Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd, eI]
    omega
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
end
end
section
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
private theorem muP_mulVec_liftVec_eB_apply (q : Matrix (Fin p) (Fin p) ℂ) (z : Fin (2 * ρ + k + 1) → ℂ) (x : U.Ix k p ρ) :
    (U.muP k p ρ q *ᵥ liftVec k p ρ z) (U.eB k p ρ x) = Sum.elim (Sum.elim (fun _ => 0) z) (fun _ => 0) x := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (U.eB k p ρ)]
  simp only [U.muP, Ux6.block3_apply, liftVec_eB]
  rcases x with (a | b) | c <;> simp [Fintype.sum_sum_type, Matrix.one_apply]
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
end
end
section
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
theorem ell_muP (z : Fin (2 * ρ + k + 1) → ℂ) (hz : inWb k ρ z) (q : Matrix (Fin p) (Fin p) ℂ) :
    ell k (p + ρ) (liftVec k p ρ z) (U.muP k p ρ q) = U.supS q := by
  simp only [Formalism.QuantumDeterminants.ell, U.supS]
  rw [Fin.sum_univ_add]
  refine (congrArg₂ HAdd.hAdd ?_ (Finset.sum_eq_zero fun b _ => ?_)).trans (add_zero _)
  · apply Finset.sum_congr rfl
    intro a _
    have ha := a.isLt
    rw [eI_X a]
    by_cases h : a.val + 1 < p
    · have h' : (Fin.castAdd ρ a).val + 1 < p + ρ := by simp; omega
      have hX' : eI k (p + ρ) ⟨(Fin.castAdd ρ a).val + 1, h'⟩ =
          U.eB k p ρ (Sum.inl (Sum.inl ⟨a.val + 1, h⟩)) := eI_X' (a.val + 1) h h'
      rw [dif_pos h', dif_pos h, hX']
      simp [U.muP, Ux6.block3_apply]
    · rw [dif_neg h]
      split_ifs with h'
      · have hρ : 0 < ρ := by simp at h'; omega
        have hV' : eI k (p + ρ) ⟨(Fin.castAdd ρ a).val + 1, h'⟩ =
            U.eB k p ρ (Sum.inl (Sum.inr (eI k ρ ⟨0, hρ⟩))) := by
          ext
          simp [U.eB, eI] <;> omega
        rw [hV']
        simp [U.muP, Ux6.block3_apply]
      · rw [muP_mulVec_liftVec_eB_apply]
        rfl
  · have hb := b.isLt
    rw [eI_V b]
    split_ifs with h'
    · have h : b.val + 1 < ρ := by simp at h'; omega
      have hV' : eI k (p + ρ) ⟨(Fin.natAdd p b).val + 1, h'⟩ =
          U.eB k p ρ (Sum.inl (Sum.inr (eI k ρ ⟨b.val + 1, h⟩))) := eI_V' (b.val + 1) h (by simp; omega)
      have hne : eI k ρ b ≠ eI k ρ ⟨b.val + 1, h⟩ := by
        intro e
        have := congrArg Fin.val e
        simp [eI] at this
      rw [hV']
      simp [U.muP, Ux6.block3_apply, Matrix.one_apply, hne]
    · rw [muP_mulVec_liftVec_eB_apply]
      exact hz _ (Or.inl (by simp [eI]))
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
end
end
section
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
theorem psi_measure_preserving : PsiMuP := by
  intro k p ρ z' u hz
  simp only [Formalism.QuantumDeterminants.psi, G.psi, U.betaU, ell_muP z' hz]
  show (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [neg_mul, Complex.ofReal_neg]
  ring
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
end
end
section
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section pt
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem core_lf (hp : 1 ≤ p) (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (hd : ∀ i, d i ≠ 0)
    (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k (p + ρ) Wp Wq) (hz' : B0.z' = liftVec k p ρ Bj.z')
    (hπ' : ∀ y : B.Mat k ρ, Bj.π' y = B0.π' (U.embG k p ρ y)) (hW' : Bj.μW' Set.univ = 1)
    (hW0' : B0.μW' = Bj.μW'.map (Formalism.FourierDecayAlt.P.PBM.levMt p ρ rfl)) (hNj : Bj.μN = D.muN k ρ)
    (hN0 : B0.μN = D.muN k (p + ρ))
    (g : B.Mat k ρ) (hg : g ∈ JF.Om k ρ Bj.z Bj.z') (H : B.Mat k (p + ρ) → (Wq →L[ℂ] Wp))
    (hHc : ContinuousOn H {x | x ∈ B.GV k (p + ρ) ∧ U.DjU k p ρ x ≠ 0}) (R : ℝ)
    (hR : ∀ x ∈ B.GV k (p + ρ), H x ≠ 0 → B.gN x ≤ R) :
    Integrable (fun x => ellL Bj σ x (PBG.Kr B0 H (sxL Bj σ x * U.mMap k p ρ (U.hMat σ d) g))) (muL Bj σ) ∧
    B.JF Bj (U.PhiFun (s := 0) k ρ σ d (liftVec k p ρ Bj.z) (liftVec k p ρ Bj.z') H (fun a => a.elim0)) g =
      ∫ x, ellL Bj σ x (PBG.Kr B0 H (sxL Bj σ x * U.mMap k p ρ (U.hMat σ d) g)) ∂(muL Bj σ) :=
  core_main gamma_xi_split psi_right_equivariant psi_right_action_comm psi_measure_preserving right_measure_preserving hp σ d hd Bj B0 hz' hπ' hW'
    hW0' hNj hN0 g hg H hHc R hR (fl_aesm Bj σ d hd H hHc g hg.1)
    (aestronglyMeasurable_germ_integrand gamma_xi_split Bj B0 hz' hπ' σ d hd H hHc g hg.1)
    (fun x hx => Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.krI_aesm B0 H hHc _ (goodL_pt Bj σ d hd g hg.1 x hx).1
      (goodL_pt Bj σ d hd g hg.1 x hx).2)
    (fun γ hγ => slice_int_cont σ d hd H hHc _ _ γ hγ)
end pt
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
end
end
section
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
theorem left_fubini_reduced_form : CoreLF := by
  intro k p m n e hp σ d hd Wp Wq _ _ _ _ _ _ Bj B0 hz hz' hπ' hW' hW0' hNj hN0
  subst e
  rw [Formalism.FourierDecayAlt.P.Dx2.Tower.castV_rfl] at hz hz'
  refine ⟨XL k p m σ, inferInstance, muL Bj σ, ellL Bj σ, sxL Bj σ, fun x => hz ▸ sxL_mem Bj σ x, ?_⟩
  intro g hg H hHc hRb
  obtain ⟨R, hR⟩ := hRb
  have hπ'' : ∀ y : B.Mat k m, Bj.π' y = B0.π' (U.embG k p m y) := fun y => by
    rw [hπ' y, Formalism.FourierDecayAlt.P.Dx2.MN.castM_rfl, Formalism.FourierDecayAlt.P.Dx2.Tower.lev_eq_embG]
  have hset : {x | x ∈ B.GV k (p + m) ∧ Dmin k (p + m) B0.z B0.z' x ⟨p, by omega⟩ ≠ 0} =
      {x | x ∈ B.GV k (p + m) ∧ U.DjU k p m x ≠ 0} := by
    ext x
    simp only [Set.mem_setOf_eq]
    rw [Formalism.FourierDecayAlt.P.hat_z_minimum_degree k p m B0.z B0.z' x]
  have hHc' : ContinuousOn H {x | x ∈ B.GV k (p + m) ∧ U.DjU k p m x ≠ 0} := hset ▸ hHc
  have h := core_lf hp σ d hd Bj B0 hz'.symm hπ'' hW' hW0' hNj hN0 g hg H hHc' R hR
  have hF : D.castF (rfl : p + m = p + m) H = H := funext fun y => by
    simp only [D.castF, Formalism.FourierDecayAlt.P.Dx2.MN.castM_rfl]
  have hV : ∀ v : Fin (2 * (p + m) + k + 1) → ℂ, D.castV (rfl : p + m = p + m).symm v = v :=
    fun v => Formalism.FourierDecayAlt.P.Dx2.Tower.castV_rfl v
  simp only [Formalism.FourierDecayAlt.P.Dx2.MN.castM_rfl, hF, hV, ← hz, ← hz']
  exact h
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
end
end
section
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem left_fubini_normalized_tower : LeftFubiniLemmas.LeftFubini := LeftFubiniReduction.leftFubini_of_core LeftFubiniLemmas.left_fubini_reduced_form
end Formalism.FourierDecayAlt.P
end
end
section
namespace GlobalTheory.LiftBoundCpt
noncomputable section
open Matrix Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG Formalism.REAL Formalism.QuantumDeterminants
open scoped ComplexConjugate
theorem degLift_of_liftDeg (hXi : B.XiExists) (hL : LiftDegAll) : KB.DegLift := by
  intro Wp Wq _ _ _ _ _ _ P p F j s hj w h h' t t' ha ha' K grid hF hgrid
  have hsz : D.ptSize (h ++ [(s, t)]) = D.ptSize h + s := Formalism.FourierDecayAlt.P.Dx2.SL.ptSize_append h s t
  have hs1 : 1 ≤ s := (ha.1 (s, t) (by simp)).1
  have hsj : s ≤ j := by rw [← ha.2, hsz]; omega
  have hN : ∀ (q : C.LPt) (hq : D.IsLocPt q j) (w' : List C.Letter), ∃ ε, ∀ a'',
      JC.NiceCoef (p.T.bs j) ε (KB.slv p.T F j hj w' q hq.2 a'') := fun q hq w' =>
    nice_vec_of_cpt (p.T.bs j) (fun a'' => Formalism.FourierDecayAlt.P.slice_compact_support_coefficient Wp Wq P p F j hj w' q hq hF a'')
  set W : ℕ → (Fin K → ℝ) → ℂ := fun m y => Wl p F j s hj w h h' t t' ha.2 ha'.2 (Lst K m y) with hW
  have hPS : F7.PolyStep K (2 * (j - s) + s) (fun _ => (-1 : ℂ) ^ (s - 1) * (t⁻¹ - t'⁻¹)) W := by
    intro a y
    obtain ⟨c, hc, hcs⟩ := lift_pairing_poly p F j s hj w h h' t t' ha.2 ha'.2 hXi hs1 hsj
      (slicePolyAll Wp Wq P p F hF j hj _ ha) (slicePolyAll Wp Wq P p F hF j hj _ ha')
      (hL Wp Wq P p F hF j s hj h t ha) (hL Wp Wq P p F hF j s hj h' t' ha') (hN _ ha) (hN _ ha') (Lst K a y)
    refine ⟨c, ?_, fun u => ?_⟩
    · rw [hc, smul_eq_mul]
    · simp only [hW]
      rw [lst_succ, hcs u]
      simp only [smul_eq_mul]
  have hinj : ∀ a, Function.Injective (fun i => grid (Fin.rev a) i) := fun a => hgrid _
  have hE := Formalism.FourierDecayAlt.P.extract_K_bound ℂ K (2 * (j - s) + s) (fun _ => (-1 : ℂ) ^ (s - 1) * (t⁻¹ - t'⁻¹)) W
    (fun a => grid (Fin.rev a)) hPS hinj (fun _ => 0)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hE
  have hW0 : W 0 (fun _ => 0) = p.RR F j w (h ++ [(s, t)]) (h' ++ [(s, t')]) := by
    simp only [hW, KB.Pl.RR, D.RRplace, dif_pos (And.intro ha ha'), dif_pos hj]
    rfl
  rw [hW0] at hE
  rw [hE]
  refine Fintype.sum_equiv ((Fin.revPerm).arrowCongr (Equiv.refl _)) _ _ (fun n => ?_)
  simp only [hW, smul_eq_mul]
  rw [lst_full]
  have e1 : (fun b : Fin K => grid (Fin.rev (Fin.rev b)) (n (Fin.rev b))) =
      fun b => grid b ((Fin.revPerm.arrowCongr (Equiv.refl (Fin (2 * (j - s) + s + 1)))) n b) := by
    funext b
    simp [Equiv.arrowCongr_apply, Fin.revPerm]
  have e2 : (∏ a : Fin K, F7.lagCo (grid (Fin.rev a)) (n a)) =
      ∏ a : Fin K, F7.lagCo (grid a) ((Fin.revPerm.arrowCongr (Equiv.refl (Fin (2 * (j - s) + s + 1)))) n a) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ (fun a => ?_)
    simp [Equiv.arrowCongr_apply, Fin.revPerm]
  rw [e1, e2]
  rfl
end
end GlobalTheory.LiftBoundCpt
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LiftBoundCpt
noncomputable section
open Matrix Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG Formalism.REAL Formalism.QuantumDeterminants
open scoped ComplexConjugate
theorem solution (hXi : B.XiExists) : KB.DegLift := by
  exact degLift_of_liftDeg hXi (liftDegAll_of left_fubini_normalized_tower LeftFubiniLemmas.normal_form_left_hypothesis right_average_smooth_comm)
