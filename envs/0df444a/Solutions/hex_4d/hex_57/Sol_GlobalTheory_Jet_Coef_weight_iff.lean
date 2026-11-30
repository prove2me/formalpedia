-- Prove2me | solution 1 for GlobalTheory.Jet.Coef.weight_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:28:18.907187+00:00
-- url     : https://prove2.me/submissions/8eab2271-e6e3-465c-b722-c7a1fe0107e4

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Theorems.hex_04.hex_41.Thm_GlobalTheory_Jet_Coef_rep_one
import Theorems.hex_50.hex_52.Thm_GlobalTheory_Jet_Coef_der_flow
import Theorems.hex_62.hex_40.Thm_GlobalTheory_Jet_Coef_exp_zero_smul
import Theorems.hex_d4.hex_b4.Thm_GlobalTheory_Jet_Coef_inK_smul
import Theorems.hex_50.hex_66.Thm_GlobalTheory_Jet_Coef_diag_inK
import Theorems.hex_ac.hex_29.Thm_GlobalTheory_Jet_Coef_exp_diag
import Theorems.hex_cf.hex_b2.Thm_GlobalTheory_Jet_Coef_act_diag
import Theorems.hex_e9.hex_c6.Thm_GlobalTheory_Jet_Coef_der_exp_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_70.Thm_Formalism_REAL_kFacts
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Coef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.Jet.Coef
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E) (μ : Fin n → ℝ) (v : V) :
    IsWeight E μ v ↔ IsWtOn (Kset ε) σ μ (v : H) := by
  constructor
  · intro hw θ _
    have hw' : ∀ a, E a a v = ((μ a : ℝ) : ℂ) • v := hw
    have hDk0 : Formalism.REAL.inG ε (Matrix.diagonal fun a => (θ a : ℂ) * Complex.I) ∧
        (Matrix.diagonal fun a => (θ a : ℂ) * Complex.I) * Formalism.REAL.Jm ε =
          Formalism.REAL.Jm ε * (Matrix.diagonal fun a => (θ a : ℂ) * Complex.I) := diag_inK ε θ
    have hDg := hDk0.1
    have hact : act E (Matrix.diagonal fun a => (θ a : ℂ) * Complex.I) v =
        (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) • v := by
      rw [act_diag]
      simp only [hw', smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hu : ∀ s : ℝ, HasDerivAt (fun t : ℝ =>
        σ (NormedSpace.exp ((t : ℂ) • Matrix.diagonal fun a => (θ a : ℂ) * Complex.I)) (v : H))
        ((((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) •
          σ (NormedSpace.exp ((s : ℂ) • Matrix.diagonal fun a => (θ a : ℂ) * Complex.I)) (v : H)) s := by
      intro s
      have h0 := der_flow hσ hD hDg v s
      rw [hact, Submodule.coe_smul, map_smul] at h0
      exact h0
    have hφ : ∀ s : ℝ, HasDerivAt (fun t : ℝ =>
        Complex.exp ((t : ℂ) * (-(((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I))) •
          σ (NormedSpace.exp ((t : ℂ) • Matrix.diagonal fun a => (θ a : ℂ) * Complex.I)) (v : H)) 0 s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (-(((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I))))
          (Complex.exp ((s : ℂ) * (-(((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I))) *
            (-(((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I))) s :=
        ((hasDerivAt_id (s : ℂ)).mul_const _).cexp.comp_ofReal.congr_deriv (by simp)
      refine (h1.smul (hu s)).congr_deriv ?_
      rw [smul_smul, ← add_smul, mul_neg (Complex.exp _), add_neg_cancel, zero_smul]
    have hconst := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt) (fun s => (hφ s).deriv) 1 0
    simp only [Complex.ofReal_one, one_mul, one_smul, Complex.ofReal_zero, zero_mul, zero_smul,
      Complex.exp_zero, NormedSpace.exp_zero] at hconst
    rw [rep_one hσ] at hconst
    have hexp : NormedSpace.exp (Matrix.diagonal fun a => (θ a : ℂ) * Complex.I) =
        Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I) := by
      have h2 := exp_diag θ 1
      simpa using h2
    rw [← hexp]
    calc σ (NormedSpace.exp (Matrix.diagonal fun a => (θ a : ℂ) * Complex.I)) (v : H)
        = Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) •
          (Complex.exp (-(((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I)) •
            σ (NormedSpace.exp (Matrix.diagonal fun a => (θ a : ℂ) * Complex.I)) (v : H)) := by
          rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
      _ = _ := by rw [hconst]
  · intro hw a
    obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e = Pi.single a (1 : ℝ) := ⟨_, rfl⟩
    have hDk := diag_inK ε e
    have hDk0 : Formalism.REAL.inG ε (Matrix.diagonal fun b => (e b : ℂ) * Complex.I) ∧
        (Matrix.diagonal fun b => (e b : ℂ) * Complex.I) * Formalism.REAL.Jm ε =
          Formalism.REAL.Jm ε * (Matrix.diagonal fun b => (e b : ℂ) * Complex.I) := hDk
    have hDg := hDk0.1
    have key : ∀ t : ℝ, σ (NormedSpace.exp ((t : ℂ) •
          Matrix.diagonal fun b => (e b : ℂ) * Complex.I)) (v : H) =
        Complex.exp ((t : ℂ) * ((μ a : ℂ) * Complex.I)) • (v : H) := by
      intro t
      have hmem := (Formalism.REAL.kFacts n ε).2.2.2.1 _ (inK_smul hDk t)
      rw [exp_diag] at hmem ⊢
      refine (hw (fun b => t * e b) hmem).trans ?_
      congr 1
      congr 1
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [he, Pi.single_apply, hb]) (by simp)]
      simp only [he, Pi.single_eq_same, mul_one]
      push_cast
      ring
    have hL := der_flow hσ hD hDg v 0
    have hR := der_exp_smul ((μ a : ℂ) * Complex.I) (v : H) 0
    have hfun : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) •
          Matrix.diagonal fun b => (e b : ℂ) * Complex.I)) (v : H)) =
        fun s : ℝ => Complex.exp ((s : ℂ) * ((μ a : ℂ) * Complex.I)) • (v : H) := funext key
    rw [hfun] at hL
    have hu := hL.unique hR
    rw [exp_zero_smul, rep_one hσ, act_diag] at hu
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hu
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [he, Pi.single_apply, hb]) (by simp)] at hu
    simp only [he, Pi.single_eq_same, Complex.ofReal_one, one_mul] at hu
    apply smul_right_injective V Complex.I_ne_zero
    apply Subtype.ext
    simp only [Submodule.coe_smul] at hu ⊢
    rw [hu, smul_smul, mul_comm]
end GlobalTheory.Jet.Coef
