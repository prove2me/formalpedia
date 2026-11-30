-- Prove2me | solution 1 for GlobalTheory.FockGauss.norm_quadMul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:40:42.947046+00:00
-- url     : https://prove2.me/submissions/45681b19-350b-4a24-bebd-a05cddf5009c

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_14.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVector
import Theorems.hex_15.hex_7d.Thm_GlobalTheory_FockGauss_re_sum_inner_le
import Theorems.hex_8d.hex_16.Thm_GlobalTheory_FockGauss_DegLt_eq_zero
import Theorems.hex_36.hex_43.Thm_GlobalTheory_FockGauss_DegLt_smul
import Theorems.hex_b7.hex_3c.Thm_GlobalTheory_FockGauss_DegLt_sum
import Theorems.hex_8a.hex_b3.Thm_GlobalTheory_FockGauss_sum_sq_pderiv_le
import Theorems.hex_07.hex_f8.Thm_GlobalTheory_FockGauss_inner_quadMul
import Theorems.hex_15.hex_47.Thm_GlobalTheory_FockGauss_inner_quadMul_self
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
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
attribute [local simp] GlobalTheory.FockSeq.diag_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix MvPolynomial Filter Topology
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FockGauss
variable {P Q : ℕ} (F : Fock (Ix P Q)) (A : Matrix (Fin P) (Fin Q) ℂ)
namespace GlobalTheory.FockGauss
theorem _root_.solution {r : ℝ} (hr : 0 ≤ r)
    (h1 : ((r : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ) - Aᴴ * A).PosSemidef)
    (h2 : ((r : ℂ) • (1 : Matrix (Fin P) (Fin P) ℂ) - A * Aᴴ).PosSemidef) (n : ℕ) :
    ∀ f, DegLt (2 * n) f →
      ‖F.ι (quadMul A f)‖ ≤ √(n * (∑ i, ∑ j, Complex.normSq (A i j)) + r * (n * (n + 1))) * ‖F.ι f‖ := by
  set T : ℝ := ∑ i, ∑ j, Complex.normSq (A i j) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  induction n with
  | zero => intro f hf; simp [hf.eq_zero, quadMul]
  | succ n ih =>
    intro f hf
    have hD : DegLt (2 * n) (quadDer A f) :=
      DegLt.sum fun i => DegLt.sum fun j => ((DegLt.pderiv (k := 2 * n + 1) hf _).pderiv _).smul _
    have hc : 0 ≤ n * T + r * (n * (n + 1)) := by positivity
    have e1 : ‖F.ι (quadDer A f)‖ ≤ √(n * T + r * (n * (n + 1))) * ‖F.ι f‖ := by
      suffices h : ‖F.ι (quadDer A f)‖ * ‖F.ι (quadDer A f)‖ ≤
          √(n * T + r * (n * (n + 1))) * ‖F.ι f‖ * ‖F.ι (quadDer A f)‖ by
        rcases (norm_nonneg (F.ι (quadDer A f))).eq_or_lt with h0 | h0
        · rw [← h0]; positivity
        · exact le_of_mul_le_mul_right h h0
      rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), ← inner_quadMul]
      refine (re_inner_le_norm _ _).trans ?_
      calc _ ≤ √(n * T + r * (n * (n + 1))) * ‖F.ι (quadDer A f)‖ * ‖F.ι f‖ :=
            mul_le_mul_of_nonneg_right (ih _ hD) (norm_nonneg _)
        _ = _ := by ring
    have e2 : ‖F.ι (quadDer A f)‖ ^ 2 ≤ (n * T + r * (n * (n + 1))) * ‖F.ι f‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) e1 2
      rwa [mul_pow, Real.sq_sqrt hc] at this
    have e3 := re_sum_inner_le h2 fun k => F.ι (pderiv (Sum.inl k) f)
    have e4 := re_sum_inner_le (M := (Aᴴ * A)ᵀ) (r := r) (by simpa using h1.transpose)
      fun k => F.ι (pderiv (Sum.inr k) f)
    have e5 := mul_le_mul_of_nonneg_left (sum_sq_pderiv_le F hf) hr
    rw [Fintype.sum_sum_type] at e5
    have e6 := congrArg Complex.re (inner_quadMul_self F A f)
    have e7 : ∀ v : F.H, (inner ℂ v v).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, e7, e7, e7, ← hT] at e6
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by positivity), e6]
    push_cast at e5 ⊢
    nlinarith
end GlobalTheory.FockGauss
