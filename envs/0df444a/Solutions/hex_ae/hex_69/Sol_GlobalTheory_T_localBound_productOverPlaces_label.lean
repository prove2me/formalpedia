-- Prove2me | solution 1 for GlobalTheory.T.localBound_productOverPlaces_label
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:59:24.252918+00:00
-- url     : https://prove2.me/submissions/3c8878de-9433-4438-bc34-c216da3a7303

import Mathlib
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalBoundProductOverPlacesLabel
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_41.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalBoundProductOverPlacesLabelStatement
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_cc.hex_72.Thm_Formalism_L2_SG_KappaOffDiagonal_exists_nfFull_of_relevant_of_G_eq_zero
import Theorems.hex_bc.hex_22.Thm_Formalism_L2_SG_KappaOffDiagonal_index_eq_normalForm
import Theorems.hex_a5.hex_d7.Thm_Formalism_L2_SG_KappaOffDiagonal_relevantSet_zeroG_not_identity
import Theorems.hex_72.hex_af.Thm_Formalism_L2_SG_Pf_LTL_Q_fvec
import Theorems.hex_46.hex_49.Thm_Formalism_L2_SG_Pf_LTL_hJ_smul_real
import Theorems.hex_34.hex_e7.Thm_Formalism_L2_SG_Pf_LTL_star_dot_conjT
import Theorems.hex_90.hex_c2.Thm_Formalism_L2_SG_Pf_frameAct_split
import Theorems.hex_0a.hex_28.Thm_Formalism_L2_SG_Pf_mem_gSmul
import Theorems.hex_db.hex_90.Thm_Formalism_L2_SG_Pf_mem_of_forall_prime
import Theorems.hex_5d.hex_c8.Thm_Formalism_L2_SG_Pf_smul_O
import Theorems.hex_6f.hex_35.Thm_Formalism_L2_SG_PoincareInHH_Cut_hform_crd
import Theorems.hex_57.hex_3c.Thm_Formalism_MainNotions_BridgeLemma_szf_card_Tau
import Theorems.hex_d5.hex_e0.Thm_Formalism_MainNotions_KappaEndpoints_PFHost_of_data
import Theorems.hex_58.hex_84.Thm_Formalism_MainNotions_KappaEndpoints_nf_Dl
import Theorems.hex_9f.hex_63.Thm_Formalism_MainNotions_KappaEndpoints_nf_gen
import Theorems.hex_67.hex_0b.Thm_Formalism_MainNotions_KappaEndpoints_one_le_minor_sigma
import Theorems.hex_c1.hex_64.Thm_Formalism_MainNotions_KappaEndpoints_pf_rd_pos
import Theorems.hex_8f.hex_f2.Thm_Formalism_MainNotions_KappaEndpoints_two_le_scale_b
import Theorems.hex_b9.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_gS_pos
import Theorems.hex_9e.hex_71.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_mem_orth
import Theorems.hex_7f.hex_5d.Thm_GlobalTheory_Amp_const_loss_le
import Theorems.hex_5a.hex_1b.Thm_GlobalTheory_Amp_prod_fold_inv_le
import Theorems.hex_68.hex_f1.Thm_GlobalTheory_Amp_size_loss_le
import Theorems.hex_f8.hex_98.Thm_GlobalTheory_DegAsm_AdaptInv_isAdm_iff
import Theorems.hex_4e.hex_d7.Thm_GlobalTheory_DegAsm_AdaptInv_isFramed_iff
import Theorems.hex_38.hex_32.Thm_GlobalTheory_DegAsm_adapt_invariants
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_DegCnt_FlagDisc_main
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_HermLat_isUnimod_iff
import Theorems.hex_43.hex_f0.Thm_GlobalTheory_TermRow_Xa_r
import Theorems.hex_95.hex_87.Thm_GlobalTheory_TermRow_fe_swap
import Theorems.hex_67.hex_cc.Thm_GlobalTheory_TermRow_fl_mapLF
import Theorems.hex_5b.hex_dd.Thm_GlobalTheory_TermRow_frF_Xa
import Theorems.hex_14.hex_dd.Thm_GlobalTheory_TermRow_mem_of_split
import Theorems.hex_cc.hex_53.Thm_GlobalTheory_TermRow_val_of_split
import Theorems.hex_05.hex_31.Thm_GlobalTheory_TypeAsm_CompatibleChartOperations_frameExp_int
import Theorems.hex_de.hex_d0.Thm_GlobalTheory_TypeAsm_CompatibleChartOperations_nloc_norm
import Theorems.hex_22.hex_02.Thm_GlobalTheory_TypeAsm_CompatibleChartOperations_norm_of_star
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_TypeAsm_GramPf_det_scaled
import Theorems.hex_44.hex_dc.Thm_GlobalTheory_TypeAsm_GramPf_frameExp_cast
import Theorems.hex_d5.hex_37.Thm_GlobalTheory_TypeAsm_GramPf_frq_fvec
import Theorems.hex_5f.hex_73.Thm_GlobalTheory_TypeAsm_GramPf_gamT_act
import Theorems.hex_32.hex_76.Thm_GlobalTheory_TypeAsm_GramPf_gamT_mem
import Theorems.hex_02.hex_c0.Thm_GlobalTheory_TypeAsm_GramPf_phiV_add
import Theorems.hex_04.hex_66.Thm_GlobalTheory_TypeAsm_GramPf_phiV_herm
import Theorems.hex_4e.hex_3c.Thm_GlobalTheory_TypeAsm_GramPf_phiV_smul
import Theorems.hex_50.hex_1b.Thm_GlobalTheory_TypeAsm_GramPf_phiV_span
import Theorems.hex_23.hex_b7.Thm_GlobalTheory_TypeAsm_GramPf_pl_vOf
import Theorems.hex_29.hex_ee.Thm_GlobalTheory_TypeAsm_HostArith_dI_star
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_TypeAsm_HostArith_fDeg_eq
import Theorems.hex_42.hex_68.Thm_GlobalTheory_TypeAsm_HostArith_finrank_O
import Theorems.hex_bf.hex_df.Thm_GlobalTheory_TypeAsm_HostArith_finrank_eq
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_TypeAsm_HostArith_rank_VS
import Theorems.hex_32.hex_aa.Thm_GlobalTheory_TypeAsm_HostArith_two_le_gS
import Theorems.hex_0c.hex_bb.Thm_GlobalTheory_TypeAsm_HostArith_vInv_eq
import Theorems.hex_af.hex_de.Thm_GlobalTheory_TypeAsm_NFEx_nfExC
import Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf
import Theorems.hex_ef.hex_81.Thm_P2M_GlobalTheory_TypeAsm_GramPf_rdE_pos__97c8621e15c0
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Prod
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Prod
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Prod
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Prod
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix
open scoped TensorProduct
open Formalism.MainNotions.S
end Formalism.MainNotions.LeviCoordinates
end
end
section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Prod
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Prod
end Formalism.L2.SG.Pf.Level
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem zhat_gamT (C : Choice X 1) {Y : Full X} {u : D.what₂.Word} (t : GlobalTheory.TypeAsm.GT Y u) (τ : D.what₂.Tau)
    (a b : Fin (D.R.rS + 1)) :
    Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (GlobalTheory.TypeAsm.gamT C t τ) a b =
      ((rhoF D a * rhoF D b : ℝ) : ℂ) * embS D τ (Formalism.MainNotions.S.Zhat (lf D (X.Fu u)).fl (frq X t.rep).fl a b) := by
  obtain ⟨_, hQQi, hH, _⟩ := C.isT τ
  obtain ⟨M, _, hM1, _, hM3⟩ := t.rep.2.1
  have hM1' : uMat (t.pt.1 (vOf X τ)) = (X.B.I.P (vOf X τ))⁻¹ *
      (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ (vOf X τ)) * X.B.I.P (vOf X τ) := hM1 _
  have hM3' : ∀ y, X.crd (t.lin y) = (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ X.crd y := hM3
  have hA : Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (GlobalTheory.TypeAsm.gamT C t τ) a b =
      hJ (X.B.I.ε (vOf X τ)) (C.Q τ *ᵥ Formalism.QuantumDeterminants.fvec D.R.k D.R.rS (zB X (C.Qi τ) u τ) a)
        (uMat (t.pt.1 (vOf X τ)) *ᵥ (C.Q τ *ᵥ Formalism.QuantumDeterminants.fvec D.R.k D.R.rS (zB X (C.Qi τ) u τ) b)) := by
    unfold Formalism.QuantumDeterminants.Zhat Formalism.QuantumDeterminants.herm GlobalTheory.TypeAsm.gamT Formalism.L2.SG.RealObj.trG hJ
    rw [← hH, ← Formalism.L2.SG.Pf.LTL.star_dot_conjT]
    congr 1
    simp only [Matrix.mulVec_mulVec]
    congr 1
    rw [show (C.Q τ)ᴴ * Formalism.REAL.Jm (X.B.I.ε (vOf X τ)) * C.Q τ *
        (C.Qi τ * uMat (t.pt.1 (vOf X τ)) * C.Q τ) =
      (C.Q τ)ᴴ * Formalism.REAL.Jm (X.B.I.ε (vOf X τ)) * (C.Q τ * C.Qi τ) * uMat (t.pt.1 (vOf X τ)) * C.Q τ by
        simp only [Matrix.mul_assoc], hQQi]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hC : ∀ y, uMat (t.pt.1 (vOf X τ)) *ᵥ rv X.B.I (vOf X τ) y =
      rv X.B.I (vOf X τ) ((M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ y) := by
    intro y
    rw [hM1']
    exact Formalism.L2.SG.Pf.rv_mulVec X (vOf X τ) _ y
  rw [hA, Formalism.L2.SG.Pf.LTL.Q_fvec C u τ a, Formalism.L2.SG.Pf.LTL.Q_fvec C u τ b, Matrix.mulVec_smul, hC, ← hM3',
    Formalism.L2.SG.Pf.LTL.hJ_smul_real, Formalism.L2.SG.Pf.hJ_rv, X.φ_eq, pl_vOf, Formalism.L2.SG.PoincareInHH.Cut.hform_crd]
  unfold Formalism.MainNotions.S.Zhat brS
  rw [frq_fvec]
end GlobalTheory.TypeAsm.GramPf
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem dmin_gamT (C : Choice X 1) {Y : Full X} {u : D.what₂.Word} (t : GlobalTheory.TypeAsm.GT Y u) (τ : D.what₂.Tau)
    (l : Fin (D.R.rS + 1)) :
    Formalism.QuantumDeterminants.Dmin D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (GlobalTheory.TypeAsm.gamT C t τ) l.castSucc =
      (∏ i : Fin l.val, ((rhoF D (Fin.castLE (by omega) i) : ℝ) : ℂ)) ^ 2 *
        embS D τ (Formalism.MainNotions.S.Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l.val) := by
  have hZ : Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (GlobalTheory.TypeAsm.gamT C t τ) =
      Matrix.of fun a b => ((rhoF D a : ℝ) : ℂ) * ((rhoF D b : ℝ) : ℂ) *
        embS D τ (Formalism.MainNotions.S.Zhat (lf D (X.Fu u)).fl (frq X t.rep).fl a b) := by
    ext a b
    rw [zhat_gamT, Matrix.of_apply]
    push_cast
    ring
  unfold Formalism.QuantumDeterminants.Dmin Formalism.MainNotions.S.Dl leadMinorE
  rw [dif_pos (by omega), hZ, ← det_scaled]
  rfl
end GlobalTheory.TypeAsm.GramPf
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem prod_rho (l : ℕ) (hl : l ≤ D.R.rS + 1) :
    ∏ i : Fin l, rhoF D (Fin.castLE hl i) = D.host.rdE ^ (-(frameExp D.R.rS l : ℝ)) := by
  rw [frameExp_cast _ _ hl, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (rdE_pos' D)]
  rfl
end GlobalTheory.TypeAsm.GramPf
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
theorem norm_dmin (l : ℕ) (hl : l ≤ D.R.rS + 1) (x : ℂ) :
    ‖(∏ i : Fin l, ((rhoF D (Fin.castLE hl i) : ℝ) : ℂ)) ^ 2 * x‖ =
      ‖x‖ * D.host.rdE ^ (-(2 * (frameExp D.R.rS l : ℝ))) := by
  rw [← Complex.ofReal_prod, prod_rho l hl, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (rdE_pos' D) _), ← Real.rpow_natCast,
    ← Real.rpow_mul (rdE_pos' D).le, mul_comm ‖x‖]
  congr 2
  push_cast
  ring
end GlobalTheory.TypeAsm.GramPf
end
end
section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem gramC_holds : GramC := by
  intro D X Y u C τ
  refine ⟨⟨GramPf.phiV_add C τ, GramPf.phiV_smul C τ, GramPf.phiV_herm C τ, GramPf.phiV_span C τ⟩,
    fun t => ⟨GramPf.gamT_mem C t τ, GramPf.gamT_act C t τ, fun l => ?_⟩⟩
  rw [GramPf.dmin_gamT, GramPf.norm_dmin]
  rfl
end GlobalTheory.TypeAsm
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.realPointGramMinorsAgree_proof : GlobalTheory.TypeAsm.GramC := by
  first | exact @GlobalTheory.TypeAsm.gramC_holds | exact GlobalTheory.TypeAsm.gramC_holds | (intros; apply GlobalTheory.TypeAsm.gramC_holds <;> assumption)
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
private theorem absNorm_dI_eq_abs_discr_of_discr_eq_sq (hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2) :
    (Ideal.absNorm (dI D) : ℝ) = |(NumberField.discr D.host.E : ℝ)| := by
  have := D.host.toHostAx.isCMField_hostE
  unfold dI
  rw [Ideal.absNorm_algebraMap, GlobalTheory.TypeAsm.HostArith.finrank_O,
    NumberField.absNorm_differentIdeal D.host.F (𝓞 D.host.F), hd]
  push_cast
  rw [abs_pow, Nat.cast_natAbs, Int.cast_abs]
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem absNorm_dI (hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2) :
    (Ideal.absNorm (dI D) : ℝ) = (2 * D.host.v) ^ (2 * D.R.f) := by
  rw [absNorm_dI_eq_abs_discr_of_discr_eq_sq D hd]
  have h2 := GlobalTheory.TypeAsm.HostArith.finrank_eq D
  have hf : (0 : ℝ) < ((2 * D.R.f : ℕ) : ℝ) := by
    rw [← h2]; exact_mod_cast Module.finrank_pos
  have hv : 2 * D.host.v = D.host.rdE := by unfold Formalism.BasicNotions.Host.v; ring
  rw [hv]
  unfold Formalism.BasicNotions.Host.rdE
  rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div,
    inv_mul_cancel₀ hf.ne', Real.rpow_one]
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
namespace Formalism.HC
open Formalism.FrobeniusOrbits
namespace Frame
variable (φ : Frame)
end Frame
end Formalism.HC
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
private theorem one_le_host_v : 1 ≤ D.host.v := by
  have h := D.host.toHostAx.der.rd_sq_ge
  have ho : (1 : ℝ) ≤ D.R.toFrame.ord := by exact_mod_cast D.R.toFrame.ord_pos
  have hrd : D.host.rdE = D.host.toHostRaw.rd := rfl
  have hnn : 0 ≤ D.host.rdE := by unfold Formalism.BasicNotions.Host.rdE; positivity
  rw [← hrd] at h
  unfold Formalism.BasicNotions.Host.v
  nlinarith
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem dI_ne_bot (hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2) : dI D ≠ ⊥ := by
  intro h
  have h1 := absNorm_dI D hd
  rw [h, Ideal.absNorm_bot, Nat.cast_zero] at h1
  have hv := one_le_host_v D
  have : (0 : ℝ) < (2 * D.host.v) ^ (2 * D.R.f) := pow_pos (by linarith) _
  linarith
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem places : GlobalTheory.DegVol.IsPlaces (embS D) := by
  have := D.host.toHostAx.isCMField_hostE
  have : IsGalois ℚ D.host.E := D.host.toHostAx.hostE_isGalois
  have hcc : ∀ g : D.R.GG, (D.R.toFrame.cc * g).1.2 = - g.1.2 := by
    intro g
    simp [Formalism.HC.Frame.cc, Formalism.FrobeniusOrbits.c0]
  have hemb : ∀ (τ : D.what₂.Tau) (x : D.host.E),
      embS D τ x = D.host.φ₀ (D.host.gal.symm (D.eTau τ : D.R.GG) x) := fun _ _ => rfl
  have hconj : ∀ y : D.host.E, D.host.φ₀ (D.host.conj y) = starRingEnd ℂ (D.host.φ₀ y) :=
    fun y => D.host.toHostAx.conjE_apply _ y
  refine ⟨fun τ a => D.sp.cm.cmUnram.2.1 _ a, fun w => ?_⟩

  have key : ∀ τ₁ τ₂ : D.what₂.Tau, NumberField.InfinitePlace.mk (embS D τ₁) =
      NumberField.InfinitePlace.mk (embS D τ₂) → τ₁ = τ₂ := by
    intro τ₁ τ₂ h
    rw [NumberField.InfinitePlace.mk_eq_iff] at h
    have h1 := (D.eTau τ₁).2
    have h2 := (D.eTau τ₂).2
    rw [Formalism.HC.Frame.mem_Psi_iff] at h1 h2
    apply D.eTau.injective
    apply Subtype.ext
    apply D.host.gal.symm.injective
    rcases h with h | h
    · ext x
      apply D.host.φ₀.injective
      have := DFunLike.congr_fun h x
      rwa [hemb, hemb] at this
    · exfalso
      have heq : D.host.conj * D.host.gal.symm (D.eTau τ₁ : D.R.GG) =
          D.host.gal.symm (D.eTau τ₂ : D.R.GG) := by
        ext x
        apply D.host.φ₀.injective
        have := DFunLike.congr_fun h x
        rw [NumberField.ComplexEmbedding.conjugate_coe_eq, hemb, hemb] at this
        rw [AlgEquiv.mul_apply, hconj]
        exact this
      have h3 := congrArg (fun g : D.R.GG => g.1.2) (congrArg D.host.gal heq)
      simp only [map_mul, MulEquiv.apply_symm_apply] at h3
      rw [show D.host.gal D.host.conj = D.R.toFrame.cc from D.host.gal.apply_symm_apply _,
        hcc, h1, h2] at h3
      exact absurd h3 (by decide)

  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    D.host.φ₀ w.embedding (Subsingleton.elim _ _)
  have hwρ : ∀ x, D.host.φ₀ (σ.symm x) = w.embedding x := fun x => by rw [← hσ]; rfl
  have hex : ∃ τ : D.what₂.Tau, NumberField.InfinitePlace.mk (embS D τ) = w := by
    by_cases hgP : D.host.gal σ.symm ∈ D.R.Psi
    · refine ⟨D.eTau.symm ⟨_, hgP⟩, ?_⟩
      have : embS D (D.eTau.symm ⟨_, hgP⟩) = w.embedding := by
        ext x
        rw [hemb, Equiv.apply_symm_apply]
        simp only [MulEquiv.symm_apply_apply]
        exact hwρ x
      rw [this, NumberField.InfinitePlace.mk_embedding]
    · have hg' : D.R.toFrame.cc * D.host.gal σ.symm ∈ D.R.Psi := by
        rw [Formalism.HC.Frame.mem_Psi_iff] at hgP ⊢
        rw [hcc]
        rcases Int.units_eq_one_or (D.host.gal σ.symm).1.2 with h | h
        · exact absurd h hgP
        · rw [h, neg_neg]
      refine ⟨D.eTau.symm ⟨_, hg'⟩, ?_⟩
      have : embS D (D.eTau.symm ⟨_, hg'⟩) = NumberField.ComplexEmbedding.conjugate w.embedding := by
        ext x
        rw [hemb, Equiv.apply_symm_apply, NumberField.ComplexEmbedding.conjugate_coe_eq]
        simp only [map_mul, MulEquiv.symm_apply_apply, AlgEquiv.mul_apply]
        rw [show D.host.gal.symm D.R.toFrame.cc = D.host.conj from rfl, hconj, hwρ]
      rw [this, NumberField.InfinitePlace.mk_conjugate_eq, NumberField.InfinitePlace.mk_embedding]
  obtain ⟨τ, hτ⟩ := hex
  exact ⟨τ, hτ, fun τ' hτ' => key τ' τ (hτ'.trans hτ.symm)⟩
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm.HostArith
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
private theorem card_Tau_eq_f : Fintype.card D.what₂.Tau = D.R.f := by
  have hP := (HostArith.places D).2
  have hb : Function.Bijective (fun τ => NumberField.InfinitePlace.mk (embS D τ)) :=
    ⟨fun a b h => (hP _).unique h rfl, fun w => (hP w).exists⟩
  rw [Fintype.card_of_bijective hb]
  exact HostArith.fDeg_eq D
end GlobalTheory.TypeAsm.HostArith
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem hostC : HostC := by
  intro D large₂ hStd
  obtain ⟨C', Cl, Cg, cb, Cw, cT, CT, C0, hK⟩ := hStd
  obtain ⟨⟨-, hD0, -⟩, -⟩ := hK
  obtain ⟨-, -, -, -, -, -, -, -, hsplit, -⟩ := hD0
  have hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2 := D.host.toHostAx.der.discr_sq
  exact ⟨D.sp.cm.cmUnram, HostArith.places D, HostArith.vInv_eq D, HostArith.one_le_host_v D,
    HostArith.fDeg_eq D, HostArith.card_Tau_eq_f D, HostArith.finrank_eq D, HostArith.dI_ne_bot D hd,
    HostArith.dI_star D, HostArith.absNorm_dI D hd, HostArith.rank_VS D, HostArith.two_le_gS D,
    fun u => ⟨(D.mem u).A.T_prime, (hsplit u).1⟩⟩
end GlobalTheory.TypeAsm
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unitaryHostFieldArithmeticConditions : GlobalTheory.TypeAsm.HostC := by
  first | exact @GlobalTheory.TypeAsm.hostC | exact GlobalTheory.TypeAsm.hostC | (intros; apply GlobalTheory.TypeAsm.hostC <;> assumption)
end
section
noncomputable section
theorem GlobalTheory.TypeAsm.nfExC_holds : GlobalTheory.TypeAsm.NFExC := GlobalTheory.TypeAsm.NFEx.nfExC GlobalTheory.T.unitaryHostFieldArithmeticConditions
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_adaptedNormalForm_relevantTerm : GlobalTheory.TypeAsm.NFExC := by
  first | exact @GlobalTheory.TypeAsm.nfExC_holds | exact GlobalTheory.TypeAsm.nfExC_holds | (intros; apply GlobalTheory.TypeAsm.nfExC_holds <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Gen
end GlobalTheory.TypeAsm
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Gen
end GlobalTheory.TypeAsm
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
namespace GlobalTheory.TermRow
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem admissibleFrame_congruent_mod_unitriangular {T T' : E} (G : Formalism.MainNotions.S.Lat.LFlag S r T) (G' : Formalism.MainNotions.S.Lat.LFlag S r T') (hT : T ≠ 0)
    (hT' : T' ≠ 0) (𝔡 : Ideal (𝓞 E)) (h𝔡 : 𝔡 ≠ ⊥) (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (f' : Fin r → S.V)
    (hfe' : ∀ a b, S.hT (f' a) (G'.fl.e b) = if a = b then 1 else 0)
    (hval' : ∀ c, ∀ y ∈ Λ, S.hT (f' c) y ∈ (aaI 𝔡 c : Submodule (𝓞 E) E))
    (hmem : ∀ a, ∀ x ∈ aaI 𝔡 a, x • G.fl.e a ∈ Λ) (hz : G.fl.z ∈ Λ)
    (hmem' : ∀ a, ∀ x ∈ aaI 𝔡 a, x • G'.fl.e a ∈ Λ) (hz' : G'.fl.z ∈ Λ)
    (hframe' : GlobalTheory.HermLat.IsFrame (GlobalTheory.TypeAsm.frF G'.fl hT') Λ (fun a => (aaI 𝔡 a : Submodule (𝓞 E) E)))
    (hconv' : Formalism.MainNotions.S.Lat.IsFixedConv Λ g G') (hadm : Formalism.MainNotions.S.Lat.IsAdmissible Λ g G G') :
    GlobalTheory.HermLat.IsAdm (GlobalTheory.TypeAsm.frF G.fl hT) (GlobalTheory.TypeAsm.frF G'.fl hT') Λ (g : 𝓞 E) := by
  obtain ⟨ξ, hup, hdiag, hmod⟩ := hadm

  set D := (𝔡 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) with hD
  have hD0 : D ≠ 0 := by rw [hD]; exact (FractionalIdeal.coeIdeal_ne_zero).2 h𝔡
  have hD1 : D ≤ 1 := FractionalIdeal.coeIdeal_le_one
  have hp : ∀ k : Fin r, aaI 𝔡 k = (D ^ (r - k.val))⁻¹ := by
    intro k
    rw [aaI, show -((r : ℤ) - k.val) = -((r - k.val : ℕ) : ℤ) by have := k.2; omega, zpow_neg, zpow_natCast]
  have hmono : ∀ i j : Fin r, i ≤ j → ∀ s ∈ aaI 𝔡 j, s ∈ aaI 𝔡 i := by
    intro i j hij s hs
    rw [hp] at hs ⊢
    exact FractionalIdeal.inv_anti_mono (pow_ne_zero _ hD0) (pow_ne_zero _ hD0)
      (pow_le_pow_right_of_le_one' hD1 (Nat.sub_le_sub_left (Fin.le_iff_val_le_val.1 hij) r)) hs
  have hone : ∀ i : Fin r, ∀ o : 𝓞 E, (o : E) ∈ aaI 𝔡 i := by
    intro i o
    have h1 := FractionalIdeal.inv_anti_mono (pow_ne_zero _ hD0) one_ne_zero (pow_le_one' hD1 (r - i.val))
    rw [inv_one] at h1
    rw [hp]; exact h1 ((FractionalIdeal.mem_one_iff _).2 ⟨o, rfl⟩)
  have hsmulI : ∀ i : Fin r, ∀ s ∈ aaI 𝔡 i, ∀ o : 𝓞 E, s * (o : E) ∈ aaI 𝔡 i := by
    intro i s hs o
    have := (aaI 𝔡 i : Submodule (𝓞 E) E).smul_mem o (FractionalIdeal.mem_coe.2 hs)
    rw [Algebra.smul_def, mul_comm] at this
    exact FractionalIdeal.mem_coe.1 this

  have hcs : ∀ i : Fin r, G.fl.fvec i.castSucc = G.fl.e i := GlobalTheory.TypeAsm.fv_cast G.fl
  have hls : G.fl.fvec (Fin.last r) = G.fl.z := GlobalTheory.TypeAsm.fv_last G.fl
  have h'cs : ∀ i : Fin r, G'.fl.fvec i.castSucc = G'.fl.e i := GlobalTheory.TypeAsm.fv_cast G'.fl
  have h'ls : G'.fl.fvec (Fin.last r) = G'.fl.z := GlobalTheory.TypeAsm.fv_last G'.fl
  have hXamono : ∀ m n : ℕ, m ≤ n → G.fl.Xa m ≤ G.fl.Xa n := fun m n h =>
    Submodule.span_mono (Set.image_mono fun _ hc => lt_of_lt_of_le hc h)
  have hXa'r : ∀ n : ℕ, G'.fl.Xa n ≤ G'.fl.X := fun n => Submodule.span_mono (Set.image_subset_range _ _)
  set ft := Formalism.MainNotions.S.Lat.frameAct (Formalism.MainNotions.S.Lat.frame G) ξ with hft
  have hsplit : ∀ b, ft b = (∑ i : Fin r, ((ξ i.castSucc b : 𝓞 E) : E) • G.fl.e i) +
      ((ξ (Fin.last r) b : 𝓞 E) : E) • G.fl.z := fun b => Formalism.L2.SG.Pf.frameAct_split G ξ b
  have hsplitc : ∀ b0 : Fin r, ft b0.castSucc = ∑ i : Fin r, ((ξ i.castSucc b0.castSucc : 𝓞 E) : E) • G.fl.e i := by
    intro b0
    rw [hsplit, hup _ _ (Fin.castSucc_lt_last b0), show ((0 : 𝓞 E) : E) = 0 from rfl, zero_smul, add_zero]
  have hftE : ∀ b0 : Fin r, ∀ s ∈ aaI 𝔡 b0, s • ft b0.castSucc ∈ Λ := by
    intro b0 s hs
    rw [hsplitc, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_smul]
    rcases le_or_gt i b0 with h | h
    · exact hmem i _ (hsmulI i s (hmono i b0 h s hs) _)
    · rw [hup _ _ (Fin.castSucc_lt_castSucc_iff.2 h), show ((0 : 𝓞 E) : E) = 0 from rfl, mul_zero, zero_smul]
      exact Submodule.zero_mem _
  have hftZ : ∀ o : 𝓞 E, (o : E) • ft (Fin.last r) ∈ Λ := by
    intro o
    rw [hsplit, hdiag, show ((1 : 𝓞 E) : E) = 1 from rfl, one_smul, smul_add, Finset.smul_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
    · rw [smul_smul]
      have h := hone i (o * ξ i.castSucc (Fin.last r))
      push_cast at h
      exact hmem i _ h
    · rw [algebraMap_smul]; exact Λ.smul_mem o hz
  have hftX : ∀ b : Fin (r + 1), ft b - G.fl.fvec b ∈ G.fl.Xa b.val := by
    intro b
    refine Fin.lastCases ?_ (fun b0 => ?_) b
    · rw [hsplit, hls, hdiag, show ((1 : 𝓞 E) : E) = 1 from rfl, one_smul, add_sub_cancel_right]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
      show i.val < (Fin.last r).val
      simp
    · rw [hsplitc, hcs, ← Finset.sum_erase_add _ _ (Finset.mem_univ b0), hdiag,
        show ((1 : 𝓞 E) : E) = 1 from rfl, one_smul, add_sub_cancel_right]
      refine Submodule.sum_mem _ fun i hi => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simpa using h, rfl⟩)
      · rw [hup _ _ (Fin.castSucc_lt_castSucc_iff.2 h), show ((0 : 𝓞 E) : E) = 0 from rfl, zero_smul]
        exact Submodule.zero_mem _
  have hftX1 : ∀ b0 : Fin r, ft b0.castSucc ∈ G.fl.Xa (b0.val + 1) := by
    intro b0
    have h1 := hXamono _ _ (Nat.le_succ b0.val) (hftX b0.castSucc)
    have h2 : G.fl.fvec b0.castSucc ∈ G.fl.Xa (b0.val + 1) := by
      rw [hcs]; exact Submodule.subset_span ⟨b0, by simp, rfl⟩
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at this

  have hf'0 : ∀ (b : Fin r) (n : ℕ), n ≤ b.val → ∀ y ∈ G'.fl.Xa n, S.hT (f' b) y = 0 := by
    intro b n hn y hy
    have hle : G'.fl.Xa n ≤ LinearMap.ker (S.hT (f' b)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      show S.hT (f' b) (G'.fl.e i) = 0
      rw [hfe', if_neg]
      rintro rfl
      have : b.val < n := hi
      omega
    exact hle hy
  have hcoord' : ∀ y ∈ G'.fl.X, y = ∑ b, S.hT (f' b) y • G'.fl.e b := by
    intro y hy
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hy
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp [map_sum, hfe']
  have hloc : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 E), (g : 𝓞 E) ∈ P.asIdeal → ∀ y ∈ Λ, y ∈ G'.fl.X →
      ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∀ b, ∃ o : 𝓞 E, (o : E) = (s : E) * S.hT (f' b) y := by
    intro P hg y hy hyX
    have := P.isPrime
    obtain ⟨c, -, hc1, hl⟩ := hconv'.1 P
    have hyL : y ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Formalism.MainNotions.S.Lat.XLam Λ G') :=
      Formalism.L2.SG.Pf.le_locP' _ _ (show y ∈ Formalism.MainNotions.S.Lat.XLam Λ G' from ⟨hy, hyX⟩)
    rw [hl] at hyL
    obtain ⟨s, hs, hsy⟩ := hyL
    refine ⟨s, hs, fun b => ?_⟩
    have hspan : Submodule.span (𝓞 E) (Set.range fun a => c a • G'.fl.e a) ≤
        (1 : Submodule (𝓞 E) E).comap ((S.hT (f' b)).restrictScalars (𝓞 E)) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      show S.hT (f' b) (c a • G'.fl.e a) ∈ (1 : Submodule (𝓞 E) E)
      rw [hc1 hg a, one_smul, hfe']
      split_ifs
      · exact Submodule.mem_one.2 ⟨1, map_one _⟩
      · exact Submodule.mem_one.2 ⟨0, map_zero _⟩
    obtain ⟨o, ho⟩ := Submodule.mem_one.1 (hspan hsy)
    refine ⟨o, ?_⟩
    have e1 : (o : E) = S.hT (f' b) (s • y) := ho
    rw [e1, Formalism.L2.SG.Pf.smul_O, map_smul, smul_eq_mul]

  have hcoef : ∀ (b : Fin (r + 1)) (t : E), t ∈ GlobalTheory.HermLat.lead (GlobalTheory.TypeAsm.frF G'.fl hT') Λ b →
      t • G'.fl.fvec b ∈ Λ ∧ t • ft b ∈ Λ ∧ ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
        (g : 𝓞 E) ∈ P.asIdeal → ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∃ o : 𝓞 E, (o : E) = (s : E) * t := by
    intro b
    refine Fin.lastCases ?_ (fun a0 => ?_) b
    · intro t hl
      rw [hframe'.2] at hl
      obtain ⟨o, rfl⟩ := Submodule.mem_one.1 hl
      refine ⟨?_, hftZ o, fun P _ => ⟨1, P.asIdeal.primeCompl.one_mem, o, by simp⟩⟩
      rw [h'ls, algebraMap_smul]; exact Λ.smul_mem o hz'
    · intro t hl
      rw [hframe'.1 a0] at hl
      have h : t ∈ aaI 𝔡 a0 := FractionalIdeal.mem_coe.1 hl
      have hm : t • G'.fl.e a0 ∈ Λ := hmem' a0 t h
      refine ⟨by rw [h'cs]; exact hm, hftE a0 t h, fun P hg => ?_⟩
      obtain ⟨s, hs, ho⟩ := hloc P hg _ hm (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a0, rfl⟩))
      obtain ⟨o, ho⟩ := ho a0
      refine ⟨s, hs, o, ?_⟩
      rw [ho, map_smul, hfe', if_pos rfl, smul_eq_mul, mul_one]
  intro a t x' hx' hxa
  change x' - t • G'.fl.fvec a ∈ (GlobalTheory.TypeAsm.frF G'.fl hT').Xa a.val at hxa
  rw [frF_Xa] at hxa
  have hlead : t ∈ GlobalTheory.HermLat.lead (GlobalTheory.TypeAsm.frF G'.fl hT') Λ a := by
    show t • G'.fl.fvec a ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 E) ((GlobalTheory.TypeAsm.frF G'.fl hT').Xa a.val)
    rw [frF_Xa]
    have e : t • G'.fl.fvec a = x' - (x' - t • G'.fl.fvec a) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hx') (Submodule.mem_sup_right hxa)
  obtain ⟨hta, htft, htloc⟩ := hcoef a t hlead
  set w := x' - t • G'.fl.fvec a with hw
  have hwΛ : w ∈ Λ := Λ.sub_mem hx' hta
  have hwX : w ∈ G'.fl.X := hXa'r _ hxa
  have hc0 : ∀ b : Fin r, a.val ≤ b.val → S.hT (f' b) w = 0 := fun b hb => hf'0 b a.val hb w hxa
  have hwexp := hcoord' w hwX
  set x := t • ft a + ∑ b, S.hT (f' b) w • ft b.castSucc with hx
  have hxΛ : x ∈ Λ := Λ.add_mem htft (Submodule.sum_mem _ fun b _ =>
    hftE b _ (FractionalIdeal.mem_coe.1 (hval' b w hwΛ)))
  refine ⟨x, hxΛ, ?_, ?_⟩
  · change x - t • G.fl.fvec a ∈ (GlobalTheory.TypeAsm.frF G.fl hT).Xa a.val
    rw [frF_Xa]
    have e : x - t • G.fl.fvec a = t • (ft a - G.fl.fvec a) + ∑ b, S.hT (f' b) w • ft b.castSucc := by
      rw [hx, smul_sub]; abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.smul_mem _ t (hftX a)) (Submodule.sum_mem _ fun b _ => ?_)
    by_cases hb : a.val ≤ b.val
    · rw [hc0 b hb, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hXamono _ _ (by omega) (hftX1 b))
  · set N : Submodule (𝓞 E) S.V := Ideal.span {(g : 𝓞 E)} • Λ with hN
    have hvΛ : x - x' ∈ Λ := Λ.sub_mem hxΛ hx'
    have hv_eq : x - x' = t • (ft a - G'.fl.fvec a) + ∑ b, S.hT (f' b) w • (ft b.castSucc - G'.fl.e b) := by
      have e1 : x' = t • G'.fl.fvec a + ∑ b, S.hT (f' b) w • G'.fl.e b := by rw [← hwexp, hw]; abel
      conv_lhs => rw [e1]
      simp only [hx, smul_sub, Finset.sum_sub_distrib]
      abel
    have hv : x - x' ∈ N := by
      apply Formalism.L2.SG.Pf.mem_of_forall_prime
      intro P
      by_cases hg : (g : 𝓞 E) ∈ P.asIdeal
      · have := P.isPrime
        obtain ⟨s0, hs0, o0, ho0⟩ := htloc P hg
        obtain ⟨s1, hs1, ho1⟩ := hloc P hg w hwΛ hwX
        choose o1 ho1 using ho1
        have hd : ∀ b, ft b - G'.fl.fvec b ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N := by
          intro b
          have h := Submodule.neg_mem _ (hmod b P hg)
          rwa [neg_sub] at h
        have hexp : (s0 * s1) • (x - x') = s1 • (o0 • (ft a - G'.fl.fvec a)) +
            s0 • ∑ b, o1 b • (ft b.castSucc - G'.fl.e b) := by
          simp only [Formalism.L2.SG.Pf.smul_O, Finset.smul_sum]
          rw [hv_eq, smul_add, Finset.smul_sum, ho0]
          congr 1
          · rw [smul_smul, smul_smul]; congr 1; push_cast; ring
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [ho1 b, smul_smul, smul_smul]; congr 1; push_cast; ring
        have hmemloc : (s0 * s1) • (x - x') ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N := by
          rw [hexp]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hd a)))
            (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_))
          rw [← h'cs]; exact hd b.castSucc
        obtain ⟨s2, hs2, h2⟩ := hmemloc
        exact ⟨s2 * (s0 * s1), P.asIdeal.primeCompl.mul_mem hs2 (P.asIdeal.primeCompl.mul_mem hs0 hs1),
          by rw [mul_smul]; exact h2⟩
      · exact ⟨g, hg, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hvΛ⟩
    obtain ⟨y, hy, hgy⟩ := (Formalism.L2.SG.Pf.mem_gSmul g Λ _).1 hv
    exact ⟨y, hy, by simpa using hgy⟩
end Gen
end GlobalTheory.TermRow
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
namespace GlobalTheory.TermRow
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem frame_gen {T : E} (G : Formalism.MainNotions.S.Lat.LFlag S r T) (hT : T ≠ 0) (𝔡 : Ideal (𝓞 E))
    (Λ : Submodule (𝓞 E) S.V) (f : Fin r → S.V)
    (hfe : ∀ a b, S.hT (f a) (G.fl.e b) = if a = b then 1 else 0)
    (hval : ∀ c, ∀ y ∈ Λ, S.hT (f c) y ∈ (aaI 𝔡 c : Submodule (𝓞 E) E))
    (hmem : ∀ a, ∀ x ∈ aaI 𝔡 a, x • G.fl.e a ∈ Λ) (hz : G.fl.z ∈ Λ)
    (hprim : ∀ c : E, c • G.fl.z ∈ Formalism.MainNotions.S.Lat.Lsub Λ G → ∃ o : 𝓞 E, (o : E) = c) :
    GlobalTheory.HermLat.IsFrame (GlobalTheory.TypeAsm.frF G.fl hT) Λ (fun a => (aaI 𝔡 a : Submodule (𝓞 E) E)) := by
  have hXa0 : ∀ a : Fin r, ∀ x ∈ G.fl.Xa a.val, S.hT (f a) x = 0 := by
    intro a x hx
    have hle : G.fl.Xa a.val ≤ LinearMap.ker (S.hT (f a)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      show S.hT (f a) (G.fl.e i) = 0
      rw [hfe, if_neg]
      rintro rfl; exact lt_irrefl _ (show a.val < a.val from hi)
    exact hle hx
  have hXiso : ∀ x ∈ G.fl.X, ∀ y ∈ G.fl.X, S.hT x y = 0 := by
    intro x hx y hy
    have h1 : ∀ a, ∀ y ∈ G.fl.X, S.hT (G.fl.e a) y = 0 := by
      intro a y hy
      have hle : G.fl.X ≤ LinearMap.ker (S.hT (G.fl.e a)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨b, rfl⟩
        exact G.fl.e_iso a b
      exact hle hy
    have hle : G.fl.X ≤ LinearMap.ker (S.hT.flip y) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      show S.hT (G.fl.e a) y = 0
      exact h1 a y hy
    simpa using hle hx
  refine ⟨fun a => ?_, ?_⟩
  · ext t
    show t • G.fl.fvec a.castSucc ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 E) ((GlobalTheory.TypeAsm.frF G.fl hT).Xa a.castSucc.val) ↔
      t ∈ (aaI 𝔡 a : Submodule (𝓞 E) E)
    rw [GlobalTheory.TypeAsm.fv_cast, frF_Xa]
    constructor
    · intro ht
      obtain ⟨y, hy, x, hx, hxy⟩ := Submodule.mem_sup.1 ht
      have h1 : S.hT (f a) (t • G.fl.e a) = t := by rw [map_smul, hfe, if_pos rfl, smul_eq_mul, mul_one]
      rw [← hxy, map_add, hXa0 a x hx, add_zero] at h1
      rw [← h1]; exact hval a y hy
    · intro ht
      exact Submodule.mem_sup_left (hmem a t ht)
  · ext t
    show t • G.fl.fvec (Fin.last r) ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 E) ((GlobalTheory.TypeAsm.frF G.fl hT).Xa (Fin.last r).val) ↔
      t ∈ (1 : Submodule (𝓞 E) E)
    rw [GlobalTheory.TypeAsm.fv_last, frF_Xa, Submodule.mem_one]
    constructor
    · intro ht
      obtain ⟨y, hy, x, hx, hxy⟩ := Submodule.mem_sup.1 ht
      have hxX : x ∈ G.fl.X := by rw [← Xa_r]; exact hx
      have hzo : ∀ w ∈ G.fl.X, S.hT w (t • G.fl.z) = 0 := by
        intro w hw
        have hle : G.fl.X ≤ LinearMap.ker (S.hT.flip (t • G.fl.z)) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨a, rfl⟩
          show S.hT (G.fl.e a) (t • G.fl.z) = 0
          rw [map_smul, G.fl.z_orth a, smul_zero]
        simpa using hle hw
      have hyo : ∀ w ∈ G.fl.X, S.hT w y = 0 := by
        intro w hw
        have hy' : y = t • G.fl.z - x := by rw [← hxy]; abel
        rw [hy', map_sub, hzo w hw, hXiso w hw x hxX, sub_zero]
      obtain ⟨o, ho⟩ := hprim t (by
        refine Submodule.mem_inf.2 ⟨?_, ?_⟩
        · refine Submodule.mem_sup.2 ⟨y, Submodule.mem_inf.2 ⟨hy, ?_⟩, x, hxX, hxy⟩
          exact Formalism.MainNotions.LatticeGluingRadicals.p_mem_orth.2 hyo
        · exact Formalism.MainNotions.LatticeGluingRadicals.p_mem_orth.2 hzo)
      exact ⟨o, ho⟩
    · rintro ⟨o, rfl⟩
      apply Submodule.mem_sup_left
      rw [algebraMap_smul]
      exact Λ.smul_mem o hz
end Gen
end GlobalTheory.TermRow
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeAsm
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
namespace GlobalTheory.TermRow
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem termC_holds : GlobalTheory.TypeAsm.TermC := by
  intro D large₂ X Y u _hStd t N hAd
  obtain ⟨h𝔡, h1, h2⟩ := hAd
  rw [GlobalTheory.DegCnt.NF.IsTerm, GlobalTheory.DegAsm.AdaptInv.isFramed_iff h1 h2, GlobalTheory.DegAsm.AdaptInv.isAdm_iff h1 h2]
  have hne : GlobalTheory.TypeAsm.dI D ≠ ⊥ := h𝔡 ▸ N.𝔡_ne
  have haa : N.aa = fun a => (aaI (GlobalTheory.TypeAsm.dI D) a : Submodule (𝓞 D.host.E) D.host.E) := by
    funext a; simp only [GlobalTheory.DegCnt.NF.aa, GlobalTheory.DegCnt.ipow, h𝔡]
  rw [haa]
  have hγ : t.rep.1.2 ∈ Formalism.HermitianLatticesTheory.isom (Formalism.MainNotions.S.VS D).hT := t.rep.2.2.1
  have hγΛ : Formalism.HermitianLatticesTheory.gmap t.rep.1.2 t.lam' = t.lam := t.rep.2.2.2.1
  obtain ⟨hLift', hAdm, hOK⟩ := t.rep.2.2.2.2
  have hrow := ((Y.rowsOK u).1 t.lam t.mem).2.1
  obtain ⟨f, L, hff, hef, hL, hz, hsplit⟩ := Y.split u t.lam t.mem
  obtain ⟨f1, L1, hff1, hef1, hL1, hz1, hsplit1⟩ := Y.split u t.lam' t.mem'
  have hfl : (Formalism.L2.SG.KappaOffDiagonal.frq X t.rep).fl = Formalism.L2.SG.TermOp.mapFlag t.rep.1.2 hγ (X.Fu u) :=
    fl_mapLF _ hγ _
  set γ := t.rep.1.2 with hγdef
  set G' := Formalism.L2.SG.KappaOffDiagonal.frq X t.rep with hG'
  set G := Formalism.MainNotions.S.lf D (X.Fu u) with hG
  have he' : ∀ b, G'.fl.e b = γ ((X.Fu u).e b) := fun b => by rw [hfl]; rfl

  have hfe : ∀ a b, (Formalism.MainNotions.S.VS D).hT (f a) (G.fl.e b) = if a = b then 1 else 0 := fe_swap hef
  have hval := val_of_split (X.Fu u) (GlobalTheory.TypeAsm.dI D) t.lam L f hff hfe (fun x hx a => (hL x hx a).2) hsplit
  have hmem := mem_of_split (X.Fu u) (GlobalTheory.TypeAsm.dI D) t.lam L f hsplit
  have hzΛ : G.fl.z ∈ t.lam := hrow.2.2.1.1

  have hfe1 := fe_swap hef1
  have hval1 := val_of_split (X.Fu u) (GlobalTheory.TypeAsm.dI D) t.lam' L1 f1 hff1 hfe1 (fun x hx a => (hL1 x hx a).2) hsplit1
  have hmem1 := mem_of_split (X.Fu u) (GlobalTheory.TypeAsm.dI D) t.lam' L1 f1 hsplit1
  have hfe' : ∀ a b, (Formalism.MainNotions.S.VS D).hT (γ (f1 a)) (G'.fl.e b) = if a = b then 1 else 0 := by
    intro a b; rw [he', hγ]; exact hfe1 a b
  have hval' : ∀ c, ∀ y ∈ t.lam, (Formalism.MainNotions.S.VS D).hT (γ (f1 c)) y ∈
      (aaI (GlobalTheory.TypeAsm.dI D) c : Submodule (𝓞 D.host.E) D.host.E) := by
    intro c y hy
    rw [← hγΛ] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    show (Formalism.MainNotions.S.VS D).hT (γ (f1 c)) (γ y') ∈ _
    rw [hγ]; exact hval1 c y' hy'
  have hmem' : ∀ a, ∀ x ∈ aaI (GlobalTheory.TypeAsm.dI D) a, x • G'.fl.e a ∈ t.lam := by
    intro a x hx
    rw [he', ← map_smul, ← hγΛ]
    exact ⟨_, hmem1 a x hx, rfl⟩
  have hz' : G'.fl.z ∈ t.lam := hLift'.1
  have hT := GlobalTheory.TypeAsm.tu_ne D u
  have hframe := frame_gen G hT (GlobalTheory.TypeAsm.dI D) t.lam f hfe hval hmem hzΛ hrow.2.2.2.2
  have hframe' := frame_gen G' hT (GlobalTheory.TypeAsm.dI D) t.lam (fun a => γ (f1 a)) hfe' hval' hmem' hz' hOK.1.2
  refine ⟨⟨?_, hframe, hframe'⟩, admissibleFrame_congruent_mod_unitriangular G G' hT hT (GlobalTheory.TypeAsm.dI D) hne t.lam _ (fun a => γ (f1 a)) hfe' hval'
    hmem hzΛ hmem' hz' hframe' hOK.1 hAdm⟩
  refine (GlobalTheory.HermLat.isUnimod_iff _ _).2 ⟨hrow.1, ?_⟩
  rw [show (GlobalTheory.TypeAsm.HV D).B.flip = (Formalism.MainNotions.S.VS D).hT from LinearMap.flip_flip _]
  exact hrow.2.1
end D7
end GlobalTheory.TermRow
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.rowLattice_term_adaptedNormalForm : GlobalTheory.TypeAsm.TermC := by
  first | exact @GlobalTheory.TermRow.termC_holds | exact GlobalTheory.TermRow.termC_holds | (intros; apply GlobalTheory.TermRow.termC_holds <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc
namespace GlobalTheory.TypeAsm.CompatibleChartOperations
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem one_le_nloc {D : D7} {large₂ : SizeData₂ D} {X : HidaSetting D} {Y : Full X} {u : D.what₂.Word} (hS : Std D large₂)
    {t : GTu Y u} (ht : t ∈ relSet Y u) (l : ℕ) (hl : l ≤ D.R.rS)
    (h0 : Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l ≠ 0) :
    1 ≤ ((Nloc (ddS D) D.R.rS l (Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l) : ℚ) : ℝ) := by
  have hK : Formalism.HermitianLatticesTheory.IsCMUnram D.host.E := by
    obtain ⟨C', Cl, Cg, cb, Cw, cT, CT, C0, hH⟩ := hS
    exact hH.2.2.2.2.2.2.2
  obtain ⟨N, hN, -, -⟩ := GlobalTheory.T.exists_adaptedNormalForm_relevantTerm D large₂ X Y u hS t ht
  have hT : N.IsTerm (gS D) t.lam := GlobalTheory.T.rowLattice_term_adaptedNormalForm D large₂ X Y u hS t N hN
  obtain ⟨-, -, -, -, -, hDl, hz, -, -⟩ :=
    GlobalTheory.DegAsm.adapt_invariants D.host.E (VS D).V (HV D) hK D.R.rS (F0 X u) (Ft t) (dI D) N hN
  have hl' : l ≤ D.R.rS + 1 := by omega
  have hnf : Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l = star (Formalism.HermitianLatticeCounting.S6.Dl (F0 X u) (Ft t) l hl') :=
    nf_Dl _ _ _ _ l hl'
  have hlj : l ≤ N.j := by
    by_contra hlt
    apply h0
    rw [hnf, hz l hl' (by omega) hl, star_zero]
  have hd : N.𝔡 = dI D := hN.1
  have hdne : dI D ≠ ⊥ := hd ▸ N.𝔡_ne
  have key : N.nD l = ((Nloc (ddS D) D.R.rS l (Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l) : ℚ) : ℝ) := by
    unfold GlobalTheory.DegCnt.NF.nD
    rw [dif_pos hl', hDl l hl', nloc_norm, hnf, norm_of_star, hd, frameExp_int _ _ hl']
  have hne : N.nD l ≠ 0 := by
    rw [key, nloc_norm]
    have hA : (Ideal.absNorm (dI D) : ℝ) ≠ 0 := by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.2 hdne)
    refine mul_ne_zero ?_ (zpow_ne_zero _ hA)
    rw [abs_ne_zero, Rat.cast_ne_zero, Algebra.norm_ne_zero_iff]
    exact h0
  rw [← key]
  exact (GlobalTheory.DegCnt.FlagDisc.main D.host.E (VS D).V (HV D) hK D.R.rS N (gS D) t.lam (Formalism.MainNotions.LatticeGluingRadicals.d_gS_pos D) hT l
    hlj hne).2
end GlobalTheory.TypeAsm.CompatibleChartOperations
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc
namespace GlobalTheory.TypeAsm.CompatibleChartOperations
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Amp
theorem prod_degBd_le_explicit (C' : ℝ) (ι : Type) [Fintype ι] (k r j q : ℕ) (H₁ : ℝ) (Dm : ι → Fin (r + 1) → ℝ)
    (De D sg : ι → ℝ) (hj : 1 ≤ j) (hjr : j ≤ r) (hk5 : 5 * r ≤ k) (hk : 40 * r ^ 4 ≤ k)
    (hq : q = (⌈C'⌉₊ + 2) * k * r) (hH : 1 ≤ H₁)
    (hD : ∀ l, (∀ v, Dm v l = 0) ∨ ((∀ v, 0 < Dm v l) ∧ 1 ≤ ∏ v, Dm v l))
    (hDe : ∀ v, De v = Finset.univ.fold max 1 fun l => (Dm v l)⁻¹)
    (hsg : ∀ v, sg v = Finset.univ.fold max 1 fun l => Dm v l / (2 * H₁) ^ (2 * r)) (hD0 : ∀ v, 0 < D v) :
    ∏ v, degBd k r j q H₁ (De v) (D v) (sg v) ≤
      (16 * Real.pi * Real.exp 1 / k) ^ (j * (k - 1 - j) * Fintype.card ι) * ((∏ v, D v) ^ (k - 1 - j))⁻¹ *
        (8 * r * H₁) ^ (80 * r ^ 4 * Fintype.card ι) * ∏ v, sg v ^ (-(C' * k)) := by
  have hr : 1 ≤ r := hj.trans hjr
  have hC : C' + 2 ≤ ((⌈C'⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil C']
  have hP : (1 : ℝ) ≤ (2 * H₁) ^ (2 * r) := one_le_pow₀ (by linarith)
  have hs1 : ∀ v, 1 ≤ sg v := fun v => by rw [hsg v]; exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hs0 : ∀ v, 0 < sg v := fun v => lt_of_lt_of_le one_pos (hs1 v)
  have hDe0 : ∀ v, 0 ≤ De v := fun v => by
    rw [hDe v]; exact (Finset.le_fold_max _).2 (Or.inl zero_le_one)
  have hprod := prod_fold_inv_le _ hP Dm De sg hD hDe hsg
  have hprod2 : ∏ v, De v ^ (8 * r ^ 2 + 2) ≤ ∏ v, ((2 * H₁) ^ (2 * r) * sg v) ^ ((r + 1) * (8 * r ^ 2 + 2)) := by
    simp only [pow_mul _ (r + 1)]
    rw [Finset.prod_pow, Finset.prod_pow _ (8 * r ^ 2 + 2)]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun v _ => hDe0 v) hprod _
  have hB : 8 * Real.pi * Real.exp 1 / ((k - 1 - j : ℕ) : ℝ) ≤ 16 * Real.pi * Real.exp 1 / k := by
    have h1 : k ≤ 2 * (k - 1 - j) := by omega
    have h2 : 0 < k - 1 - j := by omega
    have h1' : (k : ℝ) ≤ 2 * ((k - 1 - j : ℕ) : ℝ) := by exact_mod_cast h1
    have h2' : (0 : ℝ) < ((k - 1 - j : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h4 : 0 < Real.pi * Real.exp 1 := by positivity
    rw [div_le_div_iff₀ h2' h3]
    nlinarith
  have hA := const_loss_le r hr H₁ hH
  set A : ℝ := 16 * (4 * r + 4 : ℝ) * (4 * r : ℝ) ^ (4 * r ^ 2) * (2 * H₁) ^ (16 * r ^ 3 + 4 * r) with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  set B : ℝ := 8 * Real.pi * Real.exp 1 / ((k - 1 - j : ℕ) : ℝ) with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  set e : ℝ := -(((q : ℝ) - 16 * r ^ 3 - 4 * r - 1) / r) with he
  have hrest : ∀ v, 0 ≤ A * B ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * sg v ^ e := fun v => by
    have := hD0 v; have := hs0 v; positivity
  calc ∏ v, degBd k r j q H₁ (De v) (D v) (sg v)
      = (∏ v, De v ^ (8 * r ^ 2 + 2)) * ∏ v, A * B ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * sg v ^ e := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        unfold degBd
        rw [← hAdef, ← hBdef, ← he]; ring
    _ ≤ (∏ v, ((2 * H₁) ^ (2 * r) * sg v) ^ ((r + 1) * (8 * r ^ 2 + 2))) *
          ∏ v, A * B ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * sg v ^ e :=
        mul_le_mul_of_nonneg_right hprod2 (Finset.prod_nonneg fun v _ => hrest v)
    _ = ∏ v, B ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * (A * ((2 * H₁) ^ (2 * r)) ^ ((r + 1) * (8 * r ^ 2 + 2))) *
          (sg v ^ ((r + 1) * (8 * r ^ 2 + 2)) * sg v ^ e) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [mul_pow ((2 * H₁) ^ (2 * r))]; ring
    _ ≤ ∏ v, (16 * Real.pi * Real.exp 1 / k) ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * (8 * r * H₁) ^ (80 * r ^ 4) *
          sg v ^ (-(C' * k)) := by
        refine Finset.prod_le_prod (fun v _ => ?_) fun v _ => ?_
        · have := hD0 v; have := hs0 v; positivity
        · have h1 := hD0 v
          have h2 := hs0 v
          have h3 : sg v ^ ((r + 1) * (8 * r ^ 2 + 2)) * sg v ^ e ≤ sg v ^ (-(C' * k)) := by
            rw [he, hq]; exact size_loss_le C' _ k r hC hr hk _ (hs1 v)
          have h4 : B ^ (j * (k - 1 - j)) ≤ (16 * Real.pi * Real.exp 1 / k) ^ (j * (k - 1 - j)) :=
            pow_le_pow_left₀ hB0 hB _
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity)) hA (by positivity) (by positivity))
            h3 (by positivity) (by positivity)
    _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, Finset.prod_inv_distrib,
          Finset.prod_pow]
end GlobalTheory.TypeAsm.CompatibleChartOperations
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc
namespace GlobalTheory.TypeAsm
open GlobalTheory.TypeAsm.CompatibleChartOperations
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem prodC_holds : ProdC := by
  intro Cs hCs
  refine ⟨⌈Cs⌉₊ + 2, by omega, ?_⟩
  intro D large₂ X Y u C CH hS hCH hk4 hk5 t ht hj hj1
  obtain ⟨C', Cl, Cg, cb, Cw, cT, CT, C0, hH⟩ := id hS
  have hPF : PFHost D := PFHost_of_data D hH.1.2.1
  have hrd := pf_rd_pos D
  have hb := two_le_scale_b D large₂
  have hH1 : 1 ≤ H1C large₂ CH := by
    unfold H1C
    exact Real.one_le_rpow (by linarith) (by positivity)
  obtain ⟨Dm, hDm⟩ : ∃ Dm : D.what₂.Tau → Fin (D.R.rS + 1) → ℝ, ∀ τ l, Dm τ l =
      ‖Formalism.QuantumDeterminants.Dmin D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) l.castSucc‖ :=
    ⟨fun τ l => _, fun _ _ => rfl⟩
  have hgram : ∀ τ (l : Fin (D.R.rS + 1)),
      Dm τ l = absReal D.host.rdE (embS D τ) D.R.rS l.val (Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l.val) := by
    intro τ l
    rw [hDm]
    exact ((GlobalTheory.T.realPointGramMinorsAgree_proof D X Y u C τ).2 t).2.2 l
  have hD : ∀ l : Fin (D.R.rS + 1), (∀ v, Dm v l = 0) ∨ ((∀ v, 0 < Dm v l) ∧ 1 ≤ ∏ v, Dm v l) := by
    intro l
    by_cases h0 : Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l.val = 0
    · left
      intro v
      rw [hgram, h0]
      simp [absReal]
    · right
      have hpos : ∀ v, 0 < Dm v l := fun v => by
        rw [hgram]
        unfold absReal
        exact mul_pos (norm_pos_iff.2 ((map_ne_zero _).2 h0)) (Real.rpow_pos_of_pos hrd _)
      refine ⟨hpos, ?_⟩
      have h1 := one_le_nloc hS ht l.val (by omega) h0
      rw [hPF] at h1
      have h2 : (∏ v, Dm v l) ^ 2 =
          ∏ v, absReal D.host.rdE (embS D v) D.R.rS l.val (Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l.val) ^ 2 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun v _ => by rw [hgram]
      have h3 : 0 ≤ ∏ v, Dm v l := Finset.prod_nonneg fun v _ => (hpos v).le
      nlinarith
  obtain ⟨hr, hG, -⟩ := relevantSet_zeroG_not_identity ht
  obtain ⟨j, hj', c, hN⟩ := exists_nfFull_of_relevant_of_G_eq_zero Y t hr hG
  have hjT := index_eq_normalForm t hN
  have hDj0 : Dl (lf D (X.Fu u)).fl (frq X t.rep).fl (jT t) ≠ 0 := by
    rw [hjT]; exact (nf_gen _ _ _ _ j hj' c hN).2.2.2.1
  have hjr : jT t < D.R.rS + 1 := by omega
  have hDjpos : ∀ τ, 0 < Dm τ ⟨jT t, hjr⟩ := fun τ => by
    rw [hgram]
    unfold absReal
    exact mul_pos (norm_pos_iff.2 ((map_ne_zero _).2 hDj0)) (Real.rpow_pos_of_pos hrd _)
  have hDjEq : ∀ τ, GlobalTheory.Amp.Dj D.R.k D.R.rS hj (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) =
      Dm τ ⟨jT t, hjr⟩ := by
    intro τ; rw [hDm]; rfl
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = ∏ τ, Dm τ ⟨jT t, hjr⟩ := ⟨_, rfl⟩
  have hP : 0 < P := by rw [hPdef]; exact Finset.prod_pos fun τ _ => hDjpos τ
  have hdel : k2Del D (jT t) (labT t) = P ^ 2 := by
    unfold k2Del
    rw [hPF, hPdef, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [hgram τ ⟨jT t, hjr⟩]
    simp only [labT, if_pos le_rfl]
  set De : D.what₂.Tau → ℝ := fun τ => Finset.univ.fold max 1 fun l => (Dm τ l)⁻¹ with hDedef
  have hDeOK : ∀ τ, GlobalTheory.Amp.DeOK D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) (De τ) := by
    intro τ
    refine ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), fun l hl hne => ?_⟩
    have hl' : l = (⟨l.val, by omega⟩ : Fin (D.R.rS + 1)).castSucc := Fin.ext rfl
    refine (Finset.le_fold_max _).2 (Or.inr ⟨⟨l.val, by omega⟩, Finset.mem_univ _, le_of_eq ?_⟩)
    rw [hDm, ← hl']
  have hmain := prod_degBd_le_explicit Cs D.what₂.Tau D.R.k D.R.rS (jT t) ((⌈Cs⌉₊ + 2) * D.R.k * D.R.rS) (H1C large₂ CH)
    Dm De (fun τ => GlobalTheory.Amp.Dj D.R.k D.R.rS hj (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ))
    (fun τ => GlobalTheory.Amp.sgV D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) (H1C large₂ CH))
    hj1 hj hk5 hk4 rfl hH1 hD (fun v => rfl) (fun v => by unfold GlobalTheory.Amp.sgV; simp only [hDm])
    (fun v => by rw [hDjEq]; exact hDjpos v)
  have hcard := Formalism.MainNotions.BridgeLemma.szf_card_Tau D
  have hprodD : ∏ τ, GlobalTheory.Amp.Dj D.R.k D.R.rS hj (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) = P := by
    rw [hPdef]; exact Finset.prod_congr rfl fun τ _ => hDjEq τ
  rw [hcard, hprodD] at hmain
  refine ⟨De, P, hP, hdel, hDeOK, hmain.trans ?_⟩
  have hsgle : ∏ τ, GlobalTheory.Amp.sgV D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) (H1C large₂ CH) ^
      (-(Cs * D.R.k)) ≤ k2S D (H1C large₂ CH) (jT t) (labT t) ^ (-(Cs * (D.R.k : ℝ))) := by
    unfold k2S
    rw [← Real.finset_prod_rpow _ _ (fun τ _ => zero_le_one.trans (one_le_minor_sigma _ _ _ τ))]
    refine Finset.prod_le_prod (fun τ _ => ?_) fun τ _ => ?_
    · refine Real.rpow_nonneg ?_ _
      unfold GlobalTheory.Amp.sgV
      exact (Finset.le_fold_max _).2 (Or.inl zero_le_one)
    · refine Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos (one_le_minor_sigma _ _ _ τ)) ?_
        (neg_nonpos.2 (mul_nonneg hCs (Nat.cast_nonneg _)))
      unfold k2sg
      refine (Finset.fold_max_le _).2 ⟨?_, fun l hl => ?_⟩
      · unfold GlobalTheory.Amp.sgV
        exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
      · have hlj : l ≤ jT t := by
          unfold k2ends at hl
          exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
        have hlr : l < D.R.rS + 1 := by omega
        unfold GlobalTheory.Amp.sgV
        refine (Finset.le_fold_max _).2 (Or.inr ⟨⟨l, hlr⟩, Finset.mem_univ _, le_of_eq ?_⟩)
        rw [← hDm, hgram τ ⟨l, hlr⟩]
        simp only [labT, if_pos hlj]
  have hA : 0 ≤ (16 * Real.pi * Real.exp 1 / D.R.k) ^ (jT t * (D.R.k - 1 - jT t) * D.R.f) * (P ^ (D.R.k - 1 - jT t))⁻¹ *
      (8 * D.R.rS * H1C large₂ CH) ^ (80 * D.R.rS ^ 4 * D.R.f) := by
    have := hP.le
    have : 0 ≤ H1C large₂ CH := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left hsgle hA
end GlobalTheory.TypeAsm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.TypeAsm.ProdC := by
  first | exact @GlobalTheory.TypeAsm.prodC_holds | exact GlobalTheory.TypeAsm.prodC_holds | (intros; apply GlobalTheory.TypeAsm.prodC_holds <;> assumption)
