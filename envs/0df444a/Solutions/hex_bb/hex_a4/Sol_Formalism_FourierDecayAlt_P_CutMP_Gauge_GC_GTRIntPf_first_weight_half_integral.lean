-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf.first_weight_half_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:43.353712+00:00
-- url     : https://prove2.me/submissions/40933ccd-bc70-4eb5-ab29-c0a06b9eed59

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_2f.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NotCdomRaiseOfLt
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommonEigenvectors
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_f7.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRInt
import Theorems.hex_68.hex_4a.Thm_Formalism_FourierDecayAlt_P_Qx8_frameG_exists
import Theorems.hex_95.hex_45.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GTRIntPf_sdec
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_94.hex_ca.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_prod_Icc_one
import Theorems.hex_55.hex_2e.Thm_Formalism_FourierDecayAlt_P_QrCap_diag_exp_blockW
import Theorems.hex_08.hex_29.Thm_Formalism_FourierDecayAlt_P_QrCap_exp_eig
import Theorems.hex_2c.hex_30.Thm_Formalism_FourierDecayAlt_P_QrCap_fr_frame
import Theorems.hex_da.hex_a5.Thm_Formalism_FourierDecayAlt_P_QrCap_op_torus
import Theorems.hex_34.hex_3c.Thm_Formalism_FourierDecayAlt_P_QrCap_torus
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_30.hex_09.Thm_Formalism_FourierDecayAlt_P_capelli_singular
import Theorems.hex_5e.hex_76.Thm_Formalism_FourierDecayAlt_P_exists_singular_maximal_vector
import Theorems.hex_b0.hex_ef.Thm_Formalism_FourierDecayAlt_P_frame_general_linear
import Theorems.hex_c2.hex_a2.Thm_Formalism_FourierDecayAlt_Qr_mem_CapSp
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf
theorem _root_.solution {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    (P : M.Par) (z : Fin (2 * P.r + P.k + 1) → ℂ) (π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp))
    (hOK : P.OK) (hk : 2 ≤ P.k) (hz : inWb P.k P.r z) (hT : 0 < Tz P.k P.r z) (hty : IsType P.k P.r z π P.u) :
    ∃ n : ℤ, P.u 1 = n + ((P.k : ℝ) - 1) / 2 := by
  obtain ⟨hnt, hrep, hcont, -, -, hcap⟩ := hty
  have hR : IsRepW P.k P.r z π := ⟨hrep, hcont⟩
  obtain ⟨g, hgU, hgfix, hgz⟩ := Qx8.frameG_exists hz hT
  set Bs := QrCap.fr P.k P.r g with hBs
  have hB : IsFrameOf P.k P.r [z] Bs := QrCap.fr_frame hgU hgfix _ hgz
  set E := EB π Bs with hE
  have hFG := frame_general_linear Wp P.k P.r P.k z π Bs hR hB
  have hgl : GlRel E := hFG.1
  set m : Fin P.k → ℂ := fun j => ((P.u ((j : ℕ) + 1) : ℝ) : ℂ) - (P.k : ℂ) / 2 + 1 / 2 with hm
  have hq : ∀ (w : ℂ) (v : Wp), qdet E w v = cpol m w • v := by
    intro w v
    rw [← hFG.2 w v, hcap Bs hB w v, ProductIntervalFrames.prod_Icc_one]
    congr 1
    unfold cpol
    apply Finset.prod_congr rfl
    intro j _
    simp only [hm]
    ring
  have htop : CapSp E m = ⊤ := by
    rw [eq_top_iff]
    intro v _
    exact mem_CapSp.2 (hq · v)
  have hne : CapSp E m ≠ ⊥ := by
    rw [htop]
    exact top_ne_bot
  have hstabT : Stab E (⊤ : Submodule ℂ Wp) := fun _ _ _ _ => Submodule.mem_top
  obtain ⟨ν, v, -, hv0, hHW, -⟩ := exists_singular_maximal_vector Wp P.k E hgl ⊤ hstabT top_ne_bot
  have hsd := sdec P hOK
  have hν := (capelli_singular Wp P.k E m hgl hne).2 hsd ν v (by rw [htop]; exact Submodule.mem_top) hv0 hHW
  set c0 : Fin P.k := ⟨0, by omega⟩ with hc0
  have hν0 : ν c0 = m c0 := by rw [hν c0]; simp [hc0]

  set θ : Fin P.k → ℝ := fun c => if c = c0 then 2 * Real.pi else 0 with hθ
  have hDg : QrCap.Dg θ = QrCap.Dg (0 : Fin P.k → ℝ) := by
    unfold QrCap.Dg
    congr 1
    funext c
    simp only [hθ, Pi.zero_apply]
    split_ifs
    · push_cast
      rw [show (2 * (Real.pi : ℂ)) * Complex.I = 2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I]
      simp
    · rfl
  have hblk : PI.UpqRep.blockW P.k P.r (QrCap.Dg θ) = 1 := by
    rw [hDg, ← QrCap.diag_exp_blockW]
    have : QrCap.dθ P.k P.r (0 : Fin P.k → ℝ) = 0 := by
      funext i
      unfold QrCap.dθ
      split_ifs <;> simp
    rw [this, NormedSpace.exp_zero]
    exact Matrix.diagonal_one
  have hu : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).2 (WeylGroupFacts.isUnit_of_uh hgU)
  have hπ1 : π (NormedSpace.exp (∑ c, ((θ c : ℂ) * Complex.I) • unitB (Hpk P.k P.r) Bs c c)) = 1 := by
    rw [QrCap.torus hgU θ, hblk, mul_one, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]
    exact hrep.1
  have hop := QrCap.op_torus hR hB θ
  rw [hπ1] at hop
  set A : Wp →L[ℂ] Wp := ∑ c, ((θ c : ℂ) * Complex.I) • ecOp π (unitB (Hpk P.k P.r) Bs c c) with hA
  have hAv : A v = ((2 * Real.pi : ℂ) * Complex.I * ν c0) • v := by
    rw [hA, ContinuousLinearMap.sum_apply, Finset.sum_eq_single c0]
    · rw [ContinuousLinearMap.smul_apply]
      have h1 : ecOp π (unitB (Hpk P.k P.r) Bs c0 c0) v = ν c0 • v := hHW.1 c0
      rw [h1, smul_smul]
      simp [hθ]
    · intro b _ hb
      simp [hθ, hb]
    · intro h; exact absurd (Finset.mem_univ c0) h
  have hexp := QrCap.exp_eig A _ v hAv
  rw [← hop] at hexp
  have h1 : Complex.exp ((2 * Real.pi : ℂ) * Complex.I * ν c0) = 1 := by
    by_contra hne1
    have : (1 - Complex.exp ((2 * Real.pi : ℂ) * Complex.I * ν c0)) • v = 0 := by
      rw [sub_smul, one_smul]
      have := hexp
      simp only [ContinuousLinearMap.one_apply] at this
      rw [← this, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact hne1 (sub_eq_zero.1 h).symm
    · exact hv0 h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have hνn : ν c0 = n := by
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ hpi
    rw [hn]; ring
  refine ⟨n, ?_⟩
  have hre := congrArg Complex.re (hν0.symm.trans hνn)
  simp only [hm, hc0] at hre
  simp at hre
  linarith
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf
