-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.vabs_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:12.561441+00:00
-- url     : https://prove2.me/submissions/5f75a159-5042-4fdc-8cb1-92b0b0b9a92e

import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVTr
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Theorems.hex_ad.hex_28.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_star_algebraMap_real
import Theorems.hex_a5.hex_3a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_star_Ts_mul_0
import Theorems.hex_8f.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_star_Ts_mul_1
import Theorems.hex_b2.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sp
import Theorems.hex_bd.hex_2c.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sc__be685a9deb84
import Theorems.hex_a3.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sci
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_0f.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_Vp_succ
import Theorems.hex_8a.hex_40.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_Vp_zero
import Theorems.hex_ce.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_algebraMap
import Theorems.hex_3c.hex_25.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_neg
import Theorems.hex_ce.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_one
import Theorems.hex_97.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_coordE_vcb
import Theorems.hex_e3.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_famR_opL
import Theorems.hex_6c.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_famR_smul
import Theorems.hex_eb.hex_4d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_famR_sub
import Theorems.hex_fd.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_inv_coordQ_apply
import Theorems.hex_4e.hex_a0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_smR
import Theorems.hex_a6.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_mul
import Theorems.hex_19.hex_39.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_pb
import Theorems.hex_18.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_smul
import Theorems.hex_86.hex_34.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_sub
import Theorems.hex_32.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_zero
import Theorems.hex_3b.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_add
import Theorems.hex_ab.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_mul
import Theorems.hex_9b.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_zero
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
theorem _root_.solution (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k) (he : IsFrameB P Bs e) (Y : ℝ) :
    ∀ i : ℕ, i ≤ P.r → ∀ (Dc : (Fin P.r → ℂ) → Set (Q.Mx P.k P.r)) (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)),
      FamR P Bs Dc Φ →
      (FamR P Bs Dc (Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) i) 0) Φ) ∧
        trR P Bs.μsec e (Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) i) 0) Φ) =
          MA.actA P (star (Vp P Y i 0 0)) (trR P Bs.μsec e Φ)) ∧
      (FamR P Bs Dc (Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) i) 1) Φ) ∧
        trR P Bs.μsec e (Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) i) 1) Φ) =
          MA.actA P (star (Vp P Y i 1 0)) (trR P Bs.μsec e Φ)) := by
  intro i
  induction i with
  | zero =>
    intro _ Dc Φ hΦ
    have h0 : Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) 0) 0) Φ = Φ := rfl
    have h1 : Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) 0) 1) Φ = 0 := rfl
    have v0 : Vp P Y 0 0 0 = 1 := by simp [Vp_zero]
    have v1 : Vp P Y 0 1 0 = 0 := by simp [Vp_zero]
    rw [h0, h1, v0, v1, star_one, star_zero, actA_one, actA_zero, trR_zero]
    refine ⟨⟨hΦ, rfl⟩, ⟨?_, rfl⟩⟩
    have := famR_smul hΦ 0
    rwa [zero_smul] at this
  | succ i ih =>
    intro hi Dc Φ hΦ
    have h : i < P.r := hi
    set l : Fin P.r := ⟨i, h⟩ with hl
    have hv : Q.vABs (E := Wq →L[ℂ] Wp) P.r (Y : ℂ) (i + 1) =
        (fun f => (Q.vABs P.r (Y : ℂ) i).1 ((Y : ℂ) • f - pbOp l f) - (Q.vABs P.r (Y : ℂ) i).2 (cbOp l f),
          fun f => (Q.vABs P.r (Y : ℂ) i).1 (cbiOp l f)) := by
      simp only [Q.vABs, dif_pos h, hl]
    set Ψ := (Y : ℂ) • Φ - Q.crd (pbOp l) Φ with hΨ
    have hpb : FamR P Bs Dc (Q.crd (pbOp l) Φ) := famR_opL hΦ l 3
    have hcb : FamR P Bs Dc (Q.crd (cbOp l) Φ) := famR_opL hΦ l 4
    have hcbi : FamR P Bs Dc (Q.crd (cbiOp l) Φ) := famR_opL hΦ l 5
    have hΨf : FamR P Bs Dc Ψ := famR_sub (famR_smul hΦ _) hpb
    obtain ⟨⟨hA, tA⟩, -⟩ := ih (Nat.le_of_lt h) Dc Ψ hΨf
    obtain ⟨-, ⟨hB, tB⟩⟩ := ih (Nat.le_of_lt h) Dc _ hcb
    obtain ⟨⟨hA', tA'⟩, -⟩ := ih (Nat.le_of_lt h) Dc _ hcbi
    have e0 : Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) (i + 1)) 0) Φ =
        Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) i) 0) Ψ - Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) i) 1) (Q.crd (cbOp l) Φ) := by
      rw [hv]; rfl
    have e1 : Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) (i + 1)) 1) Φ =
        Q.crd (Q.cmp (Q.vABs P.r (Y : ℂ) i) 0) (Q.crd (cbiOp l) Φ) := by
      rw [hv]; rfl
    have tΨ : trR P Bs.μsec e Ψ =
        MA.actA P (star (algebraMap ℂ (MA.A P (MA.DQ P)) (Y : ℂ) + (MA.siteA P (MA.DQ P) l).p))
          (trR P Bs.μsec e Φ) := by
      rw [hΨ, trR_sub _ _ _ _ (fun ρ => smR hpl hk he (famR_smul hΦ _) ρ) (fun ρ => smR hpl hk he hpb ρ),
        trR_smul, trR_pb hpl hk he hΦ, star_add, star_algebraMap_real, actA_add, actA_algebraMap, actA_sp,
        sub_eq_add_neg]
      rfl
    have tcb : trR P Bs.μsec e (Q.crd (cbOp l) Φ) =
        MA.actA P (star (MA.siteA P (MA.DQ P) l).c) (trR P Bs.μsec e Φ) := by
      rw [actA_sc']
      exact trR_mul hpl hk he hΦ _ hcb (fun c => star (c l)) (fun _ _ => rfl) _ (fun q => coordE_vcb _ _)
    have tcbi : trR P Bs.μsec e (Q.crd (cbiOp l) Φ) =
        MA.actA P (star (MA.siteA P (MA.DQ P) l).ci) (trR P Bs.μsec e Φ) := by
      rw [actA_sci]
      exact trR_mul hpl hk he hΦ _ hcbi (fun c => (star (c l))⁻¹) (fun _ _ => rfl) _ (fun q => by
        rw [inv_coordQ_apply _ (fun x hx => by rw [coordE_vcb]; exact (star_ne_zero).2 (hx.1 _)), coordE_vcb])
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [e0]; exact famR_sub hA hB
    · rw [e0, trR_sub _ _ _ _ (fun ρ => smR hpl hk he hA ρ) (fun ρ => smR hpl hk he hB ρ), tA, tB, tΨ, tcb,
        Vp_succ P Y i h, star_Ts_mul_0, actA_add, actA_mul, actA_neg, actA_mul, sub_eq_add_neg]
    · rw [e1]; exact hA'
    · rw [e1, tA', tcbi, Vp_succ P Y i h, star_Ts_mul_1, actA_mul]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
