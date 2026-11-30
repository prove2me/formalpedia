-- Prove2me | solution 1 for GlobalTheory.IsoTorus.exists_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:02:15.897968+00:00
-- url     : https://prove2.me/submissions/4f9a19ea-8860-43b5-bacc-daeb5fe871e9

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Theorems.hex_db.hex_ed.Thm_GlobalTheory_IsoTorus_proj_frame
import Theorems.hex_71.hex_11.Thm_GlobalTheory_IsoTorus_mid_facts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace GlobalTheory.IsoTorus
variable {n : ℕ}
section Tor
variable {P Q : Matrix (Fin n) (Fin n) ℂ}
end Tor
private theorem mul_mul_right_of_mul_eq {l m p q : Type*} [Fintype m] [Fintype p] {A : Matrix l m ℂ} {B : Matrix m p ℂ}
    {C : Matrix l p ℂ} (h : A * B = C) (W : Matrix p q ℂ) : A * (B * W) = C * W := by
  rw [← Matrix.mul_assoc, h]
private theorem mul_mul_mul_right_of_mul_mul_eq {l m p q s : Type*} [Fintype m] [Fintype p] [Fintype q] {A : Matrix l m ℂ}
    {B : Matrix m p ℂ} {C : Matrix p q ℂ} {D : Matrix l q ℂ} (h : A * B * C = D) (W : Matrix q s ℂ) :
    A * (B * (C * W)) = D * W := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
private theorem conjTranspose_mul_mul_eq_zero_of_proj {r s : ℕ} {X : Matrix (Fin n) (Fin r) ℂ} {Y : Matrix (Fin n) (Fin s) ℂ}
    {M N A : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ * X = 1) (hXM : X * Xᴴ = M) (hY : Yᴴ * Y = 1)
    (hYN : Y * Yᴴ = N) (h : M * A * N = 0) : Xᴴ * A * Y = 0 := by
  calc Xᴴ * A * Y = (Xᴴ * X) * Xᴴ * A * (Y * (Yᴴ * Y)) := by
        rw [hX, hY, Matrix.one_mul, Matrix.mul_one]
    _ = Xᴴ * (X * Xᴴ * A * (Y * Yᴴ)) * Y := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hXM, hYN, h, Matrix.mul_zero, Matrix.zero_mul]
private theorem mul_eq_smul_of_mul_proj_eq_smul {r : ℕ} {X : Matrix (Fin n) (Fin r) ℂ} {M A : Matrix (Fin n) (Fin n) ℂ} {c : ℂ}
    (hX : Xᴴ * X = 1) (hXM : X * Xᴴ = M) (h : A * M = c • M) : A * X = c • X := by
  calc A * X = A * (X * Xᴴ) * X := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hX, Matrix.mul_one]
    _ = c • X := by rw [hXM, h, Matrix.smul_mul, ← hXM, Matrix.mul_assoc, hX, Matrix.mul_one]
private theorem eq_zero_of_eq_neg_flag_measures {x : Matrix (Fin n) (Fin n) ℂ} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel _
  calc x = (1 / 2 : ℂ) • ((2 : ℂ) • x) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]
private theorem frame_decomposition_of_projection_J {J P : Matrix (Fin n) (Fin n) ℂ} (hJ : J * J = 1) (hJ' : Jᴴ = J) (h : Pᴴ = P)
    (h' : P * P = P) (hi : P * J * P = 0) :
    ∃ (r s t : ℕ) (B : Matrix (Fin n) (Fin r) ℂ) (D : Matrix (Fin n) (Fin s) ℂ) (E : Matrix (Fin n) (Fin t) ℂ),
      (r : ℂ) = P.trace ∧ (s : ℂ) = (1 / 2 : ℂ) * (1 + J).trace - P.trace ∧
      (t : ℂ) = (1 / 2 : ℂ) * (1 + -J).trace - P.trace ∧
      Bᴴ * B = 1 ∧ Dᴴ * D = 1 ∧ Eᴴ * E = 1 ∧ B * Bᴴ = P ∧ Bᴴ * J * B = 0 ∧ Bᴴ * D = 0 ∧ Bᴴ * E = 0 ∧
      Dᴴ * B = 0 ∧ Eᴴ * B = 0 ∧ Dᴴ * E = 0 ∧ Eᴴ * D = 0 ∧ J * D = D ∧ J * E = -E ∧ Dᴴ * J = Dᴴ ∧
      Eᴴ * J = -Eᴴ ∧ B * Bᴴ + J * (B * (Bᴴ * J)) + D * Dᴴ + E * Eᴴ = 1 := by
  have hJ2 : (-J) * (-J) = 1 := by rw [neg_mul_neg, hJ]
  have hJ2' : (-J)ᴴ = -J := by rw [conjTranspose_neg, hJ']
  have hi2 : P * (-J) * P = 0 := by rw [mul_neg, neg_mul, hi, neg_zero]
  obtain ⟨hMs, hMM, hJM, hMJ, hPM, hMP, hMt⟩ := mid_facts hJ hJ' h h' hi
  obtain ⟨hNs, hNN, hJN, hNJ, hPN, hNP, hNt⟩ := mid_facts hJ2 hJ2' h h' hi2
  obtain ⟨r, B, hBB, hBP⟩ := proj_frame h h'
  obtain ⟨s, D, hDD, hDM⟩ := proj_frame hMs hMM
  obtain ⟨t, E, hEE, hEN⟩ := proj_frame hNs hNN
  have hJN' : J * mid (-J) P = -mid (-J) P := neg_eq_iff_eq_neg.mp (by rw [← neg_mul]; exact hJN)
  have hNJ' : mid (-J) P * J = -mid (-J) P := neg_eq_iff_eq_neg.mp (by rw [← mul_neg]; exact hNJ)
  have hMN : mid J P * mid (-J) P = 0 := eq_zero_of_eq_neg_flag_measures (by
    calc mid J P * mid (-J) P = mid J P * J * mid (-J) P := by rw [hMJ]
      _ = -(mid J P * mid (-J) P) := by rw [Matrix.mul_assoc, hJN', Matrix.mul_neg])
  have hNM : mid (-J) P * mid J P = 0 := eq_zero_of_eq_neg_flag_measures (by
    calc mid (-J) P * mid J P = mid (-J) P * (J * mid J P) := by rw [hJM]
      _ = -(mid (-J) P * mid J P) := by rw [← Matrix.mul_assoc, hNJ', Matrix.neg_mul])
  have hJD : J * D = D := by
    have := mul_eq_smul_of_mul_proj_eq_smul (A := J) (c := 1) hDD hDM (by rw [one_smul, hJM])
    rwa [one_smul] at this
  have hJE : J * E = -E := by
    have := mul_eq_smul_of_mul_proj_eq_smul (A := J) (c := -1) hEE hEN (by rw [neg_one_smul, hJN'])
    rwa [neg_one_smul] at this
  have hsum : mid J P + mid (-J) P = 1 - P - J * P * J := by
    simp only [mid, neg_mul, mul_neg, neg_neg, add_mul, one_mul]
    module
  refine ⟨r, s, t, B, D, E, ?_, ?_, ?_, hBB, hDD, hEE, hBP, conjTranspose_mul_mul_eq_zero_of_proj hBB hBP hBB hBP hi, ?_, ?_, ?_, ?_, ?_, ?_,
    hJD, hJE, ?_, ?_, ?_⟩
  · rw [← hBP, Matrix.trace_mul_comm, hBB, Matrix.trace_one, Fintype.card_fin]
  · rw [← hMt, ← hDM, Matrix.trace_mul_comm, hDD, Matrix.trace_one, Fintype.card_fin]
  · rw [← hNt, ← hEN, Matrix.trace_mul_comm, hEE, Matrix.trace_one, Fintype.card_fin]
  · have := conjTranspose_mul_mul_eq_zero_of_proj (A := 1) hBB hBP hDD hDM (by rw [Matrix.mul_one, hPM])
    rwa [Matrix.mul_one] at this
  · have := conjTranspose_mul_mul_eq_zero_of_proj (A := 1) hBB hBP hEE hEN (by rw [Matrix.mul_one, hPN])
    rwa [Matrix.mul_one] at this
  · have := conjTranspose_mul_mul_eq_zero_of_proj (A := 1) hDD hDM hBB hBP (by rw [Matrix.mul_one, hMP])
    rwa [Matrix.mul_one] at this
  · have := conjTranspose_mul_mul_eq_zero_of_proj (A := 1) hEE hEN hBB hBP (by rw [Matrix.mul_one, hNP])
    rwa [Matrix.mul_one] at this
  · have := conjTranspose_mul_mul_eq_zero_of_proj (A := 1) hDD hDM hEE hEN (by rw [Matrix.mul_one, hMN])
    rwa [Matrix.mul_one] at this
  · have := conjTranspose_mul_mul_eq_zero_of_proj (A := 1) hEE hEN hDD hDM (by rw [Matrix.mul_one, hNM])
    rwa [Matrix.mul_one] at this
  · have := congrArg Matrix.conjTranspose hJD
    rwa [conjTranspose_mul, hJ'] at this
  · have := congrArg Matrix.conjTranspose hJE
    rwa [conjTranspose_mul, hJ', conjTranspose_neg] at this
  · rw [hDM, hEN, ← Matrix.mul_assoc B, hBP, ← Matrix.mul_assoc, add_assoc (P + J * P * J), hsum]
    abel
end GlobalTheory.IsoTorus
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.IsoTorus
variable {n : ℕ}
namespace GlobalTheory.IsoTorus
theorem _root_.solution {J P P' : Matrix (Fin n) (Fin n) ℂ} (hJ : J * J = 1) (hJ' : Jᴴ = J)
    (h : Pᴴ = P) (h' : P * P = P) (hi : P * J * P = 0)
    (g : P'ᴴ = P') (g' : P' * P' = P') (gi : P' * J * P' = 0) (ht : P.trace = P'.trace) :
    ∃ k : Matrix (Fin n) (Fin n) ℂ, kᴴ * k = 1 ∧ k * J = J * k ∧ k * P' = P * k := by
  obtain ⟨r, s, t, B, D, E, hr, hs, htt, hBB, hDD, hEE, hBP, hBJB, hBD, hBE, hDB, hEB, hDE, hED, hJD, hJE,
    hDJ, hEJ, hC⟩ := frame_decomposition_of_projection_J hJ hJ' h h' hi
  obtain ⟨r', s', t', C, D', E', hr', hs', ht', hCC, hDD', hEE', hCP, hCJC, hCD, hCE, hDC, hEC, hDE', hED',
    hJD', hJE', hDJ', hEJ', hC'⟩ := frame_decomposition_of_projection_J hJ hJ' g g' gi
  have e1 : r' = r := Nat.cast_injective (R := ℂ) (by rw [hr', hr, ht])
  have e2 : s' = s := Nat.cast_injective (R := ℂ) (by rw [hs', hs, ht])
  have e3 : t' = t := Nat.cast_injective (R := ℂ) (by rw [ht', htt, ht])
  subst e1 e2 e3
  have hBJB' : Bᴴ * (J * B) = 0 := by rw [← Matrix.mul_assoc]; exact hBJB
  have hCJC' : Cᴴ * (J * C) = 0 := by rw [← Matrix.mul_assoc]; exact hCJC
  refine ⟨B * Cᴴ + J * (B * (Cᴴ * J)) + D * D'ᴴ + E * E'ᴴ, ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hJ',
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, neg_zero, Matrix.mul_one, Matrix.one_mul, hJ, mul_mul_right_of_mul_eq hJ,
      hBB, mul_mul_right_of_mul_eq hBB, hDD, mul_mul_right_of_mul_eq hDD, hEE, mul_mul_right_of_mul_eq hEE, hBJB', mul_mul_mul_right_of_mul_mul_eq hBJB, hBD, mul_mul_right_of_mul_eq hBD, hBE,
      mul_mul_right_of_mul_eq hBE, hDB, mul_mul_right_of_mul_eq hDB, hEB, mul_mul_right_of_mul_eq hEB, hDE, mul_mul_right_of_mul_eq hDE, hED, mul_mul_right_of_mul_eq hED, hJD, mul_mul_right_of_mul_eq hJD,
      hJE, mul_mul_right_of_mul_eq hJE, hDJ, mul_mul_right_of_mul_eq hDJ, hEJ, mul_mul_right_of_mul_eq hEJ]
    first | exact hC' | (rw [← hC']; abel)
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      Matrix.mul_one, Matrix.one_mul, hJ, mul_mul_right_of_mul_eq hJ, hJD, mul_mul_right_of_mul_eq hJD, hJE, mul_mul_right_of_mul_eq hJE, hDJ', hEJ']
    abel
  · rw [← hCP, ← hBP]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, Matrix.mul_one, Matrix.one_mul, hJ,
      mul_mul_right_of_mul_eq hJ, hBB, mul_mul_right_of_mul_eq hBB, hCC, mul_mul_right_of_mul_eq hCC, hBJB', mul_mul_mul_right_of_mul_mul_eq hBJB, hCJC', mul_mul_mul_right_of_mul_mul_eq hCJC, hBD, mul_mul_right_of_mul_eq hBD,
      hBE, mul_mul_right_of_mul_eq hBE, hDC, mul_mul_right_of_mul_eq hDC, hEC, mul_mul_right_of_mul_eq hEC]
end GlobalTheory.IsoTorus
