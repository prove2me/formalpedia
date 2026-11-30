-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppBound.contraction_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:37:22.159538+00:00
-- url     : https://prove2.me/submissions/b4c3a63f-62d1-4d05-a9f3-0c2be962b034

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
import Theorems.hex_01.hex_98.Thm_GlobalTheory_CompanionTheory_SuppBound_fr_nonneg
import Theorems.hex_9d.hex_c9.Thm_GlobalTheory_CompanionTheory_SuppBound_fr_conjTranspose
import Theorems.hex_6f.hex_00.Thm_GlobalTheory_CompanionTheory_SuppBound_trace_mul_conjTranspose
import Theorems.hex_5e.hex_31.Thm_GlobalTheory_CompanionTheory_SuppBound_psd_fr
import Theorems.hex_f0.hex_f8.Thm_GlobalTheory_CompanionTheory_SuppBound_psd_conj
import Theorems.hex_e8.hex_dc.Thm_GlobalTheory_CompanionTheory_SuppBound_psd_trace
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_CompanionTheory_SuppBound_psd_rsmul
import Theorems.hex_0f.hex_67.Thm_GlobalTheory_CompanionTheory_SuppBound_psd_sandwich
import Theorems.hex_cb.hex_c4.Thm_GlobalTheory_CompanionTheory_SuppBound_cone_step
import Theorems.hex_2a.hex_a3.Thm_GlobalTheory_CompanionTheory_SuppBound_trace_conj_unitary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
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
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
section Frobenius
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
private theorem cancel_lemma {a b : Matrix (Fin n) (Fin n) ℂ} (h : a * b = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    a * (b * X) = X := by
  rw [← mul_assoc, h, one_mul]
end Frobenius
private theorem psd_le_lemma_2 {N : Matrix (Fin n) (Fin n) ℂ} {M : ℝ} (hM : fr N ≤ M) :
    (M • (1 : Matrix (Fin n) (Fin n) ℂ) - N * Nᴴ).PosSemidef := by
  have e : (M • (1 : Matrix (Fin n) (Fin n) ℂ)) - N * Nᴴ =
      (M - fr N) • (1 : Matrix (Fin n) (Fin n) ℂ) + (fr N • (1 : Matrix (Fin n) (Fin n) ℂ) - N * Nᴴ) := by
    rw [sub_smul]; abel
  rw [e]
  exact (psd_rsmul Matrix.PosSemidef.one (sub_nonneg.2 hM)).add (psd_fr N)
private theorem tr_push_algHom_eq_map_tr {X : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (h : (t • (1 : Matrix (Fin n) (Fin n) ℂ) - X * Xᴴ).PosSemidef) : fr X ≤ t * n := by
  have h1 := psd_trace h
  rw [trace_mul_conjTranspose, Complex.ofReal_re] at h1
  have h2 : ((t • (1 : Matrix (Fin n) (Fin n) ℂ)).trace).re = t * n := by
    rw [trace_smul, trace_one, Fintype.card_fin, Complex.smul_re, smul_eq_mul, Complex.natCast_re]
  linarith
end GlobalTheory.CompanionTheory.SuppBound
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SuppBound
theorem _root_.solution (hn : 0 < n) {x xi y yi d : Matrix (Fin n) (Fin n) ℂ} (hx1 : x * xi = 1) (hx2 : xi * x = 1)
    (hy1 : y * yi = 1) (hy2 : yi * y = 1) (hd1 : d * dᴴ = 1) (hd2 : dᴴ * d = 1) {s M : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hM : 1 ≤ M) (hc : x * xᴴ = s • (y * yᴴ) + (1 - s) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hA : fr (xi * d * yiᴴ) ≤ M) (hN : fr (yᴴ * dᴴ * x) ≤ M) :
    (fr y ≤ bnd M n ∧ fr yi ≤ bnd M n) ∨ (fr (yi * d * yiᴴ) ≤ n * cmp M n ∧ fr (yᴴ * dᴴ * y) ≤ n * cmp M n) := by
  have c1 := cancel_lemma hx1
  have c3 := cancel_lemma hy1
  have c4 := cancel_lemma hy2
  have c5 := cancel_lemma hd1
  have c6 := cancel_lemma hd2
  have hy1' : yiᴴ * yᴴ = 1 := by rw [← conjTranspose_mul, hy1, conjTranspose_one]
  have hy2' : yᴴ * yiᴴ = 1 := by rw [← conjTranspose_mul, hy2, conjTranspose_one]
  have hx1' : xiᴴ * xᴴ = 1 := by rw [← conjTranspose_mul, hx1, conjTranspose_one]
  have c7 := cancel_lemma hy1'
  have c8 := cancel_lemma hy2'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfry := fr_nonneg y
  have hfryi := fr_nonneg yi
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have G1 : (1 - s) * fr y ≤ M := by
    have e : (yᴴ * dᴴ * x) * (yᴴ * dᴴ * x)ᴴ =
        s • ((yᴴ * dᴴ * y) * (yᴴ * dᴴ * y)ᴴ) + (1 - s) • (yᴴ * yᴴᴴ) := by
      have e0 : (yᴴ * dᴴ * x) * (yᴴ * dᴴ * x)ᴴ = yᴴ * dᴴ * (x * xᴴ) * d * y := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
      rw [e0, hc]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, mul_assoc, c6]
    have t := congrArg Matrix.trace e
    rw [trace_mul_conjTranspose, trace_add, trace_smul, trace_smul, trace_mul_conjTranspose,
      trace_mul_conjTranspose, fr_conjTranspose] at t
    have t' := congrArg Complex.re t
    simp only [Complex.ofReal_re, Complex.add_re, Complex.smul_re, smul_eq_mul] at t'
    nlinarith [mul_nonneg hs0 (fr_nonneg (yᴴ * dᴴ * y))]
  have G2 : fr yi ≤ M * (s * fr y + (1 - s) * n) := by
    have hdd : dᴴᴴ * dᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hd1
    have e1 : dᴴ * (x * (xi * d * yiᴴ)) = yiᴴ := by simp only [mul_assoc, c1, c6]
    have e2 : fr yi = fr (x * (xi * d * yiᴴ)) := by
      have h := trace_conj_unitary hdd (x * (xi * d * yiᴴ))
      rw [e1, trace_mul_conjTranspose, fr_conjTranspose] at h
      exact_mod_cast h
    have h3 := psd_trace (psd_sandwich (W := x) hA)
    rw [trace_mul_conjTranspose, Complex.ofReal_re, hc] at h3
    have h4 : ((M • (s • (y * yᴴ) + (1 - s) • (1 : Matrix (Fin n) (Fin n) ℂ))).trace).re =
        M * (s * fr y + (1 - s) * n) := by
      rw [trace_smul, trace_add, trace_smul, trace_smul, trace_mul_conjTranspose, trace_one, Fintype.card_fin]
      simp only [Complex.smul_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re, smul_eq_mul]
    rw [e2]
    linarith
  by_cases hcase : 1 ≤ 2 * n * (1 - s)
  · left
    have hy : fr y ≤ 2 * M * n := by
      nlinarith [mul_le_mul_of_nonneg_left hcase hfry,
        mul_le_mul_of_nonneg_left G1 (by positivity : (0 : ℝ) ≤ 2 * n)]
    have hyi : fr yi ≤ M * (2 * M * n + n + 1) := by
      have a1 : s * fr y ≤ fr y := by nlinarith
      have a2 : (1 - s) * n ≤ n := by nlinarith
      have a3 : M * (s * fr y + (1 - s) * n) ≤ M * (2 * M * n + n + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hM0
      linarith
    have hMn : 0 ≤ M * n := mul_nonneg hM0 (by positivity)
    have hb1 : 0 ≤ M * (2 * M * n + n + 1) := mul_nonneg hM0 (by nlinarith)
    unfold bnd
    constructor <;> nlinarith
  · right
    rw [not_le] at hcase
    have hs : 1 / 2 ≤ s := by nlinarith [mul_le_mul_of_nonneg_right hn1 (sub_nonneg.2 hs1)]
    have hQ : (d * (yiᴴ * yi) * dᴴ).PosSemidef :=
      (posSemidef_conjTranspose_mul_self yi).mul_mul_conjTranspose_same d
    have hT : (fr yi • (y * yᴴ) - 1).PosSemidef := by
      have h := psd_conj (psd_fr yi) y
      convert h using 1
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_assoc, c3, hy1']
    have h1 : (M • (d * (yiᴴ * yi) * dᴴ) - x * xᴴ).PosSemidef := by
      have h := psd_conj (psd_le_lemma_2 hN) (d * yiᴴ)
      convert h using 1
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, mul_assoc, c3, c5, c7, hd1]
    have h2 : (M • (x * xᴴ) - d * (yiᴴ * yi) * dᴴ).PosSemidef := by
      have h := psd_conj (psd_le_lemma_2 hA) x
      convert h using 1
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, mul_assoc, c1, hx1']
    have h3 : (1 - s) * fr yi ≤ M ^ 2 * (n : ℝ) ^ 2 := by
      have a1 : (1 - s) * fr yi ≤ (1 - s) * (M * (s * fr y + (1 - s) * n)) :=
        mul_le_mul_of_nonneg_left G2 (by linarith)
      have a3 : M * s * ((1 - s) * fr y) ≤ M * s * M := mul_le_mul_of_nonneg_left G1 (mul_nonneg hM0 hs0)
      have a4 : (1 - s) * (1 - s) ≤ (1 - s) * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have a5 : M * ((1 - s) * (1 - s)) * n ≤ M * ((1 - s) * M) * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a4 hM0) (by positivity)
      have b1 : 0 ≤ M ^ 2 * s * (n - 1) := mul_nonneg (mul_nonneg (sq_nonneg M) hs0) (by linarith)
      have b2 : M ^ 2 * n ≤ M ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg M)
      nlinarith [a1, a3, a5, b1, b2]
    obtain ⟨hq1, hq2⟩ := cone_step (posSemidef_self_mul_conjTranspose y) hQ hT hc h1 h2 h3 hs hs1 hM
      (by positivity)
    constructor
    · have h := psd_conj hq2 yi
      have e : yi * ((M * (2 + M ^ 2 * (n : ℝ) ^ 2)) • (y * yᴴ)) * yiᴴ - yi * (d * (yiᴴ * yi) * dᴴ) * yiᴴ =
          (M * (2 + M ^ 2 * (n : ℝ) ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℂ) - (yi * d * yiᴴ) * (yi * d * yiᴴ)ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
          mul_assoc, c4, hy2']
      rw [e] at h
      have := tr_push_algHom_eq_map_tr h
      unfold cmp
      linarith
    · have h := psd_conj hq1 (yᴴ * dᴴ)
      have e : yᴴ * dᴴ * ((M * (2 + M ^ 2 * (n : ℝ) ^ 2)) • (d * (yiᴴ * yi) * dᴴ)) * (yᴴ * dᴴ)ᴴ -
          yᴴ * dᴴ * (y * yᴴ) * (yᴴ * dᴴ)ᴴ =
          (M * (2 + M ^ 2 * (n : ℝ) ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℂ) - (yᴴ * dᴴ * y) * (yᴴ * dᴴ * y)ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, mul_assoc, c6, c8, hy2, hy2']
      rw [e] at h
      have := tr_push_algHom_eq_map_tr h
      unfold cmp
      linarith
end GlobalTheory.CompanionTheory.SuppBound
