-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_abs_sub_le_b8dd13c6bf07
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:34:41.302324+00:00
-- url     : https://prove2.me/submissions/111828e5-3674-4f21-b09d-3582967f00b9

import Mathlib
import Definitions.hex_06.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockRealGramComparison
import Definitions.hex_d9.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionSup
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_85.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockRealGramComparison
import Theorems.hex_4c.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_pairValH_conjPt_c87d5766c741
import Theorems.hex_82.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_blockGram_symm_e5e796bf486a
import Theorems.hex_5d.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_blockCGram_isHermitian_6f035b0fcfd3
import Theorems.hex_81.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_quad_gram_4efba6510f83
import Theorems.hex_bf.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_eval_comb_8a628f5f644d
import Theorems.hex_89.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_isMultiHomog_comb_30d16fe53d73
import Theorems.hex_02.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_re_det_le_of_quad_a065a1257244
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_39.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockPt_mem_f2a69c99b67e
import Theorems.hex_d1.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_mem_mcPts_311f65fbc8d3
import Theorems.hex_72.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_finrank_secM_0547973c8109
import Theorems.hex_73.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_integrable_blockPt_fa812dea64e2
import Theorems.hex_c9.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_pairValH_continuousOn_03a268ed72b8
import Theorems.hex_79.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_pairValH_torus_1bd71faf5c52
import Theorems.hex_b1.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_MCDet_re_det_nonneg_2ff552c1453c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockRealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockRealGramComparison
theorem _root_.solution (hR : BlockResolutionSupBound.Statement) (d : HSMBlockDatum D K ι Ω) :
    ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ n : ℕ, 1 ≤ n →
      |blockChi d n - blockCChi d n| ≤
        (finrank ℤ (secM d.y (blockDeg d.k₀ n)) : ℝ) * (Real.log 2 + Real.log Kc + D * Real.log n) := by
  classical
  obtain ⟨C, hC⟩ := hR D K ι Ω d
  refine ⟨max (C ^ 2) 1, le_max_right _ _, fun n hn => ?_⟩
  set Kc := max (C ^ 2) 1 with hKc
  have hK1 : 1 ≤ Kc := le_max_right _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogK := Real.log_nonneg hK1
  have hlogn := Real.log_nonneg hn1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ Real.log 2 + Real.log Kc + D * Real.log n := by positivity
  have hprob := d.vol.1
  by_cases h : ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Σ k, ι k) ℚ), IsSecBasisM d.y d.k₀ n p.2
  swap
  · simp only [blockChi, blockCChi, dif_neg h, sub_zero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hL
  simp only [blockChi, blockCChi, dif_pos h]
  have hp := h.choose_spec
  generalize h.choose = p at hp ⊢
  obtain ⟨r, b⟩ := p
  have hb : IsSecBasisM d.y d.k₀ n b := hp
  rw [SupBoundCount.finrank_secM hb]
  choose f hf hbf using hb.1
  have hbe : b = fun j => map (Int.castRingHom ℚ) (f j) := funext hbf
  subst hbe

  have hint := fun k l => SupBoundCount.integrable_blockPt d (SupBoundCount.pairValH_continuousOn d n (f k) (f l))
    (SupBoundCount.pairValH_torus d (hf k) (hf l))
  set G := blockCGram d n (fun j => map (Int.castRingHom ℚ) (f j)) with hG
  set H := blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) with hH
  set G₁ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun k l => ∫ x, pairValH d.A n (map (Int.castRingHom ℚ) (f k))
    (map (Int.castRingHom ℚ) (f l)) (conjPt (blockPt d x)) ∂d.dV with hG₁
  set Hc : Matrix (Fin r) (Fin r) ℂ := H.map (fun t : ℝ => (t : ℂ)) with hHc

  set I₁ : (Fin r → ℂ) → ℝ := fun c => ∫ x, (‖∑ k, conj (c k) * eval (blockPt d x) (map (Int.castRingHom ℂ) (f k))‖ /
    d.A.h (blockPt d x) ^ n) ^ 2 ∂d.dV with hI₁
  set I₂ : (Fin r → ℂ) → ℝ := fun c => ∫ x, (‖∑ k, conj (c k) *
    eval (conjPt (blockPt d x)) (map (Int.castRingHom ℂ) (f k))‖ / d.A.h (conjPt (blockPt d x)) ^ n) ^ 2 ∂d.dV
    with hI₂
  have qG : ∀ c, star c ⬝ᵥ (G *ᵥ c) = ((I₁ c : ℝ) : ℂ) := fun c =>
    quad_gram d.dV d.A n f (blockPt d) G (fun _ _ => rfl) (fun k l => (hint k l).1) c
  have qG₁ : ∀ c, star c ⬝ᵥ (G₁ *ᵥ c) = ((I₂ c : ℝ) : ℂ) := fun c =>
    quad_gram d.dV d.A n f (fun x => conjPt (blockPt d x)) G₁ (fun _ _ => rfl) (fun k l => (hint k l).2) c

  have hHc2 : Hc = (1 / 2 : ℂ) • (G + G₁) := by
    ext k l
    have hc : G₁ k l = conj (G k l) := by
      simp only [hG₁, hG, Matrix.of_apply, blockCGram, ← integral_conj]
      congr 1
      funext x
      exact pairValH_conjPt d.A d.conjInv n (f k) (f l) _
    simp only [hHc, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, hc, smul_eq_mul]
    have hH' : H k l = (1 / 2) * ((G k l).re + (G₁ k l).re) := by
      simp only [hH, hG, hG₁, blockGram, blockCGram, Matrix.of_apply]
    rw [hH', hc, Complex.conj_re]
    apply Complex.ext <;> simp
  have qH : ∀ c, star c ⬝ᵥ (Hc *ᵥ c) = (((I₁ c + I₂ c) / 2 : ℝ) : ℂ) := by
    intro c
    rw [hHc2, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, qG, qG₁, smul_eq_mul]
    push_cast
    ring
  have hI₁0 : ∀ c, 0 ≤ I₁ c := fun c => integral_nonneg fun x => sq_nonneg _
  have hI₂0 : ∀ c, 0 ≤ I₂ c := fun c => integral_nonneg fun x => sq_nonneg _

  have hpow : ((n : ℝ) ^ ((D : ℝ) / 2)) ^ 2 = (n : ℝ) ^ D := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show (D : ℝ) / 2 * ((2 : ℕ) : ℝ) = (D : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hI₂le : ∀ c, I₂ c ≤ C ^ 2 * (n : ℝ) ^ D * I₁ c := by
    intro c
    set F : MRingOver ℂ ι := ∑ k, conj (c k) • map (Int.castRingHom ℂ) (f k) with hF
    have hFh : IsMultiHomog F (blockDeg d.k₀ n) := isMultiHomog_comb f _ hf
    have hL2 : blockL2NormComplex d n F ^ 2 = I₁ c := by
      rw [blockL2NormComplex, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _), hI₁]
      simp only [hF, eval_comb]
    have hpt : ∀ x, (‖∑ k, conj (c k) * eval (conjPt (blockPt d x)) (map (Int.castRingHom ℂ) (f k))‖ /
        d.A.h (conjPt (blockPt d x)) ^ n) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ D * I₁ c := by
      intro x
      have h1 := hC n hn F hFh _ (SupBoundCount.conjPt_mem_mcPts (SupBoundCount.blockPt_mem d x))
      rw [hF, eval_comb] at h1
      have h0 : 0 ≤ ‖∑ k, conj (c k) * eval (conjPt (blockPt d x)) (map (Int.castRingHom ℂ) (f k))‖ /
          d.A.h (conjPt (blockPt d x)) ^ n :=
        div_nonneg (norm_nonneg _) (pow_nonneg (d.A.pos _ (SupBoundCount.conjPt_mem_mcPts
          (SupBoundCount.blockPt_mem d x)).1).le _)
      calc _ ≤ (C * (n : ℝ) ^ ((D : ℝ) / 2) * blockL2NormComplex d n F) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = C ^ 2 * (n : ℝ) ^ D * I₁ c := by rw [mul_pow, mul_pow, hpow, hL2]
    have := integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      (integrable_const (μ := d.dV) (C ^ 2 * (n : ℝ) ^ D * I₁ c)) (Eventually.of_forall hpt)
    simpa [hI₂] using this

  have hGpsd : G.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (blockCGram_isHermitian d n _) fun c => by
      rw [qG]; exact Complex.zero_le_real.mpr (hI₁0 c)
  have hHcherm : Hc.IsHermitian := by
    refine Matrix.IsHermitian.ext fun k l => ?_
    simp only [hHc, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, hH, blockGram_symm]
  have hHcpsd : Hc.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHcherm fun c => by
      rw [qH]; exact Complex.zero_le_real.mpr (by have := hI₁0 c; have := hI₂0 c; positivity)
  have hKn : (1 : ℝ) ≤ Kc * (n : ℝ) ^ D := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ D := one_le_pow₀ hn1
    nlinarith
  have d1 := re_det_le_of_quad hGpsd hHcherm 2 fun c => by
    rw [qG, qH, Complex.ofReal_re, Complex.ofReal_re]
    linarith [hI₂0 c]
  have d2 := re_det_le_of_quad hHcpsd (blockCGram_isHermitian d n _) (Kc * (n : ℝ) ^ D) fun c => by
    rw [qG, qH, Complex.ofReal_re, Complex.ofReal_re]
    have h1 := hI₂le c
    have h2 := hI₁0 c
    have h3 : C ^ 2 * (n : ℝ) ^ D ≤ Kc * (n : ℝ) ^ D :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    nlinarith
  have hdet : Hc.det.re = H.det := by
    have := (RingHom.map_det Complex.ofRealHom H).symm
    rw [hHc]
    simp only [RingHom.mapMatrix_apply, Complex.ofRealHom_eq_coe] at this
    rw [show (H.map fun t : ℝ => (t : ℂ)) = H.map Complex.ofRealHom from rfl, this]
    simp
  rw [hdet] at d1 d2
  have hH0 : 0 ≤ H.det := by
    have := GroundTheory.Heights₂.Heights.MCDet.re_det_nonneg hHcpsd
    simp only [RCLike.re_to_complex] at this
    rwa [hdet] at this
  have hG0 : 0 ≤ G.det.re := by
    have := GroundTheory.Heights₂.Heights.MCDet.re_det_nonneg hGpsd
    simpa using this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rcases hH0.eq_or_lt with hz | hHpos
  ·
    have hGz : G.det.re = 0 := le_antisymm (by rw [← hz, mul_zero] at d1; exact d1) hG0
    rw [← hz, hGz, Real.log_zero, mul_zero, sub_self, abs_zero]
    exact mul_nonneg hr0 hL
  have hKn0 : 0 < Kc * (n : ℝ) ^ D := by linarith
  have hGpos : 0 < G.det.re := by
    by_contra hle
    push Not at hle
    have : (Kc * (n : ℝ) ^ D) ^ r * G.det.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have l1 : Real.log G.det.re ≤ r * Real.log 2 + Real.log H.det := by
    have := Real.log_le_log hGpos d1
    rwa [Real.log_mul (by positivity) hHpos.ne', Real.log_pow] at this
  have l2 : Real.log H.det ≤ r * (Real.log Kc + D * Real.log n) + Real.log G.det.re := by
    have := Real.log_le_log hHpos d2
    rwa [Real.log_mul (by positivity) hGpos.ne', Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
  have a1 := mul_nonneg hr0 hlog2
  have a2 := mul_nonneg hr0 (add_nonneg hlogK (mul_nonneg (Nat.cast_nonneg D) hlogn))
  rw [abs_le]
  constructor <;> nlinarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockRealGramComparison
