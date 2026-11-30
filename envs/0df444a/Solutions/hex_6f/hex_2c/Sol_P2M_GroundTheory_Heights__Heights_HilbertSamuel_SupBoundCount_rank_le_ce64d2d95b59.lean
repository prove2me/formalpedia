-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_rank_le_ce64d2d95b59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:57.830171+00:00
-- url     : https://prove2.me/submissions/af96e33c-8939-431e-b4d6-08894985e73d

import Mathlib
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Definitions.hex_46.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMinkowskiCount
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Theorems.hex_9e.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_sup_real_fbab1ce3d537
import Theorems.hex_45.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_gram_posDef_6b24d5629169
import Theorems.hex_d2.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_quad_inv_le_ad6c2f7c8106
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_1d.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockGram_eq_b69c7ce35372
import Theorems.hex_39.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockPt_mem_f2a69c99b67e
import Theorems.hex_ae.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_comb_im_6c9f613ffafe
import Theorems.hex_39.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_comb_re_c732c185b23b
import Theorems.hex_d1.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_mem_mcPts_311f65fbc8d3
import Theorems.hex_ed.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_pairRe_integrable_d2c504e6fe0c
import Theorems.hex_5f.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_sum_integral_d1865ed82616
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution (d : HSMBlockDatum D K ι Ω) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι)
    (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) (hli : LinearIndependent ℤ fun k => aeval d.y (f k))
    {c : ℝ} (hc : 0 < c)
    (hsup : ∀ F : MRing ι, IsMultiHomog F (blockDeg d.k₀ n) → ∀ z ∈ mcPts (mCoordIdeal d.y),
      ‖eval z (map (Int.castRingHom ℂ) F)‖ / d.A.h z ^ n ≤ c * blockL2Norm d n F) :
    (r : ℝ) ≤ 2 * c ^ 2 := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) := ⟨_, rfl⟩
  have hG : G.PosDef := hGdef ▸ gram_posDef d n f hf hli hc hsup
  have hGe : ∀ k l, G k l = (1 / 2) * ((∫ x, pairRe d.A n (f k) (f l) (blockPt d x) ∂d.dV) +
      ∫ x, pairRe d.A n (f k) (f l) (conjPt (blockPt d x)) ∂d.dV) := fun k l => by
    rw [hGdef]
    exact blockGram_eq d n f hf k l
  have hu : IsUnit G.det := hG.det_pos.ne'.isUnit
  have := d.vol.1
  have hr : (r : ℝ) = ∑ k, ∑ l, G⁻¹ k l * G l k * 1 := by
    have h1 := congrArg Matrix.trace (nonsing_inv_mul G hu)
    rw [trace_one, Fintype.card_fin] at h1
    rw [← h1]
    simp [trace, mul_apply]
  have hQ : ∀ a, 0 ≤ a ⬝ᵥ (G *ᵥ a) := fun a => by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg a
  have hpt : ∀ w ∈ mcPts (mCoordIdeal d.y),
      ∑ k, ∑ l, G⁻¹ k l * pairRe d.A n (f l) (f k) w * 1 ≤ 2 * c ^ 2 := by
    intro w hw
    set H := d.A.h w ^ n with hH
    have hH0 : 0 < H := pow_pos (d.A.pos w hw.1) n
    set x : Fin r → ℝ := fun k => (eval w (map (Int.castRingHom ℂ) (f k))).re / H with hx
    set y' : Fin r → ℝ := fun k => (eval w (map (Int.castRingHom ℂ) (f k))).im / H with hy'
    have hsum : ∑ k, ∑ l, G⁻¹ k l * pairRe d.A n (f l) (f k) w * 1 =
        x ⬝ᵥ (G⁻¹ *ᵥ x) + y' ⬝ᵥ (G⁻¹ *ᵥ y') := by
      simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [pairRe, hx, hy', hH, pow_mul']
      field_simp
    have hbd : ∀ a : Fin r → ℝ, ‖comb f a w‖ / H ≤ c * Real.sqrt (a ⬝ᵥ (G *ᵥ a)) := fun a => by
      rw [hGdef]
      exact sup_real d n f hf hc hsup a hw
    have hxa : ∀ a, (a ⬝ᵥ x) ^ 2 ≤ c ^ 2 * (a ⬝ᵥ (G *ᵥ a)) := by
      intro a
      have e : a ⬝ᵥ x = (comb f a w).re / H := by
        simp only [dotProduct, hx, comb_re, Finset.sum_div, mul_div_assoc]
      rw [e]
      have h1 : |(comb f a w).re| / H ≤ c * Real.sqrt (a ⬝ᵥ (G *ᵥ a)) :=
        le_trans (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hH0.le) (hbd a)
      have h0 : 0 ≤ |(comb f a w).re| / H := by positivity
      calc ((comb f a w).re / H) ^ 2 = (|(comb f a w).re| / H) ^ 2 := by rw [div_pow, div_pow, sq_abs]
        _ ≤ (c * Real.sqrt (a ⬝ᵥ (G *ᵥ a))) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = c ^ 2 * (a ⬝ᵥ (G *ᵥ a)) := by rw [mul_pow, Real.sq_sqrt (hQ a)]
    have hya : ∀ a, (a ⬝ᵥ y') ^ 2 ≤ c ^ 2 * (a ⬝ᵥ (G *ᵥ a)) := by
      intro a
      have e : a ⬝ᵥ y' = (comb f a w).im / H := by
        simp only [dotProduct, hy', comb_im, Finset.sum_div, mul_div_assoc]
      rw [e]
      have h1 : |(comb f a w).im| / H ≤ c * Real.sqrt (a ⬝ᵥ (G *ᵥ a)) :=
        le_trans (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hH0.le) (hbd a)
      have h0 : 0 ≤ |(comb f a w).im| / H := by positivity
      calc ((comb f a w).im / H) ^ 2 = (|(comb f a w).im| / H) ^ 2 := by rw [div_pow, div_pow, sq_abs]
        _ ≤ (c * Real.sqrt (a ⬝ᵥ (G *ᵥ a))) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = c ^ 2 * (a ⬝ᵥ (G *ᵥ a)) := by rw [mul_pow, Real.sq_sqrt (hQ a)]
    rw [hsum]
    have := quad_inv_le hG hxa
    have := quad_inv_le hG hya
    linarith
  have hI : ∀ k l, Integrable (fun x => pairRe d.A n (f l) (f k) (blockPt d x)) d.dV ∧
      Integrable (fun x => pairRe d.A n (f l) (f k) (conjPt (blockPt d x))) d.dV :=
    fun k l => pairRe_integrable d n (hf l) (hf k)
  have h1 := sum_integral d.dV (fun k l => G⁻¹ k l) (fun _ _ => 1)
    (fun k l x => pairRe d.A n (f l) (f k) (blockPt d x)) fun k l => (hI k l).1
  have h2 := sum_integral d.dV (fun k l => G⁻¹ k l) (fun _ _ => 1)
    (fun k l x => pairRe d.A n (f l) (f k) (conjPt (blockPt d x))) fun k l => (hI k l).2
  have hr' : (r : ℝ) = (1 / 2) *
      ((∑ k, ∑ l, G⁻¹ k l * (∫ x, pairRe d.A n (f l) (f k) (blockPt d x) ∂d.dV) * 1) +
        ∑ k, ∑ l, G⁻¹ k l * (∫ x, pairRe d.A n (f l) (f k) (conjPt (blockPt d x)) ∂d.dV) * 1) := by
    rw [hr, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hGe]
    ring
  rw [hr', h1, h2]
  have hint1 : Integrable (fun x => ∑ k, ∑ l, G⁻¹ k l * pairRe d.A n (f l) (f k) (blockPt d x) * 1) d.dV :=
    integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => (((hI k l).1.const_mul _).mul_const _)
  have hint2 : Integrable (fun x => ∑ k, ∑ l, G⁻¹ k l * pairRe d.A n (f l) (f k) (conjPt (blockPt d x)) * 1)
      d.dV :=
    integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => (((hI k l).2.const_mul _).mul_const _)
  have i1 : ∫ x, ∑ k, ∑ l, G⁻¹ k l * pairRe d.A n (f l) (f k) (blockPt d x) * 1 ∂d.dV ≤ 2 * c ^ 2 :=
    calc _ ≤ ∫ _, 2 * c ^ 2 ∂d.dV := integral_mono hint1 (integrable_const _) fun x => hpt _ (blockPt_mem d x)
      _ = 2 * c ^ 2 := by simp
  have i2 : ∫ x, ∑ k, ∑ l, G⁻¹ k l * pairRe d.A n (f l) (f k) (conjPt (blockPt d x)) * 1 ∂d.dV ≤ 2 * c ^ 2 :=
    calc _ ≤ ∫ _, 2 * c ^ 2 ∂d.dV := integral_mono hint2 (integrable_const _)
          fun x => hpt _ (conjPt_mem_mcPts (blockPt_mem d x))
      _ = 2 * c ^ 2 := by simp
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
