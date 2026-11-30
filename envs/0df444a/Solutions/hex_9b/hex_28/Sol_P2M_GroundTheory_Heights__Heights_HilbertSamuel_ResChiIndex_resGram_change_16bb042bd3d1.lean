-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resGram_change_16bb042bd3d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:06:14.90605+00:00
-- url     : https://prove2.me/submissions/b74d8292-aaa3-4aee-b0bf-b025c42eaaca

import Mathlib
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_9e.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_mem_pts_170b56317785
import Theorems.hex_55.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuousOn_gramFun_26152b7f37be
import Theorems.hex_15.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_conj_resPt_80a7899a445f
import Theorems.hex_c4.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_resPt_584ad6e85ad5
import Theorems.hex_49.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_gramFun_smul_d9b70ec9ce8f
import Theorems.hex_2b.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_pairVal_eq_conj_95d107edde49
import Theorems.hex_4e.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_resPt_mem_pts_b99301076792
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
theorem _root_.solution (d : HSMDatum D Ω κ) {n r : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ}
    (hb : ∀ k, ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b k = map (Int.castRingHom ℚ) f)
    (c : Fin r → MvPolynomial (Ix κ) ℚ) (T : Matrix (Fin r) (Fin r) ℚ)
    (hc : ∀ k, ∀ z ∈ pts (coordIdeal ℤ d.x), secFun (c k) z = ∑ l, (T k l : ℂ) * secFun (b l) z) :
    resGram d n c = T.map (Rat.cast : ℚ → ℝ) * resGram d n b * (T.map (Rat.cast : ℚ → ℝ)).transpose := by

  have hpt : ∀ z ∈ pts (coordIdeal ℤ d.x), ∀ k l, pairVal d.m n (c k) (c l) z =
      ∑ i, ∑ j, ((T k i * T l j : ℚ) : ℂ) * pairVal d.m n (b i) (b j) z := by
    intro z hz k l
    have e1 : ∀ p q : MvPolynomial (Ix κ) ℚ, pairVal d.m n p q z =
        secFun p z * starRingEnd ℂ (secFun q z) / ((d.m.ρ z ^ (2 * n) : ℝ) : ℂ) := fun p q => rfl
    simp only [e1, hc k z hz, hc l z hz, map_sum, map_mul, map_ratCast, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_div]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring

  have hprob := d.vol.1
  have hpv : ∀ i j, pairVal d.m n (b i) (b j) = fun z =>
      starRingEnd ℂ (starRingEnd ℂ (secFun (b i) z) * secFun (b j) z * (wgt d.m n z : ℂ)) :=
    fun i j => funext (ResSym.pairVal_eq_conj d.m n (b i) (b j))
  have hcont : ∀ i j, ContinuousOn (pairVal d.m n (b i) (b j)) {0}ᶜ := fun i j => by
    rw [hpv]
    exact Complex.continuous_conj.comp_continuousOn (ResSym.continuousOn_gramFun d.smooth n (b i) (b j))
  have hdeg : ∀ i j, ∀ (a : ℂ) z, a ≠ 0 → pairVal d.m n (b i) (b j) (a • z) = pairVal d.m n (b i) (b j) z :=
    fun i j a z ha => by
      rw [hpv]
      simp only
      rw [ResSym.gramFun_smul (hb i) (hb j) a z ha]
  have hint1 : ∀ i j, Integrable (fun y => pairVal d.m n (b i) (b j) (resPt d y)) d.dV := fun i j =>
    integrableOn_univ.1 ((ResSym.continuous_degZero_resPt d (hcont i j) (hdeg i j)).continuousOn.integrableOn_compact
      isCompact_univ)
  have hint2 : ∀ i j, Integrable (fun y => pairVal d.m n (b i) (b j) (conjPt (resPt d y))) d.dV := fun i j =>
    integrableOn_univ.1
      ((ResSym.continuous_degZero_conj_resPt d (hcont i j) (hdeg i j)).continuousOn.integrableOn_compact
        isCompact_univ)
  have hsum : ∀ (g : d.R.X → Ix κ → ℂ), (∀ y, g y ∈ pts (coordIdeal ℤ d.x)) →
      (∀ i j, Integrable (fun y => pairVal d.m n (b i) (b j) (g y)) d.dV) → ∀ k l,
      ∫ y, pairVal d.m n (c k) (c l) (g y) ∂d.dV =
        ∑ i, ∑ j, ((T k i * T l j : ℚ) : ℂ) * ∫ y, pairVal d.m n (b i) (b j) (g y) ∂d.dV := by
    intro g hg hgi k l
    rw [integral_congr_ae (Filter.Eventually.of_forall fun y => hpt _ (hg y) k l),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hgi i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hgi i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  ext k l
  rw [show resGram d n c k l = (1 / 2) * ((∫ y, pairVal d.m n (c k) (c l) (resPt d y) ∂d.dV).re +
      (∫ y, pairVal d.m n (c k) (c l) (conjPt (resPt d y)) ∂d.dV).re) from rfl,
    hsum (resPt d) (ResSym.resPt_mem_pts d) hint1,
    hsum (fun y => conjPt (resPt d y)) (fun y => ResSym.conjPt_mem_pts (ResSym.resPt_mem_pts d y)) hint2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp only [resGram, Complex.re_sum, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero,
    Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
