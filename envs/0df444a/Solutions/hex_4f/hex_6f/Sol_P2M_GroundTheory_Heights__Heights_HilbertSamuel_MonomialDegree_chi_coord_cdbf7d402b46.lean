-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_chi_coord_cdbf7d402b46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:06:28.770003+00:00
-- url     : https://prove2.me/submissions/0095d117-f3c9-4844-80f8-31fa0d65202a

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_95.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integrable_monoForm_488fe8fe78be
import Theorems.hex_2b.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_bGram_monoForm_8e33b7ead3be
import Theorems.hex_c1.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_isSecBasis_monoForm_c307c96b41f1
import Theorems.hex_e7.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_exists_change_0f8413f81c5b
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_24.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsSecBasis_card_eq
import Theorems.hex_ef.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_bGram_change
import Theorems.hex_39.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_realGram_eq
import Theorems.hex_75.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sum_adtEnum
import Theorems.hex_e8.hex_95.Thm_ReciprocityTheory_GeometryOfNumbersTheory_monoNormSq_pos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
variable {Ω : Type} [Field Ω] {D : ℕ}
variable [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
theorem _root_.solution {x : Ix (Fin (D + 1)) → Ω} (hx : coordIdeal ℤ x = ⊥) (n : ℕ) :
    chi x (fsMetric (Ix (Fin (D + 1)))) (gaussMeasure (Ix (Fin (D + 1)))) n = chiP D n := by
  classical
  have hM := isSecBasis_monoForm hx n
  have h : ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Ix (Fin (D + 1))) ℚ), IsSecBasis x n p.2 :=
    ⟨⟨_, monoForm D n⟩, hM⟩
  unfold chi
  rw [dif_pos h]
  have hp := h.choose_spec
  generalize h.choose = p at hp ⊢
  obtain ⟨r', b'⟩ := p
  have hp' : IsSecBasis x n b' := hp
  have hr : r' = (Finset.Nat.antidiagonalTuple (D + 1) n).card := hp'.card_eq.trans hM.card_eq.symm
  subst hr
  obtain ⟨A, hA, hdet⟩ := exists_change hx hp'
  have hG := bGram_change (μ := gaussMeasure (Ix (Fin (D + 1)))) (fun k => secFun (monoForm D n k))
    (fun k => secFun (b' k)) (wgt (fsMetric (Ix (Fin (D + 1)))) n) A (integrable_monoForm D n)
    (fun k => Filter.Eventually.of_forall (hA k))
  rw [bGram_monoForm] at hG
  have hw : (Height.totalWeight ℚ : ℝ) = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.cast_one]
  have hcast : A.map (Int.cast : ℤ → ℂ) = (A.map (Int.cast : ℤ → ℝ)).map Complex.ofRealHom := by
    rw [Matrix.map_map]
    congr 1
  have hR : realGram (K := ℚ) (fun _ => fsMetric (Ix (Fin (D + 1)))) (fun _ => gaussMeasure (Ix (Fin (D + 1))))
      n b' = A.map (Int.cast : ℤ → ℝ) * Matrix.diagonal (fun k => monoNormSq (adtEnum D n k)) *
        (A.map (Int.cast : ℤ → ℝ)).transpose := by
    have hC : A.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun k => ((monoNormSq (adtEnum D n k) : ℝ) : ℂ)) *
        (A.map (Int.cast : ℤ → ℂ)).transpose =
        (A.map (Int.cast : ℤ → ℝ) * Matrix.diagonal (fun k => monoNormSq (adtEnum D n k)) *
          (A.map (Int.cast : ℤ → ℝ)).transpose).map Complex.ofRealHom := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hcast,
        Matrix.diagonal_map (map_zero _)]
      rfl
    ext k l
    rw [realGram_eq, hG, hC, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
  have hdA : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have hdet' : (A.det : ℝ) ^ 2 = 1 := by exact_mod_cast hdet
  simp only [l2Degree, hw, div_one]
  rw [hR, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hdA]
  have hprod : (A.det : ℝ) * (∏ k, monoNormSq (adtEnum D n k)) * (A.det : ℝ) =
      ∏ k, monoNormSq (adtEnum D n k) := by
    linear_combination (∏ k, monoNormSq (adtEnum D n k)) * hdet'
  rw [hprod, Real.log_prod (fun k _ => (monoNormSq_pos (adtEnum D n k)).ne'), chiP,
    sum_adtEnum D n (fun a => Real.log (monoNormSq a))]
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
