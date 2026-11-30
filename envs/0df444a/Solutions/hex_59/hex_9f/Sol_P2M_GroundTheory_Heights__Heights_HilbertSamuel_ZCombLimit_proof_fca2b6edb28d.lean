-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_proof_fca2b6edb28d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:42.796028+00:00
-- url     : https://prove2.me/submissions/ba25d6a1-5255-496f-b62a-44c2f71afaac

import Mathlib
import Definitions.hex_49.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZCombLimit
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_e0.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombLimit
import Theorems.hex_cb.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_isSmoothHerm_zcomb_int_fce43a6d54de
import Theorems.hex_36.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_fam_update_zcomb_int_f4c37690929a
import Theorems.hex_22.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_eq_famExt_of_position_487838e6a5eb
import Theorems.hex_90.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_exists_delta_248b51ab5785
import Theorems.hex_d8.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_famExt_div_4355e2b687de
import Theorems.hex_d1.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZCombLimit_genericFibre_79fe8007ebf5
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_fd.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_apply_175dede7bc86
import Theorems.hex_15.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_basis_49b303483717
import Theorems.hex_7d.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_snoc_zpow_be457e2d980a
import Theorems.hex_16.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_update_eq_snoc_8276b4e1bae1
import Theorems.hex_7f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_hermLine_eq_of_9e6d78ade988
import Theorems.hex_06.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_hermZpow_47ad9a4aea08
import Theorems.hex_af.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_tensor_ef70dcc84f59
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.Inter (famExt famExt_apply famExt_basis hermZpow hermLine_eq_of isSmoothHerm_tensor
  isSmoothHerm_hermZpow fam_update_eq_snoc fam_snoc_zpow)
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ZCombLimit
theorem _root_.solution (hM : MixedNumberPolynomial.Statement.{0}) : ZCombLimit.Statement := by
  classical
  intro K _ ι _ Ω _ _ y D A B II k hII hY hA hB ε hε
  set P := mCoordIdeal y with hPdef
  have hI := hII K ι

  have hfullA : ∀ m p : ℤ, II K ι P (D + 1) (fun _ => HermLine.zcomb A B m p) =
      famExt (II K ι) P (D + 1) ![A, B] (fun _ => ![(m : ℝ), (p : ℝ)]) := by
    intro m p
    have h := ZCombLimit.eq_famExt_of_position (J := II K ι) (P := P) IsSmoothHerm ![A, B]
      (HermLine.zcomb A B m p) ![(m : ℝ), (p : ℝ)] (Fin.forall_fin_two.mpr ⟨hA, hB⟩)
      (ZCombLimit.isSmoothHerm_zcomb_int hA hB m p)
      (fun L a hL => by simpa using ZCombLimit.fam_update_zcomb_int hI hY L hL a hA hB m p)
      Finset.univ (fun _ => 0)
    simpa using h

  obtain ⟨-, hadd⟩ := hM ℚ K ι (P.map (MvPolynomial.map (Int.castRingHom ℚ))) D
    (ZCombLimit.genericFibre hY).1 (ZCombLimit.genericFibre hY).2
  let Jg : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ := fun P' n L =>
    (GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ (P'.map (MvPolynomial.map (Int.castRingHom ℚ)))
      (fun j => (L j).a) : ℝ)
  have hzs : ∀ (bs : Fin D → K → ℤ) (j : Fin D) (c : ℤ) (x : K → ℤ),
      GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ)))
          (Function.update bs j (c • x)) =
        c * GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ)))
          (Function.update bs j x) := by
    intro bs j c x
    let φ : (K → ℤ) →+ ℤ := AddMonoidHom.mk' (fun x => GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ
      (P.map (MvPolynomial.map (Int.castRingHom ℚ))) (Function.update bs j x)) (fun x y => hadd bs j x y)
    exact (map_zsmul φ c x).trans (smul_eq_mul _ _)
  have hfullG : ∀ m p : ℤ, (genDeg P D (HermLine.zcomb A B m p).a : ℝ) =
      famExt Jg P D ![A, B] (fun _ => ![(m : ℝ), (p : ℝ)]) := by
    intro m p
    have hposition : ∀ (L : Fin D → HermLine ι) (a : Fin D), (∀ _ : Fin D, True) →
        Jg P D (Function.update L a (HermLine.zcomb A B m p)) =
          (![(m : ℝ), (p : ℝ)] : Fin 2 → ℝ) 0 * Jg P D (Function.update L a (![A, B] 0)) +
            (![(m : ℝ), (p : ℝ)] : Fin 2 → ℝ) 1 * Jg P D (Function.update L a (![A, B] 1)) := by
      intro L a _
      have hcomp : ∀ Z : HermLine ι, (fun j => (Function.update L a Z j).a) =
          Function.update (fun j => (L j).a) a Z.a := by
        intro Z
        funext j
        rcases eq_or_ne j a with rfl | h
        · simp
        · simp [Function.update_of_ne h]
      simp only [Jg, hcomp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have ha : (HermLine.zcomb A B m p).a = m • A.a + p • B.a := rfl
      rw [ha, hadd, hzs, hzs]
      push_cast
      ring
    have h := ZCombLimit.eq_famExt_of_position (J := Jg) (P := P) (fun _ => True) ![A, B]
      (HermLine.zcomb A B m p) ![(m : ℝ), (p : ℝ)] (fun _ => trivial) trivial hposition Finset.univ (fun _ => 0)
    simpa [Jg, genDeg] using h
  obtain ⟨δ₁, hδ₁, h₁⟩ := ZCombLimit.exists_delta (J := II K ι) (P := P) (n := D + 1) ![A, B] k ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := ZCombLimit.exists_delta (J := Jg) (P := P) (n := D) ![A, B] k ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p q hp hq hpq => ⟨?_, ?_⟩⟩
  · have ht : |(p : ℝ) / q| < δ₁ := by
      rw [abs_of_nonneg (by positivity)]
      exact hpq.trans_le (min_le_left _ _)
    have h := h₁ _ ht
    rw [← ZCombLimit.famExt_div ![A, B] k p q hq, ← hfullA] at h
    simpa using h
  · have ht : |(p : ℝ) / q| < δ₂ := by
      rw [abs_of_nonneg (by positivity)]
      exact hpq.trans_le (min_le_right _ _)
    have h := h₂ _ ht
    rw [← ZCombLimit.famExt_div ![A, B] k p q hq, ← hfullG] at h
    simpa [Jg, genDeg] using h
end ZCombLimit
end GroundTheory.Heights₂.Heights.HilbertSamuel
