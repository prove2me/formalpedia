-- Prove2me | solution 1 for GlobalTheory.WeightZeroValue.keeps_upper
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:35:49.690813+00:00
-- url     : https://prove2.me/submissions/7896953e-888e-4ecb-a97a-5a705b2abe9a

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvectionEq
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_WeightZeroSectionValueConjPoint
import Theorems.hex_2b.hex_47.Thm_GlobalTheory_Frames_existsUnique_frChg
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_Frames_frChg_refl_and_comp
import Theorems.hex_7e.hex_87.Thm_GlobalTheory_NonDominant_exists_poly
import Theorems.hex_49.hex_8c.Thm_GlobalTheory_NonDominant_transvection_eq
import Theorems.hex_90.hex_c7.Thm_GlobalTheory_WeightZeroValue_keeps_only_lower
import Theorems.hex_ca.hex_5a.Thm_GlobalTheory_WeightZeroValue_only_det
import Theorems.hex_e4.hex_b0.Thm_GlobalTheory_WeightZeroValue_only_map
import Theorems.hex_18.hex_c9.Thm_GlobalTheory_WeightZeroValue_only_mul
import Theorems.hex_ad.hex_9c.Thm_GlobalTheory_WeightZeroValue_poly_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.WeightZeroValue
open GlobalTheory.Frames GlobalTheory.NonDominant Polynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
theorem solution {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0) {τ : E →+* ℂ} {i j : Fin (Dw.mult τ)} (hij : i < j)
    (r : ℂ) : Keeps σ f (only τ (Matrix.transvection i j r)) := by
  exact fun y y' hy' => by
    have hT : ∀ s : CAt σ, (Matrix.transvection i j (X : (CAt σ)[X])).map (eval s) = Matrix.transvection i j s :=
      fun s => by
        ext k m
        simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
          eval_add]
        split_ifs <;> simp
    have hsw : ∀ {R : Type} [CommRing R], IsUnit (Matrix.swap R i j).det := fun {R} _ =>
      (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (Matrix.swap_mul_self i j))
    have hTd : ∀ {R : Type} [CommRing R] (s : R), IsUnit (Matrix.transvection i j s).det := fun s => by
      rw [Matrix.det_transvection_of_ne _ _ hij.ne]; exact isUnit_one
    obtain ⟨P, hP⟩ := exists_poly hf y (only τ (Matrix.transvection i j X)) (only_det (hTd _))
    obtain ⟨w, hw, -⟩ := existsUnique_frChg E H Dw l Xo c _ y (only τ (Matrix.swap _ i j)) 1 (only_det hsw)
    obtain ⟨Q, hQ⟩ := exists_poly hf w (only τ (Matrix.transvection i j X)) (only_det (hTd _))
    simp only [only_map, hT] at hP hQ
    have hc := poly_const P Q (fun s hs => by
      obtain ⟨B, hB, hBd, hBe⟩ := transvection_eq hij s hs
      obtain ⟨y₁, hy₁, -⟩ := existsUnique_frChg E H Dw l Xo c (CAt σ) w
        (only τ (Matrix.transvection i j (s⁻¹ : ℂ))) 1 (only_det (hTd _))
      have hBu : IsUnit B.det := by
        have := hTd s
        rw [← hBe, Matrix.det_mul] at this
        exact isUnit_of_mul_isUnit_left this
      obtain ⟨y₂, hy₂, -⟩ := existsUnique_frChg E H Dw l Xo c (CAt σ) y₁ (only (R := CAt σ) τ B) 1 (only_det hBu)
      have e3 := keeps_only_lower (σ := σ) hf hB (fun k => by
        rw [hBd k]; split_ifs <;> simp [hs]) y₁ y₂ hy₂
      have h1 := (frChg_refl_and_comp E H Dw l Xo c _ y w y₁).2 _ _ _ _ hw hy₁
      rw [only_mul (R := CAt σ) (Matrix.transvection i j (s⁻¹ : ℂ))] at h1
      have h2 := (frChg_refl_and_comp E H Dw l Xo c _ y y₁ y₂).2 _ _ _ _ h1 hy₂
      rw [only_mul (R := CAt σ) B, Units.val_one, _root_.mul_one, _root_.mul_one] at h2
      have e1 : evR Xo c f y₂ = P.eval s :=
        hP s y₂ ((congrArg (fun M => FrChg (only (R := CAt σ) τ M) 1 y y₂) hBe).mp h2)
      have e2 : evR Xo c f y₁ = Q.eval (s⁻¹ : ℂ) := hQ _ y₁ hy₁
      exact e1.symm.trans (e3.trans e2)) r
    have h0 := hP 0 y (by
      have : only τ (Matrix.transvection i j (0 : CAt σ)) = fun _ => 1 := by simp [only]
      rw [this]
      exact (frChg_refl_and_comp E H Dw l Xo c _ y y y).1)
    exact (hP r y' hy').trans (hc.trans h0.symm)
