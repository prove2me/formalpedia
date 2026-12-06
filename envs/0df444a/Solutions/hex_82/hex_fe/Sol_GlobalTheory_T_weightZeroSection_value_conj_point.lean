-- Prove2me | solution 1 for GlobalTheory.T.weightZeroSection_value_conj_point
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:01:21.336866+00:00
-- url     : https://prove2.me/submissions/d53e4f62-3d12-469e-a966-1edf05eb3a37

import Mathlib
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_WeightZeroSectionValueConjPoint
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_0c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_WeightZeroSectionValueConjPointStatement
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_2b.hex_47.Thm_GlobalTheory_Frames_existsUnique_frChg
import Theorems.hex_00.hex_45.Thm_GlobalTheory_Frames_frBor_calculus
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_Frames_frChg_exists_unique
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_Frames_frChg_refl_and_comp
import Theorems.hex_97.hex_5a.Thm_GlobalTheory_NonDominant_evR_map
import Theorems.hex_7e.hex_87.Thm_GlobalTheory_NonDominant_exists_poly
import Theorems.hex_49.hex_8c.Thm_GlobalTheory_NonDominant_transvection_eq
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_WeightZeroValue_Keeps_mul
import Theorems.hex_2f.hex_38.Thm_GlobalTheory_WeightZeroValue_evR_bor
import Theorems.hex_7c.hex_29.Thm_GlobalTheory_WeightZeroValue_keeps_lower
import Theorems.hex_90.hex_c7.Thm_GlobalTheory_WeightZeroValue_keeps_only_lower
import Theorems.hex_ca.hex_5a.Thm_GlobalTheory_WeightZeroValue_only_det
import Theorems.hex_e4.hex_b0.Thm_GlobalTheory_WeightZeroValue_only_map
import Theorems.hex_18.hex_c9.Thm_GlobalTheory_WeightZeroValue_only_mul
import Theorems.hex_51.hex_22.Thm_GlobalTheory_WeightZeroValue_only_of_ne
import Theorems.hex_ef.hex_43.Thm_GlobalTheory_WeightZeroValue_only_self
import Theorems.hex_ad.hex_9c.Thm_GlobalTheory_WeightZeroValue_poly_const
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.WeightZeroValue
open GlobalTheory.Frames GlobalTheory.NonDominant Polynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
theorem keeps_upper {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0) {τ : E →+* ℂ} {i j : Fin (Dw.mult τ)} (hij : i < j)
    (r : ℂ) : Keeps σ f (only τ (Matrix.transvection i j r)) := fun y y' hy' => by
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
end GlobalTheory.WeightZeroValue
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.WeightZeroValue
open GlobalTheory.Frames GlobalTheory.NonDominant Polynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
theorem keeps_only {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0) {τ : E →+* ℂ}
    (M : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ) (hM : M.det ≠ 0) : Keeps σ f (only τ M) := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun M => Keeps σ f (only τ M)) M hM
    (fun d hd => ?_) (fun t => ?_) fun A B hA hB kA kB => ?_
  · rw [Matrix.det_diagonal] at hd
    exact keeps_only_lower hf (fun i j hij => Matrix.diagonal_apply_ne _ hij.ne) fun i => by
      rw [Matrix.diagonal_apply_eq]; exact Finset.prod_ne_zero_iff.1 hd i (Finset.mem_univ i)
  · rcases lt_or_gt_of_ne t.hij with h | h
    · exact keeps_upper hf h t.c
    · refine keeps_only_lower hf (fun k m hkm => ?_) fun k => ?_
      · rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hkm.ne,
          Matrix.single_apply_of_ne, add_zero]
        rintro ⟨rfl, rfl⟩
        exact absurd h (not_lt.2 hkm.le)
      · rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
          Matrix.single_apply_of_ne, add_zero]
        · exact one_ne_zero
        · rintro ⟨h1, h2⟩
          exact t.hij (h1.trans h2.symm)
  · rw [← only_mul]
    exact kA.mul kB (only_det hA.isUnit) (only_det hB.isUnit)
end GlobalTheory.WeightZeroValue
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.WeightZeroValue
open GlobalTheory.Frames GlobalTheory.NonDominant Polynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
theorem keeps_all {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0)
    (g : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ) (hg : ∀ τ, IsUnit (g τ).det) :
    Keeps σ f g := by
  classical
  have key : ∀ s : Finset (E →+* ℂ), Keeps σ f fun ρ => if ρ ∈ s then g ρ else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact keeps_lower hf (fun τ i j hij => by simp [Matrix.one_apply_ne hij.ne]) fun τ i => by simp
    | insert τ s hτ ih =>
      have := (keeps_only (σ := σ) hf (g τ) (hg τ).ne_zero).mul ih (only_det (hg τ)) fun ρ => by
        split_ifs
        · exact hg ρ
        · simp
      convert this using 2 with ρ
      by_cases h : ρ = τ
      · subst h; simp [only_self, hτ]
      · simp [only_of_ne _ h, h]
  simpa using key Finset.univ
end GlobalTheory.WeightZeroValue
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.WeightZeroValue
open GlobalTheory.Frames GlobalTheory.NonDominant Polynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
theorem evR_eq_of_same_point {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0) {y y' : FrPt Xo c (CAt σ)} (h : y'.x = y.x) :
    evR Xo c f y' = evR Xo c f y := by
  obtain ⟨g, s, hg, hzw⟩ := (frChg_exists_unique E H Dw l Xo c _ y y').1 h
  obtain ⟨z1, h1, -⟩ := existsUnique_frChg E H Dw l Xo c _ y g 1 hg
  obtain ⟨z2, h2, -⟩ := existsUnique_frChg E H Dw l Xo c _ z1 (fun _ => 1) s (fun _ => by simp)
  have h3 := (frChg_refl_and_comp E H Dw l Xo c _ y z1 z2).2 _ _ _ _ h1 h2
  simp only [Units.val_one, _root_.mul_one, _root_.one_mul] at h1 h3
  have e : z2 = y' := (existsUnique_frChg E H Dw l Xo c _ y g s hg).unique h3 hzw
  let t : Ix Dw → (CAt σ)ˣ := fun i => match i with
    | none => s
    | some _ => 1
  rw [← e, evR_bor (t := t) hf (((frBor_calculus E H Dw l Xo c _ z1 z2 z2).1 t).2
    ⟨fun _ => 1, fun τ i j hij => Matrix.one_apply_ne hij.ne, fun τ i => Matrix.one_apply_eq i, h2⟩)]
  exact keeps_all hf g hg y z1 h1
end GlobalTheory.WeightZeroValue
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.WeightZeroValue
open GlobalTheory.Frames GlobalTheory.NonDominant Polynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
theorem evR_conj : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (σ : c.F →+* ℂ) (τ : ℂ ≃+* ℂ), ∀ f ∈ sec Xo c 0 0, ∀ (y : FrPt Xo c (CAt σ)) (y' : FrPt Xo c (CAt ((τ : ℂ →+* ℂ).comp σ))), y'.x = spMap (τ : ℂ →+* ℂ) ≫ y.x → Formalism.L2.PjFree.toC (evR Xo c f y') = τ (Formalism.L2.PjFree.toC (evR Xo c f y)) := by
  intro E _ _ _ H D l Xo c σ τ f hf y y' h
  let φ : CAt σ →ₐ[c.F] CAt ((τ : ℂ →+* ℂ).comp σ) := { (τ : ℂ →+* ℂ) with commutes' := fun _ => rfl }
  obtain ⟨z, hz⟩ := FramedBaseChange.exists_frMap GlobalTheory.abelianSchemeLaws_all.1.secBaseChange E H D l Xo c _ _ φ y
  rw [evR_eq_of_same_point hf (h.trans hz.1.symm), evR_map hf φ hz]
  rfl
end GlobalTheory.WeightZeroValue
end
end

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
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (σ : c.F →+* ℂ) (τ : ℂ ≃+* ℂ), ∀ f ∈ sec Xo c 0 0, ∀ (y : FrPt Xo c (CAt σ)) (y' : FrPt Xo c (CAt ((τ : ℂ →+* ℂ).comp σ))), y'.x = spMap (τ : ℂ →+* ℂ) ≫ y.x → Formalism.L2.PjFree.toC (evR Xo c f y') = τ (Formalism.L2.PjFree.toC (evR Xo c f y)) := by
  first | exact @GlobalTheory.WeightZeroValue.evR_conj | exact GlobalTheory.WeightZeroValue.evR_conj | (intros; apply GlobalTheory.WeightZeroValue.evR_conj <;> assumption)
