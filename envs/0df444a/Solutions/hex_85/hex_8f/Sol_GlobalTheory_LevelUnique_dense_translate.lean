-- Prove2me | solution 1 for GlobalTheory.LevelUnique.dense_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:30:30.864323+00:00
-- url     : https://prove2.me/submissions/17134f0d-e7d7-4577-a386-505a4f0cd135

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
import Theorems.hex_a7.hex_ce.Thm_GlobalTheory_LevelUnique_exists_mul
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_ThetaScalar_eq_zero_of_germ
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_ThetaScalar_eq_zero_of_sval
import Theorems.hex_51.hex_65.Thm_GlobalTheory_ThetaScalar_exists_actVal
import Theorems.hex_0a.hex_c7.Thm_GlobalTheory_ThetaScalar_sval_eq_zero
import Theorems.hex_c9.hex_a6.Thm_GlobalTheory_ThetaScalar_translT_mul
import Theorems.hex_f5.hex_76.Thm_GlobalTheory_ThetaScalar_translT_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.LevelUnique
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits GlobalTheory.ThetaScalar
namespace GlobalTheory.LevelUnique
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} (hL : L.IsLB) {T : Over S}
    [IsIntegral (T ⊗ A).left] {m n : ℤ} (θ : ThetaGrp A L m T) {V : Type} {Z : Scheme.{0}} (z : Z)
    (r : V → (Z ⟶ (T ⊗ A).left)) (J₀ : (Z ⟶ A.left) → L.ι) (hJ₀ : Good L z J₀) (good : V → Prop)
    (s₀ : LB.Sec (LPow A L n T)) (hs : ∃ i, s₀.f i ≠ 0) (hg : ∀ v, secVal s₀ (r v) z J₀ ≠ 0 → good v)
    (dense : ∀ u : LB.Sec (LPow A L (m + n) T), (∀ v, secVal u (r v) z J₀ = 0) → ∀ j, u.f j = 0)
    (u : LB.Sec (LPow A L m T)) (hu : ∀ v, good v → secVal u (r v ≫ (translT A θ.pt).left) z J₀ = 0) (j) :
    u.f j = 0 := by
  obtain ⟨u', hu'⟩ := exists_actVal hL θ u
  obtain ⟨w, hw⟩ := exists_mul hL u' s₀
  have h0 := dense w fun v => by
    rw [hw _ _ z J₀ hJ₀]
    by_cases h : secVal s₀ (r v) z J₀ = 0
    · rw [h, MulZeroClass.mul_zero]
    · rw [hu' _ _ z J₀ hJ₀, hu v (hg v h), MulZeroClass.mul_zero, MulZeroClass.zero_mul]
  have h1 : ∀ j, u'.f j = 0 := eq_zero_of_sval (K := Fin 1) (φ := fun _ => (snd T A).left) (ε := fun _ => m) hL u'
    fun y J hJ => by
      have e : secVal w (𝟙 _) y J = 0 :=
        sval_eq_zero (K := Fin 1) (φ := fun _ => (snd T A).left) (ε := fun _ => m + n) w h0 _ y hJ
      rw [hw _ _ y J hJ] at e
      refine (mul_eq_zero.1 e).resolve_right fun e' => ?_
      obtain ⟨i, hi⟩ := hs
      exact hi (eq_zero_of_germ (K := Fin 1) (φ := fun _ => (snd T A).left) (ε := fun _ => n) s₀ y hJ e' i)
  refine eq_zero_of_sval (K := Fin 1) (φ := fun _ => (snd T A).left) (ε := fun _ => m) hL u (fun y J hJ => ?_) j
  have e := hu' _ (translT A θ.pt⁻¹).left y J hJ
  rw [← Over.comp_left, translT_mul, mul_inv_cancel, translT_one, Over.id_left] at e
  exact (Units.mul_right_eq_zero _).1 (e.symm.trans
    (sval_eq_zero (K := Fin 1) (φ := fun _ => (snd T A).left) (ε := fun _ => m) u' h1 _ y hJ))
end GlobalTheory.LevelUnique
