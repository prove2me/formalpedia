-- Prove2me | solution 1 for GlobalTheory.HeckeScal.rigIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:53:53.12073+00:00
-- url     : https://prove2.me/submissions/de63b7cf-516d-4acf-ab1d-28be07280411

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_48.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelSumEqCardTorsionMulTraceStatement
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKernelOfGeometricFibresReducedBaseStatement
import Definitions.hex_d7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatioLocalFunctionsGeometricFibreDescendsBaseStatement
import Definitions.hex_b4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionGeneratesOfNowhereZero
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_80.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRigidifiedThetaIsoBaseChangeStatement
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedMulPullbackCommutesBaseChangeStatement
import Definitions.hex_22.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValuePulledBackAlongGroupMapStatement
import Definitions.hex_eb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslationCommutesCanonicalBaseChangeMapStatement
import Definitions.hex_bf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZeroStatement
import Definitions.hex_49.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PulledBackLocalFunctionEqMulOfValuesStatement
import Definitions.hex_c3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsChartPulledBackFunctionNeZeroOfValueStatement
import Definitions.hex_35.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PullConstantToPointEqRingImageStatement
import Definitions.hex_a9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarHeckeTraceThetaGeneratorFamily
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_20.hex_be.Thm_GlobalTheory_HeckeFrCompare_gx_ext
import Theorems.hex_bd.hex_f0.Thm_GlobalTheory_ThetaTrace_val_rigT
import Theorems.hex_32.hex_da.Thm_GlobalTheory_ThetaTraceBC_isPullback_whisk
import Theorems.hex_2d.hex_84.Thm_GlobalTheory_ThetaTraceBC_origin_whisk
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_ThetaTraceBC_snd_comm
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_1c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen_pull
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_98.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of_pull
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.ThetaTraceBC
section General
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A}
variable {Y Y' : Scheme.{0}} {x x' : Y ⟶ S} {w w' : Y' ⟶ S} {σ : Over.mk w ⟶ Over.mk x} {σ' : Over.mk w' ⟶ Over.mk x'}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk w ⊗ A).left ⟶ (Over.mk w' ⊗ A).left}
theorem isRigIso_pull {k : ℤ} (hσ : (σ'.left : Y' ⟶ Y) = σ.left) (hΨ : Ψ' ≫ (σ' ▷ A).left = (σ ▷ A).left ≫ Ψ)
    (h0 : Ψ' ≫ (fst (Over.mk w') A).left = (fst (Over.mk w) A).left) {β : LB.Gen (isoLB A L Ψ k)}
    (hβ : IsRigIso A L Ψ k β) : ∃ β', IsRigIso A L Ψ' k β' ∧ ∀ {Z : Scheme.{0}} (r : Z ⟶ (Over.mk w ⊗ A).left) (z : Z)
      {J}, Good L.L z J → val β' r z J = val β (r ≫ (σ ▷ A).left) z J := by
  have e : ∀ i, isoφ A Ψ' i = (σ ▷ A).left ≫ isoφ A Ψ i := by
    intro i; fin_cases i
    · exact (by rw [← Over.comp_left, whiskerRight_snd] :
        (snd (Over.mk w) A).left = (σ ▷ A).left ≫ (snd (Over.mk x) A).left)
    · exact snd_comm hΨ
  obtain ⟨β', g, H⟩ := exists_gen_pull (L := L.L) _ ![k, -1] β (σ ▷ A).left _ e
  refine ⟨β', ⟨⟨h0, ?_⟩, g hβ.2.1, corr_of_val L.isLB fun z J hJ => ?_⟩, fun r z J hJ => val_of_pull e H r z hJ⟩
  · refine (isPullback_whisk σ').hom_ext ?_ ?_
    · rw [Category.assoc, hΨ, ← Category.assoc, origin_whisk, Category.assoc, hβ.1.2, origin_whisk, hσ]
    · rw [Category.assoc, h0, ptSecT, ptSecT, lift_l_fst, lift_l_fst]; rfl
  · have a := val_corr hJ hβ.2.2 (σ.left : Y' ⟶ Y)
    rw [val_pull hJ, val_mul hJ] at a
    refine (val_pull hJ _ _ _).trans ((val_of_pull e H _ z hJ).trans ?_)
    refine (congrArg (fun q => val β q z J) ((Category.assoc _ _ _).trans ((Category.id_comp _).trans
      (origin_whisk σ)))).trans (a.trans (Eq.trans ?_ (val_mul hJ _ _ _).symm))
    have w₁ : (σ.left : Y' ⟶ Y) ≫ x = 𝟙 Y' ≫ w := (Over.w σ).trans (Category.id_comp _).symm
    have w₂ : (σ.left : Y' ⟶ Y) ≫ x' = 𝟙 Y' ≫ w' := hσ ▸ (Over.w σ').trans (Category.id_comp _).symm
    refine congrArg₂ (· * ·) ((val_rigT (Over.mk x) _ _ z hJ).trans (Eq.trans ?_ (val_rigT (Over.mk w) _ _ z hJ).symm))
      ((val_rigT (Over.mk x') _ _ z hJ).trans (Eq.trans ?_ (val_rigT (Over.mk w') _ _ z hJ).symm))
    · exact congrArg (fun q => val (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rig q z J ^ k) w₁
    · exact congrArg (fun q => val (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rig q z J ^ (-1 : ℤ)) w₂
end General
end GlobalTheory.ThetaTraceBC
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaTraceBC
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeckeEx
theorem exists_isRigIso_baseChange : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {T Ω : Type} [CommRing T] [CommRing Ω] (χ : T →+* Ω) {x x' : Sp T ⟶ Xo.X} {x₁ x₁' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {Ψ₁ : Gx x₁ ⟶ Gx x₁'} {pm : Gx x₁ ⟶ Gx x} {pm' : Gx x₁' ⟶ Gx x'} {k : ℤ} {β : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ k)}, IsCan χ pm → IsCan χ pm' → Ψ₁ ≫ pm' = pm ≫ Ψ → Ψ₁ ≫ (fst (Over.mk x₁') Xo.univ.t.G).left = (fst (Over.mk x₁) Xo.univ.t.G).left → IsRigIso Xo.univ.t.G Xo.univ.t.PP Ψ k β → ∃ β₁ : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ₁ k), IsRigIso Xo.univ.t.G Xo.univ.t.PP Ψ₁ k β₁ ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx x₁) (z : Z) (J : (Z ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι), Good Xo.univ.t.PP.L z J → val β₁ r z J = val β (r ≫ pm) z J := by
  intro E _ _ _ H Dw l Xo T Ω _ _ χ x x' x₁ x₁' Ψ Ψ₁ pm pm' k β hc hc' hΨ h0 hβ
  let σ : (Over.mk x₁ : Over Xo.X) ⟶ Over.mk x := Over.homMk (spMap χ) hc.1.symm
  let σ' : (Over.mk x₁' : Over Xo.X) ⟶ Over.mk x' := Over.homMk (spMap χ) hc'.1.symm
  have epm : pm = (σ ▷ Xo.univ.t.G).left := GlobalTheory.HeckeFrCompare.gx_ext
    (by rw [hc.2.2, ← Over.comp_left, whiskerRight_fst]; rfl) (by rw [hc.2.1, ← Over.comp_left, whiskerRight_snd])
  have epm' : pm' = (σ' ▷ Xo.univ.t.G).left := GlobalTheory.HeckeFrCompare.gx_ext
    (by rw [hc'.2.2, ← Over.comp_left, whiskerRight_fst]; rfl) (by rw [hc'.2.1, ← Over.comp_left, whiskerRight_snd])
  obtain ⟨β₁, h₁, hv⟩ := isRigIso_pull (σ := σ) (σ' := σ') rfl (by rw [← epm, ← epm']; exact hΨ) h0 hβ
  exact ⟨β₁, h₁, fun Z r z J hJ => by rw [hv r z hJ, ← epm]⟩
end GlobalTheory.HeckeEx
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_rigidified_theta_iso_base_change : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {T Ω : Type} [CommRing T] [CommRing Ω] (χ : T →+* Ω) {x x' : Sp T ⟶ Xo.X} {x₁ x₁' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {Ψ₁ : Gx x₁ ⟶ Gx x₁'} {pm : Gx x₁ ⟶ Gx x} {pm' : Gx x₁' ⟶ Gx x'} {k : ℤ} {β : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ k)}, IsCan χ pm → IsCan χ pm' → Ψ₁ ≫ pm' = pm ≫ Ψ → Ψ₁ ≫ (fst (Over.mk x₁') Xo.univ.t.G).left = (fst (Over.mk x₁) Xo.univ.t.G).left → IsRigIso Xo.univ.t.G Xo.univ.t.PP Ψ k β → ∃ β₁ : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ₁ k), IsRigIso Xo.univ.t.G Xo.univ.t.PP Ψ₁ k β₁ ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx x₁) (z : Z) (J : (Z ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι), Good Xo.univ.t.PP.L z J → val β₁ r z J = val β (r ≫ pm) z J := by
  first | exact @GlobalTheory.HeckeEx.exists_isRigIso_baseChange | exact GlobalTheory.HeckeEx.exists_isRigIso_baseChange | (intros; apply GlobalTheory.HeckeEx.exists_isRigIso_baseChange <;> assumption)
end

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeckeScal
theorem solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {T Ω : Type} [CommRing T] [CommRing Ω] (χ : T →+* Ω) {x x' : Sp T ⟶ Xo.X} {x₁ x₁' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {Ψ₁ : Gx x₁ ⟶ Gx x₁'} {pm : Gx x₁ ⟶ Gx x} {pm' : Gx x₁' ⟶ Gx x'} {k : ℤ} {β : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ k)}, IsCan χ pm → IsCan χ pm' → Ψ₁ ≫ pm' = pm ≫ Ψ → Ψ₁ ≫ (fst (Over.mk x₁') Xo.univ.t.G).left = (fst (Over.mk x₁) Xo.univ.t.G).left → IsRigIso Xo.univ.t.G Xo.univ.t.PP Ψ k β → ∃ β₁ : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ₁ k), IsRigIso Xo.univ.t.G Xo.univ.t.PP Ψ₁ k β₁ ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx x₁) (z : Z) (J : (Z ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι), Good Xo.univ.t.PP.L z J → val β₁ r z J = val β (r ≫ pm) z J := by
  exact GlobalTheory.T.exists_rigidified_theta_iso_base_change
