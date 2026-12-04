-- Prove2me | solution 1 for GlobalTheory.Frames.TestDescent.x_of_descended
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:19.954042+00:00
-- url     : https://prove2.me/submissions/b1dc459e-e2d5-437e-9f94-4f4f79fda66d

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFactorOpenImmersion
import Definitions.hex_1a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ModuliPointFromFgSubalgebra
import Definitions.hex_3d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFgSubalgebraDescAway
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMapStatement
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatricesStatement
import Definitions.hex_4b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePointStatement
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndCompStatement
import Definitions.hex_a2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChangeStatement
import Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRingStatement
import Definitions.hex_07.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniversalFrameTestRingStatement
import Definitions.hex_66.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniversalFrameClassifiesFramedPointsStatement
import Definitions.hex_c3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameEqOfBaseChangeInjectiveStatement
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointsGluePrincipalCoverStatement
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Theorems.hex_e6.hex_77.Thm_GlobalTheory_Frames_TestDescent_spec_comp_alg
import Theorems.hex_ba.hex_7a.Thm_GlobalTheory_Frames_TestDescent_algHom_eq_of_spec
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.Frames GlobalTheory.Frames.TestDescent
open GlobalTheory.FramedBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Frames.TestDescent
theorem _root_.solution {R A S₀ T₁ T : Type} [CommRing R] [CommRing A] [CommRing S₀] [CommRing T₁] [CommRing T]
    [Algebra c.F R] [Algebra c.F A] [Algebra c.F S₀] [Algebra c.F T₁] [Algebra c.F T]
    (xF : Sp S₀ ⟶ Xo.XF c) (j : Sp R ⟶ Xo.XF c) (y₀ : FrPt Xo c R) (hj : OpenChart j y₀)
    (κ : T₁ →ₐ[c.F] T) (hinj : Function.Injective κ) (lam₁ : S₀ →ₐ[c.F] T₁) (lam : S₀ →ₐ[c.F] T)
    (hlam : κ.comp lam₁ = lam) (ψ₁ : R →ₐ[c.F] T₁) (ψ : R →ₐ[c.F] T)
    (hψ₁ : spMap lam₁.toRingHom ≫ xF = spMap ψ₁.toRingHom ≫ j)
    (hψ : spMap lam.toRingHom ≫ xF = spMap ψ.toRingHom ≫ j)
    (π : R →ₐ[c.F] A) (a' : A →ₐ[c.F] T₁) (ha : (κ.comp a').comp π = ψ)
    (u : FrPt Xo c A) (hu : u.x = spMap π.toRingHom ≫ y₀.x) (v : FrPt Xo c T₁) (hv : FrMap a' u v) :
    v.x = spMap lam₁.toRingHom ≫ xF ≫ pullback.fst _ _ := by
  haveI := hj.1
  have e2 : κ.comp ψ₁ = ψ := by
    apply algHom_eq_of_spec
    refine (cancel_mono j).1 ?_
    rw [← hlam, spec_comp_alg _ κ, Category.assoc, hψ₁] at hψ
    rw [spec_comp_alg _ κ, Category.assoc]
    exact hψ
  have e3 : a'.comp π = ψ₁ := by
    refine AlgHom.ext fun t => hinj ?_
    have := AlgHom.congr_fun (ha.trans e2.symm) t
    exact this
  rw [hv.1, hu, ← Category.assoc, ← spec_comp_alg, e3, ← hj.2.1, ← Category.assoc,
      ← hψ₁, Category.assoc]
end GlobalTheory.Frames.TestDescent
