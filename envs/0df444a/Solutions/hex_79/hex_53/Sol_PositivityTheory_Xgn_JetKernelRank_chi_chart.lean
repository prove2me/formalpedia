-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.chi_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:27:52.153554+00:00
-- url     : https://prove2.me/submissions/a978787d-a768-4be2-a5ea-5fe22d84de2d

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_3a.hex_22.Thm_PositivityTheory_Xgn_JetKernelRank_second_jet_point
import Theorems.hex_96.hex_17.Thm_PositivityTheory_Xgn_JetKernelRank_val_left
import Theorems.hex_79.hex_8c.Thm_PositivityTheory_Xgn_JetKernelRank_val_right
import Theorems.hex_c4.hex_a1.Thm_PositivityTheory_Xgn_JetKernelRank_gm_unit
import Theorems.hex_89.hex_91.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_gm_unit
import Theorems.hex_d2.hex_4b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_val_scale
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
noncomputable section
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {k : Type} [Field k]
  {t : SAB H (Sp k)} {d : ℕ} (g : GermAt t (𝟙 (Sp k)) d) {R : Type} [CommRing R] [Algebra k R]
variable {K : Type} [Fintype K] {φ : K → ((t.G ⊗ t.G).left ⟶ t.G.left)} {ε : K → ℤ}
  (w : LB.Gen (LB.LinComb t.PP.L φ ε))
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution (c : 𝓞 E) (U : (Jet k (Fin 2 × Fin d) 3)ˣ)
    (h : LB.Gen.Corr t.PP.L _ _ _ _ (LB.mulGen t.PP.L _ _ _ _
      (LB.pullGen t.PP.L _ _ w (lift (jptG t _ d g.x 3 (0 : Fin 2)) (jptG t _ d g.x 3 (1 : Fin 2))).left)
      (peG t _ d g.x g.e 3 ![fun j => psIn d 3 ![0] (g.B.A.act c j), fun j => MvPolynomial.X ((1 : Fin 2), j)]))
      (scaleGenG t _ _ (unitΓ U) (peG t _ d g.x g.e 3
        ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d 3 ![1] (g.B.A.act (H.bar c) j)])))
    (a b : Fin d → R) (ha : ∀ i j, a i * a j = 0) (hb : ∀ i j, b i * b j = 0)
    (h₁ : ∀ j, ∑ i, rho g.B c j i • a i = 0) (h₂ : ∀ j, ∑ i, rho g.B (H.bar c) j i • b i = 0) :
    Chi w (cp g a ha) (cp g b hb) (th2 k a b ha hb U) := by
  intro T ρ z J hJ
  obtain ⟨j₀, j₁⟩ := second_jet_point g a b ha hb
  have e₀ := val_left g a b ha hb _ (g.B.A.const c) h₁ ρ hJ
  have e₁ := val_right g a b ha hb _ (g.B.A.const _) h₂ ρ hJ
  have e₂ := val_ros w (ρ ≫ hm (th2 k a b ha hb)) hJ (jptG t _ d g.x 3 (0 : Fin 2)) (jptG t _ d g.x 3 (1 : Fin 2))
  rw [Category.assoc, Category.assoc, j₀, j₁] at e₂
  have e := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) e₂ e₀)).symm.trans
    ((val_corr hJ h (ρ ≫ hm (th2 k a b ha hb)).left).trans
      ((GermB.val_scale t _ _ _ _ _ _ _ hJ).trans (congrArg₂ (· * ·) rfl e₁)))
  exact (congrArg Units.val (mul_right_cancel e)).trans (gm_unit U _ ρ z)
end PositivityTheory.Xgn.JetKernelRank
