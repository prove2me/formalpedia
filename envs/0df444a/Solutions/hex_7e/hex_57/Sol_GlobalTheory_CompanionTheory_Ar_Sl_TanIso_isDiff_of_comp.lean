-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TanIso.isDiff_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:05:24.055475+00:00
-- url     : https://prove2.me/submissions/bb04aa68-2034-4eaf-b945-5b91dd293341

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_55.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExpChartCoordinatesStatement
import Definitions.hex_7c.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierNormalFormStatement
import Definitions.hex_6f.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactorStatement
import Definitions.hex_aa.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionsFiniteDimStatement
import Definitions.hex_88.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSpaceEquivHolUnifStatement
import Definitions.hex_04.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogenyStatement
import Definitions.hex_de.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelComplexBaseChange
import Definitions.hex_bf.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0CompLinMap
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fd.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PFibreMahlerForms
import Definitions.hex_a3.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogeny
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_76.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformizationIsoTransfer
import Theorems.hex_a5.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TanIso_isTangent_comp
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e6.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PerGram_isDerivAt0_comp_linMap
import Theorems.hex_3a.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PerGram_isDerivAt0_of_isDiff
import Theorems.hex_2d.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PerGram_isHolTo_ex
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_91.hex_ad.Thm_GlobalTheory_FibreDeriv_isDerivAt0_comp
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_HomLinear_isTangent_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TanIso
open GlobalTheory.CompanionTheory.Ar.Flat.PerGram
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A']
namespace GlobalTheory.CompanionTheory.Ar.Sl.TanIso
theorem _root_.solution {M : LB A.left} {M' : LB A'.left} {g g' : ℕ} (u : HolUnif A M g) (u' : HolUnif A' M' g')
    (e : A' ≅ A) [IsMonHom e.hom] (F : (Fin g' → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hF : ∀ z, u.ex (F z) = u'.ex z ≫ e.hom)
    {c : Fin g' → ℂ} {v : epsR ℂ ⟶ A'} (ht : IsTangent v) (hd : u.IsDiff (F c) (v ≫ e.hom)) : u'.IsDiff c v := by
  have a0 := isDerivAt0_of_isDiff u (isTangent_comp e.hom ht) hd
  have a1 := isDerivAt0_comp_linMap (isHolTo_ex u) F a0
  have a2 := GlobalTheory.FibreDeriv.isDerivAt0_comp a1 e.inv.left
  have l₁ : (v ≫ e.hom).left ≫ e.inv.left = v.left := by
    rw [← Over.comp_left, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [l₁, show (fun z => (u.ex (F z)).left ≫ e.inv.left) = fun z => (u'.ex z).left from funext fun z => by
    rw [← Over.comp_left, hF, Category.assoc, e.hom_inv_id, Category.comp_id]] at a2
  exact fun U h f => a2.2 U h f
end GlobalTheory.CompanionTheory.Ar.Sl.TanIso
