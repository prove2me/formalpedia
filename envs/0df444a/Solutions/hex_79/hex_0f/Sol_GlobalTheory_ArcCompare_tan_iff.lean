-- Prove2me | solution 1 for GlobalTheory.ArcCompare.tan_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:38:48.798139+00:00
-- url     : https://prove2.me/submissions/4d0d7fb5-a5e0-4aa1-8b1b-43ed7334bcb0

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_cf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LieIdentityArcWitnessIffStatement
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullbackStatement
import Definitions.hex_cd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMapStatement
import Definitions.hex_d5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentPointStatement
import Definitions.hex_ba.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamilyStatement
import Definitions.hex_72.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_ConstLie_exists_isPullGt
import Theorems.hex_2c.hex_ec.Thm_GlobalTheory_ConstLie_isZero_iff_zeroAlong
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_32.hex_0e.Thm_P2M_GlobalTheory_ConstLie_spMap_comp__3c46dab742c0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints hiding Wit WitBC
open GlobalTheory.ConstTan GlobalTheory.FormalPoint ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj MonObj
variable {A : Type} [CommRing A] [IsDomain A] {D₀ : Out.DegPre A}
namespace GlobalTheory.ArcCompare
theorem _root_.solution (ν : Out.GtPt D₀ (epsR A)) : GtTanR ν ↔ IsTanGt ν := by
  have sec : spMap (TrivSqZeroExt.fstHom A A A).toRingHom ≫ (epsR A).hom = 𝟙 (Sp A) :=
    (ConstLie.spMap_comp' _ _).trans (Spec.map_id _)
  let p₀ : Over.mk (𝟙 (Sp A)) ⟶ epsR A := Over.homMk _ sec
  obtain ⟨g₀, h₀⟩ := ConstLie.exists_isPullGt p₀ ν
  have e₁ : GtTanR ν ↔ ConstLie.ZeroAlong ν p₀ :=
    ⟨fun ⟨_, hz, hp⟩ => (ConstLie.isZero_iff_zeroAlong (ρ := p₀) hp).1 hz,
      fun hz => ⟨g₀, (ConstLie.isZero_iff_zeroAlong h₀).2 hz, h₀⟩⟩
  have o : (1 : Over.mk (𝟙 (Sp A)) ⟶ D₀.P.A).left = η[D₀.P.A].left := Category.id_comp _
  refine e₁.trans (and_congr ⟨fun h => (congrArg (fun q : Over.mk (𝟙 (Sp A)) ⟶ D₀.P.A => q.left) h).trans o,
    fun h => Over.OverMorphism.ext (h.trans o.symm)⟩ (forall_congr' fun x => ⟨fun H => ?_, fun H Z r z J hJ => ?_⟩))
  · exact corr_of_val D₀.P.isLB fun y J hJ => (val_pull hJ _ _ _).trans ((H _ _ y J hJ).trans (val_one _).symm)
  · exact (val_pull hJ _ _ _).symm.trans ((val_corr hJ H r).trans (val_one _))
end GlobalTheory.ArcCompare
