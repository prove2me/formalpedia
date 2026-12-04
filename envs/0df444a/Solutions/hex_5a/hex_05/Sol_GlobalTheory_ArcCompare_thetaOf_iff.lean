-- Prove2me | solution 1 for GlobalTheory.ArcCompare.thetaOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:40:28.118807+00:00
-- url     : https://prove2.me/submissions/5426ba98-8a0e-4261-9aca-2b73681f3e7f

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
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {A : Type} [CommRing A] [IsDomain A] {b : O →+* A} {a : ArcIn Dw l β A b}
  {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
namespace GlobalTheory.ArcCompare
theorem _root_.solution (th : a.D₀.P.L.Sec) (θ : LB.Sec W.t.PP.L) :
    ThetaOf W th θ ↔ ∃ (σ : Out.H0 W.P.U.LG.L 1) (θ' : LB.Sec W.P.U.LG.L), ThetaId W th σ ∧ SectionOfLineBundleOne σ θ' ∧ HEq θ θ' :=
  ⟨fun ⟨σ, fam, θ', h₁, h₂, h₃⟩ => ⟨σ, θ', ⟨fam, h₁, h₂⟩, h₃⟩, fun ⟨σ, θ', ⟨fam, h₁, h₂⟩, h₃⟩ => ⟨σ, fam, θ', h₁, h₂, h₃⟩⟩
end GlobalTheory.ArcCompare
