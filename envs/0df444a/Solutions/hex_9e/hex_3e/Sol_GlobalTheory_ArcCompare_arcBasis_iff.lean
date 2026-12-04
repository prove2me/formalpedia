-- Prove2me | solution 1 for GlobalTheory.ArcCompare.arcBasis_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:45:58.848952+00:00
-- url     : https://prove2.me/submissions/edd8d819-f119-4f96-98cf-43a28c85bf11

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
import Theorems.hex_79.hex_0f.Thm_GlobalTheory_ArcCompare_tan_iff
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_ConstLie_main
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ConstTanFormal_main
import Theorems.hex_ec.hex_19.Thm_GlobalTheory_ConstTanRed_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_95.hex_57.Thm_GlobalTheory_Reg_ChartInhab_tan_iff
import Theorems.hex_0c.hex_e7.Thm_GlobalTheory_T_arc_witness_tangent_family
import Theorems.hex_29.hex_a6.Thm_GlobalTheory_T_arc_witness_tangent_point
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds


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
theorem _root_.solution [IsLocalRing A] [IsNoetherianRing A] (ρ : (E →+* ℂ) → (𝓞 E →+* A))
    (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR A)) :
    ArcBasis W ρ e ↔ ∀ τ, (letI := H.starRing; IsEigBasisGt a.oa (ρ τ) (e τ)) := by
  have hG := GlobalTheory.globalFns_holds
  have ex := ConstLie.main hG E H Dw l Xo c O β Y A b a χ W
  have eg := GlobalTheory.T.arc_witness_tangent_point hG E H Dw l Xo c O β Y A b a χ W
  have ba := fun t m e v => GlobalTheory.T.arc_witness_tangent_family hG E H Dw l Xo c O β Y A b a χ W t m e v _ fun _ => Iff.rfl
  constructor
  · rintro ⟨v, hv, h⟩ τ
    refine ⟨fun i => (tan_iff _).1 (((ex _).2 _ (hv τ i)).2 ((h τ).1 i).1),
      fun i => (eg _ _ _ (hv τ i)).2 ((h τ).1 i).2, fun ω ht he => ?_⟩
    obtain ⟨w, hw, -⟩ := (ex ω).1
    exact (ba (ρ τ) _ (e τ) (v τ) (hv τ) (h τ).1).1 (h τ).2 ω w hw (((ex _).2 _ hw).1 ((tan_iff _).2 ht))
      ((eg _ _ _ hw).1 he)
  · intro h
    choose v hv _ using fun τ k => (ex (e τ k)).1
    have h₁ := fun τ k => And.intro (((ex _).2 _ (hv τ k)).1 ((tan_iff _).2 ((h τ).1 k)))
      ((eg _ _ _ (hv τ k)).1 ((h τ).2.1 k))
    exact ⟨v, hv, fun τ => ⟨h₁ τ, (ba (ρ τ) _ (e τ) (v τ) (hv τ) (h₁ τ)).2 fun ν w hw ht he =>
      (h τ).2.2 ν ((tan_iff _).1 (((ex _).2 _ hw).2 ht)) ((eg _ _ _ hw).2 he)⟩⟩
end GlobalTheory.ArcCompare
