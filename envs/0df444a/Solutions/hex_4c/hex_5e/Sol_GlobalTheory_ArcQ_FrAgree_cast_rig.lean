-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrAgree.cast_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:19:20.414391+00:00
-- url     : https://prove2.me/submissions/a27b1eac-e8a4-4024-b02d-f7edf0f9dec4

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
namespace GlobalTheory.ArcQ.FrAgree
theorem _root_.solution {S : Scheme.{0}} {G G' : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
    {L₁ L₂ : RigLB G} (h : L₁ = L₂) {L₁' L₂' : RigLB G'} (h' : L₁' = L₂') {F : G.left ⟶ G'.left}
    (he : eSec G ≫ F = 𝟙 _ ≫ eSec G') (w : LB.Iso L₁.L (L₁'.L.pull F)) (g : w.IsGen)
    (m : LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec G) (fun _ => 1)) L₁.rig
      (rigPullOf F (𝟙 _) he L₁'.L L₁'.rig)) (θ₁ : LB.Sec L₁.L) {θ₁' : LB.Sec L₁'.L} {θ₂' : LB.Sec L₂'.L}
    (hθ : HEq θ₂' θ₁')
    (H : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) j k, F (r z) ∈ L₁'.L.U j → r z ∈ L₁.L.U k →
      gs (r ≫ F) z _ (θ₁'.f j) = (gw w r z j k).val * gs r z _ (θ₁.f k)) :
    ∃ (w₂ : LB.Iso L₂.L (L₂'.L.pull F)) (θ₂ : LB.Sec L₂.L), w₂.IsGen ∧
      LB.Gen.Maps (LB.linCombIso w₂ (K := PUnit) (fun _ => eSec G) (fun _ => 1)) L₂.rig
        (rigPullOf F (𝟙 _) he L₂'.L L₂'.rig) ∧ HEq θ₂ θ₁ ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) j k, F (r z) ∈ L₂'.L.U j → r z ∈ L₂.L.U k →
        gs (r ≫ F) z _ (θ₂'.f j) = (gw w₂ r z j k).val * gs r z _ (θ₂.f k) := by
  subst h h'
  cases hθ
  exact ⟨w, θ₁, g, m, HEq.rfl, H⟩
end GlobalTheory.ArcQ.FrAgree
