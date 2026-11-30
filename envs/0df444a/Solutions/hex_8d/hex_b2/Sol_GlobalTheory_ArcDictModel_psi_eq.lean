-- Prove2me | solution 1 for GlobalTheory.ArcDictModel.psi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:51:46.688954+00:00
-- url     : https://prove2.me/submissions/9056c85a-8dde-40ac-9528-a3914f319951

import Mathlib
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_AnalyticTorusPointBaseEqHolUnifEx
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_a9.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyOfFrameValues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcDictModel
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HostModel
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
namespace GlobalTheory.ArcDictModel
theorem _root_.solution (x : d.A.X) : ∃ j : PUnit → D₀.P.L.ι, (d.A.psi x : ℂ) =
    valAt' (Out.jFK (R := ℂ) ℂ) _ ((D₀.psi (d.eX x)).s j).val * d.u.fr (j PUnit.unit) (d.A.ct x) := by
  obtain ⟨i, hi⟩ := exists_chart_complexPoint D₀.P.isLB (d.u.ex (d.A.ct x)).left
  refine ⟨fun _ => i, ?_⟩
  rw [d.psi_val x (fun _ => i) hi, inv_mul_cancel_right₀ (d.u.fr_ne i _ hi)]
end GlobalTheory.ArcDictModel
