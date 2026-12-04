-- Prove2me | solution 1 for GlobalTheory.LogResCurv.mInt_nonpos_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:58.468484+00:00
-- url     : https://prove2.me/submissions/0f42e0a6-8288-4fb8-8e04-7a85b002b561

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphic
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Theorems.hex_fc.hex_06.Thm_GlobalTheory_LogResCurv_mInt_congr_null
import Theorems.hex_ac.hex_0f.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_mInt_nonpos
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResCurv
noncomputable section
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogResCurv
theorem _root_.solution [CompactSpace Y] [T2Space Y] (B : FinHolAtlas e Y) (Φ : Fin e → LocPot Y)
    (hΦ : ∀ i, IsPotential B (Φ i)) (hp : ∀ i, IsPsh B (Φ i)) (Z : Set Y)
    (hZ : ∀ j, volume ((B.chart j).target ∩ (B.chart j).symm ⁻¹' Z) = 0) {g : Y → ℝ} (hg : Continuous g)
    (h0 : ∀ x, x ∉ Z → g x ≤ 0) : mInt B Φ g ≤ 0 := by
  rw [mInt_congr_null B Φ Z hZ g (fun x => min (g x) 0) fun x hx => (min_eq_left (h0 x hx)).symm]
  exact TailBoundAlt.mInt_nonpos B Φ hΦ hp _ (hg.min continuous_const) fun _ => min_le_right _ _
end GlobalTheory.LogResCurv
