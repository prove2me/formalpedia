-- Prove2me | solution 1 for GlobalTheory.TorusTangent.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:07:30.201145+00:00
-- url     : https://prove2.me/submissions/98df1349-2592-4c48-be8c-d176842ef574

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Theorems.hex_54.hex_63.Thm_GlobalTheory_TorusTangent_isLocalRing_dual
import Theorems.hex_92.hex_28.Thm_GlobalTheory_TorusTangent_existsUnique_tan
import Theorems.hex_16.hex_bc.Thm_GlobalTheory_TorusTangent_dlog_smul
import Theorems.hex_5a.hex_64.Thm_GlobalTheory_TorusTangent_b_zero_of_letBC
import Theorems.hex_c1.hex_e1.Thm_GlobalTheory_TorusTangent_dlog_of_letBC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
namespace GlobalTheory.TorusTangent
theorem _root_.solution : Out.GlobalFnsSt → ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (D₀ : Out.DegPre A), (∀ φ : D₀.X →+ A, ∃! ν : Out.GtPt D₀ (epsR A), GtTanR ν ∧ ν.b = Out.DegPre.zeroT D₀ (epsR A) ∧ (∀ (x : D₀.X) j, ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφT D₀ (epsR A) ν.b x) j → TrivSqZeroExt.snd (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) = TrivSqZeroExt.fst (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) * φ x)) ∧ (∀ (φ : D₀.X →+ A) (s : A) (ν ν' : Out.GtPt D₀ (epsR A)), GtTanR ν → ν.b = Out.DegPre.zeroT D₀ (epsR A) → (∀ (x : D₀.X) j, ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφT D₀ (epsR A) ν.b x) j → TrivSqZeroExt.snd (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) = TrivSqZeroExt.fst (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) * φ x) → GtComb ![s] ![ν] ν' → ν'.b = Out.DegPre.zeroT D₀ (epsR A) ∧ (∀ (x : D₀.X) j, ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφT D₀ (epsR A) ν'.b x) j → TrivSqZeroExt.snd (valR (A := DualNumber A) (𝟙 _) _ ((ν'.s x).s j).val) = TrivSqZeroExt.fst (valR (A := DualNumber A) (𝟙 _) _ ((ν'.s x).s j).val) * (s • φ) x)) ∧ ∀ (A' : Type) [CommRing A'] [IsDomain A'] [IsLocalRing A'] (D₁ : Out.DegPre A') (f : A →+* A') (p : Out.IsPullDeg f D₀ D₁) (φ : D₀.X →+ A) (ν : Out.GtPt D₀ (epsR A)) (ν₁ : Out.GtPt D₁ (epsR A')), ν.b = Out.DegPre.zeroT D₀ (epsR A) → (∀ (x : D₀.X) j, ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφT D₀ (epsR A) ν.b x) j → TrivSqZeroExt.snd (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) = TrivSqZeroExt.fst (valR (A := DualNumber A) (𝟙 _) _ ((ν.s x).s j).val) * φ x) → LetBC p ν ν₁ → ν₁.b = Out.DegPre.zeroT D₁ (epsR A') ∧ (∀ (x : D₁.X) j, ⊤ ≤ LB.wchart D₁.P.L (Out.DegPre.gtφT D₁ (epsR A') ν₁.b x) j → TrivSqZeroExt.snd (valR (A := DualNumber A') (𝟙 _) _ ((ν₁.s x).s j).val) = TrivSqZeroExt.fst (valR (A := DualNumber A') (𝟙 _) _ ((ν₁.s x).s j).val) * (fun x => f (φ (p.xe x))) x) := by
  intro _ A _ _ _ D₀
  have := isLocalRing_dual A
  refine ⟨fun φ => existsUnique_tan φ, fun φ s ν ν' _ hb hd h => dlog_smul φ s hb hd h, ?_⟩
  intro A' _ _ _ D₁ f p φ ν ν₁ hb hd h
  have := isLocalRing_dual A'
  exact ⟨b_zero_of_letBC p hb h, fun x => dlog_of_letBC p hb h x _ (hd _)⟩
end GlobalTheory.TorusTangent
