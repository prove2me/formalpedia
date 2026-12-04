-- Prove2me | solution 1 for GlobalTheory.Discrepancy.KltAt.lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:18.441452+00:00
-- url     : https://prove2.me/submissions/cdd5b802-b3a6-4635-b069-4e094df8b492

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Theorems.hex_bd.hex_05.Thm_GlobalTheory_Discrepancy_DivOver_IsAt_through
import Theorems.hex_f0.hex_d8.Thm_GlobalTheory_Discrepancy_IsLogEqn_discrep_eq_neg
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh
open GlobalTheory GlobalTheory.Discrepancy
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
attribute [instance] DivOver.dvr
variable (p : X ⟶ Sp k) {n : ℕ}
variable {p} {Δ : X → ℚ} {η η' : RatForms p n} {x z : X} {m m' : ℕ} {g g' : X.functionFieldˣ}
  {E : DivOver p}
namespace GlobalTheory.Discrepancy
namespace KltAt
theorem _root_.solution (h : KltAt p n Δ x) (hz : z ⤳ x) (hE : E.IsAt z) : Δ z < 1 := by
  obtain ⟨η, m, g, -, hm, hg, h⟩ := h
  have := h E (hE.through hz)
  rw [hg.discrep_eq_neg hm hz hE] at this
  linarith
end KltAt
end GlobalTheory.Discrepancy
