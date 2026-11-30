-- Prove2me | solution 1 for GlobalTheory.T.hostField_two_conjugate_places_over_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:59:50.01041+00:00
-- url     : https://prove2.me/submissions/ba83366b-321a-4ea4-8d28-1b1bad291f8c

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_f0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HostFieldTwoConjugatePlacesOverTwo
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HostFieldTwoConjugatePlacesOverTwoStatement
import Theorems.hex_2b.hex_ca.Thm_GlobalTheory_CharDepth_twoPlaces_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E), H.d = D.host.d → ∀ (p : ℕ) [Fact p.Prime], p ∈ D.host.small → UpperTheory.Depth.SplitAt H.d p ∧ UpperTheory.Depth.SplitPlaces p H D.R.f (D.host.vdH p) ∧ 0 ≤ D.host.vdH p ∧ D.host.vdH p ≤ vd2 D := by
  first | exact @GlobalTheory.CharDepth.twoPlaces_host | exact GlobalTheory.CharDepth.twoPlaces_host | (intros; apply GlobalTheory.CharDepth.twoPlaces_host <;> assumption)
end _root_.GlobalTheory.T
