-- Prove2me | solution 1 for GlobalTheory.T.semipositive_iff_plurisubharmonic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:25:15.810586+00:00
-- url     : https://prove2.me/submissions/4a19679b-4cc3-4f4a-89a8-636659ca2d2b

import Mathlib
import Definitions.hex_ee.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveIffPlurisubharmonic
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_dc.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveIffPlurisubharmonicStatement
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_33.hex_9b.Thm_GlobalTheory_SemiposObj_semipos_onObj
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O A T _ _ => ∀ B : ℝ, 2 ≤ B → ∀ (u : Wt O.Y) (s : ℚ), IsRat O.Y u → 0 < s → Dominant O.Y (A.sh u s) → (∀ c, (T.M c).Smooth ((T.F c).phS (A.sh u s) s)) → (O.Y.semipos (O.Y.Mbar B u s) ↔ ∀ c σ, IsPsh ((T.M c).A σ) ((T.F c).form (A.sh u s) s ((T.F c).phS (A.sh u s) s) σ)) := by
  first | exact @GlobalTheory.SemiposObj.semipos_onObj | exact GlobalTheory.SemiposObj.semipos_onObj | (intros; apply GlobalTheory.SemiposObj.semipos_onObj <;> assumption)
end _root_.GlobalTheory.T
