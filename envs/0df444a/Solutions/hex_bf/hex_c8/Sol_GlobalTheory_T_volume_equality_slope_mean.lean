-- Prove2me | solution 1 for GlobalTheory.T.volume_equality_slope_mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:09:08.260108+00:00
-- url     : https://prove2.me/submissions/04129e09-e55e-40e8-8eb4-4f40520745fb

import Mathlib
import Definitions.hex_4f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMean
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_db.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMeanStatement
import Theorems.hex_73.hex_36.Thm_GlobalTheory_MeanOne_slopeMean_at
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ r Cf : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (Y : DV.ShimX D.what₂.Tau), 2 < D.R.f * (Y.N - 1) → DeRhamMinusHodgeTateGoodPrimesAt Y → DeRhamHodgeTateDifferenceKilledAt Y → Propor Y → FewBad Y → ∀ (A : SlopeTestRemainingChoices Y) (Φ : ℝ → Fn Y) (hh : Fn Y), Inputs A Φ hh r Cf → GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.VolEq Y ∧ GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.SlopeMean Y C := by
  first | exact @GlobalTheory.MeanOne.slopeMean_at | exact GlobalTheory.MeanOne.slopeMean_at | (intros; apply GlobalTheory.MeanOne.slopeMean_at <;> assumption)
end _root_.GlobalTheory.T
