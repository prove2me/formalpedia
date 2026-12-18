-- Prove2me | solution 1 for GlobalTheory.T.ck_flag_pair_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:05:37.012483+00:00
-- url     : https://prove2.me/submissions/15de499f-a743-4105-b974-e85bd557e9fe

import Mathlib
import Definitions.hex_c7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFlagPairIndependent
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFlagPairIndependentStatement
import Theorems.hex_14.hex_e5.Thm_GlobalTheory_FlagIndep_ck_eq_of_flagPair
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (E E' : B.X.Modules) (φ : B.GenIso E E') (r k : ℕ) (P P' : GlobalTheory.Vert.Model.FlagPair φ r) (Q : PicSym B.X), ck (P.toFPair p) k Q = ck (P'.toFPair p) k Q := by
  first | exact @GlobalTheory.FlagIndep.ck_eq_of_flagPair | exact GlobalTheory.FlagIndep.ck_eq_of_flagPair | (intros; apply GlobalTheory.FlagIndep.ck_eq_of_flagPair <;> assumption)
end _root_.GlobalTheory.T
