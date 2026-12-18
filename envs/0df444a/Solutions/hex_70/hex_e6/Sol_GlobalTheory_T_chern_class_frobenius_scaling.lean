-- Prove2me | solution 1 for GlobalTheory.T.chern_class_frobenius_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T04:40:37.4909+00:00
-- url     : https://prove2.me/submissions/b8ac54a0-2fbd-49fb-a078-c2eb876526eb

import Mathlib
import Definitions.hex_3e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFrobeniusScaling
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_dc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFrobeniusScalingStatement
import Theorems.hex_09.hex_a8.Thm_GlobalTheory_FlagFrob_ck_frob_of_flagPair
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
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
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (P P' : Pres B) (g : Γ(B.X, ⊤)), IsRootOfP p g p → Kills g P.mod → IsFrob p P.mod P'.mod → (haveI := P.iso; Nonempty (GlobalTheory.Vert.Model.FlagPair (GlobalTheory.Vert.Model.GenIso.ofHom P.ψ) P.r)) → ∀ k : ℕ, P'.ck p k = ((p : ℚ) ^ k) • P.ck p k := by
  first | exact @GlobalTheory.FlagFrob.ck_frob_of_flagPair | exact GlobalTheory.FlagFrob.ck_frob_of_flagPair | (intros; apply GlobalTheory.FlagFrob.ck_frob_of_flagPair <;> assumption)
end _root_.GlobalTheory.T
