-- Prove2me | solution 1 for GlobalTheory.T.affine_finite_cover_refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:27:50.749636+00:00
-- url     : https://prove2.me/submissions/3ab8a5c5-8d51-4027-80d6-7e6b356c46c9

import Mathlib
import Definitions.hex_5e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRefine
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_a1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRefineStatement
import Theorems.hex_ae.hex_75.Thm_GlobalTheory_GoodOpenFree_exists_free_nbhd
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B), GlobalTheory.IsNormalScheme B.X → ∀ y : B.X, ringKrullDim (B.X.presheaf.stalk y) ≤ 1 → ∀ V : B.X.Opens, y ∈ V → IsAffineOpen V → IsAffineOpen (f.f ⁻¹ᵁ V) → (letI := (f.f.app V).hom.toAlgebra; Module.Finite Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V)) → ∃ V' : B.X.Opens, y ∈ V' ∧ IsAffineOpen V' ∧ IsAffineOpen (f.f ⁻¹ᵁ V') ∧ (letI := (f.f.app V').hom.toAlgebra; Module.Free Γ(B.X, V') Γ(B'.X, f.f ⁻¹ᵁ V') ∧ Module.Finite Γ(B.X, V') Γ(B'.X, f.f ⁻¹ᵁ V')) := by
  first | exact @GlobalTheory.GoodOpenFree.exists_free_nbhd | exact GlobalTheory.GoodOpenFree.exists_free_nbhd | (intros; apply GlobalTheory.GoodOpenFree.exists_free_nbhd <;> assumption)
end _root_.GlobalTheory.T
