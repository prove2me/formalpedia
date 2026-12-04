-- Prove2me | solution 1 for P2M_GlobalTheory_interNum_shortExact__54789cd799ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:38:35.217605+00:00
-- url     : https://prove2.me/submissions/a33410b8-787f-4d9f-9b57-daed54d891ff

import Mathlib
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SumNegOnePowFinrankEqZero
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Theorems.hex_62.hex_28.Thm_P2M_GlobalTheory_FiniteCoh_of_shortExact__42012e889211
import Theorems.hex_a4.hex_fc.Thm_P2M_GlobalTheory_FiniteCohTwists_of_shortExact__0a08babb436d
import Theorems.hex_61.hex_83.Thm_GlobalTheory_interNum_shortExact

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
open GlobalTheory
open CechPic
variable {X Y Z : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
  {ι κ : Type} [Fintype ι] [Fintype κ]
variable {F G : X.Modules} {L L' : ι → LB X} {M N A B : LB X}
variable {k}
variable {S : ShortComplex X.Modules}
namespace GlobalTheory
theorem _root_.solution (hS : S.ShortExact) (hL : ∀ i, (L i).IsLB)
    (h₁ : FiniteCohTwists k S.X₁) (h₂ : FiniteCohTwists k S.X₂) :
    interNum k S.X₃ L = interNum k S.X₂ L - interNum k S.X₁ L := by
  rw [interNum_shortExact hS hL h₁ (h₁.of_shortExact₃ hS h₂)]; ring
end GlobalTheory
