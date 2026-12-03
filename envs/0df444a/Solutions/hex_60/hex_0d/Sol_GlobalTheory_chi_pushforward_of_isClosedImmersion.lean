-- Prove2me | solution 1 for GlobalTheory.chi_pushforward_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:24.158454+00:00
-- url     : https://prove2.me/submissions/29b5f27b-2746-48e1-9387-e1218a903477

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
import Theorems.hex_f5.hex_a3.Thm_GlobalTheory_cohPushMap_bijective_of_isClosedImmersion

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
variable {X Y : Scheme.{u}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules}
variable {k}
variable [Algebra k Γ(Y, ⊤)] {f : Y ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r) {H : Y.Modules}
include hf
variable (H)
namespace GlobalTheory
theorem _root_.solution [IsClosedImmersion f] :
    chi k ((Scheme.Modules.pushforward f).obj H) = chi k H :=
  chi_pushforward_of_bijective hf (cohPushMap_bijective_of_isClosedImmersion k f hf H ⊤)
end GlobalTheory
