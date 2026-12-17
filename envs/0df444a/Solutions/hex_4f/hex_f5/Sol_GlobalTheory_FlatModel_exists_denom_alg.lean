-- Prove2me | solution 1 for GlobalTheory.FlatModel.exists_denom_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:34:54.64763+00:00
-- url     : https://prove2.me/submissions/f13f60b4-71da-41a8-bd19-b006c2874ef3

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_6d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicComparisonStatement
import Definitions.hex_8f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BLieLieComb
import Definitions.hex_dc.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCombinationLieGroupPullbackStatement
import Definitions.hex_06.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombAtGBaseChangeStatement
import Definitions.hex_ad.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointOnModelPullbackCompatibleStatement
import Definitions.hex_fe.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointModelAbelianMapStatement
import Definitions.hex_d1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackTangentCombinationStatement
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicOverInclusion
import Theorems.hex_cf.hex_c9.Thm_GlobalTheory_FlatModel_exists_denom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_d6.hex_f1.Thm_GlobalTheory_GenericLB_exists_denom
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_IntegralCombination_exists_denom
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatModel
namespace GlobalTheory.FlatModel
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (d : Fin m → ℂ_[p]), ∃ δ : 𝓞_ℂ_[p],
    algebraMap 𝓞_ℂ_[p] ℂ_[p] δ ≠ 0 ∧ ∀ l, ∃ e : 𝓞_ℂ_[p], algebraMap 𝓞_ℂ_[p] ℂ_[p] e = algebraMap 𝓞_ℂ_[p] ℂ_[p] δ * d l := by
  intro p _ m d
  obtain ⟨δ, hδ, hl⟩ := exists_denom p m d
  exact ⟨δ, hδ, fun l => ⟨⟨_, hl l⟩, rfl⟩⟩
end GlobalTheory.FlatModel
