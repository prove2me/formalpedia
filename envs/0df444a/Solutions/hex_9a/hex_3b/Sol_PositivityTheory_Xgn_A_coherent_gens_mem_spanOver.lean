-- Prove2me | solution 1 for PositivityTheory.Xgn.A_coherent_gens.mem_spanOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:20.315135+00:00
-- url     : https://prove2.me/submissions/4499b347-905a-4a87-9ec2-975746c7118c

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bb.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExist
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_coherent_gens
namespace PositivityTheory.Xgn.A_coherent_gens
theorem _root_.solution {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω] {E : Type*} [AddCommGroup E]
    [Module Ω E] (R : Subalgebra o Ω) {S : Set E} {e : E} (he : e ∈ S) : e ∈ spanOver R S :=
  AddSubgroup.subset_closure ⟨1, one_mem R, e, he, (one_smul Ω e).symm⟩
end PositivityTheory.Xgn.A_coherent_gens
