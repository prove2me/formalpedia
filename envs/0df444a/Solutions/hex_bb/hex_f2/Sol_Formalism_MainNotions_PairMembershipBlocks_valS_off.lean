-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.valS_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:41:53.609547+00:00
-- url     : https://prove2.me/submissions/18913374-7966-4095-ad24-d158cad67d42

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
import Definitions.hex_e4.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MemTSetIff
import Theorems.hex_8e.hex_2c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_empty_subset
import Theorems.hex_67.hex_62.Thm_Formalism_MainNotions_NormalSetCounting_twistSub_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.TraceSpectra
  Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.TestSideWords.TwistedFiltration.G1
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
    (F : MvPolynomial (ι × Fin n) R) (h : ∀ v ∈ F.vars, v.1 ∉ S) : 0 ≤ valS LL S F := by
  have e : valS LL S F = valS LL ∅ F := by
    unfold valS sDegs
    rw [twistSub_congr LL LL S ∅ _ F fun v hv =>
      ⟨⟨fun h' => absurd h' (h v hv), fun h' => absurd h' (Set.notMem_empty _)⟩, rfl⟩]
  rw [e]
  unfold valS
  refine Finset.le_inf fun k hk => ?_
  have := Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_empty_subset LL (lastIdx n) F k hk
  rw [Set.mem_singleton_iff] at this
  rw [this]
  rfl
end Formalism.MainNotions.PairMembershipBlocks
