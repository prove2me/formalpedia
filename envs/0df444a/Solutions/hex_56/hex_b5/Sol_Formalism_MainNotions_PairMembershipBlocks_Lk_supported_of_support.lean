-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Lk.supported_of_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:48:24.480589+00:00
-- url     : https://prove2.me/submissions/cb43be9b-eb16-4bdb-b8d1-59011fa0c54b

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_8a.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_SupportedOfSupport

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
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.PairMembershipBlocks.Lk
namespace Formalism.MainNotions.PairMembershipBlocks.Lk
theorem _root_.solution {τ R : Type*} [CommSemiring R] {s : Set τ} {P Q : MvPolynomial τ R}
    (h : P.support ⊆ Q.support) (hQ : Q ∈ supported R s) : P ∈ supported R s := by
  rw [mem_supported] at hQ ⊢
  intro v hv
  obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hv)
  exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, h hd, hvd⟩))
end Formalism.MainNotions.PairMembershipBlocks.Lk
