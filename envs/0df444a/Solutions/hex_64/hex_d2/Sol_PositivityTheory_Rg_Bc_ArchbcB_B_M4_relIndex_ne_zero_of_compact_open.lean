-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.relIndex_ne_zero_of_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:50:16.099474+00:00
-- url     : https://prove2.me/submissions/feb05e30-d1d5-4d91-9022-5457f9d4b8bf

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] {C U : Subgroup G}
    (hC : IsCompact (C : Set G)) (hU : IsOpen (U : Set G)) : U.relIndex C ≠ 0 := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have : Finite (C ⧸ U.subgroupOf C) :=
    Subgroup.quotient_finite_of_isOpen _ (hU.preimage continuous_subtype_val)
  exact Subgroup.index_ne_zero_of_finite
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
