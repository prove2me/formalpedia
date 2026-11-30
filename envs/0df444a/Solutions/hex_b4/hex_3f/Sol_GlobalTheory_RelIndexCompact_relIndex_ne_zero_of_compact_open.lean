-- Prove2me | solution 1 for GlobalTheory.RelIndexCompact.relIndex_ne_zero_of_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:46:13.112098+00:00
-- url     : https://prove2.me/submissions/51aac74a-8730-4326-ba65-3bee371640c6

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfCompactOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
open scoped Classical
open GlobalTheory GlobalTheory.RelIndexCompact
namespace GlobalTheory.RelIndexCompact
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K L : Subgroup G} (hL : IsCompact (L : Set G))
    (hK : IsOpen (K : Set G)) : K.relIndex L ≠ 0 := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have ho : IsOpen ((K.subgroupOf L : Subgroup L) : Set L) := hK.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ ho
  exact Subgroup.index_ne_zero_of_finite
end GlobalTheory.RelIndexCompact
