-- Prove2me | solution 1 for GlobalTheory.ThK.CoinvFin.finite_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:35:54.494381+00:00
-- url     : https://prove2.me/submissions/cfb7651c-3f1c-47de-9545-22557e039547

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology GlobalTheory.PRep
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CoinvFin
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.ThK.CoinvFin
theorem _root_.solution {K K' : Subgroup G} (hK : IsCompact (K : Set G)) (hK' : IsOpen (K' : Set G)) :
    Finite (K ⧸ K'.subgroupOf K) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact Subgroup.quotient_finite_of_isOpen _ (hK'.preimage continuous_subtype_val)
end GlobalTheory.ThK.CoinvFin
