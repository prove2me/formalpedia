-- Prove2me | solution 1 for Formalism.L2.Col.commute_hAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:12.385194+00:00
-- url     : https://prove2.me/submissions/8e962e02-d7f3-424f-924f-f75b64a8e5bd

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution (hc : PairComm op) {a b : End K V} (ha : a ∈ hAlg O op) (hb : b ∈ hAlg O op) :
    Commute a b :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb fun b' hb' =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha fun a' ha' => hc.range b' hb' a' ha').symm
end Formalism.L2.Col
