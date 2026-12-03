-- Prove2me | solution 1 for Formalism.L2.Col.finrank_eigSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:01:13.933551+00:00
-- url     : https://prove2.me/submissions/146d7bf6-b84c-457d-b5de-2bdc2f8b4f76

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_a2.hex_10.Thm_Formalism_L2_NCov_finrank_finset_sup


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
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) {F : Finset (I → K)}
    (hF : ∀ x, Occurs op x ↔ x ∈ F) (C : (I → K) → Prop) [DecidablePred C] :
    finrank K (eigSum op C) = ∑ x ∈ F.filter C, finrank K (eigAt op x) := by
  rw [eigSum_eq_sup hF, finrank_finset_sup (iSupIndep_eigAt hc)]
end Formalism.L2.Col
