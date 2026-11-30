-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___emb_4892a6689708
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:28:33.042214+00:00
-- url     : https://prove2.me/submissions/60765893-43d3-40dc-8cdf-44632b9c37f6

import Definitions.hex_c2.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FbExists
import Definitions.hex_4a.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_ContinuousEF
import Theorems.hex_f4.hex_47.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB_continuous___dfddd6d2cbac
import Theorems.hex_41.hex_73.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB_____3258a2bb16f7
import Theorems.hex_e5.hex_d9.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB_continuous___7eb0f53cbc32

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiB
open PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
namespace PositivityTheory.RgUd.TP.Desc.Restr.PphiB
theorem _root_.solution : Topology.IsClosedEmbedding (φ B (n := n)) :=
  Function.LeftInverse.isClosedEmbedding (ψ_φ B) (continuous_ψ B) (continuous_φ B)
end PositivityTheory.RgUd.TP.Desc.Restr.PphiB
