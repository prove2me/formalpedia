-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_KZ_pos_b2752b05754a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:46:37.383901+00:00
-- url     : https://prove2.me/submissions/ec989c45-5577-47df-98a0-5fb9a1f643dd

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Theorems.hex_0f.hex_46.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_KZ_inv_e5e6e5290801
import Theorems.hex_7e.hex_f4.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Kt_KZ_627464fba74c
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_bb.hex_5f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_Kt_pos_3fe2cb63685f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) {Z : GramM D}
    (hZ : wordPairGramGood X u u' large₂ c Z) : 0 < rows_KZ D u u' Z := by
  obtain ⟨t, hG, hrel, hE, _⟩ := hZ
  rw [rows_KZ_inv hE, ← rows_Kt_KZ Y (d_rdE_pos h.hH.1)]
  exact rowsT_Kt_pos Y (d_rdE_pos h.hH.1) t hG hrel
end Formalism.MainNotions.BridgeLemma₂
