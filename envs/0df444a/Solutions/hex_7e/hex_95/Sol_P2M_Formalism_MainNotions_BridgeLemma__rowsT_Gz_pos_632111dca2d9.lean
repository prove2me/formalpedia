-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_Gz_pos_632111dca2d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:24:07.894797+00:00
-- url     : https://prove2.me/submissions/c543d26c-81ce-4891-86be-800b875db9fe

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_bd.hex_37.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_Tr_pos_dfd416b7dd2a
import Theorems.hex_18.hex_da.Thm_Formalism_MainNotions_BridgeLemma_d_Gf_eq
import Theorems.hex_55.hex_a2.Thm_Formalism_QuantumDeterminants_gNonneg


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
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t)
    (τ : D.what₂.Tau) : 0 < Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ := by
  rw [← d_Gf_eq Y hrd t τ]
  obtain ⟨r1, _, _⟩ := Y.rel t hG hrel τ
  obtain ⟨_, _, hz, hz', hT, hT', _⟩ := Y.goodW τ
  exact lt_of_le_of_ne (Formalism.QuantumDeterminants.gNonneg D.R.k D.R.rS _ _ hz hz' (by rw [hT]; exact rowsT_Tr_pos D u)
    (by rw [hT']; exact rowsT_Tr_pos D u') _ r1.1) (Ne.symm r1.2.2)
end Formalism.MainNotions.BridgeLemma₂
