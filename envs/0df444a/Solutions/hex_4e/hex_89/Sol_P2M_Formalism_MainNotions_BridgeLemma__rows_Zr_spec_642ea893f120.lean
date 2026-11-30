-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_Zr_spec_642ea893f120
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:55:15.689133+00:00
-- url     : https://prove2.me/submissions/84c10ed4-1e99-4e64-85a8-b3243b3c13ea

import Definitions.hex_71.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFibres
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Theorems.hex_ef.hex_6a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_reduced_exists_93e8ebee0706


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
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A c : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hHH : UnitaryVolumeMass.stHH D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0)
    (hrel : D.s.relevant t) :
    ZEquiv (termGramMatrix X t) (termReducedGramMatrix Y hH hHH t) ∧ wordPairGramGood X u u' large₂ c (termReducedGramMatrix Y hH hHH t) := by
  have h := Classical.choose_spec (rows_reduced_exists Y hH hHH t hG hrel)
  have e : termReducedGramMatrix Y hH hHH t = Classical.choose (rows_reduced_exists Y hH hHH t hG hrel) := by
    unfold termReducedGramMatrix; rw [dif_pos ⟨hG, hrel⟩]
  rw [e]
  exact ⟨h.1, t, hG, hrel, h.1, h.2⟩
end Formalism.MainNotions.BridgeLemma₂
