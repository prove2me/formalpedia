-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:53:57.039172+00:00
-- url     : https://prove2.me/submissions/f572d298-f897-4923-b1f6-2ed337075046

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {X}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) : IsTermF D (X.abelian₂ t) (lf D Y.F0) (X.fl' t) := by
  have hfl := Y.fl_eq t
  unfold IsTermF IsTerm
  refine ⟨⟨X.lift' t, ?_, ?_⟩, Y.frame_ok t⟩
  · rw [← hfl]
    exact X.adm t
  · rw [← hfl]
    intro h0
    apply hG
    have h := X.10 t
    rw [h0] at h
    exact (algebraMap _ _).injective (h.trans (map_zero _).symm)
end Formalism.MainNotions.BridgeLemma₂
