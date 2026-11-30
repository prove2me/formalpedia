-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF__3109efc9eb02
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:04:03.517831+00:00
-- url     : https://prove2.me/submissions/37888fb1-432e-407a-bfab-2dfb129529ae

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) :
    IsTermF D (X.abelian₂ t) (lf D Y.F0) (X.fl' t) := by
  refine ⟨⟨X.lift' t, ?_, ?_⟩, Y.frame_ok t⟩
  · have := X.adm t
    rwa [Y.fl_eq t] at this
  · have h := X.G_eq t
    rw [Y.fl_eq t] at h
    rw [← h]
    exact (map_ne_zero_iff _ (algebraMap D.host.F D.host.E).injective).2 hG
end Formalism.MainNotions.BridgeLemma₂
