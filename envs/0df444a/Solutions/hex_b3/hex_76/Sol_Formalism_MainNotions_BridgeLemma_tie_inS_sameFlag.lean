-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.tie_inS_sameFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:33.115458+00:00
-- url     : https://prove2.me/submissions/87105971-715a-4e37-bad0-469acd3e0292

import Definitions.hex_0b.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplittingAdmissibleOfTermData
import Definitions.hex_bf.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ClauseAOfIdentityFlag
import Theorems.hex_26.hex_3e.Thm_Formalism_MainNotions_BridgeLemma_tie_Xa_eq
import Theorems.hex_f7.hex_cd.Thm_Formalism_MainNotions_BridgeLemma_tie_X_eq_Xa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (X : TermTie D) {u u' : D.what₂.Word} (t : D.s.Term u u') (h : D.s.inS t) :
    FrobeniusProjectedBounds.SameFlag (X.fl t) (X.fl' t) := by
  obtain ⟨h1, h2⟩ := (X.inS_iff t).1 h
  have hXa := tie_Xa_eq (X.fl t).fl (X.fl' t).fl h1
  refine ⟨hXa, ?_⟩
  have hX : (X.fl' t).fl.X = (X.fl t).fl.X := by rw [tie_X_eq_Xa, tie_X_eq_Xa, hXa]
  show (X.fl' t).fl.X ⊔ Submodule.span D.host.E {(X.fl' t).fl.z} =
    (X.fl t).fl.X ⊔ Submodule.span D.host.E {(X.fl t).fl.z}
  rw [hX]
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.2 ?_)
    rintro _ rfl
    have : (X.fl' t).fl.z = ((X.fl' t).fl.z - (X.fl t).fl.z) + (X.fl t).fl.z := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h2)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · refine sup_le le_sup_left (Submodule.span_le.2 ?_)
    rintro _ rfl
    have : (X.fl t).fl.z = (X.fl' t).fl.z - ((X.fl' t).fl.z - (X.fl t).fl.z) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left h2)
end Formalism.MainNotions.BridgeLemma
