-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_nd_890c1cb01cdb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:37:59.384141+00:00
-- url     : https://prove2.me/submissions/aafd20d7-2d49-4302-8717-0fb4801a1bfe

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Theorems.hex_5a.hex_2d.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_318cf8a404ee
import Theorems.hex_b3.hex_99.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_gg_eq_3bf95d2276bb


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
theorem _root_.solution (hThA : VanishingOnXAndXPlus.adm14 D u u') (hSt : Cnt.Stand D u u') (hG0 : @LatticeDeterminantFactorization D X u u') (p : D.s.Pair u u')
    (hG1 : D.s.Gterm (D.s.pfst p) ≠ 0) (hG2 : D.s.Gterm (D.s.psnd p) ≠ 0) (hs : 2 ≤ D.s.s0 p) (hnd : ndP X p) :
    pairDeterminant X p ≤ (2 / gg D) ^ ((D.s.s0 p - 1) * D.R.f) *
      Real.sqrt (wordPairGramProduct D u u' (termGramMatrix X (D.s.pfst p)) * wordPairGramProduct D u u' (termGramMatrix X (D.s.psnd p))) := by
  have h := (rows_thmA Y hThA hSt p hG1 hG2 hs).1 hnd
  have e1 : G0 (X.abelian₂ (D.s.pfst p)) (gS D) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) =
      wordPairGramProduct D u u' (termGramMatrix X (D.s.pfst p)) := hG0 (D.s.pfst p) hG1
  have e2 : G0 (X.abelian₂ (D.s.psnd p)) (gS D) (X.fl (D.s.psnd p)) (X.fl' (D.s.psnd p)) =
      wordPairGramProduct D u u' (termGramMatrix X (D.s.psnd p)) := hG0 (D.s.psnd p) hG2
  rw [← X.pLam p, ← X.pfl p] at e2
  rw [e1, e2, ← X.s0_eq p, ← rows_gg_eq] at h
  exact h
end Formalism.MainNotions.BridgeLemma₂
