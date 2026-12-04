-- Prove2me | solution 1 for Formalism.L2.SG.KappaOffDiagonal.OOt_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:14:09.040249+00:00
-- url     : https://prove2.me/submissions/7d8340d0-1966-4dc8-a612-068eb3fdc42a

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KappaOffDiagonal
import Theorems.hex_33.hex_66.Thm_Formalism_L2_SG_KappaOffDiagonal_fundOf_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace Formalism.L2.SG.KappaOffDiagonal
theorem _root_.solution (hRR : RelRepC) (hCov : CovRepC) (hSch : SchurNFC) (Y : Full X) {u u' : D.what₂.Word}
    (hw : ∀ τ, uS D u τ ≠ uS D u' τ)
    (hF : FundExists X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
    (hI : OOIntAll X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
    (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) (hr : t.relevant) (hG : t.G = 0) :
    OOt t = 0 := by
  obtain ⟨hrel, hG0⟩ := hRR D X Y u u' t hr hG
  have hfs := fundOf_spec hF t
  have hcov := hCov D X u u' t.lam t.lam' t.rep hrel (FundOf t) hfs (hI t)
  exact hSch D X u u' t.lam t.lam' t.rep hw hrel hG0 (OOt t) hcov
end Formalism.L2.SG.KappaOffDiagonal
