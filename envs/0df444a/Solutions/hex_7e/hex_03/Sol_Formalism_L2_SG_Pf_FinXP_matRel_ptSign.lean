-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.matRel_ptSign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:09:15.992627+00:00
-- url     : https://prove2.me/submissions/87723241-c775-4f9c-b8a6-9d6eb6a68cd5

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Theorems.hex_f5.hex_6e.Thm_Formalism_L2_SG_Pf_FinXP_matRel_smono
import Theorems.hex_b0.hex_33.Thm_Formalism_L2_SG_Pf_FinXP_pinv_step
import Theorems.hex_fa.hex_4c.Thm_Formalism_L2_SG_PtCell_pinv_pinv
import Theorems.hex_e2.hex_41.Thm_Formalism_L2_SG_PtCell_ptMat_eq_mono
import Theorems.hex_74.hex_86.Thm_Formalism_L2_SG_PtCell_pval_ne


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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {K : Type} [Field K] [StarRing K] {r : ℕ}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution (w : Point K (r + 1)) :
    MatRel (ptMat w * Matrix.diagonal (fun b : Fin (r + 1) => (-1 : K) ^ (r - b.val))) := by
  have heq : ptMat w * Matrix.diagonal (fun b : Fin (r + 1) => (-1 : K) ^ (r - b.val)) =
      smono (Formalism.L2.SG.PtCell.pinv w) (fun a => Formalism.L2.SG.PtCell.pval w.1 a.val)
        (fun b => (-1 : K) ^ (r - b.val)) := by
    ext a b
    rw [Matrix.mul_diagonal, Formalism.L2.SG.PtCell.ptMat_eq_mono]
    rfl
  rw [heq]
  apply matRel_smono
  · exact Formalism.L2.SG.PtCell.pinv_pinv w
  · intro a
    exact Formalism.L2.SG.PtCell.pval_ne w.1 (fun b hb => (w.2.1 b hb).1) a.val (by rw [w.2.2]; exact a.isLt)
  · intro a
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  · intro y h
    rw [show r - y.val = (r - (y.val + 1)) + 1 by have := y.isLt; omega, pow_succ]
    ring
  · intro y h
    exact pinv_step w y h
end Formalism.L2.SG.Pf.FinXP
