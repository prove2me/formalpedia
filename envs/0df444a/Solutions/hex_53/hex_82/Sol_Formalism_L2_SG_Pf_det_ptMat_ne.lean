-- Prove2me | solution 1 for Formalism.L2.SG.Pf.det_ptMat_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:32.220052+00:00
-- url     : https://prove2.me/submissions/0e455b79-88f6-4fc6-9af1-12acdc26f75e

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_25.hex_9f.Thm_P2M_Formalism_L2_SG_Pf_pv_ne__b6c2a3989f77
import Theorems.hex_f5.hex_f8.Thm_Formalism_L2_SG_Pf_ptMat_sq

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (p : Point K N) : (ptMat p).det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det (ptMat_sq p)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_diagonal] at this
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (pv_ne' p i) (pv_ne' p _)) this.symm
end Formalism.L2.SG.Pf
