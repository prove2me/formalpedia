-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dlast_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:33:00.386039+00:00
-- url     : https://prove2.me/submissions/34c62ead-5c12-4ff0-98c6-6cceb4ddb23d

import Mathlib
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Theorems.hex_39.hex_d3.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_endMin_eq
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BesselShellMomentBounds Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K]
namespace Formalism.L2.SG.NGCut.LeadingMinorIntegrality
theorem _root_.solution {r : ℕ} (w : Point K (r + 1)) : DlastPt (toPts w) = leadingPrincipalMinor (ptMat w) (r + 1) := by
  have hl : 0 < (toPts w).1.length := Composition.length_pos_of_pos (toPts w).1 (Nat.succ_pos r)
  unfold DlastPt
  rw [dif_pos hl, endMin_eq]
  congr 1
  show (toPts w).1.sizeUpTo ((toPts w).1.length - 1 + 1) = r + 1
  rw [Nat.sub_add_cancel hl, Composition.sizeUpTo_length]
end Formalism.L2.SG.NGCut.LeadingMinorIntegrality
