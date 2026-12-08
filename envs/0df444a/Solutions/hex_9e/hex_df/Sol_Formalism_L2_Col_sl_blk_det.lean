-- Prove2me | solution 1 for Formalism.L2.Col.sl_blk_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:58:04.598486+00:00
-- url     : https://prove2.me/submissions/0dbd80a0-5c68-473c-b979-fff60e88e27f

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ K : Type} [CommRing κ] [Field K]
namespace Formalism.L2.Col
theorem _root_.solution {n r t j s : ℕ} (ht : 0 < t) (hn : n = r + j * t) (hs : s < j) (A : Matrix (Fin n) (Fin n) κ) :
    (A.toSquareBlock (fun i => coarse r (List.replicate j t) i.val) (s + 1)).det =
      (Matrix.of fun a b : Fin t => A (blockPositionsEquiv ht hn hs a).1 (blockPositionsEquiv ht hn hs b).1).det := by
  rw [← Matrix.det_submatrix_equiv_self (blockPositionsEquiv ht hn hs)]
  rfl
end Formalism.L2.Col
