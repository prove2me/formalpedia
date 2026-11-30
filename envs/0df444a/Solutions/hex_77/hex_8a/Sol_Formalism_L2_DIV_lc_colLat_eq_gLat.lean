-- Prove2me | solution 1 for Formalism.L2.DIV.lc_colLat_eq_gLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:46:50.205705+00:00
-- url     : https://prove2.me/submissions/acafdaf8-ce1f-4fb0-90b2-639d807a5e7f

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_91.hex_e4.Thm_Formalism_L2_DIV_colLat_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (B : GL (Fin n) K) : colLat B = gLat B (colLat 1) := by
  rw [← colLat_mul, mul_one]
end Formalism.L2.DIV
