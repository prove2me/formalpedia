-- Prove2me | solution 3 for Formalism.L2.Col.til_tmv_lastIdx
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:45:39.076976+00:00
-- url     : https://prove2.me/submissions/9f1010eb-938f-460d-b1fe-5ec1300fe489

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
theorem solution (n : ℕ) [NeZero (n + 1)] : lastIdx (n + 1) = Fin.last n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
