-- Prove2me | solution 1 for Formalism.L2.Col.til_tmv_lastIdx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T13:26:25.699042+00:00
-- url     : https://prove2.me/submissions/2a47cfc4-6824-424d-8d45-8d6112cbad78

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
  simp only [lastIdx]
  exact Fin.ext rfl
