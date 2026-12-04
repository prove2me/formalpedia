-- Prove2me | solution 1 for Formalism.L2.Col.Sizes.g_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:16:43.95616+00:00
-- url     : https://prove2.me/submissions/f26e3d07-1056-4414-9cfe-7e31ee8ecf53

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ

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
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
namespace Sizes
theorem _root_.solution {W : Wts X Pr.Word R} {a : ℝ} (h : Sizes Pr W a) (i : Fin 2) : 2 * X.f + 1 < Pr.g i := by
  have h1 := h.g_big i
  have h2 : 2 * X.f * 1 ≤ 2 * X.f * R.k := Nat.mul_le_mul_left _ (by have := R.m_add_three_le_k; omega)
  omega
end Sizes
end Formalism.L2.Col
