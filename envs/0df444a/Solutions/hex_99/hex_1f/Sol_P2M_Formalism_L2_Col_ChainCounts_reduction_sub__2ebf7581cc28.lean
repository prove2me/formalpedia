-- Prove2me | solution 1 for P2M_Formalism_L2_Col_ChainCounts_reduction_sub__2ebf7581cc28
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:54:46.871343+00:00
-- url     : https://prove2.me/submissions/f0545b7a-09b9-44af-8b88-7614beaa6359

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_96.hex_49.Thm_Formalism_L2_Col_ChainCounts_intAt_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a b : E} (ha : IntAt P a) (hb : IntAt P b) :
    redP P (a - b) = redP P a - redP P b := by
  have h := reduction_add (intAt_sub ha hb) hb
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]
end Formalism.L2.Col.ChainCounts
