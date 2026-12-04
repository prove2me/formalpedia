-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.natCast_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:17:18.780175+00:00
-- url     : https://prove2.me/submissions/5a06471a-ff9b-41de-a359-8c73065b17bd

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts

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
theorem _root_.solution {n : ℕ} (M : Submodule (𝓞 E) (Sp E n)) (k : ℕ) {w : Sp E n} (h : w ∈ M) :
    ((k : ℕ) : E) • w ∈ M := by
  rw [Nat.cast_smul_eq_nsmul]
  exact M.nsmul_mem h k
end Formalism.L2.Col.ChainCounts
