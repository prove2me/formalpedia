-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.mem_stabL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:16:30.756049+00:00
-- url     : https://prove2.me/submissions/77db88f5-ebbe-4543-a4b2-adb62d09f838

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution {n : ℕ} {M : Submodule (𝓞 E) (Sp E n)} {κ : Sp E n ≃ₗ[E] Sp E n} :
    κ ∈ stabL E n M ↔ ∀ x, κ x ∈ M ↔ x ∈ M := Iff.rfl
end Formalism.L2.Col.ChainCounts
