-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.mem_flagG_of_qinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:31:47.714756+00:00
-- url     : https://prove2.me/submissions/21c2e5cd-046a-4e4f-bbea-cd149221307a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_fd.hex_ff.Thm_Formalism_L2_Col_ChainCounts_mem_sclLat_of_qinv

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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (k₀ n c s : ℕ) {w : Sp E (n + c)}
    (hw : ((qOf P : E))⁻¹ • w ∈ LocE.lamY P (qOf P) n c fun i => i + 1) : w ∈ LocE.flagG P (qOf P) k₀ n c s := by
  unfold LocE.flagG
  unfold LocE.lamY at hw
  refine mem_sclLat_of_qinv P _ (fun l => ?_) hw
  split_ifs <;> omega
end Formalism.L2.Col.ChainCounts
