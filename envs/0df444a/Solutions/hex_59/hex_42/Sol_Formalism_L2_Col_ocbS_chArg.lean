-- Prove2me | solution 1 for Formalism.L2.Col.ocbS_chArg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:13.518011+00:00
-- url     : https://prove2.me/submissions/e99c17ea-7e9d-4297-9327-542c18a71997

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.Col
theorem _root_.solution {n' c' n c q : ℕ} (hq0 : (q : E) ≠ 0) (y : (Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E)) :
    Loc.chArg y = (∑ i ∈ Finset.range c, ocbBEnt n' n q y (n + i) (n' + i + 1)) / (q : E) := by
  unfold Loc.chArg ocbBEnt
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : LocE.scE n' (fun i => i + 1) (n' + i + 1) - LocE.scE n (fun i => i + 1) (n + i) = 1 := by
    unfold LocE.scE
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast
    omega
  rw [e, zpow_one]
  field_simp
end Formalism.L2.Col
