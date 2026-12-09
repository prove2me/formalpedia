-- Prove2me | solution 1 for Formalism.L2.Col.twZrMap_R1cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:41:43.836313+00:00
-- url     : https://prove2.me/submissions/b6fcbe95-4e51-427e-a929-de2cbefa7588

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Theorems.hex_63.hex_6a.Thm_Formalism_L2_Col_twZr_inX_mem_Ufl
import Theorems.hex_d1.hex_45.Thm_Formalism_L2_Col_twZrPr_eN
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem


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
variable {k : Type} [Field k] {n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (g : (Fin n → k) →ₗ[k] (Fin n → k)) (r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k))
    (hr : ∀ v, r v = twZrMap g v) : Loc.R1cond k n c r := by
  refine ⟨fun i v hv => ?_, ?_, fun i => ?_⟩
  · rw [hr, twZrMap_apply]
    exact add_mem (twZr_inX_mem_Ufl _ i) (sub_mem hv (twZr_inX_mem_Ufl _ i))
  · rw [hr, twZrMap_apply, twZrPr_eN n le_rfl, map_zero, map_zero, sub_zero, zero_add]
  · rw [hr, twZrMap_apply, twZrPr_eN (n + i) (by omega), map_zero, map_zero, sub_zero, zero_add, sub_self]
    exact zero_mem _
end Formalism.L2.Col
