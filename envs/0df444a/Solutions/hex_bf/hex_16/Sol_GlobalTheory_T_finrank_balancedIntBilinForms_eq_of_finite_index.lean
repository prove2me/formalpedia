-- Prove2me | solution 1 for GlobalTheory.T.finrank_balancedIntBilinForms_eq_of_finite_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:39:43.714899+00:00
-- url     : https://prove2.me/submissions/530b3247-c87b-48a0-a86f-9530d86d8490

import Mathlib
import Definitions.hex_5e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedIntBilinFormsEqOfFiniteIndex
import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_c9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedIntBilinFormsEqOfFiniteIndexStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_12.hex_f6.Thm_GlobalTheory_BalRank_finrank_balBil_eq_of_finiteIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] (bar : O → O) (X Y : Type) [AddCommGroup X] [Module O X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y] [Module O Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] (f : Y →ₗ[O] X) (m : ℕ), 0 < m → Function.Injective f → (∀ x : X, m • x ∈ LinearMap.range f) → Module.finrank ℤ (GlobalTheory.BalRank.balBil bar Y) = Module.finrank ℤ (GlobalTheory.BalRank.balBil bar X) := by
  first | exact @GlobalTheory.BalRank.finrank_balBil_eq_of_finiteIndex | exact GlobalTheory.BalRank.finrank_balBil_eq_of_finiteIndex | (intros; apply GlobalTheory.BalRank.finrank_balBil_eq_of_finiteIndex <;> assumption)
end _root_.GlobalTheory.T
