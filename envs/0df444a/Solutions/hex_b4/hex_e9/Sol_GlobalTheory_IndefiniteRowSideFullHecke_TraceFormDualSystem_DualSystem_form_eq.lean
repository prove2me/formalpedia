-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.form_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:12:59.252454+00:00
-- url     : https://prove2.me/submissions/3dadf3e6-fb80-4299-bd71-afcc9d4d6a09

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Theorems.hex_98.hex_1d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_Exponent_smul_right
import Theorems.hex_8b.hex_32.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_dual_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y]
variable {E Y}
variable (E Y)
variable {E Y}
variable (E Y)
variable {E Y}
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
namespace DualSystem
theorem _root_.solution (D : DualSystem E Y) (l : Exponent E Y) (y y' : Module.Dual (𝓞 E) Y) :
    l.form y y' = ∑ p : Fin D.n × Fin D.n,
      y (l.form (D.y p.1) (D.y p.2) • D.e p.1) * bar E (y' (D.e p.2)) := by
  conv_lhs => rw [D.dual_expand y, D.dual_expand y']
  simp only [map_sum, AddMonoidHom.finsetSum_apply, l.smul_left, l.smul_right, map_smul,
    smul_eq_mul, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring
end DualSystem
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
