-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.pairing_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:07:35.072392+00:00
-- url     : https://prove2.me/submissions/dcce3f23-7fad-4f96-a10f-781f0fbf0281

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Theorems.hex_ba.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_apply_eq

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
theorem _root_.solution (D : DualSystem E Y) (l : Exponent E Y)
    (β : balancedForms E Y) {ι : Type} [Fintype ι] (x x' : ι → Y)
    (h : ∀ y y', l.form y y' = ∑ i, y (x i) * bar E (y' (x' i))) :
    D.pairing l β = (∑ i, β.1 (x i) (x' i)) / 2 := by
  show (∑ j, ∑ k, β.1 (l.form (D.y j) (D.y k) • D.e j) (D.e k)) / 2 = _
  congr 1
  have hr : ∑ i, β.1 (x i) (x' i) =
      ∑ i, ∑ j, ∑ k, β.1 ((D.y j (x i) * bar E (D.y k (x' i))) • D.e j) (D.e k) :=
    Finset.sum_congr rfl fun i _ => D.apply_eq β (x i) (x' i)
  rw [hr]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h, Finset.sum_smul, map_sum, AddMonoidHom.finsetSum_apply]
end DualSystem
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
