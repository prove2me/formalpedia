-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.cls_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:12:52.390669+00:00
-- url     : https://prove2.me/submissions/28a99f48-df3a-4945-b11b-cc088eda0f23

import Mathlib
import Definitions.hex_18.hex_80.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechLemmas
import Definitions.hex_1f.hex_62.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {T : TopCat.{u}} {ι : Type u} (𝔘 : ι → Opens T) {P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}}
  {p : ℕ}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {α : Type*} (s : Finset α) (f : α → Cochain P 𝔘 p) (hf : ∀ a, d P 𝔘 p (f a) = 0)
    (h : d P 𝔘 p (∑ a ∈ s, f a) = 0) : cls (∑ a ∈ s, f a) h = ∑ a ∈ s, cls (f a) (hf a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    conv_rhs => rw [Finset.sum_empty]
    exact (cls_congr 𝔘 (Finset.sum_empty) h (map_zero _)).trans cls_zero
  | insert a s ha ih =>
    have hs : d P 𝔘 p (∑ b ∈ s, f b) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun b _ => hf b
    conv_rhs => rw [Finset.sum_insert ha, ← ih hs]
    exact (cls_congr 𝔘 (Finset.sum_insert ha) h (by rw [map_add, hf a, hs, add_zero])).trans
      (cls_add _ _ (hf a) hs _)
end GroundTheory.Arith.SchemeCoh
