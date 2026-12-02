-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.stage_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:16.130323+00:00
-- url     : https://prove2.me/submissions/97dd101f-cc14-4d66-abb6-359238deed47

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {S : Type} [CommRing S] [Algebra R S] [Algebra.Etale R S]
omit [Algebra.Etale R S]
namespace PositivityTheory.HtPt.Htat.Hens
theorem _root_.solution (z : S ⊗[R] FractionRing R) :
    ∃ (r : R) (y : S), r ≠ 0 ∧ algebraMap S _ y = algebraMap S _ (algebraMap R S r) * z := by
  induction z with
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | add x y hx hy =>
    obtain ⟨r, a, hr, ha⟩ := hx
    obtain ⟨s, b, hs, hb⟩ := hy
    refine ⟨r * s, algebraMap R S s * a + algebraMap R S r * b, mul_ne_zero hr hs, ?_⟩
    simp only [map_add, map_mul, ha, hb]
    ring
  | tmul x y =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) y
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing R) hb
    refine ⟨b, a • x, nonZeroDivisors.ne_zero hb, ?_⟩
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [← Algebra.smul_def, smul_tmul, smul_tmul, Algebra.smul_def, Algebra.smul_def, mul_one,
      mul_div_cancel₀ _ hb']
end PositivityTheory.HtPt.Htat.Hens
