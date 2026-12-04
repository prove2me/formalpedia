-- Prove2me | solution 1 for CrystallineSemistableComparison.D.exactUpTo_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:00:06.166956+00:00
-- url     : https://prove2.me/submissions/7b350da6-1e09-45ff-ba9b-6c3541333278

import Mathlib
import Definitions.hex_82.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PfFrom
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TestOfPre
import Definitions.hex_6e.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ExactUpToSpan
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable {R : Type} [CommRing R] {p : ℕ}
namespace CrystallineSemistableComparison.D
theorem _root_.solution {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N]
    [Module R P] (S : Set R) (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : ∀ s ∈ S, ExactUpTo s f g) :
    ∀ s ∈ Ideal.span S, ExactUpTo s f g := by
  intro s hs
  induction hs using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => intro z _; exact ⟨0, by rw [map_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    intro z hz
    obtain ⟨u, hu⟩ := hx z hz
    obtain ⟨v, hv⟩ := hy z hz
    exact ⟨u + v, by rw [map_add, hu, hv, add_smul]⟩
  | smul a x _ hx =>
    intro z hz
    obtain ⟨u, hu⟩ := hx z hz
    exact ⟨a • u, by rw [map_smul, hu, smul_eq_mul, mul_smul]⟩
end CrystallineSemistableComparison.D
