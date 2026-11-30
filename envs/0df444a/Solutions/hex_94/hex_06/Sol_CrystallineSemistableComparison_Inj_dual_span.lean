-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.dual_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:34.605016+00:00
-- url     : https://prove2.me/submissions/61848a61-da09-4b30-af01-2ede0e0fa8a6

import Mathlib
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Module.Dual k V) (hf : ∀ v, (∀ i, f i v = 0) → v = 0) (g : Module.Dual k V) :
    ∃ c : ι → k, ∀ v, g v = ∑ i, c i * f i v := by
  have hker : LinearMap.ker (LinearMap.pi f) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    exact hf v fun i => congrFun hv i
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.pi f) hker
  refine ⟨fun i => g (ρ (Pi.single i 1)), fun v => ?_⟩
  have h1 : v = ρ (LinearMap.pi f v) := by rw [← LinearMap.comp_apply, hρ, LinearMap.id_apply]
  have h2 : LinearMap.pi f v = ∑ i, f i v • Pi.single i (1 : k) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1, h2]
  simp [map_sum, mul_comm]
end CrystallineSemistableComparison.Inj
