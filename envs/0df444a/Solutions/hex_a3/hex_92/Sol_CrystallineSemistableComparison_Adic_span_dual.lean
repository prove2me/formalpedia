-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.span_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:39:56.258815+00:00
-- url     : https://prove2.me/submissions/d86f8c0d-5051-4fd0-9ecb-6f9c363a1646

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.Adic
theorem _root_.solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Set (Module.Dual K V)) (h : ∀ v, (∀ f ∈ F, f v = 0) → v = 0) : Submodule.span K F = ⊤ := by
  set W := Submodule.span K F
  have h1 : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_dualCoannihilator] at hv
    exact (Submodule.mem_bot K).2 (h v fun f hf => hv f (Submodule.subset_span hf))
  have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)
  rw [h1, Submodule.dualAnnihilator_bot] at this
  exact this.symm
end CrystallineSemistableComparison.Adic
