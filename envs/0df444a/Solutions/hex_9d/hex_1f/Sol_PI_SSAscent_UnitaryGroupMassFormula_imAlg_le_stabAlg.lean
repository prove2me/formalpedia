-- Prove2me | solution 1 for PI.SSAscent.UnitaryGroupMassFormula.imAlg_le_stabAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:00:11.629892+00:00
-- url     : https://prove2.me/submissions/92e51c19-d3dc-4899-890d-00fc6f13c067

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
import Definitions.hex_a3.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_IsSemisimpleOfIsSSRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
section Bridge
variable {k : Type} [Field k] {a : ℕ}
private theorem mem_stabAlg_iff (W : Submodule k (Fin a → k))
    (x : Matrix (Fin a) (Fin a) k) : x ∈ stabAlg W ↔ ∀ v ∈ W, x *ᵥ v ∈ W :=
  Iff.rfl
end Bridge
end PI.SSAscent.UnitaryGroupMassFormula
end

set_option autoImplicit false
open PI PI.SSAscent PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
variable {k : Type} [Field k] {a : ℕ}
namespace PI.SSAscent.UnitaryGroupMassFormula
theorem _root_.solution {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin a) k) (W : Submodule k (Fin a → k))
    (h : IsInv ρ W) : imAlg ρ ≤ stabAlg W := by
  unfold imAlg
  rw [Algebra.adjoin_le_iff]
  rintro _ ⟨g, rfl⟩
  exact (mem_stabAlg_iff W _).mpr (fun v hv => h g v hv)
end PI.SSAscent.UnitaryGroupMassFormula
