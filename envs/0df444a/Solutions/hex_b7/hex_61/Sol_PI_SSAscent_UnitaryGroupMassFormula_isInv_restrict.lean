-- Prove2me | solution 1 for PI.SSAscent.UnitaryGroupMassFormula.isInv_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:00:16.319741+00:00
-- url     : https://prove2.me/submissions/3075af83-14e5-4391-8a3b-a4aa9a33fd43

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
set_option autoImplicit false
open PI PI.SSAscent PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
variable {k : Type} [Field k] {a : ℕ}
namespace PI.SSAscent.UnitaryGroupMassFormula
theorem _root_.solution {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin a) k)
    (N : Submodule (imAlg ρ) (Fin a → k)) : IsInv ρ (N.restrictScalars k) := by
  intro g v hv
  have hg : (ρ g : Matrix (Fin a) (Fin a) k) ∈ imAlg ρ :=
    Algebra.subset_adjoin ⟨g, rfl⟩
  have hmem : (⟨_, hg⟩ : imAlg ρ) • v ∈ N := N.smul_mem _ hv
  rw [smul_sub_def] at hmem
  exact hmem
end PI.SSAscent.UnitaryGroupMassFormula
