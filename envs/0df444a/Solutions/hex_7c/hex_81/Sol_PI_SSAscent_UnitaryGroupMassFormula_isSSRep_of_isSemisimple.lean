-- Prove2me | solution 1 for PI.SSAscent.UnitaryGroupMassFormula.isSSRep_of_isSemisimple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:22:24.687739+00:00
-- url     : https://prove2.me/submissions/0b542fde-7dc1-4a3c-93e3-8a05e1e28a15

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
import Definitions.hex_a3.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_IsSemisimpleOfIsSSRep
import Theorems.hex_9d.hex_1f.Thm_PI_SSAscent_UnitaryGroupMassFormula_imAlg_le_stabAlg
import Theorems.hex_b7.hex_61.Thm_PI_SSAscent_UnitaryGroupMassFormula_isInv_restrict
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
private theorem mem_liftSub_iff (A : Subalgebra k (Matrix (Fin a) (Fin a) k))
    (W : Submodule k (Fin a → k)) (h : A ≤ stabAlg W) (v : Fin a → k) :
    v ∈ liftSub A W h ↔ v ∈ W :=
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
theorem _root_.solution {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin a) k)
    (h : IsSemisimpleModule (imAlg ρ) (Fin a → k)) : IsSSRep ρ := by
  intro W hW
  have hle : imAlg ρ ≤ stabAlg W := imAlg_le_stabAlg ρ W hW
  obtain ⟨N', hc⟩ := exists_isCompl (liftSub (imAlg ρ) W hle)
  refine ⟨N'.restrictScalars k, isInv_restrict ρ N', ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxW hxN'
    exact (Submodule.disjoint_def.mp hc.disjoint) x
      ((mem_liftSub_iff _ W hle x).mpr hxW) hxN'
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    have hx : x ∈ liftSub (imAlg ρ) W hle ⊔ N' := by
      rw [codisjoint_iff.mp hc.codisjoint]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨y, (mem_liftSub_iff _ W hle y).mp hy, z, hz, hyz⟩
end PI.SSAscent.UnitaryGroupMassFormula
