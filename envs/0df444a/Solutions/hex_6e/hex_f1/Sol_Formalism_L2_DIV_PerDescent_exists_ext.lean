-- Prove2me | solution 1 for Formalism.L2.DIV.PerDescent.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:14:36.981127+00:00
-- url     : https://prove2.me/submissions/48cac8ed-7e7d-43bc-a34e-5e2fb5095f6e

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_9b.hex_2b.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RationalColumns_Descent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.PerDescent
open Formalism.BasicNotions
namespace Formalism.L2.DIV.PerDescent
theorem _root_.solution (D : D7) (γ : D.div.RR.V →ₗ[D.what₂.LL] D.what₂.LL) :
    ∃ Λ : D.what₂.EE →ₗ[ℂ] ℂ, ∀ v, Λ (D.jEE v) = D.what₂.embLL (γ v) := by
  let B : Module.Basis D.div.RR.ι ℂ D.what₂.EE := Module.Basis.mk D.jEE_basis.1 (le_of_eq D.jEE_basis.2.symm)
  refine ⟨B.constr ℂ fun i => D.what₂.embLL (γ (D.div.RR.b i)), fun v => ?_⟩
  have hB : ∀ i, B i = D.jEE (D.div.RR.b i) := fun i => Module.Basis.mk_apply _ _ i
  conv_lhs => rw [← D.div.RR.b.linearCombination_repr v]
  conv_rhs => rw [← D.div.RR.b.linearCombination_repr v]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ, map_smul, ← hB, Module.Basis.constr_basis, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
end Formalism.L2.DIV.PerDescent
