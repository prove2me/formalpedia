-- Prove2me | solution 1 for PI.StrongApproxE.local_open_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:17.714954+00:00
-- url     : https://prove2.me/submissions/16b68422-98e5-4fd7-b9c6-1f281753175f

import Mathlib
import Definitions.hex_e2.hex_2d.Def_Formalism_PeriodIntegrals_StrongApproxE
import Definitions.hex_f5.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocSmall
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_ExistsLatticeAutomorphismApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open PI PI.StrongApproxE
open Formalism.MainNotions.S.Loc
namespace PI.StrongApproxE
theorem _root_.solution : LocOpen := by
  intro F E _ _ _ _ _ sig p L U hU n w
  have := L.top
  let f : Fin n → (L.Fp →+ L.Ep) := fun i =>
    (LinearMap.smulRight (LinearMap.id : L.Fp →ₗ[L.Fp] L.Fp) (w i)).toAddMonoidHom
  have hf : ∀ i α, f i α = α • w i := fun i α => rfl
  refine ⟨⨅ i, (U.comap (f i)), ?_, ?_⟩
  · rw [AddSubgroup.coe_iInf]
    refine isOpen_iInter_of_finite (fun i => ?_)
    have hc : Continuous (f i) := by
      have : (f i : L.Fp → L.Ep) = fun α => α • w i := funext (hf i)
      rw [this]
      exact continuous_id.smul continuous_const
    exact hU.preimage hc
  · intro α hα i
    rw [AddSubgroup.mem_iInf] at hα
    have := hα i
    rw [AddSubgroup.mem_comap, hf] at this
    exact this
end PI.StrongApproxE
