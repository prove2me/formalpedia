-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.CarPinVt.hsSum_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:47:42.709119+00:00
-- url     : https://prove2.me/submissions/c4640873-b7f6-409d-8b19-a5a988476005

import Mathlib
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_05.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinVt
variable {H' H : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
namespace Formalism.L2.SG.Pf.Carrier.CarPinVt
theorem _root_.solution {ι κ : Type*} [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℂ H') (c : OrthonormalBasis κ ℂ H')
    (A A' : H' →L[ℂ] H) : ∑ i, ⟪A (b i), A' (b i)⟫_ℂ = ∑ k, ⟪A (c k), A' (c k)⟫_ℂ := by

  set e := stdOrthonormalBasis ℂ H
  have h1 : ∀ x : H', ⟪A x, A' x⟫_ℂ = ∑ j, ⟪ContinuousLinearMap.adjoint A' (e j), x⟫_ℂ *
      ⟪x, ContinuousLinearMap.adjoint A (e j)⟫_ℂ := by
    intro x
    rw [← e.sum_inner_mul_inner (A x) (A' x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [OrthonormalBasis.sum_inner_mul_inner]
end Formalism.L2.SG.Pf.Carrier.CarPinVt
