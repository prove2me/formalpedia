-- Prove2me | solution 1 for Formalism.L2.Ker.HV_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:39:01.867288+00:00
-- url     : https://prove2.me/submissions/84bde4d0-8e5f-4cbf-b4ff-55567ef6f5b6

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Theorems.hex_5f.hex_ff.Thm_Formalism_L2_Ker_formV_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open Formalism.L2.Col
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (A : ℝ) (z w : TaylorLogMetric.VC D a b) :
    HV A⁻¹ (fun τ => z (s.iT τ) : VV X.Tau a b) (fun τ => w (s.iT τ)) = formV A D.what₂.Tau a b z w := by
  have h := Equiv.sum_comp s.iT fun τ' => ∑ i, ∑ j, z τ' i j * (starRingEnd ℂ) (w τ' i j)
  show ((A⁻¹ : ℝ) : ℂ) * (∑ τ, ∑ i, ∑ j, z (s.iT τ) i j * (starRingEnd ℂ) (w (s.iT τ) i j)) = _
  rw [h, formV_apply]
  push_cast
  rw [div_eq_inv_mul]
end Formalism.L2.Ker
