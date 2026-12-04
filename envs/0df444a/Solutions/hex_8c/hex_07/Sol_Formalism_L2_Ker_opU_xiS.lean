-- Prove2me | solution 1 for Formalism.L2.Ker.opU_xiS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:36:33.513248+00:00
-- url     : https://prove2.me/submissions/7ea9b96d-724a-4ca4-be77-3691508494e4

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
import Theorems.hex_d8.hex_ba.Thm_Formalism_L2_Ker_opU_sum
import Theorems.hex_6a.hex_70.Thm_Formalism_L2_Ker_opU_smul
import Theorems.hex_45.hex_f7.Thm_Formalism_L2_Th1_H_heisenbergMul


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
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Finset ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (H : Sesq V) (hH : IsHerm H) (α : V → ℂ) (vol : ℝ) (SA SB : Finset V) (Φ e : V → ℂ) (x z : V) :
    opU H x (xiS H α vol SA SB Φ e) z = ∑ y ∈ SB, (hatS H vol SA Φ y * α y *
      Complex.exp (((-1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I * (altE H x y : ℂ)))) * opU H (x + y) e z := by
  have h : xiS H α vol SA SB Φ e = fun v => ∑ y ∈ SB, (hatS H vol SA Φ y * α y) * opU H y e v := rfl
  rw [h, opU_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [opU_smul, heisenbergMul V H hH x y e z]
  have : -(Real.pi : ℂ) * Complex.I * (altE H x y : ℂ) = ((-1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I * (altE H x y : ℂ)) := by
    push_cast; ring
  rw [this]; ring
end Formalism.L2.Ker
