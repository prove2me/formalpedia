-- Prove2me | solution 1 for Formalism.L2.Ker.theta_coset_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:05:08.734965+00:00
-- url     : https://prove2.me/submissions/e1c72798-a164-4e3b-9945-07fb67a85355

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
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_28.hex_3c.Thm_Formalism_L2_Ker_twist_lattice_kernel
import Theorems.hex_b5.hex_17.Thm_Formalism_L2_Ker_half_periods_torsion
import Theorems.hex_50.hex_a6.Thm_Formalism_L2_Ker_snum_relIdx
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_07.hex_a9.Thm_Formalism_L2_Th1_H_cosetRepsExist
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
namespace Formalism.L2.Ker
theorem _root_.solution : ThCKer := by
  intro E _ _ _ ι _ a b emb δ d sc AA0 SS N N' c S Ξ θ hL h1 h2 h3 hS hΞ
  obtain ⟨tA, tB, tL⟩ := half_periods_torsion E ι a b emb δ AA0 SS N N' c hS.1
  have r1 := repsOf_spec _ _ h1
  have r2 := repsOf_spec _ _ h2
  have r3 := repsOf_spec _ _ h3
  refine twist_lattice_kernel _ (HV sc) (Real.sqrt d / 2) (LamC emb δ AA0 N N') S _ _ _ _ θ hL
    (fun x hx => ⟨c, hS, tA x (r1.1 x hx)⟩) (fun x hx => ⟨c, hS, tA x (r2.1 x hx).2⟩) (fun x hx => ⟨c, hS, tB x (r3.1 x hx)⟩) ?_ ?_
  · rw [(cosetRepsExist _ _ _ h2).2 _ r2]
    exact snum_relIdx _ _ c hS h2 fun x hx => tL x hx.1
  · intro x _ s _
    unfold onV
    split_ifs
    · exact hΞ _
    · exact IntOff.zero
end Formalism.L2.Ker
