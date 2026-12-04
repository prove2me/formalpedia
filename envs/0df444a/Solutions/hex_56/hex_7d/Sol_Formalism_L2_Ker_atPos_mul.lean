-- Prove2me | solution 1 for Formalism.L2.Ker.atPos_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:16:54.546488+00:00
-- url     : https://prove2.me/submissions/54485d70-953b-4fa5-ba45-77fc6d9c003b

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
import Theorems.hex_16.hex_d6.Thm_P2M_Formalism_L2_Ker_psi__psi_2cc220d3b6ce
import Theorems.hex_d4.hex_ea.Thm_Formalism_L2_Ker_psi_blockEmb
import Theorems.hex_52.hex_e5.Thm_Formalism_L2_Ker_coeff_psi_atPos
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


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
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}
namespace Formalism.L2.Ker
theorem _root_.solution (τ : ι) (π : MvPolynomial (Fin n × Fin n) K →ₗ[K] MvPolynomial (Fin n × Fin n) K) (G : MvPolynomial (Fin n × Fin n) K)
    (R : Pol K ι n) (R' : MvPolynomial (Off ι n τ) K) (hR : psi τ R = map C R') :
    atPos τ π (blockEmb K τ G * R) = blockEmb K τ (π G) * R := by
  have e : psi τ (atPos τ π (blockEmb K τ G * R)) = psi τ (blockEmb K τ (π G) * R) := by
    refine MvPolynomial.ext _ _ fun r => ?_
    rw [coeff_psi_atPos, map_mul, map_mul, psi_blockEmb, psi_blockEmb, hR, coeff_C_mul, coeff_C_mul, coeff_map, mul_comm G, mul_comm (π G),
      ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
  rw [← psi'_psi τ (atPos τ π (blockEmb K τ G * R)), e, psi'_psi]
end Formalism.L2.Ker
