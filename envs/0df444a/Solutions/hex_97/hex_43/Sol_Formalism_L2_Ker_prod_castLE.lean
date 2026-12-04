-- Prove2me | solution 1 for Formalism.L2.Ker.prod_castLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:50.015508+00:00
-- url     : https://prove2.me/submissions/dff523d3-0390-4dd7-91f9-fd1ec5f737d1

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
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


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
open MvPolynomial Formalism.L2.DIV
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b n : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution {M : Type} [CommMonoid M] (h : a ≤ b) (f : Fin b → M) (h0 : ∀ r : Fin b, a ≤ r.1 → f r = 1) :
    ∏ r, f r = ∏ r : Fin a, f (Fin.castLE h r) := by
  have e : ∏ r : Fin a, f (Fin.castLE h r) = ∏ r ∈ Finset.univ.map (Fin.castLEEmb h), f r := by
    rw [Finset.prod_map]; rfl
  rw [e]
  refine (Finset.prod_subset (Finset.subset_univ _) fun r _ hr => h0 r ?_).symm
  by_contra hlt
  exact hr (Finset.mem_map.2 ⟨⟨r.1, not_le.1 hlt⟩, Finset.mem_univ _, rfl⟩)
end Formalism.L2.Ker
