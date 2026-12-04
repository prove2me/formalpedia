-- Prove2me | solution 1 for Formalism.L2.Ker.snum_relIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:03:09.747662+00:00
-- url     : https://prove2.me/submissions/ccec0788-06fe-4b14-9832-88dbd58a0b04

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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
theorem _root_.solution {V : Type} [AddCommGroup V] {S : Finset ℕ} (Λ₁ Λ₂ : AddSubgroup V) (c : ℕ) (hS : SNum S c) (h0 : relIdx Λ₁ Λ₂ ≠ 0)
    (hk : ∀ x ∈ Λ₂, c • x ∈ Λ₁) : SNum S (relIdx Λ₁ Λ₂) := by
  refine ⟨Nat.pos_of_ne_zero h0, fun q hq hd => ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  have : (Λ₁.addSubgroupOf Λ₂).FiniteIndex := ⟨h0⟩
  have : Finite (Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂) := AddSubgroup.finite_quotient_of_finiteIndex
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂) q hd
  have h1 : c • x = 0 := by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_addSubgroupOf.2 (hk y y.2)
  have h2 := addOrderOf_dvd_of_nsmul_eq_zero h1
  rw [hx] at h2
  exact hS.2 q hq h2
end Formalism.L2.Ker
