-- Prove2me | solution 1 for GlobalTheory.KerWt.mem_TS_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:19:00.686482+00:00
-- url     : https://prove2.me/submissions/0f65d861-ad59-4605-ba77-5732d120c65c

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_7f.hex_e1.Thm_Formalism_GradedWeylDivisibility_ldtensor_prod_monomial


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
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}
namespace GlobalTheory.KerWt
theorem _root_.solution [Fintype ι] (W : ι → Submodule K (MvPolynomial (Fin n × Fin n) K)) (Q : Pol K ι n) : Q ∈ TS W ∅ := by
  classical
  rw [Q.as_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  have hm : m = ∑ t, (gOf t m).mapDomain (Prod.mk t) := by
    ext ⟨t, v⟩
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single t]
    · exact (Finsupp.mapDomain_apply (Prod.mk_right_injective t) (gOf t m) v).symm
    · intro σ _ hσ
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨w, hw⟩
      exact hσ (congrArg Prod.fst hw)
    · intro h; exact absurd (Finset.mem_univ _) h
  have h : (monomial m (coeff m Q) : Pol K ι n) = coeff m Q • ∏ σ, blockEmb K σ (monomial (gOf σ m) (1 : K)) := by
    rw [ldtensor_prod_monomial, smul_monomial, smul_eq_mul, mul_one, ← hm]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun σ hσ => absurd hσ (Finset.notMem_empty σ), rfl⟩)
end GlobalTheory.KerWt
