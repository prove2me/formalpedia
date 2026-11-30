-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:18:30.35321+00:00
-- url     : https://prove2.me/submissions/501a13ad-e643-49ed-9320-e11950d34b03

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_02.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsDominantTopWeightNonzero
import Theorems.hex_4a.hex_ee.Thm_Formalism_MainNotions_G_ColumnFamilies_partialAct_eq_fullAct_of_vars_lt
import Theorems.hex_f8.hex_a7.Thm_Formalism_MainNotions_G_ColumnFamilies_partialWeight_eq_torusWeight_of_lt
import Theorems.hex_6e.hex_ca.Thm_Formalism_MainNotions_G_ColumnFamilies_exists_dominant_top_weight_nonzero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_59.hex_9e.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_DominanceOrderLemmas_vars_act
import Theorems.hex_5e.hex_f4.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_DominanceOrderLemmas_vars_of_polB
import Theorems.hex_e9.hex_f7.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_psiPath_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : RestTop := by
  classical
  intro k _ n N isVec B pi G hpi hG hgood
  have hG' : G ∈ Submodule.span k
      (Set.range fun x : PathIdx n N isVec B => psiPath k isVec x.1.1 N x.1.2) := by
    rw [(Top.psiPath_basis n N isVec B k).2]
    exact hG
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hG'
  have key : ∀ x ∈ c.support, x.1.1 N ∈ pi := by
    intro x hx
    obtain ⟨μ₀, ha, hd, hne⟩ := exists_dominant_top_weight_nonzero k n N isVec B c x hx
    rw [hc] at hne
    have hne' : weightedHomogeneousComponent (torusW isVec) μ₀
        (actAll isVec (Formalism.InvariantFactorPaths.GelfandTsetlinBases.genMat k n) (Formalism.InvariantFactorPaths.GelfandTsetlinBases.genMat k n)⁻¹
          (map (algebraMap k (GenField k n)) G)) ≠ 0 := hne
    obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 hne'
    rw [coeff_weightedHomogeneousComponent] at he
    split_ifs at he with hw
    · have hvG : ∀ y ∈ (map (algebraMap k (GenField k n)) G).vars, y.1 < N :=
        fun y hy => DominanceOrderLemmas.vars_of_polB hG y (vars_map G (algebraMap k (GenField k n)) hy)
      have hmem : e ∈ (actI isVec N (Formalism.InvariantFactorPaths.GelfandTsetlinBases.genMat k n) (Formalism.InvariantFactorPaths.GelfandTsetlinBases.genMat k n)⁻¹
          (map (algebraMap k (GenField k n)) G)).support := by
        rw [partialAct_eq_fullAct_of_vars_lt _ _ _ _ hvG]
        exact mem_support_iff.2 he
      have hwt : Finsupp.weight (wtI isVec N) e = μ₀ := by
        rw [partialWeight_eq_torusWeight_of_lt]
        · exact hw
        · intro y hy
          exact DominanceOrderLemmas.vars_act isVec _ _ hvG y ((mem_vars_iff_mem_support y).2 ⟨e, mem_support_iff.2 he, hy⟩)
      have h3 := hgood e hmem (by rw [hwt]; exact ha)
      rw [hwt] at h3
      exact hpi μ₀ h3 _ (x.2.1.2.1 N le_rfl) hd
    · exact absurd rfl he
  rw [← hc]
  exact Submodule.sum_mem _ fun x hx =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, key x hx, rfl⟩)
end Formalism.MainNotions.G.ColumnFamilies
