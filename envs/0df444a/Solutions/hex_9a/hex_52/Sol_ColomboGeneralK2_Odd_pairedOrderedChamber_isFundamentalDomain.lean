-- Prove2me | solution 1 for ColomboGeneralK2.Odd.pairedOrderedChamber_isFundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:43:22.351165+00:00
-- url     : https://prove2.me/submissions/c6ba9099-515f-4ffb-8522-3d570e403068

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_2a.hex_a3.Thm_ColomboGeneralK2_Odd_pairTuplePerm_smul_fst
import Theorems.hex_e7.hex_14.Thm_ColomboGeneralK2_Odd_pairTuplePerm_smul_snd
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_dd.hex_82.Thm_ColomboGeneralK2_Odd_coordinateDifference_apply
import Theorems.hex_23.hex_2b.Thm_ColomboGeneralK2_Odd_disjoint_smul_orderedChamber
import Theorems.hex_f9.hex_e7.Thm_ColomboGeneralK2_Odd_exists_perm_smul_mem_orderedChamber
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_f7.hex_c4.Thm_ColomboGeneralK2_Odd_measurableSet_orderedChamber
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_62.hex_8c.Thm_ColomboGeneralK2_Odd_splitDet_self
import Theorems.hex_2f.hex_47.Thm_ColomboGeneralK2_Odd_splitMatrix_self
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_9e.hex_ad.Thm_ColomboGeneralK2_Odd_tupleVolume_ae_injective
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_7b.hex_5a.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_one
import Theorems.hex_1d.hex_00.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_three
import Theorems.hex_c9.hex_51.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_two
import Theorems.hex_ce.hex_a2.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_left
import Theorems.hex_bf.hex_bd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_right
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_a5.hex_86.Thm_ColomboGeneralK2_pairColumnEquiv_left_val
import Theorems.hex_9c.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_right_val
import Theorems.hex_76.hex_79.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_left
import Theorems.hex_72.hex_10.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_right
import Theorems.hex_77.hex_5e.Thm_ColomboGeneralK2_perfectShufflePerm_sign_one
import Theorems.hex_87.hex_43.Thm_ColomboGeneralK2_perfectShufflePerm_sign_three
import Theorems.hex_c9.hex_67.Thm_ColomboGeneralK2_perfectShufflePerm_sign_two
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_ec.hex_eb.Thm_ColomboGeneralK2_sumSideEquiv_inl
import Theorems.hex_9b.hex_41.Thm_ColomboGeneralK2_sumSideEquiv_inr
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.coordinateDifference_apply
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splitDet_self
attribute [local simp] ColomboGeneralK2.Odd.splitMatrix_self
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_one
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_three
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_two
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_left
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_right
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_left_val
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_right_val
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_left
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_right
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_one
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_three
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_two
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inl
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inr


attribute [local simp] ColomboGeneralK2.Odd.pairTuplePerm_smul_fst
attribute [local simp] ColomboGeneralK2.Odd.pairTuplePerm_smul_snd
section
namespace ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
private theorem measurableSet_tupleInjective (m : Nat) :
    MeasurableSet {t : Fin m → Real | Function.Injective t} := by
  have hset : {t : Fin m → Real | Function.Injective t} =
      ⋂ i : Fin m, ⋂ j : Fin m,
        {t : Fin m → Real | i = j ∨ t i ≠ t j} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro ht i j
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr (fun h ↦ hij (ht h))
    · intro ht i j h
      by_contra hij
      exact (ht i j).resolve_left hij h
  rw [hset]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have heq : MeasurableSet {t : Fin m → Real | t i = t j} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    have hsets : {t : Fin m → Real | i = j ∨ t i ≠ t j} =
        {t : Fin m → Real | t i = t j}ᶜ := by
      ext t
      simp [hij]
    rw [hsets]
    exact heq.compl
private theorem pair_smul_prod_set {m : Nat}
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
    (A B : Set (Fin m → Real)) :
    g • (A ×ˢ B) = (g.1 • A) ×ˢ (g.2 • B) := by
  ext z
  constructor
  · intro hz
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hz
    change g.1⁻¹ • z.1 ∈ A ∧ g.2⁻¹ • z.2 ∈ B at hz
    constructor
    · rw [Set.mem_smul_set_iff_inv_smul_mem]
      exact hz.1
    · rw [Set.mem_smul_set_iff_inv_smul_mem]
      exact hz.2
  · intro hz
    rcases hz with ⟨hzA, hzB⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hzA hzB
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change g.1⁻¹ • z.1 ∈ A ∧ g.2⁻¹ • z.2 ∈ B
    exact ⟨hzA, hzB⟩
end
end ColomboGeneralK2.Odd
end

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution (m : Nat) :
    IsFundamentalDomain
      (Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
      (orderedChamber m ×ˢ orderedChamber m)
      ((tupleVolume m).prod (tupleVolume m)) := by
  refine IsFundamentalDomain.mk''
    ((measurableSet_orderedChamber m).prod
      (measurableSet_orderedChamber m)).nullMeasurableSet ?_ ?_ ?_
  · have hae : ∀ᵐ z : (Fin m → Real) × (Fin m → Real)
        ∂((tupleVolume m).prod (tupleVolume m)),
        Function.Injective z.1 ∧ Function.Injective z.2 := by
      change ∀ᵐ z : (Fin m → Real) × (Fin m → Real)
        ∂((tupleVolume m).prod (tupleVolume m)),
        z ∈ ({t : Fin m → Real | Function.Injective t} ×ˢ
          {t : Fin m → Real | Function.Injective t})
      apply (Measure.ae_prod_iff_ae_ae
        ((measurableSet_tupleInjective m).prod (measurableSet_tupleInjective m))).2
      filter_upwards [tupleVolume_ae_injective] with a ha
      filter_upwards [tupleVolume_ae_injective] with b hb
      exact ⟨ha, hb⟩
    filter_upwards [hae] with z hz
    rcases exists_perm_smul_mem_orderedChamber z.1 hz.1 with ⟨σ, hσ⟩
    rcases exists_perm_smul_mem_orderedChamber z.2 hz.2 with ⟨τ, hτ⟩
    exact ⟨(σ, τ), hσ, hτ⟩
  · intro g hg
    rw [pair_smul_prod_set]
    by_cases hσ : g.1 = 1
    · have hτ : g.2 ≠ 1 := by
        intro h
        apply hg
        exact Prod.ext hσ h
      apply Disjoint.aedisjoint
      rw [Set.disjoint_left]
      intro z hz hch
      exact (Set.disjoint_left.mp
        (disjoint_smul_orderedChamber g.2 hτ)) hz.2 hch.2
    · apply Disjoint.aedisjoint
      rw [Set.disjoint_left]
      intro z hz hch
      exact (Set.disjoint_left.mp
        (disjoint_smul_orderedChamber g.1 hσ)) hz.1 hch.1
  · intro g
    exact (pairTuplePerm_measurePreserving g).quasiMeasurePreserving
end ColomboGeneralK2.Odd
