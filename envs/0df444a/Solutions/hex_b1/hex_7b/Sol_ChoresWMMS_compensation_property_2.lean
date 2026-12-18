-- Prove2me | solution 1 for ChoresWMMS.compensation_property_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:31:28.249726+00:00
-- url     : https://prove2.me/submissions/09ac5d2a-4089-481d-9701-069f06733835

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace CP2

open Finset

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem wmms_le_partition (I : Instance N M) (hw : ∀ j, 0 < I.w j) (i : N) (A : M → N) (c : ℝ)
    (h : ∀ j, I.cost i (bundle A j) ≤ c * I.w j) : WMMS I i ≤ I.w i * c := by
  unfold WMMS
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ A)) ?_
  apply Finset.sup'_le
  intro j _
  rw [div_le_iff₀ (hw j)]; exact h j

/-- The bundles of a partition add up to the whole item set. -/
theorem sum_bundles (I : Instance N M) (i : N) (A : M → N) :
    ∑ j, I.cost i (bundle A j) = I.cost i univ := by
  unfold Instance.cost bundle
  exact Finset.sum_fiberwise univ A (fun e => I.v i e)

/-- Max of ratios dominates the ratio of the sums. -/
theorem wmms_ge_avg (I : Instance N M) (hw : ∀ j, 0 < I.w j) (i : N) :
    I.w i * (I.cost i univ / ∑ l, I.w l) ≤ WMMS I i := by
  unfold WMMS
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  apply Finset.le_inf'
  intro A _
  have hW : 0 < ∑ l, I.w l := Finset.sum_pos (fun l _ => hw l) univ_nonempty
  rw [div_le_iff₀ hW, ← sum_bundles I i A, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have := Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (Finset.mem_univ j)
  rw [div_le_iff₀ (hw j)] at this
  exact this

end CP2
end ChoresWMMS

open ChoresWMMS ChoresWMMS.CP2 Finset in
theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (i : N) :
    (addWMMSCompensation I B).Valid ∧
    WMMS (addWMMSCompensation I B) i = WMMS I i ∧
    WMMS (addWMMSCompensation I B) i =
      I.w i * (addWMMSCompensation I B).cost i univ / ∑ l, I.w l := by
  set J := addWMMSCompensation I B with hJ
  set μ := WMMS I i / I.w i with hμ
  have hW : 0 < ∑ l, I.w l := Finset.sum_pos (fun l _ => hI.1 l) univ_nonempty
  have hJw : ∀ j, J.w j = I.w j := fun j => rfl
  -- total cost of agent i in J is μ · W
  have htot : J.cost i univ = μ * ∑ l, I.w l := by
    unfold Instance.cost
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [J, addWMMSCompensation]
    have : ∀ x : N, (∑ y : N, (if x = i then WMMS I i / I.w i * I.w y - I.cost i (bundle (B i) y) else 0)) =
        if x = i then ∑ y, (WMMS I i / I.w i * I.w y - I.cost i (bundle (B i) y)) else 0 := by
      intro x; split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq' univ i, Finset.mem_univ, if_true]
    rw [Finset.sum_sub_distrib, sum_bundles I i (B i), ← Finset.mul_sum]
    rw [hμ]; unfold Instance.cost; ring
  -- upper bound: compensated WMMS partition
  have hle : WMMS J i ≤ WMMS I i := by
    have := wmms_le_partition J hI.1 i (fun x => match x with
      | Sum.inl e => B i e
      | Sum.inr (_, j) => j) μ (fun j => by
        unfold Instance.cost bundle
        rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [J, addWMMSCompensation]
        have : ∀ x : N, (∑ y : N, if y = j then (if x = i then WMMS I i / I.w i * I.w y -
            I.cost i (bundle (B i) y) else 0) else 0) =
            if x = i then WMMS I i / I.w i * I.w j - I.cost i (bundle (B i) j) else 0 := by
          intro x; rw [Finset.sum_ite_eq' univ j]; simp
        simp only [this, Finset.sum_ite_eq' univ i, Finset.mem_univ, if_true]
        have hc : ∑ e, (if B i e = j then I.v i e else 0) = I.cost i (bundle (B i) j) := by
          unfold Instance.cost bundle; rw [Finset.sum_filter]
        rw [hc]; simp [μ])
    rw [hJw i, hμ, mul_div_cancel₀ _ (hI.1 i).ne'] at this
    exact this
  -- lower bound: averaging
  have hge : WMMS I i ≤ WMMS J i := by
    have := wmms_ge_avg J (fun j => hI.1 j) i
    simp only [hJw] at this
    rw [htot, mul_div_assoc, div_self hW.ne', mul_one, hμ,
      mul_div_cancel₀ _ (hI.1 i).ne'] at this
    exact this
  have heq : WMMS J i = WMMS I i := le_antisymm hle hge
  have hval : J.Valid := by
    refine ⟨fun j => hI.1 j, ?_⟩
    rintro k (e | ⟨k', j⟩)
    · exact hI.2 k e
    · simp only [J, addWMMSCompensation]
      split_ifs with h
      · have := hB k j
        rw [div_le_iff₀ (hI.1 j)] at this
        linarith
      · exact le_refl 0
  refine ⟨hval, heq, ?_⟩
  rw [heq, htot, hμ]
  field_simp [hW.ne', (hI.1 i).ne']
