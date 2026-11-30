-- Prove2me | solution 1 for GroupLabeledMatroid.Proximity.Supplement.rank_sum_label_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:32:15.65505+00:00
-- url     : https://prove2.me/submissions/22bc0e1d-27ec-4d0d-a1f8-d67cde2d8b49

import Theorems.hex_f7.hex_e4.Thm_GroupLabeledMatroid_Proximity_label_count_growth
import Theorems.hex_2a.hex_bc.Thm_GroupLabeledMatroid_Proximity_Supplement_filtered_rank_drop
import Mathlib.Data.Fin.Tuple.Sort

open GroupLabeledMatroid.Proximity

set_option linter.unusedSectionVars false

namespace P2M_SUPP4

variable {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

lemma coe_ground (M : Matroid E) : ((ground M : Finset E) : Set E) = M.E := by
  unfold ground; simp

lemma mem_labelsUnder (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (θ : ℝ) (D : Finset E)
    (hD : M.IsBase (D : Set E)) (hc : costSum c D ≤ θ) : labelSum ℓ D ∈ labelsUnder M ℓ c θ := by
  classical
  unfold labelsUnder
  rw [Finset.mem_image]
  refine ⟨D, ?_, rfl⟩
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, hD, hc⟩
  intro x hx
  have : (x : E) ∈ M.E := hD.subset_ground (by exact_mod_cast hx)
  rw [← coe_ground M] at this
  exact_mod_cast this

lemma eRank_eq (M : Matroid E) (B : Finset E) (hB : M.IsBase (B : Set E)) :
    M.eRank = (B.card : ℕ∞) := by
  rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard]

lemma rankOn_ground (M : Matroid E) (B : Finset E) (hB : M.IsBase (B : Set E)) :
    rankOn M (ground M) = B.card := by
  unfold rankOn
  rw [coe_ground, Matroid.eRk_ground, eRank_eq M B hB]
  simp

lemma basePrefix_zero {r : ℕ} (b : Fin r → E) : basePrefix b 0 = ∅ := by
  ext x; simp [basePrefix]

lemma basePrefix_r {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (horder : IsCostOrder c B b) : basePrefix b r = B := by
  rw [← horder.2.1]
  ext x; simp [basePrefix]

lemma mem_stageH_sub {r : ℕ} (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (b : Fin r → E)
    (i : Fin r) : stageH M ℓ c b i ⊆ (ground M).image ℓ := by
  classical
  unfold stageH; exact Finset.filter_subset _ _

end P2M_SUPP4

open P2M_SUPP4 in
theorem solution {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]
    (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (B : Finset E)
    (hB : IsUniqueLabelMinimum M ℓ c B) :
    ((labelsUnder M ℓ c (costSum c B)).card : ℤ) ≥
      (∑ h ∈ (ground M).image ℓ,
          (rankOn M ((colorClass M ℓ h).filter (fun e => ∀ x ∈ B, c e ≤ c x)) : ℤ)) -
        (rankOn M (ground M) : ℤ) + 1 := by
  have hBase := hB.1
  rw [rankOn_ground M B hBase]
  set r := B.card with hrdef
  have hmem := mem_labelsUnder M ℓ c (costSum c B) B hBase le_rfl
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · -- rank zero: every rank vanishes
    have hz : ∀ X : Finset E, rankOn M X = 0 := by
      intro X
      unfold rankOn
      have h1 := M.eRk_le_eRank (X : Set E)
      rw [eRank_eq M B hBase, ← hrdef, hr0] at h1
      simp [nonpos_iff_eq_zero.1 h1]
    simp only [hz, Nat.cast_zero, Finset.sum_const_zero, hr0]
    have : 0 < (labelsUnder M ℓ c (costSum c B)).card := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  -- cost order
  set e : Fin r → E := fun i => ((B.equivFin.symm i : B) : E) with he
  set σ := Tuple.sort (c ∘ e) with hσ
  set b : Fin r → E := e ∘ σ with hb
  have horder : IsCostOrder c B b := by
    refine ⟨?_, ?_, ?_⟩
    · exact (Subtype.val_injective.comp B.equivFin.symm.injective).comp σ.injective
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (B.equivFin.symm (σ i)).2
      · intro hx
        refine ⟨σ.symm (B.equivFin ⟨x, hx⟩), ?_⟩
        simp [hb, he]
    · exact Tuple.monotone_sort (c ∘ e)
  -- telescoping Corollary 11
  let Hc : ℕ → ℕ := fun k => if hk : k < r then (stageH M ℓ c b ⟨k, hk⟩).card else 0
  have claim1 : ∀ j, j ≤ r → (stageS M ℓ c B b 0).card + j ≥
      (stageS M ℓ c B b j).card + ∑ k ∈ Finset.range j, Hc k := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (Nat.le_of_succ_le hj)
      have h11 := label_count_growth M ℓ c B hB hr b horder ⟨j, hj⟩
      simp only at h11
      rw [Finset.sum_range_succ]
      have : Hc j = (stageH M ℓ c b ⟨j, hj⟩).card := by simp only [Hc]; rw [dif_pos (Nat.lt_of_succ_le hj)]
      omega
  have c1 := claim1 r le_rfl
  have hSr : (stageS M ℓ c B b r).card = 1 := by
    unfold stageS; simp
  have hS0 : stageS M ℓ c B b 0 = labelsUnder M ℓ c (costSum c B) := by
    unfold stageS
    rw [if_neg (by omega)]
    unfold stageMinor suffix
    rw [basePrefix_zero]
    simp
  rw [hSr, hS0] at c1
  -- telescoping Lemma 12
  let ind : ℕ → G → ℕ := fun k h =>
    if hk : k < r then (if h ∈ stageH M ℓ c b ⟨k, hk⟩ then 1 else 0) else 0
  have claim2 : ∀ h : G, ∀ j, j ≤ r →
      rankOn (stageMinor M b 0) (stageR M ℓ c b 0 h) ≤
      rankOn (stageMinor M b j) (stageR M ℓ c b j h) + ∑ k ∈ Finset.range j, ind k h := by
    intro h j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (Nat.le_of_succ_le hj)
      have h12 := GroupLabeledMatroid.Proximity.Supplement.filtered_rank_drop M ℓ c B hB hr b
        horder ⟨j, hj⟩ h
      simp only at h12
      rw [Finset.sum_range_succ]
      have : ind j h = (if h ∈ stageH M ℓ c b ⟨j, hj⟩ then 1 else 0) := by simp only [ind]; rw [dif_pos (Nat.lt_of_succ_le hj)]
      omega
  have hrk_r : ∀ h : G, rankOn (stageMinor M b r) (stageR M ℓ c b r h) = 0 := by
    intro h
    unfold rankOn stageMinor
    rw [basePrefix_r horder]
    have hb0 : (M.contract (B : Set E)).IsBase ∅ := by
      rw [hBase.indep.contract_isBase_iff]; simpa using hBase
    have h1 := (M.contract (B : Set E)).eRk_le_eRank (stageR M ℓ c b r h : Set E)
    rw [← hb0.encard_eq_eRank, Set.encard_empty] at h1
    simp [nonpos_iff_eq_zero.1 h1]
  have hrk0 : ∀ h : G, rankOn (stageMinor M b 0) (stageR M ℓ c b 0 h) =
      rankOn M ((colorClass M ℓ h).filter (fun e => ∀ x ∈ B, c e ≤ c x)) := by
    intro h
    have hm : stageMinor M b 0 = M := by
      unfold stageMinor; rw [basePrefix_zero]; simp
    rw [hm]
    congr 1
    unfold stageR stageColor
    rw [dif_pos hr, basePrefix_zero, Finset.sdiff_empty]
    apply Finset.filter_congr
    intro x _
    constructor
    · intro hx y hy
      rw [← horder.2.1] at hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact le_trans hx (horder.2.2 (Fin.mk_le_mk.2 (Nat.zero_le _) : (⟨0, hr⟩ : Fin r) ≤ j))
    · intro hx
      apply hx
      rw [← horder.2.1]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsum : ∑ h ∈ (ground M).image ℓ,
      rankOn M ((colorClass M ℓ h).filter (fun e => ∀ x ∈ B, c e ≤ c x)) ≤
      ∑ k ∈ Finset.range r, Hc k := by
    calc ∑ h ∈ (ground M).image ℓ,
          rankOn M ((colorClass M ℓ h).filter (fun e => ∀ x ∈ B, c e ≤ c x))
        ≤ ∑ h ∈ (ground M).image ℓ, ∑ k ∈ Finset.range r, ind k h := by
          apply Finset.sum_le_sum
          intro h _
          have := claim2 h r le_rfl
          rw [hrk_r h, hrk0 h, zero_add] at this
          exact this
      _ = ∑ k ∈ Finset.range r, ∑ h ∈ (ground M).image ℓ, ind k h := Finset.sum_comm
      _ = ∑ k ∈ Finset.range r, Hc k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          simp only [ind, Hc, dif_pos hk]
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 (mem_stageH_sub M ℓ c b ⟨k, hk⟩)]
          simp
  have hcast : ((∑ h ∈ (ground M).image ℓ,
      rankOn M ((colorClass M ℓ h).filter (fun e => ∀ x ∈ B, c e ≤ c x)) : ℕ) : ℤ) =
      ∑ h ∈ (ground M).image ℓ,
        (rankOn M ((colorClass M ℓ h).filter (fun e => ∀ x ∈ B, c e ≤ c x)) : ℤ) := by
    push_cast; rfl
  rw [← hcast]
  omega
