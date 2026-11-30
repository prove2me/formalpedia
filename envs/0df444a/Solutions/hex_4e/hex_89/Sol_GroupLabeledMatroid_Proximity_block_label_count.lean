-- Prove2me | solution 1 for GroupLabeledMatroid.Proximity.block_label_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:30:27.8743+00:00
-- url     : https://prove2.me/submissions/a09c42b2-56d8-48fd-9a62-5584120014ef

import Theorems.hex_f7.hex_e4.Thm_GroupLabeledMatroid_Proximity_label_count_growth
import Theorems.hex_62.hex_f1.Thm_GroupLabeledMatroid_Proximity_independent_color_classes
import Theorems.hex_fd.hex_1b.Thm_GroupLabeledMatroid_Proximity_color_rank_drop
open scoped Pointwise
open GroupLabeledMatroid.Proximity

namespace P2M_T18

lemma tele_eq (f d : ℕ → ℕ) (r : ℕ) (h : ∀ k < r, f k = f (k+1) + d k) :
    f 0 = f r + ∑ k ∈ Finset.range r, d k := by
  have : ∀ j ≤ r, f 0 = f j + ∑ k ∈ Finset.range j, d k := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega), Finset.sum_range_succ, h j (by omega)]; ring
  exact this r le_rfl

lemma tele_le (f d : ℕ → ℕ) (r : ℕ) (h : ∀ k < r, f (k+1) + d k ≤ f k + 1) :
    f r + ∑ k ∈ Finset.range r, d k ≤ f 0 + r := by
  have : ∀ j ≤ r, f j + ∑ k ∈ Finset.range j, d k ≤ f 0 + j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := h j (by omega)
      rw [Finset.sum_range_succ]; omega
  exact this r le_rfl

variable {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

lemma exists_costOrder (c : E → ℝ) (B : Finset E) :
    ∃ b : Fin B.card → E, IsCostOrder c B b := by
  let e : Fin B.card → E := fun i => (B.equivFin.symm i : E)
  have he : Function.Injective e := fun i j h =>
    B.equivFin.symm.injective (Subtype.val_injective h)
  let σ := Tuple.sort (c ∘ e)
  refine ⟨e ∘ σ, he.comp σ.injective, ?_, Tuple.monotone_sort (c ∘ e)⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact (B.equivFin.symm (σ i)).2
  · intro hx
    refine ⟨σ.symm (B.equivFin ⟨x, hx⟩), ?_⟩
    simp [e]

lemma basePrefix_zero {r : ℕ} (b : Fin r → E) : basePrefix b 0 = ∅ := by
  simp [basePrefix]

lemma basePrefix_r {r : ℕ} (b : Fin r → E) : basePrefix b r = Finset.univ.image b := by
  simp [basePrefix]

lemma rankOn_contract_base {M : Matroid E} {B : Finset E} (hB : M.IsBase (B : Set E))
    (X : Finset E) : rankOn (M.contract (B : Set E)) X = 0 := by
  have h0 : (M.contract (B : Set E)).IsBase ∅ := by
    rw [hB.indep.contract_isBase_iff]; simpa using hB
  have : (M.contract (B : Set E)).eRk (X : Set E) = 0 := by
    have h1 := (M.contract (B : Set E)).eRk_le_eRank (X : Set E)
    rw [← h0.encard_eq_eRank, Set.encard_empty] at h1
    exact le_antisymm h1 bot_le
  simp [rankOn, this]

theorem core
    (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (A B : Finset E)
    (hblock : IsBlockPair M ℓ c A B) (hpos : 0 < M.eRank.toNat)
    {r : ℕ} (b : Fin r → E) (horder : IsCostOrder c B b) :
    (labelsUnder M ℓ c (costSum c B)).card ≥ M.eRank.toNat + 1 := by
  have hBb : M.IsBase (B : Set E) := hblock.2.1.1
  have hAb : M.IsBase (A : Set E) := hblock.1.1
  have hrk : M.eRank.toNat = B.card := by
    rw [← hBb.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard]; rfl
  have hAc : A.card = B.card := by
    have h1 := hAb.encard_eq_eRank
    rw [← hBb.encard_eq_eRank] at h1
    simpa [Set.encard_coe_eq_coe_finsetCard] using h1
  have hr_def : B.card = r := by
    rw [← horder.2.1, Finset.card_image_of_injective _ horder.1, Finset.card_univ, Fintype.card_fin]
  rw [hr_def] at hrk hAc
  have hr : 0 < r := by omega
  rw [hrk]
  -- ground = A ∪ B
  have hground : ground M = A ∪ B := by
    classical
    ext x
    unfold ground
    rw [Set.mem_toFinset, ← hblock.2.2.2]
    simp
  have hgc : (ground M).card = 2 * r := by
    rw [hground, Finset.card_union_of_disjoint hblock.2.2.1, hAc, hr_def]; ring
  -- stage 0 and r
  have hminor0 : stageMinor M b 0 = M := by
    simp [stageMinor, basePrefix_zero]
  have hminorr : stageMinor M b r = M.contract (B : Set E) := by
    simp only [stageMinor, basePrefix_r, horder.2.1]
  have hS0 : stageS M ℓ c B b 0 = labelsUnder M ℓ c (costSum c B) := by
    have : (0 : ℕ) ≠ r := by omega
    simp [stageS, this, hminor0, suffix, basePrefix_zero]
  have hSr : stageS M ℓ c B b r = {0} := by simp [stageS]
  -- first telescope (Corollary 11)
  set d : ℕ → ℕ := fun k => if hk : k < r then (stageH M ℓ c b ⟨k, hk⟩).card else 0 with hd
  have hT1 := tele_le (fun k => (stageS M ℓ c B b k).card) d r (by
    intro k hk
    have := label_count_growth M ℓ c B hblock.2.1 hr b horder ⟨k, hk⟩
    try simp only [Fin.val_mk] at this
    simp only [hd, dif_pos hk]
    omega)
  simp only [hSr, hS0, Finset.card_singleton] at hT1
  -- second telescope (Lemma 17), per color
  set img := (ground M).image ℓ with himg
  set g : G → ℕ → ℕ := fun h k =>
    if hk : k < r then (if h ∈ stageH M ℓ c b ⟨k, hk⟩ then 1 else 0) else 0 with hg
  have hdsum : ∀ k ∈ Finset.range r, d k = ∑ h ∈ img, g h k := by
    intro k hk
    have hk' : k < r := Finset.mem_range.1 hk
    simp only [hd, hg, dif_pos hk']
    have hsub : stageH M ℓ c b ⟨k, hk'⟩ ⊆ img := by
      classical
      classical
      intro x hx
      unfold stageH at hx
      exact (Finset.mem_filter.1 hx).1
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, Finset.card_eq_sum_ones]
  have hcol : ∀ h : G,
      ∑ k ∈ Finset.range r, g h k = (colorClass M ℓ h).card := by
    intro h
    have hT := tele_eq (fun k => rankOn (stageMinor M b k) (stageColor M ℓ b k h)) (g h) r (by
      intro k hk
      have := color_rank_drop M ℓ c A B hblock hr b horder ⟨k, hk⟩ h
      try simp only [Fin.val_mk] at this
      simp only [hg, dif_pos hk]
      exact this)
    simp only [hminor0, hminorr, rankOn_contract_base hBb, zero_add] at hT
    rw [← hT]
    have hind := independent_color_classes M ℓ c A B hblock (by omega) h
    have h0 : stageColor M ℓ b 0 h = colorClass M ℓ h := by
      simp [stageColor, basePrefix_zero]
    rw [h0, rankOn, hind.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
    rfl
  have hsumd : ∑ k ∈ Finset.range r, d k = 2 * r := by
    rw [Finset.sum_congr rfl hdsum, Finset.sum_comm, Finset.sum_congr rfl (fun h _ => hcol h)]
    rw [← hgc, Finset.card_eq_sum_card_image ℓ (ground M)]
    apply Finset.sum_congr rfl
    intro h _
    unfold colorClass
    congr 1
  omega

end P2M_T18

open P2M_T18 in
theorem solution {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]
    (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (A B : Finset E)
    (hblock : IsBlockPair M ℓ c A B) (hpos : 0 < M.eRank.toNat) :
    (labelsUnder M ℓ c (costSum c B)).card ≥ M.eRank.toNat + 1 := by
  obtain ⟨b, horder⟩ := exists_costOrder c B
  exact core M ℓ c A B hblock hpos b horder
