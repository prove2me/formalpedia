-- Prove2me | solution 1 for SupermodDRO.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-19T16:40:02.544815+00:00
-- url     : https://prove2.me/submissions/80913fce-39e1-4ae2-9692-2c43c556771c

import Mathlib
import Definitions.hex_c2.hex_da.Def_MDPFinance_StructuredModels_Supermodular

open scoped BigOperators

namespace SupermodDROProp2

private lemma supermodular_iff_real {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    MDPFinance.StructuredModels.SupermodularOn Set.univ (fun w => (f w : EReal)) ↔
      ∀ x y : Fin n → ℝ, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y) := by
  unfold MDPFinance.StructuredModels.SupermodularOn
  constructor
  · intro h x y
    have hxy := h x (Set.mem_univ _) y (Set.mem_univ _)
    dsimp at hxy
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hxy
    exact hxy
  · intro h x _ y _
    dsimp
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact h x y

private lemma sum_prod_marginals {n : ℕ} (m : Fin n → ℕ)
    (p : (i : Fin n) → Fin (m i) → ℝ) (hsum : ∀ i, ∑ j, p i j = 1)
    (i : Fin n) (j : Fin (m i)) :
    ∑ w ∈ Finset.univ.filter (fun w : (k : Fin n) → Fin (m k) => w i = j),
      ∏ k, p k (w k) = p i j := by
  let p' : (k : Fin n) → Fin (m k) → ℝ :=
    fun k l => if hk : k = i then (if l = hk ▸ j then p k l else 0) else p k l
  have h1 : ∀ w : (k : Fin n) → Fin (m k),
      (if w i = j then ∏ k, p k (w k) else 0) = ∏ k, p' k (w k) := by
    intro w
    by_cases hwij : w i = j
    · rw [if_pos hwij]
      apply Finset.prod_congr rfl
      intro k _
      dsimp [p']
      split_ifs with hk hl
      · rfl
      · subst hk; exact False.elim (hl hwij)
      · rfl
    · rw [if_neg hwij]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      dsimp [p']
      simp [hwij]
  rw [Finset.sum_filter]
  simp_rw [h1]
  rw [← Fintype.prod_sum p']
  have h2 : ∀ k : Fin n, ∑ l : Fin (m k), p' k l = if k = i then p i j else 1 := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp [p']
    · simp [p', hk, hsum k]
  simp_rw [h2]
  simp

private lemma tiebreaker_strict_supermod {n : ℕ} {m : Fin n → ℕ}
    {w w' : (i : Fin n) → Fin (m i)} (h1 : ¬ w ≤ w') (h2 : ¬ w' ≤ w) :
    (∑ i : Fin n, (w i : ℝ)) ^ 2 + (∑ i : Fin n, (w' i : ℝ)) ^ 2 <
      (∑ i : Fin n, ((w ⊓ w') i : ℝ)) ^ 2 + (∑ i : Fin n, ((w ⊔ w') i : ℝ)) ^ 2 := by
  set Su : ℝ := ∑ i : Fin n, ((w ⊓ w') i : ℝ)
  set Sa : ℝ := ∑ i : Fin n, (w i : ℝ)
  set Sb : ℝ := ∑ i : Fin n, (w' i : ℝ)
  set Sv : ℝ := ∑ i : Fin n, ((w ⊔ w') i : ℝ)
  have hsum_eq : Sa + Sb = Su + Sv := by
    dsimp [Sa, Sb, Su, Sv]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (w i : ℝ) + (w' i : ℝ) = (min (w i) (w' i) : Fin (m i)) + (max (w i) (w' i) : Fin (m i))
    rcases le_total (w i) (w' i) with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, add_comm]
  have hle_a : ∀ i : Fin n, ((w ⊓ w') i : ℝ) ≤ (w i : ℝ) := fun i => by
    exact_mod_cast (inf_le_left : w ⊓ w' ≤ w) i
  have hle_b : ∀ i : Fin n, ((w ⊓ w') i : ℝ) ≤ (w' i : ℝ) := fun i => by
    exact_mod_cast (inf_le_right : w ⊓ w' ≤ w') i
  have hSu_lt_Sa : Su < Sa := by
    apply Finset.sum_lt_sum (fun i _ => hle_a i)
    rw [Pi.le_def] at h1
    push Not at h1
    rcases h1 with ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    change ((min (w i) (w' i) : Fin (m i)) : ℝ) < (w i : ℝ)
    rw [min_eq_right (le_of_lt hi)]
    exact_mod_cast hi
  have hSu_lt_Sb : Su < Sb := by
    apply Finset.sum_lt_sum (fun i _ => hle_b i)
    rw [Pi.le_def] at h2
    push Not at h2
    rcases h2 with ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    change ((min (w i) (w' i) : Fin (m i)) : ℝ) < (w' i : ℝ)
    rw [min_eq_left (le_of_lt hi)]
    exact_mod_cast hi
  have hprod : 0 < (Sa - Su) * (Sb - Su) := mul_pos (sub_pos.mpr hSu_lt_Sa) (sub_pos.mpr hSu_lt_Sb)
  have hSv : Sv = Sa + Sb - Su := by linarith
  have hdiff : Su ^ 2 + Sv ^ 2 - (Sa ^ 2 + Sb ^ 2) = 2 * ((Sa - Su) * (Sb - Su)) := by
    rw [hSv]; ring
  linarith

private lemma uncross_sum {G : Type*} [Fintype G] [DecidableEq G] [Lattice G]
    (π : G → ℝ) (w w' : G) (ε : ℝ) (g : G → ℝ) :
    let π' : G → ℝ := fun u =>
      π u - (if u = w then ε else 0) - (if u = w' then ε else 0) +
        (if u = w ⊓ w' then ε else 0) + (if u = w ⊔ w' then ε else 0)
    ∑ u, π' u * g u = ∑ u, π u * g u + ε * (g (w ⊓ w') + g (w ⊔ w') - g w - g w') := by
  intro π'
  have hexp : ∀ u, π' u * g u =
      π u * g u - (if u = w then ε * g u else 0) - (if u = w' then ε * g u else 0) +
        (if u = w ⊓ w' then ε * g u else 0) + (if u = w ⊔ w' then ε * g u else 0) := by
    intro u
    dsimp [π']
    split_ifs <;> ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

private lemma chain_card_bound {n : ℕ} (m : Fin n → ℕ)
    (S : Finset ((i : Fin n) → Fin (m i)))
    (hchain : ∀ w ∈ S, ∀ w' ∈ S, w ≤ w' ∨ w' ≤ w) :
    S.card ≤ ∑ i : Fin n, (m i - 1) + 1 := by
  let rank : ((i : Fin n) → Fin (m i)) → ℕ := fun w => ∑ i : Fin n, (w i : ℕ)
  have hinj : Set.InjOn rank S := by
    intro w hw w' hw' heq
    rcases hchain w hw w' hw' with hle | hle
    · by_contra hne
      have hlt : w < w' := lt_of_le_of_ne hle hne
      have hrl : rank w < rank w' := by
        apply Finset.sum_lt_sum (fun i _ => hle i)
        have : ∃ i, w i < w' i := by
          by_contra hall
          push Not at hall
          exact hne (le_antisymm hle hall)
        rcases this with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, hi⟩
      omega
    · by_contra hne
      have hlt : w' < w := lt_of_le_of_ne hle (Ne.symm hne)
      have hrl : rank w' < rank w := by
        apply Finset.sum_lt_sum (fun i _ => hle i)
        have : ∃ i, w' i < w i := by
          by_contra hall
          push Not at hall
          exact hne (le_antisymm hall hle)
        rcases this with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, hi⟩
      omega
  have hsub : S.image rank ⊆ Finset.range (∑ i : Fin n, (m i - 1) + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨w, _, rfl⟩
    rw [Finset.mem_range]
    have hle : rank w ≤ ∑ i : Fin n, (m i - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (w i : ℕ) < m i := (w i).isLt
      omega
    omega
  calc S.card = (S.image rank).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (∑ i : Fin n, (m i - 1) + 1)).card := Finset.card_le_card hsub
    _ = ∑ i : Fin n, (m i - 1) + 1 := Finset.card_range _

private lemma forward_dir {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x y : Fin n → ℝ, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (m : Fin n → ℕ) (xs : (i : Fin n) → Fin (m i) → ℝ) (p : (i : Fin n) → Fin (m i) → ℝ)
    (_hm : ∀ i, 0 < m i) (hxs : ∀ i, StrictMono (xs i)) (hp_pos : ∀ i j, 0 < p i j)
    (hp_sum : ∀ i, ∑ j, p i j = 1) :
    ∃ π : ((i : Fin n) → Fin (m i)) → ℝ,
      (∀ w, 0 ≤ π w) ∧ ∑ w, π w = 1 ∧
      (∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π w = p i j) ∧
      (∀ π' : ((i : Fin n) → Fin (m i)) → ℝ, (∀ w, 0 ≤ π' w) → ∑ w, π' w = 1 →
        (∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π' w = p i j) →
        ∑ w, π' w * f (fun i => xs i (w i)) ≤ ∑ w, π w * f (fun i => xs i (w i))) ∧
      (∀ w w', 0 < π w → 0 < π w' →
        ((fun i => xs i (w i)) ≤ (fun i => xs i (w' i)) ∨
          (fun i => xs i (w' i)) ≤ (fun i => xs i (w i)))) ∧
      ((Finset.univ.filter (fun w => 0 < π w)).image
          (fun w => (fun i => xs i (w i) : Fin n → ℝ))).card ≤ ∑ i, (m i - 1) + 1 := by
  let G := (i : Fin n) → Fin (m i)
  let Pset : Set (G → ℝ) :=
    {π | (∀ w, 0 ≤ π w) ∧ ∑ w, π w = 1 ∧
      ∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π w = p i j}
  have hP_nonempty : Pset.Nonempty := by
    refine ⟨fun w => ∏ i, p i (w i), ?_, ?_, ?_⟩
    · intro w
      exact Finset.prod_nonneg (fun i _ => le_of_lt (hp_pos i (w i)))
    · rw [← Fintype.prod_sum p]
      simp [hp_sum]
    · intro i j
      exact sum_prod_marginals m p hp_sum i j
  have hP_closed : IsClosed Pset := by
    have h1 : IsClosed {π : G → ℝ | ∀ w, 0 ≤ π w} := by
      simpa [Set.ofPred_forall] using
        isClosed_iInter fun w : G => isClosed_le continuous_const (continuous_apply w)
    have h2 : IsClosed {π : G → ℝ | ∑ w, π w = 1} :=
      isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const
    have h3 : IsClosed {π : G → ℝ | ∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π w = p i j} := by
      simpa [Set.ofPred_forall] using
        isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const
    exact h1.inter (h2.inter h3)
  have hP_sub : Pset ⊆ Set.pi Set.univ (fun _ : G => Set.Icc (0 : ℝ) 1) := by
    intro π hπ w _
    refine ⟨hπ.1 w, ?_⟩
    rw [← hπ.2.1]
    exact Finset.single_le_sum (fun u _ => hπ.1 u) (Finset.mem_univ w)
  have hP_compact : IsCompact Pset :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hP_closed hP_sub
  let L : (G → ℝ) → ℝ := fun π => ∑ w, π w * f (fun i => xs i (w i))
  have hL_cont : Continuous L :=
    continuous_finsetSum _ fun w _ => (continuous_apply w).mul continuous_const
  obtain ⟨π0, hπ0_mem, hπ0_max⟩ := hP_compact.exists_isMaxOn hP_nonempty hL_cont.continuousOn
  let M : ℝ := L π0
  let Popt : Set (G → ℝ) := Pset ∩ {π | L π = M}
  have hPopt_nonempty : Popt.Nonempty := ⟨π0, hπ0_mem, rfl⟩
  have hPopt_compact : IsCompact Popt :=
    hP_compact.inter_right (isClosed_eq hL_cont continuous_const)
  let h : G → ℝ := fun w => (∑ i : Fin n, (w i : ℝ)) ^ 2
  let H : (G → ℝ) → ℝ := fun π => ∑ w, π w * h w
  have hH_cont : Continuous H :=
    continuous_finsetSum _ fun w _ => (continuous_apply w).mul continuous_const
  obtain ⟨π, hπ_opt, hπ_Hmax⟩ := hPopt_compact.exists_isMaxOn hPopt_nonempty hH_cont.continuousOn
  have hπ_mem : π ∈ Pset := hπ_opt.1
  have hπ_Lmax : ∀ π' ∈ Pset, L π' ≤ L π := by
    intro π' hπ'
    rw [hπ_opt.2]
    exact hπ0_max hπ'
  have hchain_idx : ∀ w w' : G, 0 < π w → 0 < π w' → w ≤ w' ∨ w' ≤ w := by
    intro w w' hw hw'
    by_contra hinc
    push Not at hinc
    rcases hinc with ⟨h1, h2⟩
    have hne_ww' : w ≠ w' := fun heq => h1 (le_of_eq heq)
    have hne_w_inf : w ≠ w ⊓ w' := fun heq => h1 (by rw [heq]; exact inf_le_right)
    have hne_w_sup : w ≠ w ⊔ w' := fun heq => h2 (by rw [heq]; exact le_sup_right)
    have hne_w'_inf : w' ≠ w ⊓ w' := fun heq => h2 (by rw [heq]; exact inf_le_left)
    have hne_w'_sup : w' ≠ w ⊔ w' := fun heq => h1 (by rw [heq]; exact le_sup_left)
    let ε : ℝ := min (π w) (π w')
    have hε_pos : 0 < ε := lt_min hw hw'
    let π' : G → ℝ := fun u =>
      π u - (if u = w then ε else 0) - (if u = w' then ε else 0) +
        (if u = w ⊓ w' then ε else 0) + (if u = w ⊔ w' then ε else 0)
    have hπ'_nonneg : ∀ u, 0 ≤ π' u := by
      intro u
      dsimp [π']
      by_cases huw : u = w
      · subst huw
        simp [hne_ww', hne_w_inf, hne_w_sup, ε]
      · by_cases huw' : u = w'
        · subst huw'
          simp [Ne.symm hne_ww', hne_w'_inf, hne_w'_sup, ε]
        · have hnonneg := hπ_mem.1 u
          simp only [if_neg huw, if_neg huw', sub_zero]
          have h1' : 0 ≤ (if u = w ⊓ w' then ε else 0) := by split_ifs <;> linarith
          have h2' : 0 ≤ (if u = w ⊔ w' then ε else 0) := by split_ifs <;> linarith
          linarith
    have hπ'_sum : ∑ u, π' u = 1 := by
      have hu := uncross_sum π w w' ε (fun _ => (1 : ℝ))
      simp only [mul_one, add_sub_cancel_right, sub_self, mul_zero, add_zero] at hu
      rw [hu, hπ_mem.2.1]
    have hπ'_marg : ∀ i j, ∑ u ∈ Finset.univ.filter (fun u => u i = j), π' u = p i j := by
      intro i j
      have hu := uncross_sum π w w' ε (fun u => if u i = j then (1 : ℝ) else 0)
      have hind :
          (if (w ⊓ w') i = j then (1 : ℝ) else 0) + (if (w ⊔ w') i = j then 1 else 0) -
            (if w i = j then 1 else 0) - (if w' i = j then 1 else 0) = 0 := by
        change (if min (w i) (w' i) = j then (1 : ℝ) else 0) +
            (if max (w i) (w' i) = j then 1 else 0) -
            (if w i = j then 1 else 0) - (if w' i = j then 1 else 0) = 0
        rcases le_total (w i) (w' i) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]; ring
        · rw [min_eq_right hle, max_eq_left hle]; ring
      rw [hind, mul_zero, add_zero] at hu
      have hconv : ∀ φ : G → ℝ,
          ∑ u ∈ Finset.univ.filter (fun u => u i = j), φ u =
            ∑ u, φ u * (if u i = j then (1 : ℝ) else 0) := by
        intro φ
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _
        split_ifs <;> ring
      rw [hconv π', hu, ← hconv π, hπ_mem.2.2 i j]
    have hπ'_mem : π' ∈ Pset := ⟨hπ'_nonneg, hπ'_sum, hπ'_marg⟩
    have hxs_inf : (fun i => xs i ((w ⊓ w') i)) = (fun i => xs i (w i)) ⊓ (fun i => xs i (w' i)) := by
      ext i
      exact (hxs i).monotone.map_min
    have hxs_sup : (fun i => xs i ((w ⊔ w') i)) = (fun i => xs i (w i)) ⊔ (fun i => xs i (w' i)) := by
      ext i
      exact (hxs i).monotone.map_max
    have hL_ge : L π ≤ L π' := by
      have hu := uncross_sum π w w' ε (fun u => f (fun i => xs i (u i)))
      have hsup := hf (fun i => xs i (w i)) (fun i => xs i (w' i))
      rw [← hxs_inf, ← hxs_sup] at hsup
      dsimp [L]
      rw [hu]
      nlinarith
    have hL_eq : L π' = M := le_antisymm (hπ0_max hπ'_mem) (by rw [← hπ_opt.2]; exact hL_ge)
    have hπ'_opt : π' ∈ Popt := ⟨hπ'_mem, hL_eq⟩
    have hH_gt : H π < H π' := by
      have hu := uncross_sum π w w' ε h
      have hstrict := tiebreaker_strict_supermod h1 h2
      dsimp [H]
      rw [hu]
      nlinarith
    exact not_lt_of_ge (hπ_Hmax hπ'_opt) hH_gt
  refine ⟨π, hπ_mem.1, hπ_mem.2.1, hπ_mem.2.2, ?_, ?_, ?_⟩
  · intro π' h1 h2 h3
    exact hπ_Lmax π' ⟨h1, h2, h3⟩
  · intro w w' hw hw'
    rcases hchain_idx w w' hw hw' with hle | hle
    · left; intro i; exact (hxs i).monotone (hle i)
    · right; intro i; exact (hxs i).monotone (hle i)
  · calc ((Finset.univ.filter (fun w => 0 < π w)).image
            (fun w => (fun i => xs i (w i) : Fin n → ℝ))).card
        ≤ (Finset.univ.filter (fun w => 0 < π w)).card := Finset.card_image_le
      _ ≤ ∑ i : Fin n, (m i - 1) + 1 := by
          apply chain_card_bound m
          intro w hw w' hw'
          exact hchain_idx w w' (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hw').2

private lemma backward_dir {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hrhs : ∀ (m : Fin n → ℕ) (xs : (i : Fin n) → Fin (m i) → ℝ) (p : (i : Fin n) → Fin (m i) → ℝ),
      (∀ i, 0 < m i) → (∀ i, StrictMono (xs i)) → (∀ i j, 0 < p i j) →
      (∀ i, ∑ j, p i j = 1) →
      ∃ π : ((i : Fin n) → Fin (m i)) → ℝ,
        (∀ w, 0 ≤ π w) ∧ ∑ w, π w = 1 ∧
        (∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π w = p i j) ∧
        (∀ π' : ((i : Fin n) → Fin (m i)) → ℝ, (∀ w, 0 ≤ π' w) → ∑ w, π' w = 1 →
          (∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π' w = p i j) →
          ∑ w, π' w * f (fun i => xs i (w i)) ≤ ∑ w, π w * f (fun i => xs i (w i))) ∧
        (∀ w w', 0 < π w → 0 < π w' →
          ((fun i => xs i (w i)) ≤ (fun i => xs i (w' i)) ∨
            (fun i => xs i (w' i)) ≤ (fun i => xs i (w i)))) ∧
        ((Finset.univ.filter (fun w => 0 < π w)).image
            (fun w => (fun i => xs i (w i) : Fin n → ℝ))).card ≤ ∑ i, (m i - 1) + 1)
    (x y : Fin n → ℝ) :
    f x + f y ≤ f (x ⊓ y) + f (x ⊔ y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  classical
  let m : Fin n → ℕ := fun i => if x i = y i then 1 else 2
  have hm : ∀ i, 0 < m i := fun i => by dsimp [m]; split_ifs <;> omega
  let xs : (i : Fin n) → Fin (m i) → ℝ := fun i j =>
    if h : x i = y i then x i
    else if (j : ℕ) = 0 then min (x i) (y i) else max (x i) (y i)
  have hxs : ∀ i, StrictMono (xs i) := by
    intro i a b hab
    dsimp [xs]
    by_cases h : x i = y i
    · have ha : (a : ℕ) < 1 := by simpa [m, h] using a.isLt
      have hb : (b : ℕ) < 1 := by simpa [m, h] using b.isLt
      have : (a : ℕ) < (b : ℕ) := hab
      omega
    · rw [if_neg h, if_neg h]
      have ha : (a : ℕ) < 2 := by simpa [m, h] using a.isLt
      have hb : (b : ℕ) < 2 := by simpa [m, h] using b.isLt
      have hlt : (a : ℕ) < (b : ℕ) := hab
      have ha0 : (a : ℕ) = 0 := by omega
      have hb1 : (b : ℕ) = 1 := by omega
      simp only [ha0, hb1, if_true, Nat.one_ne_zero, if_false]
      rcases lt_or_gt_of_ne h with h1 | h2
      · rw [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1)]; exact h1
      · rw [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2)]; exact h2
  let p : (i : Fin n) → Fin (m i) → ℝ := fun i _ =>
    if x i = y i then 1 else (1 : ℝ) / 2
  have hp_pos : ∀ i j, 0 < p i j := fun i j => by dsimp [p]; split_ifs <;> norm_num
  have hp_sum : ∀ i, ∑ j : Fin (m i), p i j = 1 := by
    intro i
    dsimp [p]
    by_cases h : x i = y i
    · simp only [if_pos h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      simp [m, h]
    · simp only [if_neg h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm2 : m i = 2 := by simp [m, h]
      rw [hm2]; norm_num
  obtain ⟨π, hπ_nn, hπ_sum, hπ_marg, hπ_opt, hπ_chain, _⟩ :=
    hrhs m xs p hm hxs hp_pos hp_sum
  let G := (i : Fin n) → Fin (m i)
  let w_min : G := fun i => ⟨0, hm i⟩
  let w_max : G := fun i => ⟨m i - 1, by have := hm i; omega⟩
  let w_x : G := fun i =>
    if h : x i = y i then ⟨0, hm i⟩
    else if x i ≤ y i then ⟨0, hm i⟩ else ⟨1, by simp [m, h]⟩
  let w_y : G := fun i =>
    if h : x i = y i then ⟨0, hm i⟩
    else if y i ≤ x i then ⟨0, hm i⟩ else ⟨1, by simp [m, h]⟩
  have hxs_min : (fun i => xs i (w_min i)) = x ⊓ y := by
    ext i; dsimp [xs, w_min]; split_ifs with h <;> simp [h]
  have hxs_max : (fun i => xs i (w_max i)) = x ⊔ y := by
    ext i; dsimp [xs, w_max]
    by_cases h : x i = y i
    · simp [h]
    · have hm2 : m i = 2 := by simp [m, h]
      simp [h, hm2]
  have hxs_x : (fun i => xs i (w_x i)) = x := by
    ext i; dsimp [xs, w_x]
    by_cases h : x i = y i
    · simp [h]
    · rw [if_neg h, dif_neg h]
      by_cases hle : x i ≤ y i
      · simp [hle]
      · simp [hle, max_eq_left (le_of_not_ge hle)]
  have hxs_y : (fun i => xs i (w_y i)) = y := by
    ext i; dsimp [xs, w_y]
    by_cases h : x i = y i
    · simp [h]
    · rw [if_neg h, dif_neg h]
      by_cases hle : y i ≤ x i
      · simp [hle]
      · simp [hle, max_eq_right (le_of_not_ge hle)]
  have hne_wx_wy : w_x ≠ w_y := by
    intro heq
    apply hxy
    rw [← hxs_x, ← hxs_y, heq]
  have hne_min_max : w_min ≠ w_max := by
    intro heq
    have : ∃ i, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases this with ⟨i, hi⟩
    have := congr_arg (fun w : G => (w i : ℕ)) heq
    dsimp [w_min, w_max] at this
    have hm2 : m i = 2 := by simp [m, hi]
    omega
  -- Construct π' putting 1/2 on w_x and 1/2 on w_y
  let π' : G → ℝ := fun w => (if w = w_x then (1 : ℝ) / 2 else 0) + (if w = w_y then 1 / 2 else 0)
  have hπ'_nn : ∀ w, 0 ≤ π' w := fun w => by dsimp [π']; split_ifs <;> norm_num
  have hπ'_sum : ∑ w, π' w = 1 := by
    dsimp [π']
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    norm_num
  have hπ'_marg : ∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π' w = p i j := by
    intro i j
    dsimp [π']
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : x i = y i
    · have hj : (j : ℕ) = 0 := by
        have hlt := j.isLt
        have hm1 : m i = 1 := by simp [m, h]
        omega
      have hwx : w_x i = j := Fin.ext (by simp [w_x, h, hj])
      have hwy : w_y i = j := Fin.ext (by simp [w_y, h, hj])
      simp only [hwx, hwy, if_true, p, h]
      norm_num
    · have hj_lt : (j : ℕ) < 2 := by
        have hlt := j.isLt
        have hm2 : m i = 2 := by simp [m, h]
        omega
      dsimp [p]
      rw [if_neg h]
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hwx : (w_x i : ℕ) = 0 := by simp [w_x, h, le_of_lt hlt]
        have hwy : (w_y i : ℕ) = 1 := by simp [w_y, h, not_le.mpr hlt]
        by_cases hj0 : (j : ℕ) = 0
        · have e1 : w_x i = j := Fin.ext (by omega)
          have e2 : w_y i ≠ j := fun he => by have := congr_arg Fin.val he; omega
          simp [e1, e2]
        · have hj1 : (j : ℕ) = 1 := by omega
          have e1 : w_x i ≠ j := fun he => by have := congr_arg Fin.val he; omega
          have e2 : w_y i = j := Fin.ext (by omega)
          simp [e1, e2]
      · have hwx : (w_x i : ℕ) = 1 := by simp [w_x, h, not_le.mpr hgt]
        have hwy : (w_y i : ℕ) = 0 := by simp [w_y, h, le_of_lt hgt]
        by_cases hj0 : (j : ℕ) = 0
        · have e1 : w_x i ≠ j := fun he => by have := congr_arg Fin.val he; omega
          have e2 : w_y i = j := Fin.ext (by omega)
          simp [e1, e2]
        · have hj1 : (j : ℕ) = 1 := by omega
          have e1 : w_x i = j := Fin.ext (by omega)
          have e2 : w_y i ≠ j := fun he => by have := congr_arg Fin.val he; omega
          simp [e1, e2]
  -- Show any w with π w > 0 is either w_min or w_max
  have hsupp : ∀ w, 0 < π w → w = w_min ∨ w = w_max := by
    intro w hw
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hne1, hne2⟩
    have hex1 : ∃ i₁, x i₁ ≠ y i₁ ∧ (w i₁ : ℕ) = 1 := by
      by_contra hall; push Not at hall
      apply hne1; ext i; dsimp [w_min]
      by_cases h : x i = y i
      · have hlt := (w i).isLt
        have hm1 : m i = 1 := by simp [m, h]
        omega
      · have hlt := (w i).isLt
        have hm2 : m i = 2 := by simp [m, h]
        have := hall i h
        omega
    have hex0 : ∃ i₀, x i₀ ≠ y i₀ ∧ (w i₀ : ℕ) = 0 := by
      by_contra hall; push Not at hall
      apply hne2; ext i; dsimp [w_max]
      by_cases h : x i = y i
      · have hlt := (w i).isLt
        have hm1 : m i = 1 := by simp [m, h]
        omega
      · have hlt := (w i).isLt
        have hm2 : m i = 2 := by simp [m, h]
        have := hall i h
        omega
    rcases hex1 with ⟨i₁, hi₁, hw1⟩
    rcases hex0 with ⟨i₀, hi₀, hw0⟩
    let j₁ : Fin (m i₁) := ⟨1, by simp [m, hi₁]⟩
    let j₀ : Fin (m i₀) := ⟨1, by simp [m, hi₀]⟩
    have hsub : Finset.univ.filter (fun u : G => u i₀ = j₀ ∧ 0 < π u) ⊂
        Finset.univ.filter (fun u : G => u i₁ = j₁ ∧ 0 < π u) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.ext hw1, hw⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro heq
          have := congr_arg Fin.val heq
          dsimp [j₀] at this; omega
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        refine ⟨?_, hu.2⟩
        rcases hπ_chain u w hu.2 hw with hle | hle
        · have h0 : xs i₀ (u i₀) ≤ xs i₀ (w i₀) := hle i₀
          have h0' : u i₀ ≤ w i₀ := (hxs i₀).le_iff_le.mp h0
          have : (u i₀ : ℕ) ≤ (w i₀ : ℕ) := h0'
          rw [hu.1] at this; dsimp [j₀] at this; omega
        · have h1 : xs i₁ (w i₁) ≤ xs i₁ (u i₁) := hle i₁
          have h1' : w i₁ ≤ u i₁ := (hxs i₁).le_iff_le.mp h1
          have : (w i₁ : ℕ) ≤ (u i₁ : ℕ) := h1'
          have hlt := (u i₁).isLt
          have hm2 : m i₁ = 2 := by simp [m, hi₁]
          exact Fin.ext (by dsimp [j₁]; omega)
    have hsum_eq_pos : ∀ (i : Fin n) (j : Fin (m i)),
        ∑ u ∈ Finset.univ.filter (fun u : G => u i = j ∧ 0 < π u), π u = p i j := by
      intro i j
      rw [← hπ_marg i j]
      apply Finset.sum_subset
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1
      · intro u hu hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hnot
        have hle : π u ≤ 0 := by push Not at hnot; exact hnot hu
        exact le_antisymm hle (hπ_nn u)
    have hlt_sum :
        ∑ u ∈ Finset.univ.filter (fun u : G => u i₀ = j₀ ∧ 0 < π u), π u <
        ∑ u ∈ Finset.univ.filter (fun u : G => u i₁ = j₁ ∧ 0 < π u), π u := by
      obtain ⟨u, hu1, hu0⟩ := Finset.exists_of_ssubset hsub
      exact Finset.sum_lt_sum_of_subset (Finset.ssubset_iff_subset_ne.mp hsub).1
        hu1 hu0 (Finset.mem_filter.mp hu1).2.2 (fun v _ _ => hπ_nn v)
    rw [hsum_eq_pos i₀ j₀, hsum_eq_pos i₁ j₁] at hlt_sum
    simp [p, hi₀, hi₁] at hlt_sum
  have hex_diff : ∃ i, x i ≠ y i := by
    by_contra hall; push Not at hall; exact hxy (funext hall)
  rcases hex_diff with ⟨i₀, hi₀⟩
  have hπ_min : π w_min = 1 / 2 := by
    let j0 : Fin (m i₀) := ⟨0, hm i₀⟩
    have hm_eq := hπ_marg i₀ j0
    have hsingle : ∑ w ∈ Finset.univ.filter (fun w : G => w i₀ = j0), π w = π w_min := by
      rw [Finset.sum_eq_single w_min]
      · intro w hw hne
        by_contra hnz
        have hpos : 0 < π w := lt_of_le_of_ne (hπ_nn w) (Ne.symm hnz)
        rcases hsupp w hpos with rfl | rfl
        · exact hne rfl
        · have hw0 := (Finset.mem_filter.mp hw).2
          have := congr_arg Fin.val hw0
          have hm2 : m i₀ = 2 := by simp [m, hi₀]
          dsimp [w_max, j0] at this; omega
      · intro hnot
        exfalso; apply hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
    rw [hsingle] at hm_eq
    simpa [p, hi₀] using hm_eq
  have hπ_max : π w_max = 1 / 2 := by
    let j1 : Fin (m i₀) := ⟨1, by simp [m, hi₀]⟩
    have hm_eq := hπ_marg i₀ j1
    have hsingle : ∑ w ∈ Finset.univ.filter (fun w : G => w i₀ = j1), π w = π w_max := by
      rw [Finset.sum_eq_single w_max]
      · intro w hw hne
        by_contra hnz
        have hpos : 0 < π w := lt_of_le_of_ne (hπ_nn w) (Ne.symm hnz)
        rcases hsupp w hpos with rfl | rfl
        · have hw1 := (Finset.mem_filter.mp hw).2
          have := congr_arg Fin.val hw1
          dsimp [w_min, j1] at this; omega
        · exact hne rfl
      · intro hnot
        exfalso; apply hnot
        have hm2 : m i₀ = 2 := by simp [m, hi₀]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.ext (by dsimp [w_max, j1]; omega)
    rw [hsingle] at hm_eq
    simpa [p, hi₀] using hm_eq
  have hopt := hπ_opt π' hπ'_nn hπ'_sum hπ'_marg
  have hLHS : ∑ w, π' w * f (fun i => xs i (w i)) = (1 / 2) * f x + (1 / 2) * f y := by
    have h1 : ∀ w, π' w * f (fun i => xs i (w i)) =
        (if w = w_x then (1 / 2) * f (fun i => xs i (w i)) else 0) +
        (if w = w_y then (1 / 2) * f (fun i => xs i (w i)) else 0) := by
      intro w; dsimp [π']; split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, hxs_x, hxs_y]
  have hRHS : ∑ w, π w * f (fun i => xs i (w i)) = (1 / 2) * f (x ⊓ y) + (1 / 2) * f (x ⊔ y) := by
    have hsub_s : ∑ w : G, π w * f (fun i => xs i (w i)) =
        ∑ w ∈ ({w_min, w_max} : Finset G), π w * f (fun i => xs i (w i)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hnot
      have hzero : π w = 0 := by
        by_contra hnz
        have hpos : 0 < π w := lt_of_le_of_ne (hπ_nn w) (Ne.symm hnz)
        rcases hsupp w hpos with rfl | rfl
        · exact hnot (Finset.mem_insert_self _ _)
        · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [hzero, zero_mul]
    rw [hsub_s, Finset.sum_pair hne_min_max, hπ_min, hπ_max, hxs_min, hxs_max]
  linarith

end SupermodDROProp2

theorem solution {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    MDPFinance.StructuredModels.SupermodularOn Set.univ (fun w => (f w : EReal)) ↔
      ∀ (m : Fin n → ℕ) (xs : (i : Fin n) → Fin (m i) → ℝ) (p : (i : Fin n) → Fin (m i) → ℝ),
        (∀ i, 0 < m i) → (∀ i, StrictMono (xs i)) → (∀ i j, 0 < p i j) →
        (∀ i, ∑ j, p i j = 1) →
        ∃ π : ((i : Fin n) → Fin (m i)) → ℝ,
          (∀ w, 0 ≤ π w) ∧ ∑ w, π w = 1 ∧
          (∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π w = p i j) ∧
          (∀ π' : ((i : Fin n) → Fin (m i)) → ℝ, (∀ w, 0 ≤ π' w) → ∑ w, π' w = 1 →
            (∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π' w = p i j) →
            ∑ w, π' w * f (fun i => xs i (w i)) ≤ ∑ w, π w * f (fun i => xs i (w i))) ∧
          (∀ w w', 0 < π w → 0 < π w' →
            ((fun i => xs i (w i)) ≤ (fun i => xs i (w' i)) ∨
              (fun i => xs i (w' i)) ≤ (fun i => xs i (w i)))) ∧
          ((Finset.univ.filter (fun w => 0 < π w)).image
              (fun w => (fun i => xs i (w i) : Fin n → ℝ))).card ≤ ∑ i, (m i - 1) + 1 := by
  rw [SupermodDROProp2.supermodular_iff_real]
  exact ⟨SupermodDROProp2.forward_dir f, SupermodDROProp2.backward_dir f⟩
