-- Prove2me | solution 1 for BalancedKneser.theorem_9_7
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T03:53:38.087147+00:00
-- url     : https://prove2.me/submissions/1854fcce-605a-48e7-9183-e7cd80f0d9bb

import Mathlib

open Finset

section

variable {m s : ℕ}

-- Record the total, the constraint sums and the coordinates frozen outside F.
-- Even in the square, nonsingular case we can increase every constraint sum.
private lemma feasible_direction (F : Finset (Fin m)) (hF : 5 < F.card)
    (hs : s ≤ 5) (T : Fin s → Finset (Fin m)) :
    ∃ d : Fin m → ℝ, d ≠ 0 ∧ ∑ j, d j = 0 ∧
      (∀ i, 0 ≤ ∑ j ∈ T i, d j) ∧ ∀ j ∉ F, d j = 0 := by
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ × (Fin s → ℝ) × (↥(Fᶜ) → ℝ) :=
    { toFun := fun d => (∑ j, d j, fun i => ∑ j ∈ T i, d j, fun j => d j)
      map_add' := by
        intro u v
        refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl) <;>
          simp [sum_add_distrib]
      map_smul' := by
        intro a u
        refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl) <;>
          simp [smul_eq_mul, mul_sum] }
  have hdir : ∃ (d : Fin m → ℝ) (c : ℝ), d ≠ 0 ∧ 0 ≤ c ∧ L d = (0, fun _ => c, 0) := by
    by_cases hi : Function.Injective L
    · have hdim := LinearMap.finrank_le_finrank_of_injective hi
      have hcard : F.card ≤ m := by simpa using card_le_univ F
      simp only [Module.finrank_pi, Module.finrank_prod, Module.finrank_self,
        Fintype.card_fin, Fintype.card_coe, card_compl] at hdim
      have heq : Module.finrank ℝ (Fin m → ℝ) =
          Module.finrank ℝ (ℝ × (Fin s → ℝ) × (↥(Fᶜ) → ℝ)) := by
        simp only [Module.finrank_pi, Module.finrank_prod, Module.finrank_self,
          Fintype.card_fin, Fintype.card_coe, card_compl]
        omega
      obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp
        hi (0, fun _ => 1, 0)
      refine ⟨d, 1, ?_, zero_le_one, hd⟩
      intro hz
      rw [hz, map_zero] at hd
      have h := congrArg (fun p => p.2.1 ⟨0, by omega⟩) hd
      exact zero_ne_one (α := ℝ) h
    · obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hi
      refine ⟨u - v, 0, sub_ne_zero.mpr hne, le_rfl, ?_⟩
      rw [map_sub, huv, sub_self]
      rfl
  obtain ⟨d, c, hd, hc, he⟩ := hdir
  refine ⟨d, hd, congrArg Prod.fst he, fun i => ?_, fun j hj => ?_⟩
  · exact hc.trans_eq (congrArg (fun p => p.2.1 i) he).symm
  · exact congrArg (fun p => p.2.2 ⟨j, mem_compl.mpr hj⟩) he

private noncomputable def fractional (x : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter fun j => 0 < x j ∧ x j < 1

-- Move to the first box face encountered along d.
private lemma hit_face (x d : Fin m → ℝ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hd : d ≠ 0) (hfix : ∀ j ∉ fractional x, d j = 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ j, 0 ≤ x j + t * d j ∧ x j + t * d j ≤ 1) ∧
      fractional (fun j => x j + t * d j) ⊂ fractional x := by
  let S := univ.filter fun j => d j ≠ 0
  have hS (j) : j ∈ S ↔ d j ≠ 0 := by simp [S]
  have hint (j) (hj : j ∈ S) : j ∈ fractional x :=
    by_contra fun h => (hS j).mp hj (hfix j h)
  let step := fun j => if 0 < d j then (1 - x j) / d j else -x j / d j
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hd
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image step ⟨a, (hS a).mpr ha⟩
  have hk' := (hS k).mp hk
  have ⟨hk₀, hk₁⟩ := (mem_filter.mp (hint k hk)).2
  have ht : 0 < step k := by
    dsimp [step]
    split
    · exact div_pos (by linarith) (by assumption)
    · exact div_pos_of_neg_of_neg (by linarith) (by grind)
  refine ⟨step k, ht, fun j => ?_, ?_⟩
  · obtain ⟨h₀, h₁⟩ := hx j
    by_cases hz : d j = 0
    · simpa [hz] using hx j
    have h := hmin j ((hS j).mpr hz)
    rcases lt_or_gt_of_ne hz with hj | hj
    · rw [show step j = -x j / d j from if_neg hj.not_gt] at h
      have hl := (le_div_iff_of_neg hj).mp h
      have hu := mul_neg_of_pos_of_neg ht hj
      constructor <;> linarith
    · rw [show step j = (1 - x j) / d j from if_pos hj] at h
      have hu := (le_div_iff₀ hj).mp h
      have hl := mul_pos ht hj
      constructor <;> linarith
  · refine ⟨?_, fun h => ?_⟩
    · intro j hj
      by_contra hn
      apply hn
      simpa [fractional, hfix j hn] using hj
    · have hbounds := (mem_filter.mp (h (hint k hk))).2
      dsimp [step] at hbounds
      split at hbounds <;> rw [div_mul_cancel₀ _ hk'] at hbounds <;> linarith

private lemma sparse_point (ℓ : ℤ) (hs : s ≤ 5) (T : Fin s → Finset (Fin m)) (b : Fin s → ℤ)
    (hPi : ∃ x : Fin m → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∑ j, x j = ℓ ∧
      ∀ i, (b i : ℝ) ≤ ∑ j ∈ T i, x j) :
    ∃ x : Fin m → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∑ j, x j = ℓ ∧
      (∀ i, (b i : ℝ) ≤ ∑ j ∈ T i, x j) ∧ (fractional x).card ≤ 5 := by
  obtain ⟨x, ⟨hx, hxsum, hxT⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT _
    (fun x : Fin m → ℝ => (fractional x).card) hPi
  refine ⟨x, hx, hxsum, hxT, ?_⟩
  by_contra! hF
  obtain ⟨d, hd, hsum, hT, hfix⟩ := feasible_direction _ hF hs T
  obtain ⟨t, ht, hy, hlt⟩ := hit_face x d hx hd hfix
  refine (card_lt_card hlt).not_ge (hmin ⟨hy, ?_, fun i => ?_⟩ (card_lt_card hlt).le)
  · rw [sum_add_distrib, ← mul_sum, hsum, mul_zero, add_zero, hxsum]
  · rw [sum_add_distrib, ← mul_sum]
    exact (hxT i).trans (le_add_of_nonneg_right (mul_nonneg ht.le (hT i)))

-- With total weight two, the sets of weight at most one cannot cover all pairs.
-- A triple in such a cover forces its complementary pair to occur separately.
private lemma escape_pair (F : Finset (Fin m)) (hlo : 4 ≤ F.card) (hhi : F.card ≤ 5)
    (x : Fin m → ℝ) (hx : ∀ j ∈ F, 0 < x j ∧ x j < 1) (ht : ∑ j ∈ F, x j = 2)
    (A : Finset (Finset (Fin m))) (ha : A.card ≤ 5)
    (hA : ∀ D ∈ A, D ⊆ F ∧ ∑ j ∈ D, x j ≤ 1) :
    ∃ P ⊆ F, P.card = 2 ∧ ∀ D ∈ A, ¬ P ⊆ D := by
  by_contra! cover
  have hcomp (D) (hD : D ∈ A) : 1 ≤ ∑ j ∈ F \ D, x j := by
    obtain ⟨hsub, hw⟩ := hA D hD
    linarith [sum_sdiff (f := x) hsub]
  have hsize (D) (hD : D ∈ A) : D.card + 2 ≤ F.card := by
    have hw := hcomp D hD
    have hne : (F \ D).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      norm_num [he] at hw
    have hlt := sum_lt_sum_of_nonempty (f := x) (g := fun _ => (1 : ℝ)) hne
      (fun j hj => (hx j (sdiff_subset hj)).2)
    have htwo : 1 < (F \ D).card := by
      exact_mod_cast (show (1 : ℝ) < ((F \ D).card : ℝ) by simpa using hw.trans_lt hlt)
    have := card_sdiff_add_card_eq_card (hA D hD).1
    omega
  let B := A.filter fun D => D.card = 3
  let C := A \ B
  have hB (D) (hD : D ∈ B) : D ∈ A ∧ D.card = 3 ∧ F.card = 5 := by
    obtain ⟨h, h3⟩ := mem_filter.mp hD
    have := hsize D h
    exact ⟨h, h3, by omega⟩
  have hBC : B.card ≤ C.card := by
    apply card_le_card_of_injOn (fun D => F \ D)
    · intro D hD
      obtain ⟨h, h3, h5⟩ := hB D hD
      have hsub := (hA D h).1
      have h2 : (F \ D).card = 2 := by rw [card_sdiff_of_subset hsub, h5, h3]
      obtain ⟨E, he, hcov⟩ := cover (F \ D) sdiff_subset h2
      have heq : F \ D = E := by
        apply Subset.antisymm hcov
        intro j hj
        by_contra hn
        have hlt := sum_lt_sum_of_subset hcov hj hn (hx j ((hA E he).1 hj)).1
          (fun k hk _ => (hx k ((hA E he).1 hk)).1.le)
        exact (hcomp D h).not_gt (hlt.trans_le (hA E he).2)
      change F \ D ∈ C
      refine mem_sdiff.mpr ⟨by rwa [heq], fun hb => ?_⟩
      have hthree := (hB (F \ D) hb).2.1
      omega
    · intro D hD E hE h
      simpa only [Finset.sdiff_sdiff_eq_self (hA D (hB D hD).1).1,
        Finset.sdiff_sdiff_eq_self (hA E (hB E hE).1).1] using congrArg (fun U => F \ U) h
  have hcount : F.card.choose 2 ≤ B.card * 3 + C.card * 1 := by
    rw [← card_powersetCard]
    have sub : F.powersetCard 2 ⊆ A.biUnion (powersetCard 2) := by
      intro P hp
      obtain ⟨hpf, hp2⟩ := mem_powersetCard.mp hp
      obtain ⟨D, hd, hpd⟩ := cover P hpf hp2
      exact mem_biUnion.mpr ⟨D, hd, mem_powersetCard.mpr ⟨hpd, hp2⟩⟩
    have hu : B ∪ C = A := union_sdiff_of_subset (filter_subset _ _)
    rw [← hu, union_biUnion] at sub
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (card_biUnion_le_card_mul _ _ _ ?_) (card_biUnion_le_card_mul _ _ _ ?_)))
    · intro D hd
      rw [card_powersetCard, (hB D hd).2.1]
      decide
    · intro D hd
      obtain ⟨h, hn⟩ := mem_sdiff.mp hd
      have h3 : D.card ≠ 3 := fun e => hn (mem_filter.mpr ⟨h, e⟩)
      have := hsize D h
      rw [card_powersetCard]
      exact (Nat.choose_le_choose 2 (show D.card ≤ 2 by omega)).trans (by decide)
  have hsum : C.card + B.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  rcases B.eq_empty_or_nonempty with hb | ⟨D, hd⟩
  · have h6 : 6 ≤ F.card.choose 2 := (show 6 ≤ Nat.choose 4 2 by decide).trans
      (Nat.choose_le_choose 2 hlo)
    rw [hb, card_empty] at hcount hsum
    omega
  · rw [(hB D hd).2.2, Nat.choose_two_right] at hcount
    omega

-- Round the smaller of the mass and the missing mass, controlling upward error.
private lemma round_small (F : Finset (Fin m)) (hF : F.card ≤ 5) (hs : s ≤ 5)
    (x : Fin m → ℝ) (hx : ∀ j ∈ F, 0 < x j ∧ x j < 1)
    (n : ℤ) (ht : ∑ j ∈ F, x j = n) (half : 2 * (n : ℝ) ≤ F.card)
    (D : Fin s → Finset (Fin m)) (hD : ∀ i, D i ⊆ F) :
    ∃ z : Fin m → ℝ, (∀ j, z j = 0 ∨ z j = 1) ∧ ∑ j ∈ F, z j = n ∧
      ∀ i, ∑ j ∈ D i, z j < (∑ j ∈ D i, x j) + 1 := by
  have hn : 0 ≤ n := by
    exact_mod_cast (show (0 : ℝ) ≤ n by
      rw [← ht]
      exact sum_nonneg fun j hj => (hx j hj).1.le)
  let k := n.toNat
  have hk : (k : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
  have hhalf : 2 * k ≤ F.card := by rw [← hk] at half; exact_mod_cast half
  have pick : ∃ P ⊆ F, P.card = k ∧
      (k = 2 → ∀ i, P ⊆ D i → 1 < ∑ j ∈ D i, x j) := by
    by_cases h2 : k = 2
    · let A := (univ.image D).filter fun U => ∑ j ∈ U, x j ≤ 1
      have ha : A.card ≤ 5 := (card_filter_le _ _).trans (card_image_le.trans
        (by simpa using hs))
      have hA (U) (hu : U ∈ A) : U ⊆ F ∧ ∑ j ∈ U, x j ≤ 1 := by
        obtain ⟨hmem, hw⟩ := mem_filter.mp hu
        obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
        exact ⟨hD i, hw⟩
      obtain ⟨P, hp, hp2, havoid⟩ := escape_pair F (by omega) hF x hx
        (by rw [ht, ← hk, h2]; norm_num) A ha hA
      refine ⟨P, hp, hp2.trans h2.symm, fun _ i hsub => ?_⟩
      exact lt_of_not_ge fun hw =>
        havoid (D i) (mem_filter.mpr ⟨mem_image_of_mem D (mem_univ i), hw⟩) hsub
    · obtain ⟨P, hp, hpk⟩ := exists_subset_card_eq (show k ≤ F.card by omega)
      exact ⟨P, hp, hpk, fun h => (h2 h).elim⟩
  obtain ⟨P, hp, hpk, hgood⟩ := pick
  refine ⟨fun j => if j ∈ P then 1 else 0, fun j => by by_cases h : j ∈ P <;> simp [h],
    ?_, fun i => ?_⟩
  · rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hp, hpk, hk]
  · rw [sum_boole, filter_mem_eq_inter]
    rcases (D i).eq_empty_or_nonempty with he | he
    · simp [he]
    have hw := sum_pos (f := x) (fun j hj => (hx j (hD i hj)).1) he
    have hle : (D i ∩ P).card ≤ P.card := card_le_card inter_subset_right
    by_cases h1 : (D i ∩ P).card ≤ 1
    · have hreal : ((D i ∩ P).card : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    · have heq : D i ∩ P = P := eq_of_subset_of_card_le inter_subset_right (by omega)
      have h2 : k = 2 := by omega
      have h := hgood h2 i (inter_eq_right.mp heq)
      rw [heq, hpk, h2]
      norm_num
      linarith

private lemma round_fractional (F : Finset (Fin m)) (hF : F.card ≤ 5) (hs : s ≤ 5)
    (x : Fin m → ℝ) (hx : ∀ j ∈ F, 0 < x j ∧ x j < 1)
    (n : ℤ) (ht : ∑ j ∈ F, x j = n) (T : Fin s → Finset (Fin m)) :
    ∃ z : Fin m → ℝ, (∀ j, z j = 0 ∨ z j = 1) ∧ ∑ j ∈ F, z j = n ∧
      ∀ i, ∑ j ∈ F ∩ T i, x j < (∑ j ∈ F ∩ T i, z j) + 1 := by
  by_cases half : 2 * (n : ℝ) ≤ F.card
  · obtain ⟨z, hz, hzsum, h⟩ := round_small F hF hs x hx n ht half
      (fun i => F \ T i) (fun _ => sdiff_subset)
    refine ⟨z, hz, hzsum, fun i => ?_⟩
    linarith [h i, sum_inter_add_sum_sdiff F (T i) x, sum_inter_add_sum_sdiff F (T i) z]
  · have ht' : ∑ j ∈ F, (1 - x j) = ((F.card : ℤ) - n : ℤ) := by
      simp [sum_sub_distrib, ht]
    have half' : 2 * (((F.card : ℤ) - n : ℤ) : ℝ) ≤ F.card := by
      push_cast
      linarith
    obtain ⟨w, hw, hwsum, h⟩ := round_small F hF hs (fun j => 1 - x j)
      (fun j hj => by obtain ⟨h₀, h₁⟩ := hx j hj; constructor <;> linarith)
      _ ht' half' (fun i => F ∩ T i) (fun _ => inter_subset_left)
    refine ⟨fun j => 1 - w j, fun j => ?_, ?_, fun i => ?_⟩
    · rcases hw j with e | e <;> simp [e]
    · simp [sum_sub_distrib, hwsum]
    · specialize h i
      rw [sum_sub_distrib] at h ⊢
      linarith

private lemma binary_sum (S : Finset (Fin m)) (x : Fin m → ℝ)
    (hx : ∀ j ∈ S, x j = 0 ∨ x j = 1) : ∃ n : ℤ, ∑ j ∈ S, x j = n := by
  refine ⟨∑ j ∈ S, if x j = 0 then (0 : ℤ) else 1, ?_⟩
  rw [Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  rcases hx j hj with h | h <;> simp [h]

end

theorem solution(m : ℕ) (hm : 1 ≤ m) (ℓ : ℤ) (s : ℕ) (hs : s ≤ 5)
    (T : Fin s → Finset (Fin m)) (b : Fin s → ℤ)
    (hPi : ∃ x : Fin m → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∑ j, x j = ℓ ∧
      ∀ i, (b i : ℝ) ≤ ∑ j ∈ T i, x j) :
    ∃ y : Fin m → ℝ, (∀ j, y j = 0 ∨ y j = 1) ∧ ∑ j, y j = ℓ ∧
      ∀ i, (b i : ℝ) ≤ ∑ j ∈ T i, y j := by
  obtain ⟨x, hx, hsum, hT, hF⟩ := sparse_point ℓ hs T b hPi
  let F := fractional x
  have hin (j) (hj : j ∈ F) : 0 < x j ∧ x j < 1 := (mem_filter.mp hj).2
  have hout (j) (hj : j ∉ F) : x j = 0 ∨ x j = 1 := by
    obtain ⟨h₀, h₁⟩ := hx j
    by_contra! h
    exact hj (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne h₀ h.1.symm, lt_of_le_of_ne h₁ h.2⟩)
  obtain ⟨a, ha⟩ := binary_sum (univ \ F) x (fun j hj => hout j (mem_sdiff.mp hj).2)
  have ht : ∑ j ∈ F, x j = ((ℓ - a : ℤ) : ℝ) := by
    rw [Int.cast_sub]
    linarith [sum_sdiff (f := x) (subset_univ F)]
  obtain ⟨z, hz, hzsum, herr⟩ := round_fractional F hF hs x hin _ ht T
  let y := fun j => if j ∈ F then z j else x j
  have hy (j) : y j = 0 ∨ y j = 1 := by
    by_cases hj : j ∈ F
    · simpa [y, hj] using hz j
    · simpa [y, hj] using hout j hj
  have split_sum (S : Finset (Fin m)) :
      ∑ j ∈ S, y j = (∑ j ∈ F ∩ S, z j) + ∑ j ∈ S \ F, x j := by
    rw [← sum_inter_add_sum_sdiff S F y, inter_comm F S]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun j hj => if_pos (mem_inter.mp hj).2)
      (sum_congr rfl fun j hj => if_neg (mem_sdiff.mp hj).2)
  refine ⟨y, hy, ?_, fun i => ?_⟩
  · rw [split_sum, inter_univ, hzsum, ha, Int.cast_sub, sub_add_cancel]
  · obtain ⟨r, hr⟩ := binary_sum (T i) y (fun j _ => hy j)
    have hlt : (b i : ℝ) < (r : ℝ) + 1 := by
      have hsplit := sum_inter_add_sum_sdiff (T i) F x
      rw [inter_comm] at hsplit
      rw [← hr, split_sum]
      linarith [hT i, herr i]
    rw [hr]
    exact_mod_cast Int.le_of_lt_add_one (show b i < r + 1 by exact_mod_cast hlt)
