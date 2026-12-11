-- Prove2me | solution 1 for CoherentQLDPC.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:15:41.564204+00:00
-- url     : https://prove2.me/submissions/5ba62b25-f249-4003-8511-58500ad32f25

import Definitions.hex_fb.hex_fe.Def_CoherentQLDPC_Code

open Finset Classical
open CoherentQLDPC
open scoped BigOperators

-- Count completions of A avoiding R by splitting on one eligible boundary vertex.
private theorem rootedCount {V : Type} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (C : Finset V → Prop) [DecidablePred C] (d : ℕ)
    (hN : ∀ v, (N v).card ≤ d)
    (hcut : ∀ K, C K → ∀ A, A.Nonempty → A ⊆ K → A ≠ K →
      ∃ x ∈ K, x ∉ A ∧ ∃ a ∈ A, x ∈ N a)
    (A R : Finset V) (hA : A.Nonempty) (k : ℕ) :
    let F := (A.biUnion N) \ (A ∪ R)
    let S := (univ : Finset (Finset V)).filter
      (fun K => C K ∧ A ⊆ K ∧ Disjoint R K ∧ (K \ A).card = k)
    S.card ≤ (F.card + d * (k - 1)).choose k := by
  classical
  let F (A R : Finset V) := (A.biUnion N) \ (A ∪ R)
  let S (A R : Finset V) (k : ℕ) := (univ : Finset (Finset V)).filter
    (fun K => C K ∧ A ⊆ K ∧ Disjoint R K ∧ (K \ A).card = k)
  change (S A R k).card ≤ ((F A R).card + d * (k - 1)).choose k
  have memS (A R : Finset V) (k : ℕ) (K : Finset V) :
      K ∈ S A R k ↔ C K ∧ A ⊆ K ∧ Disjoint R K ∧ (K \ A).card = k := by
    simp [S]
  have zeroCount (A R : Finset V) : (S A R 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro K hK L hL
    have eqA : ∀ T ∈ S A R 0, T = A := by
      intro T hT
      obtain ⟨_, hsub, _, hdiff⟩ := (memS A R 0 T).mp hT
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hdiff)) hsub
    exact (eqA K hK).trans (eqA L hL).symm
  generalize hn : (F A R).card + d * (k - 1) = n
  induction n using Nat.strong_induction_on generalizing A R k with
  | h n ih =>
    cases k with
    | zero => simpa using zeroCount A R
    | succ k =>
      by_cases hF : (F A R).Nonempty
      · obtain ⟨v, hv⟩ := hF
        have hvA : v ∉ A := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
        have hpos : 0 < n := by
          have := card_pos.mpr (show (F A R).Nonempty from ⟨v, hv⟩)
          omega
        have rejectBoundary : F A (insert v R) = (F A R).erase v := by
          ext x
          simp only [F, mem_sdiff, mem_union, mem_insert, mem_erase]
          tauto
        have acceptBoundary : F (insert v A) R ⊆ (F A R).erase v ∪ N v := by
          intro x hx
          simp only [F, mem_sdiff, mem_union, mem_insert, mem_erase, mem_biUnion] at hx ⊢
          rcases hx with ⟨⟨a, ha, hxN⟩, hnot⟩
          rcases ha with rfl | ha
          · exact Or.inr hxN
          · exact Or.inl ⟨fun h => hnot (Or.inl (Or.inl h)),
              ⟨⟨a, ha, hxN⟩, fun h => hnot (h.imp Or.inr id)⟩⟩
        have rejectBudget : (F A (insert v R)).card + d * (k + 1 - 1) = n - 1 := by
          have hh := card_erase_add_one hv
          rw [rejectBoundary]
          omega
        have rejectSubset :
            (S A R (k + 1)).filter (fun K => v ∉ K) ⊆ S A (insert v R) (k + 1) := by
          intro K hK
          obtain ⟨hK, hvK⟩ := mem_filter.mp hK
          obtain ⟨hC, hsub, hd, hk⟩ := (memS A R (k + 1) K).mp hK
          exact (memS _ _ _ _).mpr ⟨hC, hsub, disjoint_insert_left.mpr ⟨hvK, hd⟩, hk⟩
        have acceptSubset :
            (S A R (k + 1)).filter (fun K => v ∈ K) ⊆ S (insert v A) R k := by
          intro K hK
          obtain ⟨hK, hvK⟩ := mem_filter.mp hK
          obtain ⟨hC, hsub, hd, hk⟩ := (memS A R (k + 1) K).mp hK
          have heq : K \ insert v A = (K \ A).erase v := by
            ext x
            simp only [mem_sdiff, mem_insert, mem_erase]
            tauto
          have hh := card_erase_add_one (mem_sdiff.mpr ⟨hvK, hvA⟩)
          refine (memS _ _ _ _).mpr ⟨hC, insert_subset hvK hsub, hd, ?_⟩
          rw [heq]
          omega
        have rejectCount := (card_le_card rejectSubset).trans
          (ih (n - 1) (by omega) A (insert v R) hA (k + 1) rejectBudget)
        have acceptCount :
            ((S A R (k + 1)).filter (fun K => v ∈ K)).card ≤ (n - 1).choose k := by
          apply (card_le_card acceptSubset).trans
          cases k with
          | zero => simpa using zeroCount (insert v A) R
          | succ r =>
            have acceptBudget : (F (insert v A) R).card + d * (r + 1 - 1) ≤ n - 1 := by
              have hh := (card_le_card acceptBoundary).trans (card_union_le _ _)
              have he := card_erase_add_one hv
              have hd := hN v
              simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one] at hn ⊢
              omega
            exact (ih _ (by omega) (insert v A) R (insert_nonempty _ _) (r + 1) rfl).trans
              (Nat.choose_le_choose _ acceptBudget)
        calc
          (S A R (k + 1)).card = _ := (card_filter_add_card_filter_not (fun K => v ∈ K)).symm
          _ ≤ (n - 1).choose k + (n - 1).choose (k + 1) := Nat.add_le_add acceptCount rejectCount
          _ = n.choose (k + 1) := by
            rw [← Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      · have hs : S A R (k + 1) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro K hK
          obtain ⟨hC, hsub, hdis, hcard⟩ := (memS _ _ _ _).mp hK
          have hne : A ≠ K := by
            intro h
            simp [← h] at hcard
          obtain ⟨v, hvK, hvA, a, ha, hvN⟩ := hcut K hC A hA hsub hne
          have hvR : v ∉ R := fun hv => (disjoint_left.mp hdis) hv hvK
          exact hF ⟨v, mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a, ha, hvN⟩,
            fun h => (mem_union.mp h).elim hvA hvR⟩⟩
        simp [hs]

private theorem chooseBound (d k : ℕ) :
    ((d * k).choose k : ℝ) ≤ (max 1 (Real.exp 1 * d)) ^ k := by
  calc
    ((d * k).choose k : ℝ) ≤ ((d * k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) :=
      Nat.choose_le_pow_div k (d * k)
    _ = (d : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [Nat.cast_mul, mul_pow, mul_div_assoc]
    _ ≤ (d : ℝ) ^ k * Real.exp (k : ℝ) := by
      gcongr
      exact Real.pow_div_factorial_le_exp _ (by positivity) k
    _ = (Real.exp 1 * d) ^ k := by
      rw [mul_pow, mul_comm, ← Real.exp_nat_mul, mul_one]
    _ ≤ (max 1 (Real.exp 1 * d)) ^ k := by
      gcongr
      exact le_max_right _ _

private theorem crossWalk {V : Type} (H : SimpleGraph V) (A K : Finset V)
    {u w : (K : Set V)} (p : (H.induce (K : Set V)).Walk u w)
    (hu : u.val ∈ A) (hw : w.val ∉ A) :
    ∃ x ∈ K, x ∉ A ∧ ∃ a ∈ A, H.Adj a x := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons u v w huv _ ih =>
    by_cases hv : v.val ∈ A
    · exact ih hv hw
    · exact ⟨v.val, v.property, hv, u.val, hu, huv⟩

private theorem connectedCut {V : Type} [DecidableEq V] (H : SimpleGraph V) (K A : Finset V)
    (hC : (H.induce (K : Set V)).Preconnected) (hA : A.Nonempty)
    (hsub : A ⊆ K) (hne : A ≠ K) :
    ∃ x ∈ K, x ∉ A ∧ ∃ a ∈ A, H.Adj a x := by
  obtain ⟨u, hu⟩ := hA
  have hdiff : (K \ A).Nonempty := by
    by_contra he
    exact hne (Subset.antisymm hsub
      (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)))
  obtain ⟨w, hw⟩ := hdiff
  obtain ⟨hwK, hwA⟩ := mem_sdiff.mp hw
  obtain ⟨p⟩ := hC ⟨u, hsub hu⟩ ⟨w, hwK⟩
  exact crossWalk H A K p hu hwA

theorem solution {V : Type} [Fintype V] (H : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ v, (Finset.univ.filter (H.Adj v)).card ≤ Δ) (j : ℕ) (hj : 1 ≤ j) :
    ((((Finset.univ : Finset (Finset V)).filter
        fun K => K.card = j ∧ IsConnectedSet H K).card : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) * (max 1 (Real.exp 1 * Δ)) ^ (j - 1) := by
  classical
  let N (v : V) := univ.filter (H.Adj v)
  have hcut (K : Finset V) (hK : IsConnectedSet H K) (A : Finset V) (hA : A.Nonempty)
      (hsub : A ⊆ K) (hne : A ≠ K) : ∃ x ∈ K, x ∉ A ∧ ∃ a ∈ A, x ∈ N a := by
    obtain ⟨x, hxK, hxA, a, ha, hax⟩ := connectedCut H K A hK.preconnected hA hsub hne
    exact ⟨x, hxK, hxA, a, ha, mem_filter.mpr ⟨mem_univ _, hax⟩⟩
  let all := (univ : Finset (Finset V)).filter (fun K => K.card = j ∧ IsConnectedSet H K)
  let rooted (v : V) := all.filter (fun K => v ∈ K)
  have hroot (v : V) : ((rooted v).card : ℝ) ≤ (max 1 (Real.exp 1 * Δ)) ^ (j - 1) := by
    let counted := (univ : Finset (Finset V)).filter
      (fun K => IsConnectedSet H K ∧ {v} ⊆ K ∧ Disjoint ∅ K ∧ (K \ {v}).card = j - 1)
    have hsub : rooted v ⊆ counted := by
      intro K hK
      have ⟨hK, hvK⟩ := mem_filter.mp hK
      have ⟨_, hsize, hC⟩ := mem_filter.mp hK
      have hvsub : {v} ⊆ K := singleton_subset_iff.mpr hvK
      have hc := card_sdiff_add_card_eq_card hvsub
      rw [card_singleton, hsize] at hc
      exact mem_filter.mpr ⟨mem_univ _, hC, hvsub, disjoint_empty_left _, by omega⟩
    let k := j - 1
    let frontier := ((({v} : Finset V).biUnion N) \ ({v} ∪ ∅))
    have hcount : counted.card ≤ (frontier.card + Δ * (k - 1)).choose k :=
      rootedCount N (IsConnectedSet H) Δ hΔ hcut {v} ∅ (singleton_nonempty _) k
    have hF : frontier.card ≤ Δ := by
      dsimp only [frontier]
      rw [singleton_biUnion]
      exact (card_le_card sdiff_subset).trans (hΔ v)
    have hbinom : (rooted v).card ≤ (Δ * k).choose k := by
      apply (card_le_card hsub).trans
      by_cases hzero : k = 0
      · simpa [hzero] using hcount
      · have heq : (k - 1).succ = k := by omega
        refine hcount.trans (Nat.choose_le_choose _ ?_)
        calc
          _ ≤ Δ * (k - 1) + Δ := by omega
          _ = Δ * k := by rw [← Nat.mul_succ, heq]
    exact (show ((rooted v).card : ℝ) ≤ ((Δ * k).choose k : ℝ) by exact_mod_cast hbinom).trans
      (chooseBound Δ k)
  have hall : all ⊆ (univ : Finset V).biUnion rooted := by
    intro K hK
    have ⟨_, hsize, _⟩ := mem_filter.mp hK
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < K.card by omega)
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨hK, hv⟩⟩
  change (all.card : ℝ) ≤ _
  calc
    (all.card : ℝ) ≤ (∑ v : V, ((rooted v).card : ℝ)) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (card_le_card hall).trans card_biUnion_le
    _ ≤ ∑ _v : V, (max 1 (Real.exp 1 * Δ)) ^ (j - 1) := sum_le_sum (fun v _ => hroot v)
    _ = _ := by simp
