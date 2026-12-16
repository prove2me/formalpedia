-- Prove2me | solution 1 for SplitPMSGame.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T15:26:49.268791+00:00
-- url     : https://prove2.me/submissions/8a67266e-048a-4752-8bdb-6dfb9308a287

import Mathlib
import Definitions.hex_7d.hex_ca.Def_SplitPMSGame_IsCoreAlloc
import Definitions.hex_d7.hex_06.Def_SplitPMSGame_ConstrainedTotallyBalanced
import Definitions.hex_3b.hex_0a.Def_SplitPMSGame_pmsCost
import Definitions.hex_cb.hex_55.Def_SplitPMSGame_ucbGame
import Theorems.hex_1a.hex_3f.Thm_SplitPMSGame_lemma_1
import Theorems.hex_56.hex_5f.Thm_SplitPMSGame_theorem_1
import Theorems.hex_08.hex_26.Thm_SplitPMSGame_observation_1
import Theorems.hex_f8.hex_ed.Thm_SplitPMSGame_theorem_2

open SplitPMSGame

private lemma sum_range_sub_nat (b : ℕ) :
    ∑ i ∈ Finset.range b, ((b - i : ℕ) : ℝ) = (b : ℝ) * ((b : ℝ) + 1) / 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ']
    have hsub : ∀ i ∈ Finset.range b, ((b + 1 - (i + 1) : ℕ) : ℝ) = ((b - i : ℕ) : ℝ) := by
      intro i _
      simp
    rw [Finset.sum_congr rfl hsub, ih]
    simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    ring

private lemma sort_replicate_zero_one (a b : ℕ) :
    (Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ)).sort =
      List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ) := by
  set L : List ℝ := List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)
  have hcoe : (↑L : Multiset ℝ) = Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ) := by
    exact (Multiset.coe_add (List.replicate a (0 : ℝ)) (List.replicate b (1 : ℝ))).symm
  rw [← hcoe]
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
  · exact Multiset.pairwise_sort _ _
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro x hx y hy
      rw [List.mem_replicate] at hx hy
      rw [hx.2, hy.2]
      norm_num
  · rw [← Multiset.coe_eq_coe]
    exact Multiset.sort_eq _ _

private lemma sptCost_replicate_zero_one (a b : ℕ) (V : ℝ) :
    sptCost (Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ)) V =
      (b : ℝ) * ((b : ℝ) + 1) / (2 * V) := by
  unfold sptCost
  rw [sort_replicate_zero_one]
  have hcard : (Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ)).card = a + b := by
    simp
  rw [hcard, Finset.sum_range_add]
  have h1 :
      ∑ k ∈ Finset.range a,
        ((a + b - k : ℕ) : ℝ) * (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD k 0 = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hget : (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hk]),
        List.getElem?_replicate]
      simp [hk]
    rw [hget, mul_zero]
  have h2 :
      ∑ i ∈ Finset.range b,
        ((a + b - (a + i) : ℕ) : ℝ) *
          (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD (a + i) 0 =
        (b : ℝ) * ((b : ℝ) + 1) / 2 := by
    have hcongr : ∀ i ∈ Finset.range b,
        ((a + b - (a + i) : ℕ) : ℝ) *
          (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD (a + i) 0 =
        ((b - i : ℕ) : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hget : (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD (a + i) 0 = 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_replicate]
        simp [hi]
      rw [hget, mul_one, Nat.add_sub_add_left]
    rw [Finset.sum_congr rfl hcongr, sum_range_sub_nat]
  rw [h1, zero_add, h2]
  ring

private lemma sptCost_zero_one_map {α : Type*} (A : Finset α) (q : α → ℝ)
    (hq : ∀ a ∈ A, q a = 0 ∨ q a = 1) (V : ℝ) :
    sptCost (A.val.map q) V =
      ((A.filter (fun a => q a = 1)).card : ℝ) *
        (((A.filter (fun a => q a = 1)).card : ℝ) + 1) / (2 * V) := by
  classical
  have hsplit : A.val =
      (A.filter (fun a => q a ≠ 1)).val + (A.filter (fun a => q a = 1)).val := by
    have h := (Multiset.filter_add_not (fun a => q a ≠ 1) A.val).symm
    simpa [Finset.filter_val] using h
  have hmap : A.val.map q =
      Multiset.replicate (A.filter (fun a => q a ≠ 1)).card (0 : ℝ) +
      Multiset.replicate (A.filter (fun a => q a = 1)).card (1 : ℝ) := by
    rw [hsplit, Multiset.map_add]
    congr 1
    · have hc : ∀ a ∈ (A.filter (fun a => q a ≠ 1)).val, q a = 0 := by
        intro a ha
        rw [Finset.mem_val, Finset.mem_filter] at ha
        rcases hq a ha.1 with h0 | h1
        · exact h0
        · exact absurd h1 ha.2
      rw [Multiset.map_congr rfl hc, Multiset.map_const']
      rfl
    · have hc : ∀ a ∈ (A.filter (fun a => q a = 1)).val, q a = 1 := by
        intro a ha
        rw [Finset.mem_val, Finset.mem_filter] at ha
        exact ha.2
      rw [Multiset.map_congr rfl hc, Multiset.map_const']
      rfl
  rw [hmap, sptCost_replicate_zero_one]

private lemma unitGame_eq_card (z u : ℕ) (B : Finset (Fin (z + u))) :
    unitGame z u B =
      ((B.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card : ℝ) *
        (((B.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card : ℝ) + 1) /
        (2 * (B.card : ℝ)) := by
  unfold unitGame pmsCost
  have hjobs : jobsOf id B = B := by
    ext k
    simp [jobsOf]
  rw [hjobs]
  have hspd : speed (fun _ : Fin (z + u) => (1 : ℚ)) B = (B.card : ℝ) := by
    unfold speed
    simp
  rw [hspd]
  have hq : ∀ k ∈ B, (if (k : ℕ) < z then (0 : ℝ) else 1) = 0 ∨
      (if (k : ℕ) < z then (0 : ℝ) else 1) = 1 := by
    intro k _
    split_ifs <;> simp
  rw [sptCost_zero_one_map B _ hq]
  have hfilt : B.filter (fun k : Fin (z + u) => (if (k : ℕ) < z then (0 : ℝ) else 1) = 1) =
      B.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, h⟩
      refine ⟨hk, ?_⟩
      split_ifs at h with hlt
      · norm_num at h
      · exact hlt
    · rintro ⟨hk, hnot⟩
      exact ⟨hk, by simp [hnot]⟩
  rw [hfilt]

private lemma ucbCost_eq_card {N : Type*} {ψ : ℕ} (f : Fin ψ → N) (m : N → ℕ) (j : Fin ψ)
    (A : Finset (UnitPlayer f m)) :
    ucbCost f m j A =
      ((A.filter (fun a => ucbReq f m j a = 1)).card : ℝ) *
        (((A.filter (fun a => ucbReq f m j a = 1)).card : ℝ) + 1) /
        (2 * (A.card : ℝ)) := by
  unfold ucbCost
  apply sptCost_zero_one_map
  intro a _
  unfold ucbReq
  split_ifs <;> simp

private lemma ucbCost_totallyBalanced {N : Type*} {ψ : ℕ} (f : Fin ψ → N) (m : N → ℕ)
    (j : Fin ψ) : TotallyBalanced (ucbCost f m j) := by
  classical
  intro S
  by_cases hS0 : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hSe
    refine ⟨0, ?_, ?_⟩
    · simp [ucbCost_eq_card]
    · intro T hT
      have hTe : T = ∅ := Finset.subset_empty.mp hT
      subst hTe
      simp [ucbCost_eq_card]
  · by_cases hS1 : S.card = 1
    · rcases Finset.card_eq_one.mp hS1 with ⟨a, rfl⟩
      refine ⟨fun _ => ucbCost f m j {a}, ?_, ?_⟩
      · simp
      · intro T hT
        rcases Finset.subset_singleton_iff.mp hT with rfl | rfl
        · simp [ucbCost_eq_card]
        · simp
    · have hS2 : 2 ≤ S.card := by omega
      set S0 := S.filter (fun a => ucbReq f m j a = 0)
      set S1 := S.filter (fun a => ucbReq f m j a = 1)
      set z := S0.card
      set u := S1.card
      have h01 : ∀ a, ucbReq f m j a = 0 ∨ ucbReq f m j a = 1 := by
        intro a; unfold ucbReq; split_ifs <;> simp
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro a ha0 ha1
        rw [Finset.mem_filter] at ha0 ha1
        linarith [ha0.2, ha1.2]
      have hunion : S0 ∪ S1 = S := by
        ext a
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ha
          rcases h01 a with h | h
          · exact Or.inl ⟨ha, h⟩
          · exact Or.inr ⟨ha, h⟩
      have hzu : z + u = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hn : 2 ≤ z + u := by omega
      have hcore_unit : ∃ y : Fin (z + u) → ℝ, IsCoreAlloc (unitGame z u) Finset.univ y := by
        have ht2 := theorem_2 z u hn
        by_cases hu0 : u = 0
        · exact ⟨0, (ht2.2.1 hu0 0).mpr rfl⟩
        · by_cases hz0 : z = 0
          · exact ⟨fun _ => 1 / 2 + 1 / (2 * ((z + u : ℕ) : ℝ)), (ht2.2.2 hz0 _).mpr rfl⟩
          · have hz1 : 1 ≤ z := Nat.one_le_iff_ne_zero.mpr hz0
            have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr hu0
            exact ⟨symAlloc z u (alpha1 z u) (beta1 z u),
              (ht2.1 hz1 hu1 _ _).mpr ⟨1, ⟨by norm_num, le_rfl⟩, by ring, by ring⟩⟩
      rcases hcore_unit with ⟨y, hy⟩
      let e0 : {a // a ∈ S0} ≃ Fin z := Fintype.equivFinOfCardEq (by simp [z])
      let e1 : {a // a ∈ S1} ≃ Fin u := Fintype.equivFinOfCardEq (by simp [u])
      let eSum : {a // a ∈ S} ≃ {a // a ∈ S0} ⊕ {a // a ∈ S1} :=
        { toFun := fun a =>
            if h : ucbReq f m j a.1 = 0 then
              Sum.inl ⟨a.1, Finset.mem_filter.mpr ⟨a.2, h⟩⟩
            else
              Sum.inr ⟨a.1, Finset.mem_filter.mpr ⟨a.2, (h01 a.1).resolve_left h⟩⟩
          invFun := fun s =>
            match s with
            | Sum.inl a => ⟨a.1, (Finset.mem_filter.mp a.2).1⟩
            | Sum.inr a => ⟨a.1, (Finset.mem_filter.mp a.2).1⟩
          left_inv := fun a => by
            dsimp only
            split_ifs <;> rfl
          right_inv := fun s => by
            cases s with
            | inl a =>
              have h0 : ucbReq f m j a.1 = 0 := (Finset.mem_filter.mp a.2).2
              simp [h0]
            | inr a =>
              have h1 : ucbReq f m j a.1 = 1 := (Finset.mem_filter.mp a.2).2
              have hne : ucbReq f m j a.1 ≠ 0 := by linarith
              simp [hne] }
      let e : {a // a ∈ S} ≃ Fin (z + u) :=
        eSum.trans ((Equiv.sumCongr e0 e1).trans finSumFinEquiv)
      have he_lt : ∀ a : {a // a ∈ S}, ((e a : Fin (z + u)) : ℕ) < z ↔ ucbReq f m j a.1 = 0 := by
        intro a
        simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, eSum, Equiv.coe_fn_mk]
        split_ifs with h0
        · simp [h0, finSumFinEquiv_apply_left]
        · have hge : ¬ ((finSumFinEquiv (Sum.inr (e1 ⟨a.1, Finset.mem_filter.mpr
              ⟨a.2, (h01 a.1).resolve_left h0⟩⟩)) : Fin (z + u)) : ℕ) < z := by
            simp [finSumFinEquiv_apply_right]
          simp [h0, hge]
      let x : UnitPlayer f m → ℝ := fun a => if ha : a ∈ S then y (e ⟨a, ha⟩) else 0
      have htrans : ∀ T : Finset (UnitPlayer f m), T ⊆ S →
          ∃ B : Finset (Fin (z + u)),
            B.card = T.card ∧
            (∑ a ∈ T, x a = ∑ k ∈ B, y k) ∧ ucbCost f m j T = unitGame z u B := by
        intro T hTS
        let emb : {a // a ∈ T} ↪ Fin (z + u) :=
          ⟨fun a => e ⟨a.1, hTS a.2⟩, fun a b hab => by
            have := e.injective hab
            exact Subtype.ext (congrArg (fun p : {a // a ∈ S} => p.1) this)⟩
        let B : Finset (Fin (z + u)) := T.attach.map emb
        have hBcard : B.card = T.card := by
          simp [B]
        refine ⟨B, hBcard, ?_, ?_⟩
        · rw [Finset.sum_map]
          conv_lhs => rw [← Finset.sum_attach T x]
          apply Finset.sum_congr rfl
          intro a _
          dsimp only [x, emb, Function.Embedding.coeFn_mk]
          rw [dif_pos (hTS a.2)]
          rfl
        · rw [ucbCost_eq_card, unitGame_eq_card]
          have hBfilt : (B.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card =
              (T.filter (fun a => ucbReq f m j a = 1)).card := by
            have h1 : B.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z) =
                (T.attach.filter (fun a : {a // a ∈ T} => ucbReq f m j a.1 = 1)).map emb := by
              ext k
              simp only [B, Finset.mem_filter, Finset.mem_map, Finset.mem_attach, true_and]
              constructor
              · rintro ⟨⟨a, rfl⟩, hnot⟩
                refine ⟨a, ?_, rfl⟩
                have hne0 : ucbReq f m j a.1 ≠ 0 := by
                  intro h0
                  exact hnot ((he_lt ⟨a.1, hTS a.2⟩).mpr h0)
                exact (h01 a.1).resolve_left hne0
              · rintro ⟨a, h1, rfl⟩
                refine ⟨⟨a, rfl⟩, ?_⟩
                intro hlt
                have h0 := (he_lt ⟨a.1, hTS a.2⟩).mp hlt
                linarith
            rw [h1, Finset.card_map]
            have h2 : (T.attach.filter (fun a : {a // a ∈ T} => ucbReq f m j a.1 = 1)).card =
                (T.filter (fun a => ucbReq f m j a = 1)).card := by
              apply Finset.card_bij (fun a _ => a.1)
              · intro a ha
                rw [Finset.mem_filter] at ha ⊢
                exact ⟨a.2, ha.2⟩
              · intro a₁ _ a₂ _ h
                exact Subtype.ext h
              · intro b hb
                rw [Finset.mem_filter] at hb
                exact ⟨⟨b, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb.2⟩, rfl⟩
            exact h2
          rw [hBcard, hBfilt]
      refine ⟨x, ?_, ?_⟩
      · rcases htrans S (Finset.Subset.refl S) with ⟨B, hBcard, hsum, hcost⟩
        have hBuniv : B = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [hBcard, Fintype.card_fin, hzu]
        rw [hsum, hcost, hBuniv]
        exact hy.1
      · intro T hTS
        rcases htrans T hTS with ⟨B, _, hsum, hcost⟩
        rw [hsum, hcost]
        exact hy.2 B (Finset.subset_univ B)

private lemma m_pos_of_hvm {N : Type*} [DecidableEq N] {ψ : ℕ}
    (f : Fin ψ → N) (v : N → ℚ) (m : N → ℕ)
    (hv : ∀ i, 0 < v i) (hvm : ∀ i, v i = (jobCount f i : ℚ) * (m i : ℚ)) (i : N) :
    0 < m i := by
  by_contra h
  have hm0 : m i = 0 := by omega
  have hvi := hvm i
  rw [hm0] at hvi
  simp only [Nat.cast_zero, mul_zero] at hvi
  linarith [hv i]

private lemma ucbFather_surjective {N : Type*} [DecidableEq N] {ψ : ℕ}
    (f : Fin ψ → N) (v : N → ℚ) (m : N → ℕ)
    (hv : ∀ i, 0 < v i) (hf : Function.Surjective f)
    (hvm : ∀ i, v i = (jobCount f i : ℚ) * (m i : ℚ)) :
    Function.Surjective (ucbFather f m) := by
  intro i
  rcases hf i with ⟨ℓ, rfl⟩
  exact ⟨⟨ℓ, ⟨0, m_pos_of_hvm f v m hv hvm (f ℓ)⟩⟩, rfl⟩

private lemma ucbCost_feasible_eq_basic {N : Type*} [Fintype N] [DecidableEq N] {ψ : ℕ}
    (f : Fin ψ → N) (v : N → ℚ) (m : N → ℕ)
    (hv : ∀ i, 0 < v i) (hvm : ∀ i, v i = (jobCount f i : ℚ) * (m i : ℚ))
    (j : Fin ψ) (S : Finset N) :
    ucbCost f m j (feasibleCoalition (ucbFather f m) S) = pmsCost (basicReq j) f v S := by
  rw [ucbCost_eq_card]
  unfold pmsCost
  have hqb : ∀ ℓ ∈ jobsOf f S, basicReq j ℓ = 0 ∨ basicReq j ℓ = 1 := by
    intro ℓ _
    unfold basicReq
    split_ifs <;> simp
  rw [sptCost_zero_one_map (jobsOf f S) (basicReq j) hqb]
  set A := feasibleCoalition (ucbFather f m) S
  have hmemA : ∀ a : UnitPlayer f m, a ∈ A ↔ f a.1 ∈ S := by
    intro a
    change a ∈ Finset.univ.filter (fun x : UnitPlayer f m => ucbFather f m x ∈ S) ↔ f a.1 ∈ S
    rw [Finset.mem_filter]
    simp [ucbFather]
  have hAsig : A = (jobsOf f S).sigma (fun ℓ => (Finset.univ : Finset (Fin (m (f ℓ))))) := by
    ext a
    rw [hmemA, Finset.mem_sigma]
    simp [jobsOf]
  have hAcard : (A.card : ℝ) = speed v S := by
    have hnat : A.card = ∑ i ∈ S, jobCount f i * m i := by
      rw [hAsig, Finset.card_sigma]
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S)]
      · apply Finset.sum_congr rfl
        intro i _
        have hfilt : (jobsOf f S).filter (fun ℓ => f ℓ = i) = jobsOf f {i} := by
          ext ℓ
          simp only [jobsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · intro h
            rw [h]
            exact ⟨‹i ∈ S›, rfl⟩
        rw [hfilt]
        calc ∑ ℓ ∈ jobsOf f {i}, m (f ℓ)
            = ∑ _ℓ ∈ jobsOf f {i}, m i := by
                apply Finset.sum_congr rfl
                intro ℓ hℓ
                simp only [jobsOf, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton] at hℓ
                rw [hℓ]
          _ = jobCount f i * m i := by
                simp [jobCount]
      · intro ℓ hℓ
        simp only [jobsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        exact hℓ
    rw [hnat]
    unfold speed
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have hvi : (v i : ℝ) = ((jobCount f i : ℝ) * (m i : ℝ)) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (hvm i)
      simpa using this
    exact hvi.symm
  have hcount : (A.filter (fun a => ucbReq f m j a = 1)).card =
      ((jobsOf f S).filter (fun ℓ => basicReq j ℓ = 1)).card := by
    apply Finset.card_bij (fun a _ => a.1)
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have hmem : a.1 ∈ jobsOf f S := by
        simp only [jobsOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmemA a).mp ha.1
      have hreq : j ≤ a.1 := by
        have h1 := ha.2
        unfold ucbReq at h1
        split_ifs at h1 with hc
        · exact hc.2
        · norm_num at h1
      exact ⟨hmem, by simp [basicReq, hreq]⟩
    · intro a₁ ha₁ a₂ ha₂ hfst
      rw [Finset.mem_filter] at ha₁ ha₂
      have h10 : (a₁.2 : ℕ) = 0 := by
        have h1 := ha₁.2
        unfold ucbReq at h1
        split_ifs at h1 with hc
        · exact hc.1
        · norm_num at h1
      have h20 : (a₂.2 : ℕ) = 0 := by
        have h2 := ha₂.2
        unfold ucbReq at h2
        split_ifs at h2 with hc
        · exact hc.1
        · norm_num at h2
      cases a₁ with | mk l₁ r₁ =>
      cases a₂ with | mk l₂ r₂ =>
      dsimp only at hfst h10 h20
      subst hfst
      congr 1
      exact Fin.ext (by omega)
    · intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ
      have hj : j ≤ ℓ := by
        have h1 := hℓ.2
        unfold basicReq at h1
        split_ifs at h1 with hc
        · exact hc
        · norm_num at h1
      have hm : 0 < m (f ℓ) := m_pos_of_hvm f v m hv hvm (f ℓ)
      refine ⟨⟨ℓ, ⟨0, hm⟩⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hmemA]
        simpa [jobsOf] using hℓ.1
      · simp [ucbReq, hj]
  rw [hAcard, hcount]

theorem solution {N : Type*} [Fintype N] [DecidableEq N] {ψ : ℕ} (p : Fin ψ → ℝ)
    (f : Fin ψ → N) (v : N → ℚ) (m : N → ℕ) (hv : ∀ i, 0 < v i) (hp : ∀ j, 0 ≤ p j)
    (hmono : Monotone p) (hf : Function.Surjective f)
    (hvm : ∀ i, v i = (jobCount f i : ℚ) * (m i : ℚ)) :
    TotallyBalanced (pmsCost p f v) ↔
      ∀ j : Fin ψ, ConstrainedTotallyBalanced (ucbFather f m) (ucbCost f m j) := by
  constructor
  · intro _ j
    exact (observation_1 (ucbFather f m) (ucbFather_surjective f v m hv hf hvm)
      (ucbCost f m j) (ucbCost_totallyBalanced f m j)).1
  · intro hucb S
    choose y hy using fun j : Fin ψ => hucb j S
    let xj : Fin ψ → N → ℝ := fun j i =>
      ∑ a ∈ feasibleCoalition (ucbFather f m) {i}, y j a
    have hsum_xj : ∀ (j : Fin ψ) (T : Finset N),
        ∑ i ∈ T, xj j i = ∑ a ∈ feasibleCoalition (ucbFather f m) T, y j a := by
      intro j T
      dsimp only [xj]
      rw [← Finset.sum_fiberwise_of_maps_to (s := feasibleCoalition (ucbFather f m) T)
        (t := T) (g := ucbFather f m) (f := y j)]
      · apply Finset.sum_congr rfl
        intro i hi
        have hfilt : (feasibleCoalition (ucbFather f m) T).filter (fun a => ucbFather f m a = i) =
            feasibleCoalition (ucbFather f m) {i} := by
          ext a
          simp only [feasibleCoalition, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · intro h
            rw [h]
            exact ⟨hi, rfl⟩
        rw [hfilt]
      · intro a ha
        simpa [feasibleCoalition] using ha
    let x : N → ℝ := fun i => ∑ j : Fin ψ, marginalInc p j * xj j i
    have hΔ : ∀ j : Fin ψ, 0 ≤ marginalInc p j := (lemma_1 p f v hv hp hmono hf).1
    refine ⟨x, ?_, ?_⟩
    · calc ∑ i ∈ S, x i
          = ∑ j : Fin ψ, marginalInc p j * ∑ i ∈ S, xj j i := by
              dsimp only [x]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
        _ = ∑ j : Fin ψ, marginalInc p j * pmsCost (basicReq j) f v S := by
              apply Finset.sum_congr rfl
              intro j _
              rw [hsum_xj, (hy j).1, ucbCost_feasible_eq_basic f v m hv hvm]
        _ = pmsCost p f v S := (theorem_1 p f v hv hp hmono hf S).symm
    · intro T hTS
      calc ∑ i ∈ T, x i
          = ∑ j : Fin ψ, marginalInc p j * ∑ i ∈ T, xj j i := by
              dsimp only [x]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
        _ ≤ ∑ j : Fin ψ, marginalInc p j * pmsCost (basicReq j) f v T := by
              apply Finset.sum_le_sum
              intro j _
              apply mul_le_mul_of_nonneg_left _ (hΔ j)
              rw [hsum_xj, ← ucbCost_feasible_eq_basic f v m hv hvm]
              exact (hy j).2 T hTS
        _ = pmsCost p f v T := (theorem_1 p f v hv hp hmono hf T).symm

