-- Prove2me | solution 1 for StationarityTest.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:34:02.378687+00:00
-- url     : https://prove2.me/submissions/f8d25d26-8611-425f-a461-2e42d49dd60f

import Definitions.hex_d3.hex_95.Def_StationarityTest_Geometry

open StationarityTest

namespace L53

variable {n q k : ℕ}

lemma supp_card_le (γ : KLocal n q k) : (siteSupport γ.1).card ≤ k := γ.2.2

lemma supp_nonempty (γ : KLocal n q k) : (siteSupport γ.1).Nonempty := by
  obtain ⟨hne, _⟩ := γ.2
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hne
  funext i j
  by_contra hij
  have hi : i ∈ siteSupport γ.1 := by
    simp only [siteSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, hij⟩
  rw [h] at hi
  simp at hi

lemma overlap_iff (γ₁ γ₂ : KLocal n q k) :
    Overlap γ₁ γ₂ ↔ ∃ i, i ∈ siteSupport γ₁.1 ∧ i ∈ siteSupport γ₂.1 := by
  unfold Overlap
  rw [Finset.not_disjoint_iff]

lemma site_count (T : Finset (KLocal n q k)) (e : ℕ) (hT : DegreeLe T e) (i : Fin n) :
    (T.filter fun γ' => i ∈ siteSupport γ'.1).card ≤ e := by
  by_cases h : (T.filter fun γ' => i ∈ siteSupport γ'.1).Nonempty
  · obtain ⟨γ₁, hγ₁⟩ := h
    rw [Finset.mem_filter] at hγ₁
    calc _ ≤ (T.filter fun γ' => Overlap γ₁ γ').card := by
          apply Finset.card_le_card
          intro γ' hγ'
          rw [Finset.mem_filter] at hγ' ⊢
          exact ⟨hγ'.1, (overlap_iff _ _).mpr ⟨i, hγ₁.2, hγ'.2⟩⟩
      _ ≤ e := hT γ₁ hγ₁.1
  · rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h]; simp

lemma overlap_count (T : Finset (KLocal n q k)) (e : ℕ) (hT : DegreeLe T e)
    (γ : KLocal n q k) : (T.filter fun γ' => Overlap γ γ').card ≤ k * e := by
  calc (T.filter fun γ' => Overlap γ γ').card
      ≤ ((siteSupport γ.1).biUnion fun i => T.filter fun γ' => i ∈ siteSupport γ'.1).card := by
        apply Finset.card_le_card
        intro γ' hγ'
        rw [Finset.mem_filter] at hγ'
        obtain ⟨i, hi1, hi2⟩ := (overlap_iff _ _).mp hγ'.2
        rw [Finset.mem_biUnion]
        exact ⟨i, hi1, Finset.mem_filter.mpr ⟨hγ'.1, hi2⟩⟩
    _ ≤ ∑ i ∈ siteSupport γ.1, (T.filter fun γ' => i ∈ siteSupport γ'.1).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ siteSupport γ.1, e := Finset.sum_le_sum (fun i _ => site_count T e hT i)
    _ = (siteSupport γ.1).card * e := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k * e := Nat.mul_le_mul_right _ (supp_card_le γ)

lemma degree_union (Γ Λ : Finset (KLocal n q k)) (d Δ : ℕ) (hΓ : DegreeLe Γ d)
    (hΛ : DegreeLe Λ Δ) : DegreeLe (Γ ∪ Λ) (2 * k * (d + Δ)) := by
  intro γ _
  calc ((Γ ∪ Λ).filter fun γ' => Overlap γ γ').card
      ≤ (Γ.filter fun γ' => Overlap γ γ').card + (Λ.filter fun γ' => Overlap γ γ').card := by
        rw [Finset.filter_union]; exact Finset.card_union_le _ _
    _ ≤ k * d + k * Δ := add_le_add (overlap_count Γ d hΓ γ) (overlap_count Λ Δ hΛ γ)
    _ ≤ 2 * k * (d + Δ) := by nlinarith [Nat.zero_le (k * d), Nat.zero_le (k * Δ)]

lemma siteDist_le_clauseDist (Γ : Finset (KLocal n q k)) (i : Fin n) (γ₀ γ : KLocal n q k)
    (h0 : γ₀ ∈ Γ) (hi : i ∈ siteSupport γ₀.1) : siteDist Γ i γ ≤ clauseDist Γ γ₀ γ := by
  unfold siteDist
  exact iInf_le_of_le γ₀ (iInf_le_of_le h0 (iInf_le_of_le hi le_rfl))

lemma walk_claim (Γ Λ : Finset (KLocal n q k)) :
    ∀ {u v : KLocal n q k} (w : (interactionGraph (Γ ∪ Λ)).Walk u v),
      v ∈ Λ ∨ (∃ lam ∈ Λ, ∃ i ∈ siteSupport lam.1, siteDist Γ i v ≤ w.length) ∨
        (u ∉ Λ ∧ clauseDist Γ u v ≤ w.length)
  | _, _, .nil => by
      rename_i v
      by_cases hv : v ∈ Λ
      · exact Or.inl hv
      · refine Or.inr (Or.inr ⟨hv, ?_⟩)
        simp [clauseDist, SimpleGraph.edist_self]
  | u, v, .cons hadj w' => by
      rename_i u'
      have hadj' := hadj
      rw [interactionGraph, SimpleGraph.fromRel_adj] at hadj'
      obtain ⟨hne, hr⟩ := hadj'
      have hu : u ∈ Γ ∪ Λ := by rcases hr with h | h; exact h.1; exact h.2.1
      have hu' : u' ∈ Γ ∪ Λ := by rcases hr with h | h; exact h.2.1; exact h.1
      have hov : Overlap u u' := by
        rcases hr with h | h
        · exact h.2.2
        · obtain ⟨i, h1, h2⟩ := (overlap_iff _ _).mp h.2.2
          exact (overlap_iff _ _).mpr ⟨i, h2, h1⟩
      have hlen : ((w'.length : ℕ) : ℕ∞) ≤ ((SimpleGraph.Walk.cons hadj w').length : ℕ∞) := by
        simp
      rcases walk_claim Γ Λ w' with h | ⟨lam, hlam, i, hi, hd⟩ | ⟨hu'Λ, hd⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨lam, hlam, i, hi, hd.trans hlen⟩)
      · have hu'Γ : u' ∈ Γ := by
          rcases Finset.mem_union.mp hu' with h | h
          · exact h
          · exact absurd h hu'Λ
        by_cases huΛ : u ∈ Λ
        · obtain ⟨i, hi1, hi2⟩ := (overlap_iff _ _).mp hov
          refine Or.inr (Or.inl ⟨u, huΛ, i, hi1, ?_⟩)
          exact ((siteDist_le_clauseDist Γ i u' v hu'Γ hi2).trans hd).trans hlen
        · have huΓ : u ∈ Γ := by
            rcases Finset.mem_union.mp hu with h | h
            · exact h
            · exact absurd h huΛ
          refine Or.inr (Or.inr ⟨huΛ, ?_⟩)
          have hadjΓ : (interactionGraph Γ).Adj u u' := by
            rw [interactionGraph, SimpleGraph.fromRel_adj]
            exact ⟨hne, Or.inl ⟨huΓ, hu'Γ, hov⟩⟩
          have h1 : clauseDist Γ u u' ≤ 1 := by
            have := SimpleGraph.edist_le (SimpleGraph.Walk.cons hadjΓ SimpleGraph.Walk.nil)
            simpa [clauseDist] using this
          calc clauseDist Γ u v ≤ clauseDist Γ u u' + clauseDist Γ u' v :=
                SimpleGraph.edist_triangle
            _ ≤ 1 + (w'.length : ℕ∞) := add_le_add h1 hd
            _ = ((SimpleGraph.Walk.cons hadj w').length : ℕ∞) := by
                simp [SimpleGraph.Walk.length_cons, add_comm]


/-- extract a walk from a finite clause distance -/
lemma walk_of_le {T : Finset (KLocal n q k)} {u v : KLocal n q k} {r : ℕ}
    (h : clauseDist T u v ≤ r) :
    ∃ w : (interactionGraph T).Walk u v, w.length ≤ r := by
  have hne : clauseDist T u v ≠ ⊤ := fun ht => by
    rw [ht] at h; exact absurd h (by simp)
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  refine ⟨w, ?_⟩
  have : (w.length : ℕ∞) ≤ r := by rw [hw]; exact h
  exact_mod_cast this

lemma site_witness (T : Finset (KLocal n q k)) (i : Fin n) (γ : KLocal n q k) (r : ℕ)
    (h : siteDist T i γ ≤ r) :
    ∃ γ₀ ∈ T, i ∈ siteSupport γ₀.1 ∧ clauseDist T γ₀ γ ≤ r := by
  have hlt : siteDist T i γ < (r : ℕ∞) + 1 := by
    rw [ENat.lt_add_one_iff (ENat.natCast_ne_top r)]; exact h
  unfold siteDist at hlt
  obtain ⟨γ₀, h1⟩ := iInf_lt_iff.mp hlt
  obtain ⟨h0, h2⟩ := iInf_lt_iff.mp h1
  obtain ⟨hi, h3⟩ := iInf_lt_iff.mp h2
  exact ⟨γ₀, h0, hi, (ENat.lt_add_one_iff (ENat.natCast_ne_top r)).mp h3⟩

/-- The big union of Γ-balls around the sites of Λ. -/
noncomputable def lamBalls (Γ Λ : Finset (KLocal n q k)) (r : ℕ) : Finset (KLocal n q k) :=
  Λ.biUnion fun lam => (siteSupport lam.1).biUnion fun i => clauseBall Γ (Sum.inl i) r

lemma mem_lamBalls (Γ Λ : Finset (KLocal n q k)) (r : ℕ) (γ : KLocal n q k) (hγ : γ ∈ Γ)
    (lam : KLocal n q k) (hlam : lam ∈ Λ) (i : Fin n) (hi : i ∈ siteSupport lam.1)
    (hd : siteDist Γ i γ ≤ r) : γ ∈ lamBalls Γ Λ r := by
  unfold lamBalls
  rw [Finset.mem_biUnion]
  refine ⟨lam, hlam, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨i, hi, ?_⟩
  unfold clauseBall
  rw [Finset.mem_filter]
  exact ⟨hγ, hd⟩

lemma ball_site_subset (Γ Λ : Finset (KLocal n q k)) (i : Fin n) (r : ℕ) :
    clauseBall (Γ ∪ Λ) (Sum.inl i) r ⊆ Λ ∪ (clauseBall Γ (Sum.inl i) r ∪ lamBalls Γ Λ r) := by
  intro γ hγ
  unfold clauseBall at hγ
  rw [Finset.mem_filter] at hγ
  obtain ⟨hγU, hγd⟩ := hγ
  by_cases hγΛ : γ ∈ Λ
  · exact Finset.mem_union_left _ hγΛ
  have hγΓ : γ ∈ Γ := by
    rcases Finset.mem_union.mp hγU with h | h
    · exact h
    · exact absurd h hγΛ
  obtain ⟨γ₀, h0, hi, hd⟩ := site_witness (Γ ∪ Λ) i γ r hγd
  obtain ⟨w, hw⟩ := walk_of_le hd
  have hwr : ((w.length : ℕ) : ℕ∞) ≤ r := by exact_mod_cast hw
  rcases walk_claim Γ Λ w with h | ⟨lam, hlam, i', hi', hd'⟩ | ⟨h0Λ, hd'⟩
  · exact absurd h hγΛ
  · exact Finset.mem_union_right _ (Finset.mem_union_right _
      (mem_lamBalls Γ Λ r γ hγΓ lam hlam i' hi' (hd'.trans hwr)))
  · have h0Γ : γ₀ ∈ Γ := by
      rcases Finset.mem_union.mp h0 with h | h
      · exact h
      · exact absurd h h0Λ
    refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    unfold clauseBall
    rw [Finset.mem_filter]
    exact ⟨hγΓ, ((siteDist_le_clauseDist Γ i γ₀ γ h0Γ hi).trans hd').trans hwr⟩

lemma ball_clause_subset (Γ Λ : Finset (KLocal n q k)) (γ₀ : KLocal n q k) (h0 : γ₀ ∈ Γ ∪ Λ)
    (r : ℕ) :
    clauseBall (Γ ∪ Λ) (Sum.inr γ₀) r ⊆
      Λ ∪ ((if γ₀ ∈ Γ then clauseBall Γ (Sum.inr γ₀) r else ∅) ∪ lamBalls Γ Λ r) := by
  intro γ hγ
  unfold clauseBall at hγ
  rw [Finset.mem_filter] at hγ
  obtain ⟨hγU, hγd⟩ := hγ
  by_cases hγΛ : γ ∈ Λ
  · exact Finset.mem_union_left _ hγΛ
  have hγΓ : γ ∈ Γ := by
    rcases Finset.mem_union.mp hγU with h | h
    · exact h
    · exact absurd h hγΛ
  obtain ⟨w, hw⟩ := walk_of_le (show clauseDist (Γ ∪ Λ) γ₀ γ ≤ r from hγd)
  have hwr : ((w.length : ℕ) : ℕ∞) ≤ r := by exact_mod_cast hw
  rcases walk_claim Γ Λ w with h | ⟨lam, hlam, i', hi', hd'⟩ | ⟨h0Λ, hd'⟩
  · exact absurd h hγΛ
  · exact Finset.mem_union_right _ (Finset.mem_union_right _
      (mem_lamBalls Γ Λ r γ hγΓ lam hlam i' hi' (hd'.trans hwr)))
  · have h0Γ : γ₀ ∈ Γ := by
      rcases Finset.mem_union.mp h0 with h | h
      · exact h
      · exact absurd h h0Λ
    refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    rw [if_pos h0Γ]
    unfold clauseBall
    rw [Finset.mem_filter]
    exact ⟨hγΓ, hd'.trans hwr⟩

lemma card_lamBalls (Γ Λ : Finset (KLocal n q k)) (r : ℕ) (B : ℝ)
    (hB : ∀ i : Fin n, ((clauseBall Γ (Sum.inl i) r).card : ℝ) ≤ B) (hB0 : 0 ≤ B) :
    ((lamBalls Γ Λ r).card : ℝ) ≤ (k : ℝ) * Λ.card * B := by
  unfold lamBalls
  have h1 : ((Λ.biUnion fun lam => (siteSupport lam.1).biUnion fun i =>
      clauseBall Γ (Sum.inl i) r).card : ℝ) ≤
      ∑ lam ∈ Λ, (((siteSupport lam.1).biUnion fun i => clauseBall Γ (Sum.inl i) r).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have h2 : ∀ lam ∈ Λ, (((siteSupport lam.1).biUnion fun i =>
      clauseBall Γ (Sum.inl i) r).card : ℝ) ≤ k * B := by
    intro lam _
    calc (((siteSupport lam.1).biUnion fun i => clauseBall Γ (Sum.inl i) r).card : ℝ)
        ≤ ∑ i ∈ siteSupport lam.1, ((clauseBall Γ (Sum.inl i) r).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ siteSupport lam.1, B := Finset.sum_le_sum (fun i _ => hB i)
      _ = (siteSupport lam.1).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          exact_mod_cast supp_card_le lam
  calc _ ≤ ∑ lam ∈ Λ, (((siteSupport lam.1).biUnion fun i =>
        clauseBall Γ (Sum.inl i) r).card : ℝ) := h1
    _ ≤ ∑ _lam ∈ Λ, (k : ℝ) * B := Finset.sum_le_sum h2
    _ = (k : ℝ) * Λ.card * B := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma card_le_k_card (Λ : Finset (KLocal n q k)) : (Λ.card : ℝ) ≤ k * Λ.card := by
  rcases Λ.eq_empty_or_nonempty with h | ⟨lam, _⟩
  · simp [h]
  · have h1 : 1 ≤ (siteSupport lam.1).card := Finset.card_pos.mpr (supp_nonempty lam)
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast h1.trans (supp_card_le lam)
    nlinarith [Nat.cast_nonneg (α := ℝ) Λ.card]

end L53

open L53 in
theorem solution {n q k d D Δ : ℕ} {cgr : ℝ} (hd : 1 ≤ d) (hD : 1 ≤ D) (hcgr : 1 ≤ cgr)
    (Γ Λ : Finset (KLocal n q k)) (hΓ : IsDDcgr d D cgr Γ) (hΛ : DegreeLe Λ Δ) :
    IsDDcgr (2 * k * (d + Δ)) D (cgr * (1 + 2 * k * (Λ.card : ℝ))) (Γ ∪ Λ) := by
  obtain ⟨hdeg, hsite, hclause⟩ := hΓ
  refine ⟨degree_union Γ Λ d Δ hdeg hΛ, ?_, ?_⟩
  · intro i r hr
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hr)
    set B := cgr * (r : ℝ) ^ D with hBdef
    have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith
    have hlb := card_lamBalls Γ Λ r B (fun i' => hsite i' r hr) (by linarith)
    have hsub := Finset.card_le_card (ball_site_subset Γ Λ i r)
    have hu1 := Finset.card_union_le Λ (clauseBall Γ (Sum.inl i) r ∪ lamBalls Γ Λ r)
    have hu2 := Finset.card_union_le (clauseBall Γ (Sum.inl i) r) (lamBalls Γ Λ r)
    have hb := hsite i r hr
    have hk := card_le_k_card Λ
    have hcast : ((clauseBall (Γ ∪ Λ) (Sum.inl i) r).card : ℝ) ≤
        (Λ.card : ℝ) + (clauseBall Γ (Sum.inl i) r).card + (lamBalls Γ Λ r).card := by
      have : (clauseBall (Γ ∪ Λ) (Sum.inl i) r).card ≤
          Λ.card + ((clauseBall Γ (Sum.inl i) r).card + (lamBalls Γ Λ r).card) := by omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this; linarith
    have hkΛ : (Λ.card : ℝ) ≤ (k : ℝ) * Λ.card * B := by
      have h0 : (0 : ℝ) ≤ (k : ℝ) * Λ.card := by positivity
      nlinarith
    calc ((clauseBall (Γ ∪ Λ) (Sum.inl i) r).card : ℝ)
        ≤ (Λ.card : ℝ) + (clauseBall Γ (Sum.inl i) r).card + (lamBalls Γ Λ r).card := hcast
      _ ≤ (k : ℝ) * Λ.card * B + B + (k : ℝ) * Λ.card * B := by linarith
      _ = cgr * (1 + 2 * k * (Λ.card : ℝ)) * (r : ℝ) ^ D := by rw [hBdef]; ring
  · intro γ₀ h0 r hr
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hr)
    set B := cgr * (r : ℝ) ^ D with hBdef
    have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith
    have hlb := card_lamBalls Γ Λ r B (fun i' => hsite i' r hr) (by linarith)
    have hsub := Finset.card_le_card (ball_clause_subset Γ Λ γ₀ h0 r)
    have hmid : (((if γ₀ ∈ Γ then clauseBall Γ (Sum.inr γ₀) r else ∅) : Finset _).card : ℝ) ≤ B := by
      split_ifs with hg
      · exact hclause γ₀ hg r hr
      · simp; linarith
    have hu1 := Finset.card_union_le Λ
      ((if γ₀ ∈ Γ then clauseBall Γ (Sum.inr γ₀) r else ∅) ∪ lamBalls Γ Λ r)
    have hu2 := Finset.card_union_le (if γ₀ ∈ Γ then clauseBall Γ (Sum.inr γ₀) r else ∅)
      (lamBalls Γ Λ r)
    have hk := card_le_k_card Λ
    have hcast : ((clauseBall (Γ ∪ Λ) (Sum.inr γ₀) r).card : ℝ) ≤
        (Λ.card : ℝ) + ((if γ₀ ∈ Γ then clauseBall Γ (Sum.inr γ₀) r else ∅) : Finset _).card +
          (lamBalls Γ Λ r).card := by
      have : (clauseBall (Γ ∪ Λ) (Sum.inr γ₀) r).card ≤
          Λ.card + (((if γ₀ ∈ Γ then clauseBall Γ (Sum.inr γ₀) r else ∅) : Finset _).card +
            (lamBalls Γ Λ r).card) := by omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this; linarith
    have hkΛ : (Λ.card : ℝ) ≤ (k : ℝ) * Λ.card * B := by
      have h0 : (0 : ℝ) ≤ (k : ℝ) * Λ.card := by positivity
      nlinarith
    calc ((clauseBall (Γ ∪ Λ) (Sum.inr γ₀) r).card : ℝ)
        ≤ (Λ.card : ℝ) + ((if γ₀ ∈ Γ then clauseBall Γ (Sum.inr γ₀) r else ∅) : Finset _).card +
          (lamBalls Γ Λ r).card := hcast
      _ ≤ (k : ℝ) * Λ.card * B + B + (k : ℝ) * Λ.card * B := by linarith
      _ = cgr * (1 + 2 * k * (Λ.card : ℝ)) * (r : ℝ) ^ D := by rw [hBdef]; ring
