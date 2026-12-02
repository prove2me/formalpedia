-- Prove2me | solution 1 for MaxIsoVertexCuts.Shredders.lemma_1_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:47:39.899353+00:00
-- url     : https://prove2.me/submissions/d4aec20c-58c6-4d17-bb6d-91c19c0e9f80

import Definitions.hex_38.hex_38.Def_MaxIsoVertexCuts_Shredders_CollectionTargets
import Theorems.hex_41.hex_db.Thm_MaxIsoVertexCuts_Shredders_lemma_3_5

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Shore

theorem mem_nbhd {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (v : Fin n) :
    v ∈ HypRecov.nbhd G L ↔ v ∉ L ∧ ∃ u ∈ L, G.Adj u v := by
  simp [HypRecov.nbhd]

theorem mem_cN {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (v : Fin n) :
    v ∈ closedNbhd G L ↔ v ∈ L ∨ ∃ u ∈ L, G.Adj u v := by
  unfold closedNbhd
  rw [Finset.mem_union, mem_nbhd]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hv : v ∈ L
      · exact Or.inl hv
      · exact Or.inr ⟨hv, h⟩

theorem weight_mono {n : ℕ} (w : Fin n → ℝ) (hw : Positive w) {S S' : VSet n} (h : S ⊆ S') :
    weight w S ≤ weight w S' :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => (hw v).le)

def Feas {n : ℕ} (G : SimpleGraph (Fin n)) (X Y L : VSet n) : Prop :=
  X ⊆ L ∧ Disjoint (closedNbhd G L) Y

def cutOf {n : ℕ} (G : SimpleGraph (Fin n)) (L : VSet n) : Cut n :=
  ⟨L, HypRecov.nbhd G L, Finset.univ \ closedNbhd G L⟩

theorem cutOf_isXY {n : ℕ} (G : SimpleGraph (Fin n)) {X Y L : VSet n} (hX : X.Nonempty)
    (hY : Y.Nonempty) (hXY : Disjoint X Y) (h : Feas G X Y L) : IsXYCut G X Y (cutOf G L) := by
  refine ⟨hX, hY, hXY, ⟨?_, ?_, ?_, ?_, ?_⟩, h.1, ?_⟩
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    exact ((mem_nbhd G L v).1 hv').1 hv
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv'
    exact hv' (Finset.mem_union_left _ hv)
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv'
    exact hv' (Finset.mem_union_right _ hv)
  · ext v
    simp only [cutOf, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ closedNbhd G L
    · rcases Finset.mem_union.1 hv with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · exact Or.inr hv
  · intro u hu v hv hadj
    simp only [cutOf, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
    apply hv
    rw [mem_cN]
    exact Or.inr ⟨u, hu, hadj⟩
  · intro y hy
    simp only [cutOf, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hc
    exact Finset.disjoint_left.1 h.2 hc hy

theorem nbhd_sub_sep {n : ℕ} {G : SimpleGraph (Fin n)} {c : Cut n} (hc : IsCut G c) :
    HypRecov.nbhd G c.L ⊆ c.S := by
  intro v hv
  rw [mem_nbhd] at hv
  obtain ⟨hvL, u, hu, hadj⟩ := hv
  have hall : v ∈ c.L ∪ c.S ∪ c.R := by rw [hc.2.2.2.1]; exact Finset.mem_univ _
  rcases Finset.mem_union.1 hall with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact absurd h hvL
    · exact h
  · exact absurd hadj (hc.2.2.2.2 u hu v h)

theorem feas_of_cut {n : ℕ} {G : SimpleGraph (Fin n)} {X Y : VSet n} {c : Cut n}
    (h : IsXYCut G X Y c) : Feas G X Y c.L := by
  obtain ⟨_, _, _, hc, hXL, hYR⟩ := h
  refine ⟨hXL, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hvY
  have hR := hYR hvY
  rcases Finset.mem_union.1 hv with h | h
  · exact Finset.disjoint_left.1 hc.2.1 h hR
  · exact Finset.disjoint_left.1 hc.2.2.1 (nbhd_sub_sep hc h) hR

theorem minShore_iff {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w)
    {X Y L : VSet n} (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : Disjoint X Y) :
    IsMinShore G w X Y L ↔ Feas G X Y L ∧
      ∀ L', Feas G X Y L' → weight w (HypRecov.nbhd G L) ≤ weight w (HypRecov.nbhd G L') := by
  constructor
  · rintro ⟨c, ⟨hc, hmin⟩, rfl⟩
    refine ⟨feas_of_cut hc, fun L' hL' => ?_⟩
    have h1 := hmin _ (cutOf_isXY G hX hY hXY hL')
    exact (weight_mono w hw (nbhd_sub_sep hc.2.2.2.1)).trans h1
  · rintro ⟨hF, hmin⟩
    refine ⟨cutOf G L, ⟨cutOf_isXY G hX hY hXY hF, fun d hd => ?_⟩, rfl⟩
    exact (hmin _ (feas_of_cut hd)).trans (weight_mono w hw (nbhd_sub_sep hd.2.2.2.1))

end MaxIsoVertexCuts.Shredders.Dev.Shore
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.L17

open Dev.Shore

variable {n r : ℕ}

def Q (G : SimpleGraph (Fin n)) (L : Fin r → VSet n) (i : Fin r) : VSet n :=
  L i \ (Finset.univ.erase i).biUnion (fun j => closedNbhd G (L j))

theorem mem_Q (G : SimpleGraph (Fin n)) (L : Fin r → VSet n) (i : Fin r) (v : Fin n) :
    v ∈ Q G L i ↔ v ∈ L i ∧ ∀ j, j ≠ i → v ∉ closedNbhd G (L j) := by
  simp [Q]

theorem Q_sub (G : SimpleGraph (Fin n)) (L : Fin r → VSet n) (i : Fin r) : Q G L i ⊆ L i :=
  Finset.sdiff_subset

theorem weight_sum_card (w : Fin n → ℝ) (F : Fin r → VSet n) :
    ∑ i, weight w (F i) = ∑ v, w v * ((Finset.univ.filter fun i => v ∈ F i).card : ℝ) := by
  simp only [weight_eq_sum']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, mul_comm]
where
  weight_eq_sum' (w : Fin n → ℝ) (X : VSet n) :
      weight w X = ∑ v : Fin n, if v ∈ X then w v else 0 := by
    simp [weight, Finset.sum_ite_mem]

theorem Q_minShore (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w) (T : VSet n)
    (A L : Fin r → VSet n) (hT : Independent G T) (hr : 2 ≤ r)
    (hA : ∀ i, (A i).Nonempty ∧ A i ⊆ T) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hL : ∀ i, IsMinShore G w (A i) (T \ A i) (L i)) (i : Fin r) :
    IsMinShore G w (A i) (T \ A i) (Q G L i) := by
  have hstrict : ∀ i, A i ⊂ T := by
    intro i
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
    obtain ⟨x, hx⟩ := (hA j).1
    refine ⟨(hA i).2, fun hTA => ?_⟩
    exact Finset.disjoint_left.1 (hdis hj.symm) (hTA ((hA j).2 hx)) hx
  have key : ∀ J : Finset (Fin r), i ∉ J →
      IsMinShore G w (A i) (T \ A i) (L i \ J.biUnion (fun j => closedNbhd G (L j))) := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; simpa using hL i
    | insert j J hjJ ih =>
      intro hi
      have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      have hiJ : i ∉ J := fun h => hi (Finset.mem_insert_of_mem h)
      have h35 := lemma_3_5 G w hw T (A i) (A j) _ (L j) hT (hA i).1 (hA j).1
        (hstrict i) (hstrict j) (hdis hij) (ih hiJ) (hL j)
      have heq : L i \ (insert j J).biUnion (fun j => closedNbhd G (L j)) =
          (L i \ J.biUnion (fun j => closedNbhd G (L j))) \ closedNbhd G (L j) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, fun ⟨a, ha, hv⟩ => h2 ⟨a, Or.inr ha, hv⟩⟩, fun hv => h2 ⟨j, Or.inl rfl, hv⟩⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun ⟨a, ha, hv⟩ => ?_⟩
          rcases ha with rfl | ha
          · exact h3 hv
          · exact h2 ⟨a, ha, hv⟩
      rw [heq]
      exact h35.1
  have := key ((Finset.univ.erase i)) (by simp)
  exact this


theorem N_Q_sub (G : SimpleGraph (Fin n)) (L : Fin r → VSet n) (i : Fin r) (v : Fin n)
    (hv : v ∈ HypRecov.nbhd G (Q G L i)) : v ∈ closedNbhd G (L i) := by
  rw [mem_nbhd] at hv
  obtain ⟨_, u, hu, hadj⟩ := hv
  rw [mem_cN]
  exact Or.inr ⟨u, Q_sub G L i hu, hadj⟩

theorem not_N_Q_of_mem (G : SimpleGraph (Fin n)) (L : Fin r → VSet n) (i j : Fin r) (hij : j ≠ i)
    (v : Fin n) (hv : v ∈ L i) : v ∉ HypRecov.nbhd G (Q G L j) := by
  intro h
  rw [mem_nbhd] at h
  obtain ⟨_, u, hu, hadj⟩ := h
  rw [mem_Q] at hu
  apply hu.2 i hij.symm
  rw [mem_cN]
  exact Or.inr ⟨v, hv, hadj.symm⟩

theorem q_le_s (G : SimpleGraph (Fin n)) (L : Fin r → VSet n) (v : Fin n) :
    (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (Q G L i)).card ≤
      (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (L i)).card ∧
    ((Finset.univ.filter fun i => v ∈ L i).card = 1 →
      (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (Q G L i)).card ≤ 1) ∧
    (2 ≤ (Finset.univ.filter fun i => v ∈ L i).card →
      (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (Q G L i)).card = 0) := by
  have hnb : ∀ i, v ∈ HypRecov.nbhd G (Q G L i) → v ∈ L i ∨ v ∈ HypRecov.nbhd G (L i) := by
    intro i hv
    have := N_Q_sub G L i v hv
    exact Finset.mem_union.1 this
  have h2 : 2 ≤ (Finset.univ.filter fun i => v ∈ L i).card →
      (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (Q G L i)).card = 0 := by
    intro h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
    rw [Finset.mem_filter] at ha hb
    by_cases hai : a = i
    · exact not_N_Q_of_mem G L b i (fun h => hab (hai.trans h)) v hb.2 hi
    · exact not_N_Q_of_mem G L a i (fun h => hai h.symm) v ha.2 hi
  have h1 : (Finset.univ.filter fun i => v ∈ L i).card = 1 →
      (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (Q G L i)).card ≤ 1 := by
    intro h
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.1 h
    have hmem : v ∈ L i0 := by
      have : i0 ∈ Finset.univ.filter fun i => v ∈ L i := by rw [hi0]; simp
      exact (Finset.mem_filter.1 this).2
    apply Finset.card_le_one.2
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    by_contra hne
    by_cases hai : a = i0
    · exact not_N_Q_of_mem G L i0 b (fun h => hne (hai.trans h.symm)) v hmem hb.2
    · exact not_N_Q_of_mem G L i0 a hai v hmem ha.2
  refine ⟨?_, h1, h2⟩
  by_cases hm : 2 ≤ (Finset.univ.filter fun i => v ∈ L i).card
  · rw [h2 hm]; exact Nat.zero_le _
  by_cases hm0 : (Finset.univ.filter fun i => v ∈ L i).card = 0
  · apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    rcases hnb i hi.2 with h | h
    · exfalso
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm0
      exact hm0 (Finset.mem_univ i) h
    · exact h
  · have hm1 : (Finset.univ.filter fun i => v ∈ L i).card = 1 := by omega
    have hq := h1 hm1
    by_cases hs : (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (L i)).card = 0
    · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.1 hm1
      have hmem : v ∈ L i0 := by
        have : i0 ∈ Finset.univ.filter fun i => v ∈ L i := by rw [hi0]; simp
        exact (Finset.mem_filter.1 this).2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hs
      have hvQ : v ∈ Q G L i0 := by
        rw [mem_Q]
        refine ⟨hmem, fun j hj hv => ?_⟩
        rcases (mem_cN G (L j) v).1 hv with h | ⟨u, hu, hadj⟩
        · have : j ∈ Finset.univ.filter fun i => v ∈ L i := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
          rw [hi0] at this
          exact hj (Finset.mem_singleton.1 this)
        · by_cases hvj : v ∈ L j
          · have : j ∈ Finset.univ.filter fun i => v ∈ L i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hvj⟩
            rw [hi0] at this
            exact hj (Finset.mem_singleton.1 this)
          · exact hs (Finset.mem_univ j) ((mem_nbhd G (L j) v).2 ⟨hvj, u, hu, hadj⟩)
      have : (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (Q G L i)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hj
        by_cases hji : j = i0
        · subst hji
          exact ((mem_nbhd G _ v).1 hj).1 hvQ
        · exact not_N_Q_of_mem G L i0 j hji v hmem hj
      rw [this]; exact Nat.zero_le _
    · omega


theorem strict_of (T : VSet n) (A : Fin r → VSet n) (hr : 2 ≤ r)
    (hA : ∀ i, (A i).Nonempty ∧ A i ⊆ T) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (i : Fin r) : A i ⊂ T := by
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  obtain ⟨x, hx⟩ := (hA j).1
  refine ⟨(hA i).2, fun hTA => ?_⟩
  exact Finset.disjoint_left.1 (hdis hj.symm) (hTA ((hA j).2 hx)) hx

theorem main17 (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hw : Positive w) (T : VSet n) (A L : Fin r → VSet n)
    (hT : Independent G T) (hr : 2 ≤ r)
    (hA : ∀ i, (A i).Nonempty ∧ A i ⊆ T) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hL : ∀ i, IsMinShore G w (A i) (T \ A i) (L i)) :
    (∀ v, (Finset.univ.filter fun i => v ∈ L i).card = 1 →
      (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (L i)).card ≤ 1) ∧
    (∀ v, 2 ≤ (Finset.univ.filter fun i => v ∈ L i).card →
      ∀ i, v ∉ HypRecov.nbhd G (L i)) := by
  have hQ := Q_minShore G w hw T A L hT hr hA hdis hL
  have hweq : ∀ i, weight w (HypRecov.nbhd G (Q G L i)) = weight w (HypRecov.nbhd G (L i)) := by
    intro i
    have hne : (T \ A i).Nonempty := Finset.sdiff_nonempty.2 (strict_of T A hr hA hdis i).2
    have hd : Disjoint (A i) (T \ A i) := Finset.disjoint_sdiff
    have h1 := (minShore_iff G w hw (hA i).1 hne hd).1 (hL i)
    have h2 := (minShore_iff G w hw (hA i).1 hne hd).1 (hQ i)
    exact le_antisymm (h2.2 _ h1.1) (h1.2 _ h2.1)
  have hsum : ∑ v, w v * ((Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (Q G L i)).card : ℝ) =
      ∑ v, w v * ((Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (L i)).card : ℝ) := by
    rw [← weight_sum_card, ← weight_sum_card]
    exact Finset.sum_congr rfl (fun i _ => hweq i)
  have hle : ∀ v ∈ (Finset.univ : Finset (Fin n)),
      w v * ((Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (Q G L i)).card : ℝ) ≤
      w v * ((Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (L i)).card : ℝ) := by
    intro v _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (q_le_s G L v).1) (hw v).le
  have hpt := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  have hqs : ∀ v, (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (Q G L i)).card =
      (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (L i)).card := by
    intro v
    have := hpt v (Finset.mem_univ _)
    have := mul_left_cancel₀ (hw v).ne' this
    exact_mod_cast this
  refine ⟨fun v hv => ?_, fun v hv i hvi => ?_⟩
  · rw [← hqs v]; exact (q_le_s G L v).2.1 hv
  · have h0 := (q_le_s G L v).2.2 hv
    rw [hqs v, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ i) hvi

end MaxIsoVertexCuts.Shredders.Dev.L17

namespace MaxIsoVertexCuts.Shredders

theorem chk_lemma_1_7 {n r : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hw : Positive w) (T : VSet n) (A L : Fin r → VSet n)
    (hT : Independent G T) (hr : 2 ≤ r)
    (hA : ∀ i, (A i).Nonempty ∧ A i ⊆ T) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hL : ∀ i, IsMinShore G w (A i) (T \ A i) (L i)) :
    (∀ v, (Finset.univ.filter fun i => v ∈ L i).card = 1 →
      (Finset.univ.filter fun i => v ∈ HypRecov.nbhd G (L i)).card ≤ 1) ∧
    (∀ v, 2 ≤ (Finset.univ.filter fun i => v ∈ L i).card →
      ∀ i, v ∉ HypRecov.nbhd G (L i)) :=
  Dev.L17.main17 G w hw T A L hT hr hA hdis hL

end MaxIsoVertexCuts.Shredders
end
end

theorem solution : type_of% @MaxIsoVertexCuts.Shredders.chk_lemma_1_7 := @MaxIsoVertexCuts.Shredders.chk_lemma_1_7
