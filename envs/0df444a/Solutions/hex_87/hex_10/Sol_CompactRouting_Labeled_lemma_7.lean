-- Prove2me | solution 1 for CompactRouting.Labeled.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:41:35.896367+00:00
-- url     : https://prove2.me/submissions/8b56d3ff-f2c8-4bcc-b947-d2a842be0cf1

import Mathlib
import Definitions.hex_fd.hex_f3.Def_CompactRouting_Labeled_Scheme
import Definitions.hex_ab.hex_1a.Def_CompactRouting_Labeled_Tables

open TZLevelsADO

namespace M345

lemma isWalk_append (G : Graph) : ∀ (P : List (Fin G.m × Bool)) (u x v : Fin G.n) (R : List (Fin G.m × Bool)),
    IsWalk G u x P → IsWalk G x v R → IsWalk G u v (P ++ R)
  | [], u, x, v, R, h1, h2 => by simp only [IsWalk] at h1; subst h1; simpa using h2
  | s :: P, u, x, v, R, h1, h2 => by
      simp only [IsWalk, List.cons_append] at h1 ⊢
      exact ⟨h1.1, isWalk_append G P _ x v R h1.2 h2⟩

lemma isWalk_of_append (G : Graph) : ∀ (P : List (Fin G.m × Bool)) (u v : Fin G.n) (R : List (Fin G.m × Bool)),
    IsWalk G u v (P ++ R) → ∃ y, IsWalk G y v R
  | [], u, v, R, h => ⟨u, by simpa using h⟩
  | s :: P, u, v, R, h => by
      simp only [IsWalk, List.cons_append] at h
      exact isWalk_of_append G P _ v R h.2

def flip (G : Graph) (s : Fin G.m × Bool) : Fin G.m × Bool := (s.1, !s.2)

lemma isWalk_reverse (G : Graph) : ∀ (W : List (Fin G.m × Bool)) (u v : Fin G.n),
    IsWalk G u v W → IsWalk G v u ((W.map (flip G)).reverse)
  | [], u, v, h => by simp only [IsWalk] at h ⊢; simp [IsWalk, h]
  | s :: W, u, v, h => by
      simp only [IsWalk] at h
      simp only [List.map_cons, List.reverse_cons]
      refine isWalk_append G _ v (G.head s) u _ (isWalk_reverse G W _ v h.2) ?_
      obtain ⟨a, b⟩ := s
      cases b <;> simp_all [IsWalk, Graph.tail, Graph.head, flip]

lemma walkLen_reverse (G : Graph) (W : List (Fin G.m × Bool)) :
    walkLen G ((W.map (flip G)).reverse) = walkLen G W := by
  unfold walkLen
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  rfl

lemma walkLen_nonneg (G : Graph) (hW : ∀ e, 0 ≤ G.wt e) (W : List (Fin G.m × Bool)) :
    0 ≤ walkLen G W := by
  unfold walkLen
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨s, -, rfl⟩ := hx
  exact hW _

lemma dist_symm (G : Graph) (hW : ∀ e, 0 ≤ G.wt e) (u v : Fin G.n) : TZLevelsADO.dist G u v = TZLevelsADO.dist G v u := by
  have key : ∀ a b : Fin G.n, {c : ℝ | ∃ W, IsWalk G a b W ∧ walkLen G W = c} ⊆
      {c : ℝ | ∃ W, IsWalk G b a W ∧ walkLen G W = c} := by
    rintro a b c ⟨W, hW1, rfl⟩
    exact ⟨_, isWalk_reverse G W a b hW1, walkLen_reverse G W⟩
  unfold TZLevelsADO.dist
  rw [Set.Subset.antisymm (key u v) (key v u)]

/-- shortening -/
lemma short_walk (G : Graph) : ∀ (W : List (Fin G.m × Bool)) (u v : Fin G.n),
    IsWalk G u v W → ∃ W', IsWalk G u v W' ∧ (v :: W'.map G.tail).Nodup
  | [], u, v, h => ⟨[], h, by simp⟩
  | s :: W, u, v, h => by
      simp only [IsWalk] at h
      obtain ⟨W', hW', hnd⟩ := short_walk G W _ v h.2
      by_cases huv : u = v
      · exact ⟨[], by simp [IsWalk, huv], by simp⟩
      by_cases hu : u ∈ W'.map G.tail
      · simp only [List.mem_map] at hu
        obtain ⟨t, ht, htu⟩ := hu
        obtain ⟨P, Q, rfl⟩ := List.append_of_mem ht
        obtain ⟨y, hy⟩ := isWalk_of_append G P _ v _ hW'
        have hy' : IsWalk G u v (t :: Q) := by
          simp only [IsWalk] at hy ⊢
          exact ⟨htu, hy.2⟩
        refine ⟨t :: Q, hy', ?_⟩
        rw [List.nodup_cons] at hnd ⊢
        simp only [List.map_append, List.mem_append, not_or] at hnd
        refine ⟨hnd.1.2, ?_⟩
        exact (List.nodup_append.mp hnd.2).2.1
      · refine ⟨s :: W', ⟨h.1, hW'⟩, ?_⟩
        simp only [List.map_cons]
        rw [List.nodup_cons] at hnd ⊢
        rw [List.nodup_cons]
        simp only [List.mem_cons, not_or]
        refine ⟨⟨fun e => huv (h.1 ▸ e.symm), hnd.1⟩, h.1 ▸ hu, hnd.2⟩

lemma dist_le (G : Graph) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ e, 1 ≤ G.wt e ∧ G.wt e ≤ B) (hC : G.Connected) (u v : Fin G.n) :
    TZLevelsADO.dist G u v ≤ (G.n - 1 : ℕ) * B := by
  obtain ⟨W, hW⟩ := hC.2 u v
  obtain ⟨W', hW', hnd⟩ := short_walk G W u v hW
  have hlen : W'.length ≤ G.n - 1 := by
    have := hnd.length_le_card
    simp at this
    omega
  have h1 : TZLevelsADO.dist G u v ≤ walkLen G W' := by
    unfold TZLevelsADO.dist
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro c ⟨W, -, rfl⟩
      exact walkLen_nonneg G (fun e => by linarith [(hB e).1]) W
    · exact ⟨W', hW', rfl⟩
  have h2 : walkLen G W' ≤ W'.length * B := by
    unfold walkLen
    have := List.sum_le_card_nsmul (W'.map fun s => G.wt s.1) B (by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨s, -, rfl⟩ := hx; exact (hB _).2)
    simpa using this
  calc TZLevelsADO.dist G u v ≤ W'.length * B := h1.trans h2
    _ ≤ (G.n - 1 : ℕ) * B := by gcongr


open CompactRouting.Labeled

lemma encNat_len (z : ℕ) : (encNat z).length = 2 * (Nat.digits 2 z).length + 1 := by
  simp [encNat]; ring

lemma encNat_le (z K : ℕ) (hz : z < 2 ^ K) : (encNat z).length ≤ 2 * K + 1 := by
  rw [encNat_len]
  have := (Nat.digits_length_le_iff (k := K) (by norm_num : 1 < 2) z).mpr hz
  omega

lemma encBits_le (b : List Bool) (K : ℕ) (hb : b.length ≤ K) : (encBits b).length ≤ 3 * K + 1 := by
  have h := encNat_le b.length K (lt_of_le_of_lt hb (Nat.lt_two_pow_self))
  simp only [encBits, List.length_append]
  omega

lemma encList_le {α : Type} (f : α → List Bool) (l : List α) (K b : ℕ) (hl : l.length < 2 ^ K)
    (hf : ∀ e ∈ l, (f e).length ≤ b) : (encList f l).length ≤ 2 * K + 1 + l.length * b := by
  simp only [encList, List.length_append, List.length_flatten, List.map_map]
  have h1 := encNat_le l.length K hl
  have h2 : ((l.map (List.length ∘ f))).sum ≤ l.length * b := by
    have := List.sum_le_card_nsmul (l.map (List.length ∘ f)) b (by
      intro x hx; simp only [List.mem_map, Function.comp] at hx; obtain ⟨e, he, rfl⟩ := hx; exact hf e he)
    simpa using this
  omega

lemma untopD_le {n : ℕ} (X : Finset (Fin n)) (g : Fin n → ℝ) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ w, g w ≤ B) :
    WithTop.untopD 0 (X.inf fun w => ((g w : ℝ) : WithTop ℝ)) ≤ B := by
  rcases X.eq_empty_or_nonempty with h | h
  · subst h; simpa using hB
  · obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_inf X h (fun w => ((g w : ℝ) : WithTop ℝ))
    rw [he]; simpa using hg w

lemma mem_bunch_of_mem_cluster {G : Graph} {k : ℕ} (A : Hierarchy G k) (hW : ∀ e, 0 ≤ G.wt e)
    (u x : Fin G.n) (hx : x ∈ cluster A u) : u ∈ bunch A x := by
  classical
  unfold cluster clusterAt clusterOf at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hspec : u ∈ A.A (topLevel A u) := by
    unfold topLevel
    exact Nat.findGreatest_spec (P := fun i => u ∈ A.A i) (Nat.zero_le k) (by simp [A.zero])
  have hle : topLevel A u ≤ k := Nat.findGreatest_le k
  have hlt : topLevel A u < k := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · rw [h, A.last] at hspec; simp at hspec
  unfold bunch
  rw [Finset.mem_biUnion]
  refine ⟨topLevel A u, Finset.mem_range.mpr hlt, ?_⟩
  unfold bunchAt
  simp only [Finset.mem_filter]
  refine ⟨hspec, ?_⟩
  rw [dist_symm G hW x u]
  exact hx


lemma main :
    ∀ a C₁ c₁ c₀ : ℕ, ∃ C c : ℕ, ∀ (G : Graph) (k : ℕ), IsSimple G → G.Connected →
      IntWeights G a → 2 ≤ k → k ≤ Nat.log 2 G.n + 1 →
      ∀ A : Hierarchy G k,
        (∀ i < k, ∀ u : Fin G.n,
          ((bunchAt A i u).card : ℝ) ≤ C₁ * (G.n : ℝ) ^ (1 / (k : ℝ)) * ((Nat.log 2 G.n : ℝ) + 1) ^ c₁) →
      ∀ p : ℕ → Fin G.n → Fin G.n, IsPivots A p →
      ∀ tl : Fin G.n → Fin G.n → List Bool,
        (∀ w x : Fin G.n, ((tl w x).length : ℝ) ≤ c₀ * ((Nat.log 2 G.n : ℝ) + 1) ^ 2) →
        (∑ u : Fin G.n, ((tableOf A p tl u).size : ℝ)) ≤
            C * (G.n : ℝ) ^ (1 + 1 / (k : ℝ)) * ((Nat.log 2 G.n : ℝ) + 1) ^ c ∧
          ∀ u : Fin G.n, ((labelOf A p tl u).size : ℝ) ≤ C * k * ((Nat.log 2 G.n : ℝ) + 1) ^ c := by
  intro a C₁ c₁ c₀
  refine ⟨(a + 2 + c₀) * (24 + 14 * C₁), 3 + c₁, ?_⟩
  intro G k hS hC hW hk hkL A hB p hp tl htl
  classical
  have htl' : ∀ w x, (tl w x).length ≤ c₀ * (Nat.log 2 G.n + 1) ^ 2 := by
    intro w x
    have h := htl w x
    have : ((tl w x).length : ℝ) ≤ ((c₀ * (Nat.log 2 G.n + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast; simpa using h
    exact_mod_cast this
  set L := Nat.log 2 G.n + 1 with hL_def
  set K := (a + 2 + c₀) * L ^ 2 with hK_def
  have hn : 0 < G.n := hC.1
  have hL1 : 1 ≤ L := by omega
  have hnL : G.n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) G.n
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hLK : L ≤ K := by
    calc L ≤ L ^ 2 := hLL
      _ ≤ (a + 2 + c₀) * L ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hK1 : 1 ≤ K := le_trans hL1 hLK
  have hnK : G.n < 2 ^ K := lt_of_lt_of_le hnL (Nat.pow_le_pow_right (by norm_num) hLK)
  have hkK : k < 2 ^ K := lt_of_le_of_lt (hkL.trans hLK) Nat.lt_two_pow_self
  -- weights
  have hwt : ∀ e, 1 ≤ G.wt e ∧ G.wt e ≤ (G.n : ℝ) ^ a := by
    intro e
    obtain ⟨z, hz1, hz2, he⟩ := hW e
    rw [he]
    exact ⟨by exact_mod_cast hz1, by exact_mod_cast hz2⟩
  have hW0 : ∀ e, 0 ≤ G.wt e := fun e => by linarith [(hwt e).1]
  have hdist : ∀ u v : Fin G.n, TZLevelsADO.dist G u v ≤ ((G.n - 1 : ℕ) : ℝ) * (G.n : ℝ) ^ a :=
    fun u v => dist_le G _ (by positivity) hwt hC u v
  have hB0 : (0 : ℝ) ≤ ((G.n - 1 : ℕ) : ℝ) * (G.n : ℝ) ^ a := by positivity
  have hBlt : ((G.n - 1 : ℕ) : ℝ) * (G.n : ℝ) ^ a < ((G.n ^ (a + 1) : ℕ) : ℝ) := by
    have h1 : ((G.n - 1 : ℕ) : ℝ) = (G.n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h1]; push_cast
    have : (0 : ℝ) < (G.n : ℝ) ^ a := by positivity
    rw [pow_succ]; nlinarith
  have hpowK : G.n ^ (a + 1) ≤ 2 ^ K := by
    calc G.n ^ (a + 1) ≤ (2 ^ L) ^ (a + 1) := Nat.pow_le_pow_left hnL.le _
      _ = 2 ^ (L * (a + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by
          rw [hK_def]; nlinarith)
  have hheight : ∀ i (v : Fin G.n), ⌊height A i v⌋₊ < 2 ^ K := by
    intro i v
    have h1 : height A i v ≤ ((G.n - 1 : ℕ) : ℝ) * (G.n : ℝ) ^ a := by
      unfold height distToSet
      exact untopD_le _ _ _ hB0 (fun w => hdist v w)
    have h2 : ⌊height A i v⌋₊ < G.n ^ (a + 1) :=
      (Nat.floor_lt' (by positivity)).mpr (lt_of_le_of_lt h1 hBlt)
    omega
  have htlK : ∀ w x, (tl w x).length ≤ K := by
    intro w x
    have h3 : (tl w x).length ≤ c₀ * L ^ 2 := htl' w x
    calc (tl w x).length ≤ c₀ * L ^ 2 := h3
      _ ≤ K := Nat.mul_le_mul_right _ (by omega)
  have hvid : ∀ x : Fin G.n, vid x < 2 ^ K := fun x => by
    unfold vid; have := x.isLt; omega
  -- label bound
  have hlab : ∀ u, (labelOf A p tl u).size ≤ 20 * k * K := by
    intro u
    unfold Label.size Label.enc
    rw [List.length_append]
    have h1 := encNat_le _ K (hvid u)
    have h2 := encList_le LabelEntry.enc (labelOf A p tl u).entries K (17 * K) (by
        simp [labelOf]; exact hkK) (by
        intro e he
        simp only [labelOf, List.mem_map, List.mem_range] at he
        obtain ⟨i, hi, rfl⟩ := he
        simp only [LabelEntry.enc, List.length_append]
        have e1 := encNat_le i K (lt_trans hi hkK)
        have e2 := encNat_le _ K (hheight i u)
        have e3 := encNat_le _ K (hvid (p i u))
        have e4 := encBits_le _ K (htlK (p i u) u)
        have e5 := encBits_le _ K (htlK (p i u) (p i u))
        omega)
    have hlen : (labelOf A p tl u).entries.length = k := by simp [labelOf]
    rw [hlen] at h2
    simp only [labelOf] at h1 h2 ⊢
    nlinarith
  -- table bound
  have htab : ∀ u, (tableOf A p tl u).size ≤ 23 * k * K + 7 * K * ((bunch A u).card + (cluster A u).card) := by
    intro u
    unfold Table.size Table.enc
    simp only [List.length_append]
    have hpair : ∀ (w y x : Fin G.n), (encPair (vid w, tl y x)).length ≤ 7 * K := by
      intro w y x
      simp only [encPair, List.length_append]
      have := encNat_le _ K (hvid w)
      have := encBits_le _ K (htlK y x)
      omega
    have h1 := hlab u
    have h2 := encList_le encPair (tableOf A p tl u).bunchPart K (7 * K) (by
        simp only [tableOf, List.length_map, Finset.length_toList]
        exact lt_of_le_of_lt (le_trans (Finset.card_le_univ _) (by simp)) hnK) (by
        intro e he
        simp only [tableOf, List.mem_map] at he
        obtain ⟨w, -, rfl⟩ := he
        exact hpair w w u)
    have h3 := encList_le encPair (tableOf A p tl u).clusterPart K (7 * K) (by
        simp only [tableOf, List.length_map, Finset.length_toList]
        exact lt_of_le_of_lt (le_trans (Finset.card_le_univ _) (by simp)) hnK) (by
        intro e he
        simp only [tableOf, List.mem_map] at he
        obtain ⟨w, -, rfl⟩ := he
        exact hpair w u w)
    simp only [tableOf, List.length_map, Finset.length_toList] at h1 h2 h3 ⊢
    unfold Label.size at h1
    nlinarith
  -- cluster sum
  have hcl : ∑ u : Fin G.n, (cluster A u).card ≤ ∑ u : Fin G.n, (bunch A u).card := by
    have e1 : ∀ u : Fin G.n, (cluster A u).card = ∑ x : Fin G.n, if x ∈ cluster A u then 1 else 0 := by
      intro u; rw [Finset.sum_boole]; simp
    have e2 : ∀ x : Fin G.n, (bunch A x).card = ∑ u : Fin G.n, if u ∈ bunch A x then 1 else 0 := by
      intro x; rw [Finset.sum_boole]; simp
    simp_rw [e1, e2]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro x _
    by_cases h : x ∈ cluster A u
    · simp [h, mem_bunch_of_mem_cluster A hW0 u x h]
    · simp [h]
  -- real facts
  have hLr : ((Nat.log 2 G.n : ℝ) + 1) = (L : ℝ) := by rw [hL_def]; push_cast; ring
  rw [hLr]
  rw [hLr] at hB
  have hKr : (K : ℝ) = (a + 2 + c₀ : ℝ) * (L : ℝ) ^ 2 := by rw [hK_def]; push_cast; ring
  have hnr : (1 : ℝ) ≤ G.n := by exact_mod_cast hn
  set P := (G.n : ℝ) ^ (1 / (k : ℝ)) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hnr (by positivity)
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  set Q := (L : ℝ) ^ c₁ with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hL1r
  have hkLr : (k : ℝ) ≤ L := by exact_mod_cast hkL
  have hrp : (G.n : ℝ) ^ (1 + 1 / (k : ℝ)) = G.n * P := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  have hpw : (L : ℝ) ^ (3 + c₁) = L ^ 3 * Q := by rw [pow_add]
  rw [hrp, hpw]
  have hbunch : ∀ u, ((bunch A u).card : ℝ) ≤ k * (C₁ * P * Q) := by
    intro u
    have h1 : (bunch A u).card ≤ ∑ i ∈ Finset.range k, (bunchAt A i u).card := Finset.card_biUnion_le
    have h2 : (∑ i ∈ Finset.range k, ((bunchAt A i u).card : ℝ)) ≤ ∑ i ∈ Finset.range k, (C₁ * P * Q) :=
      Finset.sum_le_sum fun i hi => hB i (Finset.mem_range.mp hi) u
    have h3 : ((bunch A u).card : ℝ) ≤ ∑ i ∈ Finset.range k, ((bunchAt A i u).card : ℝ) := by
      exact_mod_cast h1
    simpa using h3.trans h2
  have hD : (0 : ℝ) ≤ (a + 2 + c₀ : ℝ) := by positivity
  have hPQ : 1 ≤ P * Q := one_le_mul_of_one_le_of_one_le hP1 hQ1
  constructor
  · have hsum1 : (∑ u : Fin G.n, ((tableOf A p tl u).size : ℝ)) ≤
        ∑ u : Fin G.n, ((23 * k * K : ℕ) + 7 * (K : ℝ) * ((bunch A u).card + (cluster A u).card)) := by
      apply Finset.sum_le_sum; intro u _
      have := htab u
      have : ((tableOf A p tl u).size : ℝ) ≤ ((23 * k * K + 7 * K * ((bunch A u).card + (cluster A u).card) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this ⊢; linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
    have hclr : (∑ u : Fin G.n, ((cluster A u).card : ℝ)) ≤ ∑ u : Fin G.n, ((bunch A u).card : ℝ) := by
      exact_mod_cast hcl
    have hbr : (∑ u : Fin G.n, ((bunch A u).card : ℝ)) ≤ G.n * (k * (C₁ * P * Q)) := by
      have := Finset.sum_le_sum (s := Finset.univ) fun u (_ : u ∈ Finset.univ) => hbunch u
      simpa using this
    have hK0 : (0 : ℝ) ≤ K := by positivity
    have step : (∑ u : Fin G.n, ((tableOf A p tl u).size : ℝ)) ≤
        G.n * (23 * k * K) + 14 * K * (G.n * (k * (C₁ * P * Q))) := by
      push_cast at hsum1
      nlinarith
    rw [hKr] at step
    have t1 : (G.n : ℝ) * (23 * k * ((a + 2 + c₀ : ℝ) * L ^ 2)) ≤
        (a + 2 + c₀ : ℝ) * 23 * (G.n * P) * (L ^ 3 * Q) := by
      have : (G.n : ℝ) * (23 * k * ((a + 2 + c₀ : ℝ) * L ^ 2)) =
          (a + 2 + c₀ : ℝ) * 23 * G.n * (k * L ^ 2) * 1 := by ring
      rw [this]
      have : (a + 2 + c₀ : ℝ) * 23 * (G.n * P) * (L ^ 3 * Q) =
          (a + 2 + c₀ : ℝ) * 23 * G.n * (L * L ^ 2) * (P * Q) := by ring
      rw [this]
      gcongr
    have t2 : 14 * ((a + 2 + c₀ : ℝ) * L ^ 2) * (G.n * (k * (C₁ * P * Q))) ≤
        (a + 2 + c₀ : ℝ) * (14 * C₁) * (G.n * P) * (L ^ 3 * Q) := by
      have : 14 * ((a + 2 + c₀ : ℝ) * L ^ 2) * (G.n * (k * (C₁ * P * Q))) =
          (a + 2 + c₀ : ℝ) * (14 * C₁) * G.n * (k * L ^ 2) * (P * Q) := by ring
      rw [this]
      have : (a + 2 + c₀ : ℝ) * (14 * C₁) * (G.n * P) * (L ^ 3 * Q) =
          (a + 2 + c₀ : ℝ) * (14 * C₁) * G.n * (L * L ^ 2) * (P * Q) := by ring
      rw [this]
      gcongr
    have t3 : 0 ≤ (a + 2 + c₀ : ℝ) * ((G.n : ℝ) * P) * ((L : ℝ) ^ 3 * Q) := by positivity
    have t4 : (a + 2 + c₀ : ℝ) * 23 * (G.n * P) * (L ^ 3 * Q) +
        (a + 2 + c₀ : ℝ) * (14 * C₁) * (G.n * P) * (L ^ 3 * Q) ≤
        ((a + 2 + c₀ : ℝ) * (24 + 14 * C₁)) * (G.n * P) * (L ^ 3 * Q) := by
      have e : ((a + 2 + c₀ : ℝ) * (24 + 14 * C₁)) * (G.n * P) * (L ^ 3 * Q) -
          ((a + 2 + c₀ : ℝ) * 23 * (G.n * P) * (L ^ 3 * Q) +
          (a + 2 + c₀ : ℝ) * (14 * C₁) * (G.n * P) * (L ^ 3 * Q)) =
          (a + 2 + c₀ : ℝ) * ((G.n : ℝ) * P) * ((L : ℝ) ^ 3 * Q) := by ring
      linarith only [e, t3]
    push_cast
    linarith only [step, t1, t2, t4]
  · intro u
    have h := hlab u
    have h' : ((labelOf A p tl u).size : ℝ) ≤ 20 * k * ((a + 2 + c₀ : ℝ) * L ^ 2) := by
      rw [← hKr]; exact_mod_cast h
    have hL2 : (L : ℝ) ^ 2 ≤ L ^ 3 * Q := by
      calc (L : ℝ) ^ 2 = L ^ 2 * 1 * 1 := by ring
        _ ≤ L ^ 2 * L * Q := by gcongr
        _ = L ^ 3 * Q := by ring
    have : 20 * (k : ℝ) * ((a + 2 + c₀ : ℝ) * L ^ 2) ≤
        ((a + 2 + c₀ : ℝ) * (24 + 14 * C₁)) * k * (L ^ 3 * Q) := by
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hL2' : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
      have hc : (0 : ℝ) ≤ (C₁ : ℝ) * ((L : ℝ) ^ 3 * Q) := by positivity
      have a1 : 20 * (L : ℝ) ^ 2 ≤ (24 + 14 * (C₁ : ℝ)) * ((L : ℝ) ^ 3 * Q) := by
        linarith only [hL2, hc, hL2']
      have a2 := mul_le_mul_of_nonneg_left a1 (mul_nonneg hD hk0)
      have e1 : 20 * (k : ℝ) * ((a + 2 + c₀ : ℝ) * L ^ 2) = ((a + 2 + c₀ : ℝ) * k) * (20 * (L : ℝ) ^ 2) := by ring
      have e2 : ((a + 2 + c₀ : ℝ) * (24 + 14 * C₁)) * k * (L ^ 3 * Q) =
          ((a + 2 + c₀ : ℝ) * k) * ((24 + 14 * (C₁ : ℝ)) * ((L : ℝ) ^ 3 * Q)) := by ring
      rw [e1, e2]; exact a2
    push_cast
    linarith only [h', this]

end M345

open CompactRouting.Labeled

theorem solution :
    ∀ a C₁ c₁ c₀ : ℕ, ∃ C c : ℕ, ∀ (G : Graph) (k : ℕ), IsSimple G → G.Connected →
      IntWeights G a → 2 ≤ k → k ≤ Nat.log 2 G.n + 1 →
      ∀ A : Hierarchy G k,
        (∀ i < k, ∀ u : Fin G.n,
          ((bunchAt A i u).card : ℝ) ≤ C₁ * (G.n : ℝ) ^ (1 / (k : ℝ)) * ((Nat.log 2 G.n : ℝ) + 1) ^ c₁) →
      ∀ p : ℕ → Fin G.n → Fin G.n, IsPivots A p →
      ∀ tl : Fin G.n → Fin G.n → List Bool,
        (∀ w x : Fin G.n, ((tl w x).length : ℝ) ≤ c₀ * ((Nat.log 2 G.n : ℝ) + 1) ^ 2) →
        (∑ u : Fin G.n, ((tableOf A p tl u).size : ℝ)) ≤
            C * (G.n : ℝ) ^ (1 + 1 / (k : ℝ)) * ((Nat.log 2 G.n : ℝ) + 1) ^ c ∧
          ∀ u : Fin G.n, ((labelOf A p tl u).size : ℝ) ≤ C * k * ((Nat.log 2 G.n : ℝ) + 1) ^ c :=
  M345.main
