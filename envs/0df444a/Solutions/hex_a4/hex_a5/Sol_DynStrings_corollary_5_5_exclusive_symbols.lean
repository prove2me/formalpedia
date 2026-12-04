-- Prove2me | solution 1 for DynStrings.corollary_5_5_exclusive_symbols
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:34:10.925629+00:00
-- url     : https://prove2.me/submissions/9f2ba72c-3469-4de2-ad52-f23455f7cd8f

import Theorems.hex_37.hex_18.Thm_DynStrings_lemma_5_4_active_pairs
import Theorems.hex_ec.hex_5a.Thm_DynStrings_fact_4_4_local_sparsity

open DynStrings

variable {α : Type}

private theorem mem_unfolding [DecidableEq α] {w : List (StrSym α)} {A : StrSym α} :
    A ∈ StrSym.symsL w ↔ ∃ B ∈ w, A ∈ B.syms := by
  induction w with
  | nil => simp [StrSym.symsL]
  | cons B w ih => simp [StrSym.symsL, ih]

private theorem mem_own_unfolding [DecidableEq α] (A : StrSym α) : A ∈ A.syms := by
  cases A <;> simp [StrSym.syms]

private theorem cuts_increasing (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    (cuts lt k w).Pairwise (· < ·) := by
  unfold cuts
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem mem_cuts {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a : ℕ} :
    a ∈ cuts lt k w ↔ a ≤ w.length ∧ IsCut lt k w a := by
  classical
  simp [cuts]

private theorem block_no_interior_cut {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    b ≤ w.length ∧ ∀ c, a < c → c < b → ¬ IsCut lt k w c := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := (congrArg Prod.snd heq)
  have hbLen : b ≤ w.length := (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1
  refine ⟨hbLen, ?_⟩
  intro c hac hcb hc
  have hcL : c ∈ L := mem_cuts.mpr ⟨by omega, hc⟩
  obtain ⟨i, hi, heqc⟩ := List.getElem_of_mem hcL
  have hsorted := List.pairwise_iff_getElem.mp (show L.Pairwise (· < ·) from cuts_increasing lt k w)
  rcases lt_trichotomy i j with hij | hij | hij
  · have hca : c < a := calc
      c = L[i] := heqc.symm
      _ < L[j] := hsorted i j hi hj' hij
      _ = a := ha
    exact (not_lt_of_ge hac.le) hca
  · subst i
    exact (lt_irrefl _) (ha.symm.trans heqc ▸ hac)
  · rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with he | hlt
    · subst i
      exact (lt_irrefl _) (heqc.symm.trans hb ▸ hcb)
    · have hbc : b < c := calc
        b = L[j + 1] := hb.symm
        _ < L[i] := hsorted (j + 1) i hlen hi hlt
        _ = c := heqc
      exact (not_lt_of_ge hcb.le) hbc

private theorem active_in_block {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w)
    (hlen : 2 ≤ b - a) {A : StrSym α} (hA : A ∈ frag w a b) : Active k A := by
  obtain ⟨hb, hcuts⟩ := block_no_interior_cut h
  obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hA
  have hi' : i < b - a := by
    simp only [frag, List.length_take, List.length_drop] at hi
    omega
  have hj : a + i < w.length := by omega
  have hget : w[a + i]? = some A := by
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨hj, by simpa [frag] using hval⟩
  by_contra hp
  by_cases ha : i = 0
  · apply hcuts (a + 1) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨A, by simpa [ha] using hget, hp⟩⟩)
  · apply hcuts (a + i) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr (Or.inl ⟨A, hget, hp⟩)⟩)

private theorem mem_of_mem_frag {w : List (StrSym α)} {a b : ℕ} {A : StrSym α}
    (h : A ∈ frag w a b) : A ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

-- A transition from a cut at or below i to one above i supplies its block.
private theorem zip_tail_covers {i x : ℕ} (xs : List ℕ) (hx : x ≤ i)
    (h : ∃ b ∈ xs, i < b) :
    ∃ a b, (a, b) ∈ (x :: xs).zip xs ∧ a ≤ i ∧ i < b := by
  induction xs generalizing x with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : i < y
    · exact ⟨x, y, by simp, hx, hy⟩
    · have htail : ∃ b ∈ ys, i < b := by
        obtain ⟨b, hb, hi⟩ := h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (hy hi).elim
        · exact ⟨b, hb, hi⟩
      obtain ⟨a, b, hab, ha, hi⟩ := ih (Nat.le_of_not_gt hy) htail
      exact ⟨a, b, by simp [hab], ha, hi⟩

private theorem block_covers_index (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) {i : ℕ} (hi : i < w.length) :
    ∃ a b, (a, b) ∈ blockIntervals lt k w ∧ a ≤ i ∧ i < b ∧ b ≤ w.length := by
  let L := cuts lt k w
  have hzero : 0 ∈ L := mem_cuts.mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  have hend : w.length ∈ L := mem_cuts.mpr ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  have hsorted : L.Pairwise (· < ·) := cuts_increasing lt k w
  cases heq : L with
  | nil => simp [heq] at hzero
  | cons x xs =>
    have hx : x = 0 := by
      rw [heq] at hzero hsorted
      rcases List.mem_cons.mp hzero with h | h
      · exact h.symm
      · exact (Nat.not_lt_zero _ ((List.pairwise_cons.mp hsorted).1 0 h)).elim
    have hend' : w.length ∈ xs := by
      rw [heq] at hend
      rcases List.mem_cons.mp hend with he | ht
      · omega
      · exact ht
    obtain ⟨a, b, hab, ha, hb⟩ :=
      zip_tail_covers xs (x := x) (i := i) (by omega) ⟨w.length, hend', hi⟩
    have hblock : (a, b) ∈ blockIntervals lt k w := by
      change (a, b) ∈ L.zip L.tail
      simpa [heq] using hab
    exact ⟨a, b, hblock, ha, hb, (block_no_interior_cut hblock).1⟩

private theorem index_in_frag {w : List (StrSym α)} {a b i : ℕ}
    (ha : a ≤ i) (hi : i < b) (hb : b ≤ w.length) : w[i]'(hi.trans_le hb) ∈ frag w a b := by
  have hlocal : i - a < (frag w a b).length := by
    simp only [frag, List.length_take, List.length_drop]
    omega
  have heq : a + (i - a) = i := by omega
  have hmem := List.getElem_mem (l := frag w a b) hlocal
  simpa only [frag, List.getElem_take, List.getElem_drop, heq] using hmem

variable [DecidableEq α]

private theorem group_sublist {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b))) : g.Sublist w := by
  have h := List.sublist_flatten_of_mem hg
  rwa [List.flatten_splitBy] at h

private theorem group_eq_head {w g : List (StrSym α)} {B A : StrSym α}
    (hg : B :: g ∈ w.splitBy (fun a b => decide (a = b))) (hA : A ∈ B :: g) : A = B := by
  have hc : (B :: g).IsChain Eq := (List.isChain_of_mem_splitBy hg).imp (by simp)
  rcases List.mem_cons.mp hA with h | h
  · exact h
  · exact ((List.pairwise_cons.mp hc.pairwise).1 A h).symm

-- Every input symbol keeps its unfolding and is either still a top-level
-- symbol or is consumed in an active group of length at least two.
private theorem round_tracks_input (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) {A : StrSym α} (hA : A ∈ w) :
    A.syms ⊆ StrSym.symsL (DynStrings.round lt k w) ∧
      (A ∈ DynStrings.round lt k w ∨ (w.length ≠ 1 ∧ Active k A)) := by
  classical
  have hstay {v : List (StrSym α)} (h : A ∈ v) :
      A.syms ⊆ StrSym.symsL v ∧ (A ∈ v ∨ (w.length ≠ 1 ∧ Active k A)) :=
    ⟨fun _ hZ => mem_unfolding.mpr ⟨A, h, hZ⟩, Or.inl h⟩
  unfold DynStrings.round
  split
  next _ =>
    have hflat : A ∈ (w.splitBy (fun a b : StrSym α => decide (a = b))).flatten := by
      rwa [List.flatten_splitBy]
    obtain ⟨g, hg, hAg⟩ := List.mem_flatten.mp hflat
    cases g with
    | nil => simp at hAg
    | cons B g =>
      by_cases hc : 2 ≤ (B :: g).length ∧ Active k B
      · have hAr : A = B := group_eq_head hg hAg
        have hr : StrSym.run B (B :: g).length ∈ runRound k w :=
          List.mem_flatMap.mpr ⟨B :: g, hg, by
            change _ ∈ (if 2 ≤ (B :: g).length ∧ Active k B then
              [StrSym.run B (B :: g).length] else B :: g)
            rw [if_pos hc]
            simp⟩
        have hlen := (group_sublist hg).length_le
        refine ⟨?_, Or.inr ⟨by omega, hAr ▸ hc.2⟩⟩
        intro Z hZ
        exact mem_unfolding.mpr ⟨_, hr, by
          rw [StrSym.syms, Finset.mem_insert]
          exact Or.inr (hAr ▸ hZ)⟩
      · apply hstay
        refine List.mem_flatMap.mpr ⟨B :: g, hg, ?_⟩
        change _ ∈ (if 2 ≤ (B :: g).length ∧ Active k B then
          [StrSym.run B (B :: g).length] else B :: g)
        rwa [if_neg hc]
  next _ =>
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hA
    obtain ⟨a, b, hab, ha, hib, hb⟩ := block_covers_index lt k w hi
    have hAf : A ∈ frag w a b := heq ▸ index_in_frag ha hib hb
    by_cases hlen : 2 ≤ b - a
    · have htuple : StrSym.tuple (frag w a b) ∈ blockRound lt k w :=
        List.mem_flatMap.mpr ⟨(a, b), hab, by simp [hlen]⟩
      refine ⟨?_, Or.inr ⟨by omega, active_in_block hab hlen hAf⟩⟩
      intro Z hZ
      exact mem_unfolding.mpr ⟨_, htuple, by
        rw [StrSym.syms, Finset.mem_insert]
        exact Or.inr (mem_unfolding.mpr ⟨A, hAf, hZ⟩)⟩
    · exact hstay (List.mem_flatMap.mpr ⟨(a, b), hab, by simpa [hlen] using hAf⟩)

private theorem round_unfolding_origin (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) {A : StrSym α}
    (hA : A ∈ StrSym.symsL (DynStrings.round lt k w)) :
    A ∈ DynStrings.round lt k w ∨ A ∈ StrSym.symsL w := by
  classical
  obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
  unfold DynStrings.round at hB ⊢
  split at hB
  next hk =>
    rw [if_pos hk]
    obtain ⟨g, hg, hBg⟩ := List.mem_flatMap.mp hB
    have hsub := group_sublist hg
    cases g with
    | nil => simp at hBg
    | cons C g =>
      dsimp only at hBg
      split at hBg
      next _ =>
        simp only [List.mem_singleton] at hBg
        subst B
        rw [StrSym.syms, Finset.mem_insert] at hAB
        rcases hAB with rfl | hAC
        · exact Or.inl hB
        · exact Or.inr (mem_unfolding.mpr ⟨C, hsub.subset (by simp), hAC⟩)
      next _ => exact Or.inr (mem_unfolding.mpr ⟨B, hsub.subset hBg, hAB⟩)
  next hk =>
    rw [if_neg hk]
    obtain ⟨⟨a, b⟩, _, hBb⟩ := List.mem_flatMap.mp hB
    dsimp only at hBb
    split at hBb
    next _ =>
      simp only [List.mem_singleton] at hBb
      subst B
      rw [StrSym.syms, Finset.mem_insert] at hAB
      rcases hAB with rfl | hAf
      · exact Or.inl hB
      · obtain ⟨C, hC, hAC⟩ := mem_unfolding.mp hAf
        exact Or.inr (mem_unfolding.mpr ⟨C, mem_of_mem_frag hC, hAC⟩)
    next _ => exact Or.inr (mem_unfolding.mpr ⟨B, mem_of_mem_frag hBb, hAB⟩)

private theorem unfolding_monotone (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) : Monotone (fun k => StrSym.symsL (level lt X k)) := by
  apply monotone_nat_of_le_succ
  intro k A hA
  obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
  exact (round_tracks_input lt (k + 1) (level lt X k) hB).1 hAB

private theorem unfolded_symbol_origin (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {A : StrSym α} (hA : A ∈ StrSym.symsL (level lt X k)) :
    A ∈ level lt X k ∨
      ∃ j < k, (level lt X j).length ≠ 1 ∧ A ∈ level lt X j ∧ Active (j + 1) A := by
  induction k with
  | zero =>
    obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
    have hB₀ := hB
    rw [level] at hB₀
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB₀
    simp only [StrSym.syms, Finset.mem_singleton] at hAB
    exact Or.inl (hAB ▸ hB)
  | succ k ih =>
    rcases round_unfolding_origin lt (k + 1) (level lt X k) hA with htop | hold
    · exact Or.inl htop
    · rcases ih hold with htop | ⟨j, hj, hw, hm, ha⟩
      · rcases (round_tracks_input lt (k + 1) (level lt X k) htop).2 with hstay | ⟨hns, ha⟩
        · exact Or.inl hstay
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hns, htop, ha⟩
      · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self k), hw, hm, ha⟩

private theorem late_level_short (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt)
    (X : List α) {k : ℕ} (hk : kappa X.length ≤ k) : (level lt X k).length ≤ 1 := by
  let b : ℝ := 4 / 3
  let n : ℝ := X.length
  let t := ⌈Real.logb b (4 * max 2 n)⌉₊
  have hc : 2 * t ≤ k := hk
  have hb : 1 < b := by norm_num [b]
  have hx : 0 < 4 * max 2 n := mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _))
  have hpow : 4 * max 2 n ≤ b ^ t := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow hb hx).1 (Nat.le_ceil _)
  have hexp : (t : ℤ) ≤ (((k + 1 + 1) / 2 : ℕ) : ℤ) - 1 := by omega
  have hell : b ^ t ≤ ell (k + 1) := by
    unfold ell
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hb.le hexp
  have h4n : 4 * n ≤ ell (k + 1) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (hpow.trans hell)
  have hpos : 0 < ell (k + 1) := hx.trans_le (hpow.trans hell)
  have hratio : 4 * n / ell (k + 1) ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using h4n)
  have hbound := (fact_4_4_local_sparsity X k lt hlt).2
  have hlt₂ : ((level lt X k).length : ℝ) < 2 :=
    hbound.trans_le (by linarith only [hratio])
  have hnat : (level lt X k).length < 2 := by exact_mod_cast hlt₂
  omega

private theorem nontrivial_level_symbols_in_grammar (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (Y : List α) {k : ℕ} {A : StrSym α}
    (hns : (level lt Y k).length ≠ 1) (hA : A ∈ level lt Y k) : A ∈ grammar lt Y := by
  have hpos : 0 < (level lt Y k).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem hA)
  have hk : k ≤ kappa Y.length := by
    by_contra! h
    have hshort := late_level_short lt hlt Y h.le
    omega
  exact unfolding_monotone lt Y hk (mem_unfolding.mpr ⟨A, hA, mem_own_unfolding A⟩)

private theorem level_nil (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ) :
    level lt [] k = [] := by
  induction k with
  | zero => simp [level]
  | succ k ih =>
    rw [level, ih]
    unfold DynStrings.round
    split
    · simp [runRound, List.splitBy]
    · simp [blockRound, blockIntervals, cuts, IsCut]

private theorem one_le_novelty (X : List α) (𝒞 : Multiset (List α)) : 1 ≤ Lam X 𝒞 := by
  unfold Lam
  have h0 : 0 ∈ Finset.range (⌈lg (X.length : ℝ)⌉₊ + 1) := by simp
  have h := Finset.single_le_sum
    (f := fun p : ℕ => 1 + (enov (2 ^ p) X 𝒞 : ℝ) / (2 : ℝ) ^ p)
    (fun _ _ => by positivity) h0
  exact (le_add_of_nonneg_right (by positivity)).trans h

theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (α : Type) [DecidableEq α] (X : List α) (𝒞 : Multiset (List α))
      (lt : ℕ → StrSym α → StrSym α → Prop), IsOrderFamily lt →
      ((excl lt X 𝒞).card : ℝ) ≤ C₀ * Lam X 𝒞 := by
  obtain ⟨C, hC, hpairs⟩ := lemma_5_4_active_pairs
  refine ⟨C + 1, by positivity, ?_⟩
  intro α _ X 𝒞 lt hlt
  by_cases hX : X = []
  · subst X
    simp only [excl, grammar, level_nil, StrSym.symsL, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero]
    exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_novelty [] 𝒞))
  obtain ⟨hfinite, hbound⟩ := hpairs α X 𝒞 lt hX hlt
  let roots := (level lt X (kappa X.length)).toFinset
  let pairs := hfinite.toFinset
  let symbols := pairs.image Prod.fst
  have hsubset : excl lt X 𝒞 ⊆ roots ∪ symbols := by
    intro A hA
    have hEx : A ∈ grammar lt X ∧ ∀ Y ∈ 𝒞, A ∉ grammar lt Y := Finset.mem_filter.mp hA
    rcases unfolded_symbol_origin lt X (kappa X.length) hEx.1 with hroot | ⟨k, _, hns, hmem, hact⟩
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hroot)
    · have hpair : (A, k) ∈ activePairs lt X 𝒞 := by
        refine ⟨hns, hmem, hact, ?_⟩
        intro Y hY hYns hAY
        exact hEx.2 Y hY (nontrivial_level_symbols_in_grammar lt hlt Y hYns hAY)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(A, k), hfinite.mem_toFinset.mpr hpair, rfl⟩)
  have hroot : roots.card ≤ 1 :=
    (List.toFinset_card_le _).trans (late_level_short lt hlt X le_rfl)
  have hcard : (excl lt X 𝒞).card ≤ 1 + (activePairs lt X 𝒞).ncard := calc
    _ ≤ (roots ∪ symbols).card := Finset.card_le_card hsubset
    _ ≤ roots.card + symbols.card := Finset.card_union_le _ _
    _ ≤ 1 + pairs.card := Nat.add_le_add hroot Finset.card_image_le
    _ = _ := by rw [Set.ncard_eq_toFinset_card _ hfinite]
  have hcast : ((excl lt X 𝒞).card : ℝ) ≤ 1 + ((activePairs lt X 𝒞).ncard : ℝ) := by
    exact_mod_cast hcard
  linarith only [hcast, hbound, one_le_novelty X 𝒞]
