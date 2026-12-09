-- Prove2me | solution 1 for DynStrings.Supplement.newNeededPairs_split_concat_bound
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-09T19:29:47.728559+00:00
-- url     : https://prove2.me/submissions/16e5b428-e753-43cc-923e-1e59ea974ac6

import Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs
import Theorems.hex_ec.hex_5a.Thm_DynStrings_fact_4_4_local_sparsity
import Theorems.hex_2a.hex_88.Thm_DynStrings_lemma_4_10_locality_across_strings

open DynStrings DynStrings.Supplement

namespace OrderEditPairCountProof

variable {α : Type}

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

private theorem mem_of_mem_frag {w : List (StrSym α)} {a b : ℕ} {A : StrSym α}
    (h : A ∈ frag w a b) : A ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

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

private theorem frag_length {β : Type} (w : List β) {a b : ℕ} (hb : b ≤ w.length) :
    (frag w a b).length = b - a := by
  simp only [frag, List.length_take, List.length_drop]
  exact min_eq_left (Nat.sub_le_sub_right hb _)

private theorem frag_join {β : Type} (w : List β) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    frag w a b ++ frag w b c = frag w a c := by
  dsimp [frag]
  rw [show c - a = b - a + (c - b) by omega, List.take_add, List.drop_drop]
  rw [show a + (b - a) = b by omega]

omit [DecidableEq α] in
private theorem valL_eq_flatten (w : List (StrSym α)) :
    StrSym.valL w = (w.map StrSym.val).flatten := by
  induction w with
  | nil => rfl
  | cons A w ih => simp [StrSym.valL, ih]

omit [DecidableEq α] in
private theorem valL_append (u v : List (StrSym α)) :
    StrSym.valL (u ++ v) = StrSym.valL u ++ StrSym.valL v := by
  simp [valL_eq_flatten, List.flatten_append]

omit [DecidableEq α] in
private theorem valL_flatten (L : List (List (StrSym α))) :
    StrSym.valL L.flatten = (L.map StrSym.valL).flatten := by
  induction L with
  | nil => rfl
  | cons g L ih => simp [valL_append, ih]

omit [DecidableEq α] in
private theorem valL_replicate (r : ℕ) (A : StrSym α) :
    StrSym.valL (List.replicate r A) = (List.replicate r A.val).flatten := by
  simp [valL_eq_flatten, List.map_replicate]

open Classical in
private noncomputable def runPiece (k : ℕ) : List (StrSym α) → List (StrSym α)
  | [] => []
  | A :: rest => if 2 ≤ (A :: rest).length ∧ Active k A
      then [.run A (A :: rest).length] else A :: rest

private theorem runPiece_preserves (k : ℕ) {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b))) :
    StrSym.valL (runPiece k g) = StrSym.valL g := by
  cases g with
  | nil => rfl
  | cons A g =>
    simp only [runPiece]
    split
    next _ =>
      have he : A :: g = List.replicate (A :: g).length A :=
        List.eq_replicate_of_mem (fun B hB => group_eq_head hg hB)
      have he' := congrArg StrSym.valL he
      rw [valL_replicate] at he'
      simpa [StrSym.valL, StrSym.val] using he'.symm
    next _ => rfl

private theorem runRound_as_flatMap (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (w.splitBy (fun a b => decide (a = b))).flatMap (runPiece k) := by
  unfold runRound
  apply List.flatMap_congr
  intro g _
  cases g <;> simp only [runPiece]

private theorem val_runRound (k : ℕ) (w : List (StrSym α)) :
    StrSym.valL (runRound k w) = StrSym.valL w := by
  let G := w.splitBy (fun a b : StrSym α => decide (a = b))
  have h : StrSym.valL (runRound k w) = StrSym.valL G.flatten := by
    rw [runRound_as_flatMap]
    change StrSym.valL (G.flatMap (runPiece k)) = _
    rw [List.flatMap_def, valL_flatten, List.map_map, valL_flatten]
    congr 1
    apply List.map_congr_left
    intro g hg
    exact runPiece_preserves k hg
  simpa only [G, List.flatten_splitBy] using h

omit [DecidableEq α] in
private theorem cuts_endpoints (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    ∃ L : List ℕ, cuts lt k w = 0 :: L ∧ (0 :: L).getLast (by simp) = w.length := by
  have hzero : 0 ∈ cuts lt k w := mem_cuts.mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  have hend : w.length ∈ cuts lt k w := mem_cuts.mpr ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  have hsorted := cuts_increasing lt k w
  cases heq : cuts lt k w with
  | nil => simp [heq] at hzero
  | cons c L =>
    rw [heq] at hzero hsorted hend
    have hc : c = 0 := by
      rcases List.mem_cons.mp hzero with h | h
      · exact h.symm
      · exact (Nat.not_lt_zero _ ((List.pairwise_cons.mp hsorted).1 0 h)).elim
    subst c
    refine ⟨L, rfl, le_antisymm ?_ ?_⟩
    · exact (mem_cuts.mp (by rw [heq]; exact List.getLast_mem _)).1
    · rw [List.getLast_eq_getElem]
      obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hend
      have hj : (0 :: L).length - 1 < (0 :: L).length := by simp
      rcases eq_or_lt_of_le (show i ≤ (0 :: L).length - 1 by omega) with he | hi'
      · subst i
        exact hval.ge
      · exact hval ▸ (List.pairwise_iff_getElem.mp hsorted i ((0 :: L).length - 1) hi hj hi').le

omit [DecidableEq α] in
private theorem block_valid {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    a < b ∧ b ≤ w.length := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := congrArg Prod.snd heq
  have hp : L.Pairwise (· < ·) := cuts_increasing lt k w
  exact ⟨(congrArg₂ (· < ·) ha hb).mp
    (List.pairwise_iff_getElem.mp hp j (j + 1) hj' hlen (Nat.lt_succ_self _)),
    (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1⟩

private def blockRoot (w : List (StrSym α)) (p : ℕ × ℕ) : StrSym α :=
  if 2 ≤ p.2 - p.1 then .tuple (frag w p.1 p.2)
  else (frag w p.1 p.2).headD (.tuple [])

omit [DecidableEq α] in
private theorem block_as_map (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) :
    blockRound lt k w = (blockIntervals lt k w).map (blockRoot w) := by
  calc
    _ = (blockIntervals lt k w).flatMap (fun p => [blockRoot w p]) := by
      unfold blockRound
      apply List.flatMap_congr
      rintro ⟨a, b⟩ hp
      have ⟨hab, hb⟩ := block_valid hp
      dsimp [blockRoot]
      split
      next _ => rfl
      next h =>
        have hlen : (frag w a b).length = 1 := by rw [frag_length w hb]; omega
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
        simp [hx]
    _ = _ := by
      rw [List.flatMap_def]
      change ((blockIntervals lt k w).map ((fun c => [c]) ∘ blockRoot w)).flatten = _
      rw [← List.map_map, ← List.flatMap_def, List.flatMap_singleton']

omit [DecidableEq α] in
private theorem blockRoot_expands (w : List (StrSym α)) {a b : ℕ} (hab : a < b)
    (hb : b ≤ w.length) :
    (blockRoot w (a, b)).val = StrSym.valL (frag w a b) := by
  dsimp [blockRoot]
  split
  next _ => rfl
  next h =>
    have hlen : (frag w a b).length = 1 := by rw [frag_length w hb]; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    simp [hx, StrSym.valL]

private theorem fragments_prefix {β : Type} (w : List β) {L : List ℕ}
    (hs : L.Pairwise (· < ·)) {j : ℕ} (hj : j < L.length) :
    (((L.zip L.tail).take j).map (fun p => frag w p.1 p.2)).flatten =
      frag w (L.headD 0) L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a L ih =>
    cases j with
    | zero => simp [frag]
    | succ j =>
      cases L with
      | nil => simp at hj
      | cons b L =>
        have hj' : j < (b :: L).length := Nat.lt_of_succ_lt_succ hj
        have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
        have htail := (List.pairwise_cons.mp hs).2
        have hbc : b ≤ (b :: L)[j] := by
          cases j with
          | zero => simp
          | succ j =>
            have hh : (b :: L)[j + 1] ∈ L := by simp
            exact ((List.pairwise_cons.mp htail).1 _ hh).le
        simp only [List.tail_cons, List.zip_cons_cons, List.take_succ_cons, List.map_cons,
          List.flatten_cons, List.headD_cons, List.getElem_cons_succ]
        have hh := ih htail hj'
        simp only [List.tail_cons, List.headD_cons] at hh
        rw [hh]
        exact frag_join w hab.le hbc

omit [DecidableEq α] in
private theorem block_prefix (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) {j : ℕ} (hj : j < (cuts lt k w).length) :
    StrSym.valL ((blockRound lt k w).take j) =
      StrSym.valL (w.take (cuts lt k w)[j]) := by
  classical
  let L := cuts lt k w
  have hL : L.Pairwise (· < ·) := cuts_increasing lt k w
  have hfirst : L.headD 0 = 0 := by
    obtain ⟨rest, heq, _⟩ := cuts_endpoints lt k w
    simp [L, heq]
  have hflat := fragments_prefix w hL hj
  rw [hfirst] at hflat
  rw [block_as_map, ← List.map_take, valL_eq_flatten, List.map_map]
  change (((L.zip L.tail).take j).map (StrSym.val ∘ blockRoot w)).flatten = _
  have heq : ((L.zip L.tail).take j).map (StrSym.val ∘ blockRoot w) =
      ((L.zip L.tail).take j).map (fun p => StrSym.valL (frag w p.1 p.2)) := by
    apply List.map_congr_left
    rintro ⟨a, b⟩ h
    obtain ⟨hab, hb⟩ := block_valid (List.mem_of_mem_take h)
    exact blockRoot_expands w hab hb
  rw [heq]
  change (((L.zip L.tail).take j).map (StrSym.valL ∘ fun p => frag w p.1 p.2)).flatten = _
  rw [← List.map_map, ← valL_flatten, hflat]
  simp [frag, L]

omit [DecidableEq α] in
private theorem val_blockRound (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) : StrSym.valL (blockRound lt k w) = StrSym.valL w := by
  obtain ⟨L, hL, hl⟩ := cuts_endpoints lt k w
  have hne : cuts lt k w ≠ [] := by simp [hL]
  have hlen : (blockRound lt k w).length = (cuts lt k w).length - 1 := by
    rw [block_as_map, blockIntervals, List.length_map, List.length_zip, hL]
    simp
  have hj : (blockRound lt k w).length < (cuts lt k w).length := by
    rw [hL] at hlen ⊢
    simp at hlen ⊢
    omega
  have hlast : (cuts lt k w).getLast hne = w.length := by simpa [hL] using hl
  have hidx : (cuts lt k w)[(blockRound lt k w).length] = w.length := calc
    _ = (cuts lt k w).getLast hne :=
      by simp only [List.getLast_eq_getElem, hlen]
    _ = _ := hlast
  have h := block_prefix lt k w hj
  simpa only [List.take_length, hidx] using h

private theorem val_level (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : StrSym.valL (level lt X k) = X := by
  induction k with
  | zero =>
    rw [level]
    induction X with
    | nil => rfl
    | cons a X ih => simp [StrSym.valL, StrSym.val, ih]
  | succ k ih =>
    rw [level, DynStrings.round]
    split
    · rw [val_runRound, ih]
    · rw [val_blockRound, ih]

omit [DecidableEq α] in
private theorem mem_len_le_valL {w : List (StrSym α)} {A : StrSym α} (hA : A ∈ w) :
    A.len ≤ (StrSym.valL w).length := by
  rw [StrSym.len, valL_eq_flatten]
  exact (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨A, hA, rfl⟩)).length_le

private theorem level_len_pos (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : ∀ A ∈ level lt X k, 0 < A.len := by
  induction k with
  | zero =>
    intro A hA
    rw [level] at hA
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hA
    simp [StrSym.len, StrSym.val]
  | succ k ih =>
    intro A hA
    rw [level, DynStrings.round] at hA
    split at hA
    next _ =>
      obtain ⟨g, hg, hgA⟩ := List.mem_flatMap.mp hA
      have hs := group_sublist hg
      cases g with
      | nil => simp at hgA
      | cons B g =>
        dsimp only at hgA
        split at hgA
        next hc =>
          simp only [List.mem_singleton] at hgA
          subst A
          have hB := ih B (hs.subset (by simp))
          have hm : B.val ∈ List.replicate (B :: g).length B.val := by simp
          exact hB.trans_le (List.sublist_flatten_of_mem hm).length_le
        next _ => exact ih A (hs.subset hgA)
    next _ =>
      obtain ⟨⟨a, b⟩, hab, hp⟩ := List.mem_flatMap.mp hA
      dsimp only at hp
      split at hp
      next _ =>
        simp only [List.mem_singleton] at hp
        subst A
        obtain ⟨hab', hb⟩ := block_valid hab
        have hlen : 0 < (frag (level lt X k) a b).length := by
          rw [frag_length _ hb]
          omega
        let B := (frag (level lt X k) a b)[0]'hlen
        have hm : B ∈ frag (level lt X k) a b := List.getElem_mem hlen
        exact (ih B (mem_of_mem_frag hm)).trans_le (mem_len_le_valL hm)
      next _ => exact ih A (mem_of_mem_frag hp)

private theorem bnd_step (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k i : ℕ) (hi : i < (level lt X k).length) :
    bnd lt X k (i + 1) = bnd lt X k i + ((level lt X k)[i]).len := by
  unfold bnd
  rw [List.take_succ_eq_append_getElem hi, valL_append, List.length_append]
  simp [StrSym.valL, StrSym.len]

private theorem bnd_strict (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ (level lt X k).length) :
    bnd lt X k i < bnd lt X k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < (level lt X k).length := by omega
    have hstep := bnd_step lt X k j hj'
    have hpos := level_len_pos lt X k _ (List.getElem_mem hj')
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | h
    · omega
    · have hprev := ih h (by omega)
      omega

private theorem bnd_order (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hi : i ≤ (level lt X k).length)
    (hj : j ≤ (level lt X k).length) :
    bnd lt X k i ≤ bnd lt X k j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra! hh
    exact (not_lt_of_ge h) (bnd_strict lt X k hh hi)
  · intro h
    rcases eq_or_lt_of_le h with rfl | hh
    · rfl
    · exact (bnd_strict lt X k hh hj).le

private theorem bnd_inj (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hi : i ≤ (level lt X k).length)
    (hj : j ≤ (level lt X k).length) (h : bnd lt X k i = bnd lt X k j) : i = j :=
  le_antisymm ((bnd_order lt X k hi hj).1 h.le) ((bnd_order lt X k hj hi).1 h.ge)

private theorem bnd_full (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : bnd lt X k (level lt X k).length = X.length := by
  simp [bnd, val_level]

private theorem bnd_le_text (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i : ℕ} (hi : i ≤ (level lt X k).length) : bnd lt X k i ≤ X.length :=
  (bnd_full lt X k) ▸ (bnd_order lt X k hi le_rfl).2 hi

private theorem parse_level_final_short (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt)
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

private theorem lg_one_real(x : ℝ) : 1 ≤ lg x := by
  rw [lg, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)

/-- Bound the last parse round by the same logarithm used by the operation
interface. -/
private theorem kappa_log_bound (n : ℕ) : (kappa n : ℝ) ≤ 20 * lg n := by
  let b : ℝ := 4 / 3
  let x : ℝ := 4 * max 2 (n : ℝ)
  have hb : 1 < b := by norm_num [b]
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax : (2 : ℝ) ≤ max 2 (n : ℝ) := le_max_left _ _
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hcubed : (2 : ℝ) ≤ b ^ (3 : ℕ) := by norm_num [b]
  have hlogs : Real.log 2 ≤ 3 * Real.log b := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hcubed
    simpa [Real.log_pow] using h
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 : Real.logb 2 x = 2 + lg n := by
    dsimp [x, lg, Real.logb]
    rw [Real.log_mul (by norm_num) (zero_lt_two.trans_le hmax).ne', hlog4]
    field_simp
  have he : Real.logb b x ≤ 3 * (2 + lg n) := calc
    _ = (Real.log 2 / Real.log b) * Real.logb 2 x := by
      unfold Real.logb
      field_simp
    _ ≤ 3 * (2 + lg n) := by
      rw [hlog2]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hlb).2 hlogs)
        (by linarith [lg_one_real (n : ℝ)])
  have hceil := Nat.ceil_lt_add_one (Real.logb_nonneg hb hx)
  change ((2 * ⌈Real.logb b x⌉₊ : ℕ) : ℝ) ≤ _
  push_cast
  linarith [lg_one_real (n : ℝ)]

private theorem frag_slice {β : Type} (w : List β) {s a b t : ℕ}
    (hs : s ≤ a) (hab : a ≤ b) (ht : b ≤ t) :
    frag (frag w s t) (a - s) (b - s) = frag w a b := by
  simp only [frag, List.drop_take, List.drop_drop, List.take_take]
  congr 2 <;> omega

private theorem concat_left_fragment {β : Type} (left right : List β) :
    frag (left ++ right) 0 (0 + left.length) = left := by
  simp [frag]

private theorem concat_right_fragment {β : Type} (left right : List β) :
    frag (left ++ right) left.length (left.length + right.length) = right := by
  simp [frag]

private theorem ell_next_ge (k : ℕ) : ell k ≤ ell (k + 1) := by
  unfold ell
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Positions in the actual parsed level whose symbols do not occur at the
same level of any of the previously available strings. -/
noncomputable def novelLevelOccurrences (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) (old : List (List α)) : Finset (Fin (level lt S k).length) := by
  classical
  exact Finset.univ.filter (fun i => ∀ X ∈ old, (level lt S k)[(i : ℕ)] ∉ level lt X k)

private theorem phrase_at_level_index (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) (i : Fin (level lt S k).length) :
    IsPhrase lt S k (bnd lt S k i) (bnd lt S k ((i : ℕ) + 1)) (level lt S k)[(i : ℕ)] :=
  ⟨i, List.getElem?_eq_some_iff.mpr ⟨i.isLt, rfl⟩, rfl, rfl⟩

private theorem phrase_symbol_mem {lt : ℕ → StrSym α → StrSym α → Prop} {S : List α}
    {k x y : ℕ} {A : StrSym α} (h : IsPhrase lt S k x y A) : A ∈ level lt S k := by
  obtain ⟨i, elem, _, _⟩ := h
  exact List.mem_of_getElem? elem

/-- A phrase a full locality margin within a substring is the same
structural symbol in the parse of the substring and the whole text. -/
theorem levelPhrase_in_framed_fragment (lt : ℕ → StrSym α → StrSym α → Prop) (orders : IsOrderFamily lt)
    (part whole : List α) (k offset x y : ℕ) (A : StrSym α)
    (piece : frag whole offset (offset + part.length) = part)
    (fits : offset + part.length ≤ whole.length)
    (left : muk k ≤ x) (ordered : x ≤ y) (right : y + muk k ≤ part.length) :
    IsPhrase lt part k x y A ↔ IsPhrase lt whole k (offset + x) (offset + y) A := by
  have alignedLength : y - x = offset + y - (offset + x) := by omega
  have framed : frag part (x - muk k) (y + muk k) =
      frag whole (offset + x - muk k) (offset + y + muk k) := by
    have sliced := frag_slice whole (s := offset) (a := offset + x - muk k)
      (b := offset + y + muk k) (t := offset + part.length) (by omega) (by omega) (by omega)
    rw [piece] at sliced
    simpa only [show offset + x - muk k - offset = x - muk k by omega,
      show offset + y + muk k - offset = y + muk k by omega] using sliced
  have forward := (lemma_4_10_locality_across_strings
    part whole lt orders k x y (offset + x) (offset + y) ordered (by omega) alignedLength).2
      left right (by omega) (by omega) framed
  have backward := (lemma_4_10_locality_across_strings
    whole part lt orders k (offset + x) (offset + y) x y (by omega) ordered alignedLength.symm).2
      (by omega) (by omega) left right framed.symm
  constructor
  · intro phrase
    have transfer := forward.2 x y A le_rfl ordered le_rfl phrase
    simpa only [Nat.sub_self, Nat.add_zero, show offset + x + (y - x) = offset + y by omega] using transfer
  · intro phrase
    have transfer := backward.2 (offset + x) (offset + y) A le_rfl (by omega) le_rfl phrase
    simpa only [Nat.sub_self, Nat.add_zero, show x + (offset + y - (offset + x)) = y by omega] using transfer

private noncomputable def phraseEndpointIndices (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k offset : ℕ) (window : Finset ℕ) : Finset (Fin (level lt S k).length) :=
  Finset.univ.filter (fun i => bnd lt S k ((i : ℕ) + offset) ∈ window)

private theorem phraseEndpointIndices_mem {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k offset : ℕ} {window : Finset ℕ} {i : Fin (level lt S k).length} :
    i ∈ phraseEndpointIndices lt S k offset window ↔ bnd lt S k ((i : ℕ) + offset) ∈ window := by
  simp [phraseEndpointIndices]

private theorem phraseEndpointIndices_card_le_boundary (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k offset : ℕ) (window : Finset ℕ) (offsetBound : offset ≤ 1) :
    (phraseEndpointIndices lt S k offset window).card ≤ (boundaries lt S k ∩ window).card := by
  refine Finset.card_le_card_of_injOn (fun i : Fin (level lt S k).length =>
    bnd lt S k ((i : ℕ) + offset)) ?_ ?_
  · intro i hi
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(i : ℕ) + offset, Finset.mem_range.mpr ?_, rfl⟩,
      phraseEndpointIndices_mem.mp hi⟩
    have := i.isLt
    omega
  · intro i _ j _ same
    have hi : (i : ℕ) + offset ≤ (level lt S k).length := by have := i.isLt; omega
    have hj : (j : ℕ) + offset ≤ (level lt S k).length := by have := j.isLt; omega
    have equal := bnd_inj lt S k hi hj same
    exact Fin.ext (by omega)

private theorem short_boundary_window_card (lt : ℕ → StrSym α → StrSym α → Prop) (orders : IsOrderFamily lt)
    (S : List α) (k a b : ℕ) (ordered : a ≤ b) (fits : b ≤ S.length) (span : b - a ≤ muk k) :
    (boundaries lt S k ∩ Finset.Icc a b).card ≤ 65 := by
  have scale : 0 < ell (k + 1) := by unfold ell; positivity
  have positive : 0 < ell k := by unfold ell; positivity
  have margin : (muk k : ℝ) ≤ 16 * ell (k + 1) := by
    unfold muk
    push_cast
    have rounded := Nat.floor_le (show 0 ≤ 8 * ell k by positivity)
    have increased := ell_next_ge k
    linarith
  have spanR : ((b - a : ℕ) : ℝ) ≤ (muk k : ℝ) := by exact_mod_cast span
  have ratio : (4 * ((b - a + 1 : ℕ) : ℝ) - 4) / ell (k + 1) ≤ 64 := by
    apply (div_le_iff₀ scale).mpr
    push_cast
    linarith
  have sparse := (fact_4_4_local_sparsity S k lt orders).1 a b ordered fits
  have strict : ((boundaries lt S k ∩ Finset.Icc a b).card : ℝ) < 66 := by linarith
  have integral : (boundaries lt S k ∩ Finset.Icc a b).card < 66 := by exact_mod_cast strict
  omega

private theorem short_phrase_endpoint_window_card (lt : ℕ → StrSym α → StrSym α → Prop)
    (orders : IsOrderFamily lt) (S : List α) (k offset a b : ℕ)
    (offsetBound : offset ≤ 1) (ordered : a ≤ b) (fits : b ≤ S.length) (span : b - a ≤ muk k) :
    (phraseEndpointIndices lt S k offset (Finset.Icc a b)).card ≤ 65 :=
  (phraseEndpointIndices_card_le_boundary lt S k offset _ offsetBound).trans
    (short_boundary_window_card lt orders S k a b ordered fits span)

/-- At most 130 occurrences in a substring's actual parsed level
are represented by symbols absent from the same level in the source. -/
theorem novelLevelOccurrences_fragment_card (lt : ℕ → StrSym α → StrSym α → Prop)
    (orders : IsOrderFamily lt) (part whole : List α) (k offset : ℕ)
    (piece : frag whole offset (offset + part.length) = part)
    (fits : offset + part.length ≤ whole.length) :
    (novelLevelOccurrences lt part k [whole]).card ≤ 130 := by
  let left := phraseEndpointIndices lt part k 0 (Finset.Icc 0 (min (muk k) part.length))
  let right := phraseEndpointIndices lt part k 1 (Finset.Icc (part.length - muk k) part.length)
  have leftCount : left.card ≤ 65 := short_phrase_endpoint_window_card lt orders part k 0 0 _
    (by decide) (Nat.zero_le _) (min_le_right _ _) (by omega)
  have rightCount : right.card ≤ 65 := short_phrase_endpoint_window_card lt orders part k 1 _ _
    (by decide) (Nat.sub_le _ _) le_rfl (by omega)
  have cover : novelLevelOccurrences lt part k [whole] ⊆ left ∪ right := by
    intro i fresh
    let x := bnd lt part k i
    let y := bnd lt part k ((i : ℕ) + 1)
    have inside : (i : ℕ) + 1 ≤ (level lt part k).length := i.isLt
    have xBound : x ≤ part.length := bnd_le_text lt part k i.isLt.le
    have yBound : y ≤ part.length := bnd_le_text lt part k inside
    have ordered : x ≤ y := (bnd_order lt part k i.isLt.le inside).2 (Nat.le_succ _)
    by_cases nearLeft : x < muk k
    · apply Finset.mem_union.mpr
      left
      apply phraseEndpointIndices_mem.mpr
      simpa only [Nat.add_zero] using (Finset.mem_Icc.mpr ⟨Nat.zero_le x, le_min nearLeft.le xBound⟩)
    by_cases nearRight : part.length - muk k < y
    · exact Finset.mem_union.mpr (Or.inr (phraseEndpointIndices_mem.mpr
        (Finset.mem_Icc.mpr ⟨nearRight.le, yBound⟩)))
    have rooted := (levelPhrase_in_framed_fragment lt orders part whole k offset x y
      (level lt part k)[(i : ℕ)] piece fits (by omega) ordered (by omega)).1
        (phrase_at_level_index lt part k i)
    exact False.elim (((Finset.mem_filter.mp fresh).2 whole (by simp)) (phrase_symbol_mem rooted))
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (by omega))

private noncomputable def crossingPhraseIndices (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k cut : ℕ) : Finset (Fin (level lt S k).length) :=
  Finset.univ.filter (fun i => bnd lt S k i < cut ∧ cut < bnd lt S k ((i : ℕ) + 1))

private theorem crossingPhraseIndices_mem {lt : ℕ → StrSym α → StrSym α → Prop} {S : List α}
    {k cut : ℕ} {i : Fin (level lt S k).length} :
    i ∈ crossingPhraseIndices lt S k cut ↔ bnd lt S k i < cut ∧ cut < bnd lt S k ((i : ℕ) + 1) := by
  simp [crossingPhraseIndices]

private theorem crossingPhraseIndices_card_le_one (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k cut : ℕ) : (crossingPhraseIndices lt S k cut).card ≤ 1 := by
  have impossible (i j : Fin (level lt S k).length) (order : i < j)
      (iCross : i ∈ crossingPhraseIndices lt S k cut) (jCross : j ∈ crossingPhraseIndices lt S k cut) :
      False := by
    have endpointLe := (bnd_order lt S k (Nat.succ_le_of_lt i.isLt) j.isLt.le).2 (Nat.succ_le_of_lt order)
    exact (not_lt_of_ge endpointLe) ((crossingPhraseIndices_mem.mp jCross).1.trans
      (crossingPhraseIndices_mem.mp iCross).2)
  apply Finset.card_le_one.mpr
  intro i iCross j jCross
  rcases lt_trichotomy i j with order | equal | order
  · exact (impossible i j order iCross jCross).elim
  · exact equal
  · exact (impossible j i order jCross iCross).elim

/-- Splitting changes at most 260 phrase occurrences per level,
counted across both outputs against the original source. -/
theorem novelLevelOccurrences_split_card (lt : ℕ → StrSym α → StrSym α → Prop)
    (orders : IsOrderFamily lt) (left right : List α) (k : ℕ) :
    (novelLevelOccurrences lt left k [left ++ right]).card +
      (novelLevelOccurrences lt right k [left ++ right]).card ≤ 260 := by
  have leftCount := novelLevelOccurrences_fragment_card lt orders left (left ++ right) k 0
    (concat_left_fragment left right) (by simp)
  have rightCount := novelLevelOccurrences_fragment_card lt orders right (left ++ right) k left.length
    (concat_right_fragment left right) (by simp)
  omega

/-- Concatenating changes at most 261 phrase occurrences at each level,
counted against both original inputs. Four locality margins contribute
at most 65 each, and at most one phrase straddles the join. -/
theorem novelLevelOccurrences_concat_card (lt : ℕ → StrSym α → StrSym α → Prop)
    (orders : IsOrderFamily lt) (left right : List α) (k : ℕ) :
    (novelLevelOccurrences lt (left ++ right) k [left, right]).card ≤ 261 := by
  let S := left ++ right
  let cut := left.length
  let margin := muk k
  have cutFits : cut ≤ S.length := by simp [cut, S]
  let start := phraseEndpointIndices lt S k 0 (Finset.Icc 0 (min margin S.length))
  let leftJoin := phraseEndpointIndices lt S k 1 (Finset.Icc (cut - margin) cut)
  let rightJoin := phraseEndpointIndices lt S k 0 (Finset.Icc cut (min (cut + margin) S.length))
  let finish := phraseEndpointIndices lt S k 1 (Finset.Icc (S.length - margin) S.length)
  let cross := crossingPhraseIndices lt S k cut
  have startCount : start.card ≤ 65 := short_phrase_endpoint_window_card lt orders S k 0 0 _
    (by decide) (Nat.zero_le _) (min_le_right _ _) (by omega)
  have leftCount : leftJoin.card ≤ 65 := short_phrase_endpoint_window_card lt orders S k 1 _ _
    (by decide) (Nat.sub_le _ _) cutFits (by omega)
  have rightCount : rightJoin.card ≤ 65 := short_phrase_endpoint_window_card lt orders S k 0 _ _
    (by decide) (le_min (Nat.le_add_right _ _) cutFits) (min_le_right _ _) (by omega)
  have finishCount : finish.card ≤ 65 := short_phrase_endpoint_window_card lt orders S k 1 _ _
    (by decide) (Nat.sub_le _ _) le_rfl (by omega)
  have crossCount : cross.card ≤ 1 := crossingPhraseIndices_card_le_one lt S k cut
  have cover : novelLevelOccurrences lt S k [left, right] ⊆ ((start ∪ leftJoin) ∪ (rightJoin ∪ finish)) ∪ cross := by
    intro i fresh
    let x := bnd lt S k i
    let y := bnd lt S k ((i : ℕ) + 1)
    let A := (level lt S k)[(i : ℕ)]
    have inside : (i : ℕ) + 1 ≤ (level lt S k).length := i.isLt
    have xBound : x ≤ S.length := bnd_le_text lt S k i.isLt.le
    have yBound : y ≤ S.length := bnd_le_text lt S k inside
    have ordered : x ≤ y := (bnd_order lt S k i.isLt.le inside).2 (Nat.le_succ _)
    have phrase : IsPhrase lt S k x y A := phrase_at_level_index lt S k i
    have unavailable : ∀ X ∈ [left, right], A ∉ level lt X k := (Finset.mem_filter.mp fresh).2
    by_cases before : y ≤ cut
    · by_cases nearStart : x < margin
      · apply Finset.mem_union.mpr
        left
        apply Finset.mem_union.mpr
        left
        apply Finset.mem_union.mpr
        left
        apply phraseEndpointIndices_mem.mpr
        simpa only [Nat.add_zero] using (Finset.mem_Icc.mpr ⟨Nat.zero_le x, le_min nearStart.le xBound⟩)
      by_cases nearJoin : cut - margin < y
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (phraseEndpointIndices_mem.mpr (Finset.mem_Icc.mpr ⟨nearJoin.le, before⟩)))))))
      have leftPhrase : IsPhrase lt left k x y A := by
        apply (levelPhrase_in_framed_fragment lt orders left S k 0 x y A
          (concat_left_fragment left right) (by simp [S]) (by omega) ordered (by omega)).2
        simpa only [Nat.zero_add] using phrase
      exact False.elim (unavailable left (by simp) (phrase_symbol_mem leftPhrase))
    by_cases after : cut ≤ x
    · by_cases nearJoin : x < cut + margin
      · apply Finset.mem_union.mpr
        left
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_union.mpr
        left
        apply phraseEndpointIndices_mem.mpr
        simpa only [Nat.add_zero] using (Finset.mem_Icc.mpr ⟨after, le_min nearJoin.le xBound⟩)
      by_cases nearFinish : S.length - margin < y
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inr (phraseEndpointIndices_mem.mpr (Finset.mem_Icc.mpr ⟨nearFinish.le, yBound⟩)))))))
      have wholeLength : S.length = cut + right.length := List.length_append
      have rightPhrase : IsPhrase lt right k (x - cut) (y - cut) A := by
        apply (levelPhrase_in_framed_fragment lt orders right S k cut (x - cut) (y - cut) A
          (concat_right_fragment left right) (by simp [wholeLength]) (by omega) (by omega) (by omega)).2
        rwa [show cut + (x - cut) = x by omega, show cut + (y - cut) = y by omega]
      exact False.elim (unavailable right (by simp) (phrase_symbol_mem rightPhrase))
    exact Finset.mem_union.mpr (Or.inr (crossingPhraseIndices_mem.mpr ⟨by omega, by omega⟩))
  have firstPair : (start ∪ leftJoin).card ≤ 130 := (Finset.card_union_le _ _).trans (by omega)
  have secondPair : (rightJoin ∪ finish).card ≤ 130 := (Finset.card_union_le _ _).trans (by omega)
  have ends : ((start ∪ leftJoin) ∪ (rightJoin ∪ finish)).card ≤ 260 :=
    (Finset.card_union_le _ _).trans (by omega)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (by omega))

/-- The distinct symbols underlying the novel occurrences. -/
noncomputable def novelLevelSymbols (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) (old : List (List α)) : Finset (StrSym α) :=
  (novelLevelOccurrences lt S k old).image (fun (i : Fin (level lt S k).length) => (level lt S k)[(i : ℕ)])

private theorem mem_novelLevelSymbols_of_mem {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} {old : List (List α)} {A : StrSym α}
    (present : A ∈ level lt S k) (absent : ∀ X ∈ old, A ∉ level lt X k) :
    A ∈ novelLevelSymbols lt S k old := by
  obtain ⟨i, valid, symbol⟩ := List.getElem_of_mem present
  refine Finset.mem_image.mpr ⟨⟨i, valid⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, symbol⟩
  change ∀ X ∈ old, (level lt S k)[i] ∉ level lt X k
  simpa only [symbol] using absent

private noncomputable def singletonLevelSymbols (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (old : List (List α)) : Finset (StrSym α) :=
  old.toFinset.biUnion (fun X => if (level lt X k).length = 1 then (level lt X k).toFinset else ∅)

private theorem singletonLevelSymbols_card_le (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (old : List (List α)) : (singletonLevelSymbols lt k old).card ≤ old.length := by
  unfold singletonLevelSymbols
  calc
    _ ≤ ∑ X ∈ old.toFinset, (if (level lt X k).length = 1 then (level lt X k).toFinset else ∅).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _X ∈ old.toFinset, 1 := by
      refine Finset.sum_le_sum fun X _ => ?_
      split
      next single =>
        exact (List.toFinset_card_le _).trans single.le
      next _ =>
        simp
    _ ≤ old.length := by simpa using List.toFinset_card_le old

/-- The symbol coordinates of the newly needed order entries in one round.
A new nonroot occurrence of an old root can require an entry. -/
noncomputable def newNeededOrderSymbolsAt (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (old : List (List α)) (k : ℕ) : Finset (StrSym α) := by
  classical
  exact (level lt S (k - 1)).toFinset.filter (fun A =>
    (A, k) ∈ neededPairs lt {S} \ neededPairs lt (old : Multiset (List α)))

theorem mem_newNeededOrderSymbolsAt {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {old : List (List α)} {k : ℕ} {A : StrSym α} :
    A ∈ newNeededOrderSymbolsAt lt S old k ↔
      (A, k) ∈ neededPairs lt {S} \ neededPairs lt (old : Multiset (List α)) := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro new
    obtain ⟨_, _, _, X, hX, _, present⟩ := new.1
    have same : X = S := by simpa using hX
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (same ▸ present), new⟩

theorem newNeededOrderSymbolsAt_card_le (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (old : List (List α)) (k : ℕ) :
    (newNeededOrderSymbolsAt lt S old k).card ≤ (novelLevelOccurrences lt S (k - 1) old).card + old.length := by
  have cover : newNeededOrderSymbolsAt lt S old k ⊆
      novelLevelSymbols lt S (k - 1) old ∪ singletonLevelSymbols lt (k - 1) old := by
    intro A inNew
    have new := mem_newNeededOrderSymbolsAt.mp inNew
    obtain ⟨even, lower, active, X, member, _, present⟩ := new.1
    have same : X = S := by simpa using member
    by_cases absent : ∀ Y ∈ old, A ∉ level lt Y (k - 1)
    · exact Finset.mem_union.mpr (Or.inl (mem_novelLevelSymbols_of_mem (same ▸ present) absent))
    · push Not at absent
      obtain ⟨Y, earlier, earlierSymbol⟩ := absent
      have single : (level lt Y (k - 1)).length = 1 := by
        by_contra nonsingle
        exact new.2 ⟨even, lower, active, Y, Multiset.mem_coe.mpr earlier, nonsingle, earlierSymbol⟩
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Y, List.mem_toFinset.mpr earlier, ?_⟩))
      simpa only [if_pos single, List.mem_toFinset] using earlierSymbol
  exact ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add Finset.card_image_le (singletonLevelSymbols_card_le lt (k - 1) old))

/-- The actual level of a concatenation introduces at most 263 needed order
entries. Two of these may be old roots becoming nonroot occurrences. -/
theorem newNeededOrderSymbolsAt_concat_card (lt : ℕ → StrSym α → StrSym α → Prop)
    (orders : IsOrderFamily lt) (left right : List α) (k : ℕ) :
    (newNeededOrderSymbolsAt lt (left ++ right) [left, right] k).card ≤ 263 := by
  have bound := novelLevelOccurrences_concat_card lt orders left right (k - 1)
  have count := newNeededOrderSymbolsAt_card_le lt (left ++ right) [left, right] k
  simpa only [List.length_cons, List.length_nil] using count.trans (Nat.add_le_add_right bound 2)

theorem newNeededOrderSymbolsAt_fragment_card (lt : ℕ → StrSym α → StrSym α → Prop)
    (orders : IsOrderFamily lt) (part whole : List α) (k offset : ℕ)
    (piece : frag whole offset (offset + part.length) = part)
    (fits : offset + part.length ≤ whole.length) :
    (newNeededOrderSymbolsAt lt part [whole] k).card ≤ 131 := by
  have bound := novelLevelOccurrences_fragment_card lt orders part whole (k - 1) offset piece fits
  have count := newNeededOrderSymbolsAt_card_le lt part [whole] k
  simpa only [List.length_cons, List.length_nil] using count.trans (Nat.add_le_add_right bound 1)

/-- The actual newly needed pairs, recorded over the finitely many rounds
that can contain a nonroot occurrence. -/
noncomputable def newNeededOrderPairs (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (old : List (List α)) : Finset (StrSym α × ℕ) :=
  (Finset.range (kappa S.length + 1)).biUnion
    (fun k => (newNeededOrderSymbolsAt lt S old k).image (fun A => (A, k)))

private theorem neededOrderRound_le_kappa {lt : ℕ → StrSym α → StrSym α → Prop}
    (orders : IsOrderFamily lt) {S : List α} {A : StrSym α} {k : ℕ}
    (needed : (A, k) ∈ neededPairs lt {S}) : k ≤ kappa S.length := by
  obtain ⟨_, _, _, X, member, nonsingle, present⟩ := needed
  have same : X = S := by simpa using member
  subst X
  change (level lt S (k - 1)).length ≠ 1 at nonsingle
  change A ∈ level lt S (k - 1) at present
  by_contra past
  have short := parse_level_final_short lt orders S (k := k - 1) (by omega)
  have positive := List.length_pos_of_mem present
  exact nonsingle (by omega)

theorem mem_newNeededOrderPairs {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    {S : List α} {old : List (List α)} {pair : StrSym α × ℕ} :
    pair ∈ newNeededOrderPairs lt S old ↔
      pair ∈ neededPairs lt {S} \ neededPairs lt (old : Multiset (List α)) := by
  rcases pair with ⟨A, k⟩
  constructor
  · intro found
    obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp found
    obtain ⟨B, new, same⟩ := Finset.mem_image.mp h
    exact same ▸ mem_newNeededOrderSymbolsAt.mp new
  · intro needed
    have fit := neededOrderRound_le_kappa orders needed.1
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr
      ⟨A, mem_newNeededOrderSymbolsAt.mpr needed, rfl⟩⟩

theorem coe_newNeededOrderPairs_eq (lt : ℕ → StrSym α → StrSym α → Prop) (orders : IsOrderFamily lt)
    (S : List α) (old : List (List α)) :
    (↑(newNeededOrderPairs lt S old) : Set (StrSym α × ℕ)) =
      neededPairs lt {S} \ neededPairs lt (old : Multiset (List α)) := by
  ext pair
  exact mem_newNeededOrderPairs orders

private theorem newNeededOrderPairs_card_le (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (old : List (List α)) (bound : ℕ)
    (perRound : ∀ k, (newNeededOrderSymbolsAt lt S old k).card ≤ bound) :
    (newNeededOrderPairs lt S old).card ≤ (kappa S.length + 1) * bound := by
  unfold newNeededOrderPairs
  simpa only [Finset.card_range] using (Finset.card_biUnion_le_card_mul
    (Finset.range (kappa S.length + 1))
    (fun k => (newNeededOrderSymbolsAt lt S old k).image (fun A => (A, k))) bound
    (fun k _ => Finset.card_image_le.trans (perRound k)))

private theorem lg_at_least_one (n : ℕ) : 1 ≤ lg (n : ℝ) := by
  unfold lg
  rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)

private theorem lg_monotone : Monotone lg := by
  intro a b order
  exact Real.logb_le_logb_of_le (by norm_num) ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left 2 a))
    (max_le_max_left 2 order)

private theorem kappa_plus_one_le (n : ℕ) : ((kappa n + 1 : ℕ) : ℝ) ≤ 21 * lg (n : ℝ) := by
  push_cast
  linarith [kappa_log_bound n, lg_at_least_one n]

/-- The number of newly needed order pairs for a concatenation is
logarithmic in the resulting text length, for every choice of the orders. -/
theorem newNeededPairs_concat_ncard_le (lt : ℕ → StrSym α → StrSym α → Prop)
    (orders : IsOrderFamily lt) (left right : List α) :
    ((neededPairs lt {left ++ right} \ neededPairs lt (↑[left, right] : Multiset (List α))).ncard : ℝ) ≤
      5523 * lg ((left ++ right).length : ℝ) := by
  have same := coe_newNeededOrderPairs_eq lt orders (left ++ right) [left, right]
  rw [← same, Set.ncard_coe_finset]
  have count := newNeededOrderPairs_card_le lt (left ++ right) [left, right] 263
    (newNeededOrderSymbolsAt_concat_card lt orders left right)
  have realCount : ((newNeededOrderPairs lt (left ++ right) [left, right]).card : ℝ) ≤
      ((kappa (left ++ right).length + 1 : ℕ) : ℝ) * 263 := by exact_mod_cast count
  linarith [kappa_plus_one_le (left ++ right).length]

private theorem neededPairs_two (lt : ℕ → StrSym α → StrSym α → Prop) (left right : List α) :
    neededPairs lt (↑[left, right] : Multiset (List α)) = neededPairs lt {left} ∪ neededPairs lt {right} := by
  ext ⟨A, k⟩
  constructor
  · rintro ⟨even, two, active, X, member, nonsingle, present⟩
    have either : X = left ∨ X = right := by simpa using member
    rcases either with rfl | rfl
    · exact Or.inl ⟨even, two, active, X, by simp, nonsingle, present⟩
    · exact Or.inr ⟨even, two, active, X, by simp, nonsingle, present⟩
  · rintro (⟨even, two, active, X, member, nonsingle, present⟩ |
      ⟨even, two, active, X, member, nonsingle, present⟩)
    · have same : X = left := by simpa using member
      exact ⟨even, two, active, X, by simp [same], nonsingle, present⟩
    · have same : X = right := by simpa using member
      exact ⟨even, two, active, X, by simp [same], nonsingle, present⟩

private theorem coe_splitNewNeededOrderPairs_eq (lt : ℕ → StrSym α → StrSym α → Prop)
    (orders : IsOrderFamily lt) (left right : List α) :
    (↑(newNeededOrderPairs lt left [left ++ right] ∪ newNeededOrderPairs lt right [left ++ right]) :
      Set (StrSym α × ℕ)) =
      neededPairs lt (↑[left, right] : Multiset (List α)) \ neededPairs lt {left ++ right} := by
  rw [neededPairs_two lt left right, Finset.coe_union,
    coe_newNeededOrderPairs_eq lt orders, coe_newNeededOrderPairs_eq lt orders, Multiset.coe_singleton]
  ext pair
  simp only [Set.mem_union, Set.mem_sdiff]
  tauto

/-- The union of newly needed order pairs for both outputs of a split is
logarithmic in the original text length. -/
theorem newNeededPairs_split_ncard_le (lt : ℕ → StrSym α → StrSym α → Prop)
    (orders : IsOrderFamily lt) (left right : List α) :
    ((neededPairs lt (↑[left, right] : Multiset (List α)) \ neededPairs lt {left ++ right}).ncard : ℝ) ≤
      5502 * lg ((left ++ right).length : ℝ) := by
  let old := [left ++ right]
  let leftPairs := newNeededOrderPairs lt left old
  let rightPairs := newNeededOrderPairs lt right old
  have same := coe_splitNewNeededOrderPairs_eq lt orders left right
  rw [← same, Set.ncard_coe_finset]
  have leftCount := newNeededOrderPairs_card_le lt left old 131
    (fun k => newNeededOrderSymbolsAt_fragment_card lt orders left (left ++ right) k 0
      (concat_left_fragment left right) (by simp))
  have rightCount := newNeededOrderPairs_card_le lt right old 131
    (fun k => newNeededOrderSymbolsAt_fragment_card lt orders right (left ++ right) k left.length
      (concat_right_fragment left right) (by simp))
  have total := (Finset.card_union_le leftPairs rightPairs).trans (Nat.add_le_add leftCount rightCount)
  have realCount : ((leftPairs ∪ rightPairs).card : ℝ) ≤
      ((kappa left.length + 1 : ℕ) : ℝ) * 131 + ((kappa right.length + 1 : ℕ) : ℝ) * 131 := by
    exact_mod_cast total
  have leftLg : lg (left.length : ℝ) ≤ lg ((left ++ right).length : ℝ) := by
    apply lg_monotone
    exact_mod_cast (show left.length ≤ (left ++ right).length by simp)
  have rightLg : lg (right.length : ℝ) ≤ lg ((left ++ right).length : ℝ) := by
    apply lg_monotone
    exact_mod_cast (show right.length ≤ (left ++ right).length by simp)
  linarith [kappa_plus_one_le left.length, kappa_plus_one_le right.length]

end OrderEditPairCountProof

theorem solution {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (orders : IsOrderFamily lt) (left right : List α) :
    (((neededPairs lt {left ++ right} \ neededPairs lt (↑[left, right] : Multiset (List α))).ncard : ℝ) ≤
      5523 * lg ((left ++ right).length : ℝ)) ∧
    (((neededPairs lt (↑[left, right] : Multiset (List α)) \ neededPairs lt {left ++ right}).ncard : ℝ) ≤
      5502 * lg ((left ++ right).length : ℝ)) := by
  exact ⟨OrderEditPairCountProof.newNeededPairs_concat_ncard_le lt orders left right,
    OrderEditPairCountProof.newNeededPairs_split_ncard_le lt orders left right⟩
