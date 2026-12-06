-- Prove2me | solution 1 for Tile.Construction.Passes.Out.FanOutEven.even_owned_inv
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:10:16.671924+00:00
-- url     : https://prove2.me/submissions/51664fd4-b72d-4734-a879-cec70eaac526

import Definitions.hex_e9.hex_a9.Def_Tile_Construction_Select_Confine
import Definitions.hex_7d.hex_39.Def_Tile_Construction_Orientation_CertSelNativeProved
import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Theorems.hex_3a.hex_b2.Thm_Tile_Construction_Select_SpellInj_spellInjU
import Theorems.hex_d9.hex_c0.Thm_Tile_Construction_Select_StoreSpelling_launch_noKeyed
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.DecimalOrderWeight
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalOrderWeight

theorem wcount_append (f : Nat → Nat) :
    ∀ l l' : List Nat, wcount f (l ++ l') = wcount f l + wcount f l'
  | [], _ => by simp only [List.nil_append, wcount, Nat.zero_add]
  | _ :: l, l' => by
      simp only [List.cons_append, wcount, wcount_append f l l', Nat.add_assoc]

/-- The weighted count of a concatenation over `0, …, m - 1`. -/
theorem wcount_flatMap_range (f : Nat → Nat) (g : Nat → List Nat) :
    ∀ m, wcount f ((List.range m).flatMap g) = rsum (fun d => wcount f (g d)) m
  | 0 => by simp only [List.range_zero, List.flatMap_nil, wcount, rsum]
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, wcount_append, wcount_flatMap_range f g m]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rsum]

/-- Telescoping, in additive form. -/
theorem rsum_telescope (S A : Nat → Nat) (h : ∀ d, S d + A d = A (d + 1)) :
    ∀ m, rsum S m + A 0 = A m
  | 0 => by simp only [rsum, Nat.zero_add]
  | m + 1 => by
      have ih := rsum_telescope S A h m
      have hm := h m
      simp only [rsum]
      omega

theorem rsum_succ' (g : Nat → Nat) :
    ∀ m, rsum g (m + 1) = g 0 + rsum (fun k => g (k + 1)) m
  | 0 => by simp only [rsum, Nat.zero_add, Nat.add_zero]
  | m + 1 => by
      have ih := rsum_succ' g m
      simp only [rsum] at ih ⊢
      omega

theorem rsum_four (g : Nat → Nat) : rsum g 4 = 0 + g 0 + g 1 + g 2 + g 3 := rfl

theorem rsum_one (g : Nat → Nat) : rsum g 1 = 0 + g 0 := rfl

theorem prefixW_succ (f : Nat → Nat) {N n : Nat} (h : n ≤ N) :
    prefixW f N (n + 1) = prefixW f N n + f n := by
  simp only [prefixW, Nat.min_eq_left (show n + 1 ≤ N + 1 by omega),
    Nat.min_eq_left (show n ≤ N + 1 by omega), rsum]

theorem prefixW_top (f : Nat → Nat) {N x : Nat} (h : N < x) :
    prefixW f N x = rsum f (N + 1) := by
  simp only [prefixW, Nat.min_eq_right (show N + 1 ≤ x by omega)]

theorem mul_ten_pow (a k : Nat) : a * 10 ^ (k + 1) = 10 * a * 10 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, ← Nat.mul_assoc, Nat.mul_comm a 10]

theorem ten_mul_succ (n : Nat) : 10 * (n + 1) = 10 * n + 10 := by omega

theorem one_le_ten_pow : ∀ k : Nat, 1 ≤ 10 ^ k
  | 0 => Nat.le_of_eq (Nat.pow_zero 10).symm
  | k + 1 => by
      have ih := one_le_ten_pow k
      rw [Nat.pow_succ]
      omega

theorem lt_mul_ten_pow {N n : Nat} (h : N < n) (k : Nat) : N < n * 10 ^ k := by
  have hm := Nat.mul_le_mul_left n (one_le_ten_pow k)
  rw [Nat.mul_one] at hm
  exact Nat.lt_of_lt_of_le h hm

section Order

variable (F : Nat → Nat → Nat → List Nat)

/-- **The weighted count of the order started at `n`**: the weights of the intervals
`[n 10^k, (n + 1) 10^k)`, `k < fuel`, cut at `N`. -/
theorem wcount_from (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) :
    ∀ fuel n, wcount f (F N fuel n) + rsum (fun k => prefixW f N (n * 10 ^ k)) fuel =
      rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) fuel
  | 0, _ => by simp only [hF0, wcount, rsum, Nat.zero_add]
  | fuel + 1, n => by
      by_cases h : n ≤ N
      · rw [hFs, if_pos h]
        simp only [wcount]
        rw [wcount_flatMap_range]
        have htel : rsum (fun d => wcount f (F N fuel (10 * n + d))) 10 +
            rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel =
              rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel :=
          rsum_telescope (fun d => wcount f (F N fuel (10 * n + d)))
            (fun d => rsum (fun k => prefixW f N ((10 * n + d) * 10 ^ k)) fuel)
            (fun d => by
              have hd := wcount_from hF0 hFs f N fuel (10 * n + d)
              rw [show 10 * n + d + 1 = 10 * n + (d + 1) by omega] at hd
              exact hd) 10
        have h0 : rsum (fun k => prefixW f N (n * 10 ^ k)) (fuel + 1) =
            prefixW f N n + rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one, Nat.add_zero]
          simp only [mul_ten_pow]
        have h1 : rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) (fuel + 1) =
            prefixW f N (n + 1) + rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one]
          simp only [mul_ten_pow, ten_mul_succ]
        rw [h0, h1, prefixW_succ f h]
        omega
      · rw [hFs, if_neg h]
        simp only [wcount, Nat.zero_add]
        congr 1
        funext k
        rw [prefixW_top f (lt_mul_ten_pow (Nat.lt_of_not_le h) k),
          prefixW_top f (lt_mul_ten_pow (show N < n + 1 by omega) k)]

/-- **The weighted count of the whole order**: every number `1, …, N` once, for `N < 10000`. -/
theorem wcount_order (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) (hN : N < 10000) :
    wcount f ((List.range 9).flatMap (fun d => F N 4 (d + 1))) + f 0 = rsum f (N + 1) := by
  rw [wcount_flatMap_range]
  have htel : rsum (fun d => wcount f (F N 4 (d + 1))) 9 +
      rsum (fun k => prefixW f N ((0 + 1) * 10 ^ k)) 4 =
        rsum (fun k => prefixW f N ((9 + 1) * 10 ^ k)) 4 :=
    rsum_telescope (fun d => wcount f (F N 4 (d + 1)))
      (fun d => rsum (fun k => prefixW f N ((d + 1) * 10 ^ k)) 4)
      (fun d => wcount_from F hF0 hFs f N 4 (d + 1)) 9
  rw [rsum_four, rsum_four] at htel
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at htel
  have hp1 : prefixW f N 1 = 0 + f 0 := by
    rw [prefixW, Nat.min_eq_left (show 1 ≤ N + 1 by omega), rsum_one]
  have hpT : prefixW f N 10000 = rsum f (N + 1) := prefixW_top f hN
  omega

end Order

theorem gapW_eq_one {us : List Nat} {m : Nat} (h : us.contains m = false) : gapW us m = 1 := by
  unfold gapW
  rw [h]
  exact if_pos rfl

theorem gapW_eq_zero {us : List Nat} {m : Nat} (h : us.contains m = true) : gapW us m = 0 := by
  unfold gapW
  rw [h]
  exact if_neg Bool.false_ne_true

theorem length_filter_gap (us : List Nat) :
    ∀ l : List Nat, (l.filter (fun n => !us.contains n)).length = wcount (gapW us) l
  | [] => by simp only [List.filter_nil, List.length_nil, wcount]
  | m :: l => by
      have ih := length_filter_gap us l
      cases hc : us.contains m
      · have hp : (!us.contains m) = true := by simp only [hc, Bool.not_false]
        rw [List.filter_cons, if_pos hp, List.length_cons, ih, wcount, gapW_eq_one hc]
        omega
      · have hp : ¬ (!us.contains m) = true := by
          simp only [hc, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
        rw [List.filter_cons, if_neg hp, ih, wcount, gapW_eq_zero hc, Nat.zero_add]

theorem gapW_off {u₁ u₂ u₃ u₄ m : Nat} (h₁ : m ≠ u₁) (h₂ : m ≠ u₂) (h₃ : m ≠ u₃)
    (h₄ : m ≠ u₄) : gapW [u₁, u₂, u₃, u₄] m = 1 := by
  apply gapW_eq_one
  rw [Bool.eq_false_iff]
  intro hc
  have hm := List.contains_iff_mem.mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

theorem gapW_on {u₁ u₂ u₃ u₄ m : Nat} (h : m = u₁ ∨ m = u₂ ∨ m = u₃ ∨ m = u₄) :
    gapW [u₁, u₂, u₃, u₄] m = 0 := by
  apply gapW_eq_zero
  apply List.contains_iff_mem.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact h

theorem rsum_ones (g : Nat → Nat) (a : Nat) :
    ∀ b, (∀ k, k < b → g (a + k) = 1) → rsum g (a + b) = rsum g a + b
  | 0, _ => by simp only [Nat.add_zero]
  | b + 1, h => by
      have ih := rsum_ones g a b (fun k hk => h k (by omega))
      have hb := h b (by omega)
      rw [show a + (b + 1) = a + b + 1 from (Nat.add_assoc a b 1).symm]
      simp only [rsum]
      omega

theorem rsum_zero_step (g : Nat → Nat) (a : Nat) (h : g a = 0) : rsum g (a + 1) = rsum g a := by
  simp only [rsum, h, Nat.add_zero]

/-- The numbers below `M` off four numbers `0 < u₁ < u₂ < u₃ < u₄ < M`. -/
theorem rsum_gaps (u₁ u₂ u₃ u₄ M : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃)
    (h₃₄ : u₃ < u₄) (h₄ : u₄ < M) : rsum (gapW [u₁, u₂, u₃, u₄]) M = M - 4 := by
  have r0 : rsum (gapW [u₁, u₂, u₃, u₄]) 0 = 0 := by simp only [rsum]
  have s0 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) 0 u₁
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z1 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₁ (gapW_on (Or.inl rfl))
  have s1 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₁ + 1) (u₂ - u₁ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z2 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₂ (gapW_on (Or.inr (Or.inl rfl)))
  have s2 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₂ + 1) (u₃ - u₂ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z3 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₃ (gapW_on (Or.inr (Or.inr (Or.inl rfl))))
  have s3 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₃ + 1) (u₄ - u₃ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z4 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₄ (gapW_on (Or.inr (Or.inr (Or.inr rfl))))
  have s4 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₄ + 1) (M - u₄ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  rw [Nat.zero_add] at s0
  rw [show u₁ + 1 + (u₂ - u₁ - 1) = u₂ by omega] at s1
  rw [show u₂ + 1 + (u₃ - u₂ - 1) = u₃ by omega] at s2
  rw [show u₃ + 1 + (u₄ - u₃ - 1) = u₄ by omega] at s3
  rw [show u₄ + 1 + (M - u₄ - 1) = M by omega] at s4
  omega

/-- **The order with four numbers removed** has `N - 4` entries. -/
theorem filter_length (F : Nat → Nat → Nat → List Nat) (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (N : Nat) (hN : N < 10000) (u₁ u₂ u₃ u₄ : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂)
    (h₂₃ : u₂ < u₃) (h₃₄ : u₃ < u₄) (h₄ : u₄ ≤ N) :
    (((List.range 9).flatMap (fun d => F N 4 (d + 1))).filter
      (fun n => !([u₁, u₂, u₃, u₄].contains n))).length = N - 4 := by
  rw [length_filter_gap]
  have h1 := wcount_order F hF0 hFs (gapW [u₁, u₂, u₃, u₄]) N hN
  have h2 := rsum_gaps u₁ u₂ u₃ u₄ (N + 1) h₀ h₁₂ h₂₃ h₃₄ (by omega)
  have h3 : gapW [u₁, u₂, u₃, u₄] 0 = 1 := gapW_off (by omega) (by omega) (by omega) (by omega)
  omega

end Tile.Construction.Family.DecimalOrderWeight



end

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

/-- The bounded substring check excludes every valid UTF-8 match position. -/
theorem noMatchRange_sound (s pattern : String) (hp : pattern ≠ "") (lo hi : Nat)
    (check : NoMatchRange s pattern lo hi) (p : s.toSlice.Pos)
    (hlo : lo ≤ p.offset.byteIdx) (hhi : p.offset.byteIdx < hi) :
    ¬ MatchesAt pattern p := by
  intro hm
  obtain ⟨q, hq⟩ := matchesAt_iff_exists_isLongestMatchAt.mp hm
  have hoff := ForwardStringSearcher.offset_of_isLongestMatchAt hp hq
  have heq := (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mp hq
  have hbound : p.offset.byteIdx < s.utf8ByteSize + 1 := by
    have h := p.le_endPos
    simp only [Slice.Pos.le_iff, Pos.Raw.le_iff, Slice.offset_endPos,
      Slice.byteIdx_rawEndPos, String.utf8ByteSize_toSlice] at h
    omega
  apply check ⟨p.offset.byteIdx, hbound⟩ hlo hhi
  simpa [hoff] using heq

/-- Replacing an absent nonempty pattern leaves a nonempty literal unchanged. -/
theorem replace_of_noMatch (s pattern replacement : String) (hp : pattern ≠ "")
    (hs : 0 < s.utf8ByteSize) (check : NoMatchRange s pattern 0 s.utf8ByteSize) :
    s.replace pattern replacement = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro p _ hhi
      apply noMatchRange_sound s pattern hp 0 s.utf8ByteSize check p (Nat.zero_le _)
      simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
    · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

theorem replace_of_oneMatch_raw (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText := by
  obtain ⟨p, q, hpre, hpost, before, after, matchBytes, prefix_eq, suffix_eq⟩ := cert
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos p, .matched p q, .rejected q s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · intro x _ hhi
      apply noMatchRange_sound s pattern hp 0 p.offset.byteIdx before x (Nat.zero_le _)
      exact hhi
    · apply IsValidSearchFrom.matched
      · apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
        simpa using matchBytes
      · apply IsValidSearchFrom.mismatched hpost
        · intro x hlo hhi
          apply noMatchRange_sound s pattern hp q.offset.byteIdx s.utf8ByteSize after x hlo
          simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
        · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [prefix_eq, suffix_eq, String.append_assoc]

/-- One source substitution, stated only through its semantic certificate. -/
theorem replace_of_oneMatch (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText :=
  replace_of_oneMatch_raw s pattern replacement beforeText afterText hp cert

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Construction.Select.Side
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- A row predicate survives an overwrite when it holds for the new row. -/
theorem all_set (p : List (Bool × Nat) → Bool) (t : List (List (Bool × Nat)))
    (index : Nat) (row : List (Bool × Nat))
    (ht : t.all p = true) (hr : p row = true) :
    (t.set index row).all p = true := by
  induction t generalizing index with
  | nil => simp
  | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ht
      cases index with
      | zero =>
          change (row :: tail).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using And.intro hr ht.2
      | succ index =>
          change (head :: tail.set index row).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using
            And.intro ht.1 (ih index ht.2)

/-- Every overwrite preserves a row predicate certified for each replacement. -/
theorem setRows_all (p : List (Bool × Nat) → Bool)
    (t : List (List (Bool × Nat))) (rows : List (Nat × List (Bool × Nat)))
    (ht : t.all p = true) (hr : rows.all (fun row => p row.2) = true) :
    (setRows t rows).all p = true := by
  induction rows generalizing t with
  | nil => exact ht
  | cons row rows ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hr
      change (setRows (t.set row.1 row.2) rows).all p = true
      exact ih _ (all_set p t row.1 row.2 ht hr.1) hr.2

/-- Side-digit changes preserve any row property shared by the base and the
six replacement rows, without inspecting the generated table. -/
theorem optTable_all (p : List (Bool × Nat) → Bool)
    (base : List (List (Bool × Nat))) (d : Nat)
    (hb : base.all p = true)
    (hzero : bit0Rows.all (fun row => p row.2) = true)
    (hone : bit1Rows.all (fun row => p row.2) = true) :
    (optTable base d).all p = true := by
  have hzero' : (if d % 2 = 1 then bit0Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hzero
    · rfl
  have hone' : (if d / 2 % 2 = 1 then bit1Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hone
    · rfl
  unfold optTable
  exact setRows_all p _ _ (setRows_all p base _ hb hzero') hone'

end Tile.Construction.Select.Select.BFSide



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.EvenCodebookAscii
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ECodebook

open Tile.Checker.IndexTree

theorem utf8Encode_data_toList (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  rw [List.utf8Encode, List.data_toByteArray, List.toList_toArray]

/-- **Transfer.** A successful ASCII decode of the UTF-8 bytes of `l` returns `l`. -/
theorem asciiDecode_flatMap :
    ∀ (l cs : List Char), asciiDecode (l.flatMap String.utf8EncodeChar) = some cs → l = cs
  | [], cs, h => by
      simp only [List.flatMap_nil, asciiDecode, Option.some.injEq] at h
      exact h
  | c :: l, cs, h => by
      rw [List.flatMap_cons] at h
      unfold String.utf8EncodeChar at h
      dsimp only at h
      split_ifs at h with h1 h2 h3
      · simp only [List.cons_append, List.nil_append, asciiDecode] at h
        have hlt : (UInt8.ofNat c.val.toNat).toNat < 128 := by
          rw [UInt8.toNat_ofNat']
          omega
        rw [if_pos hlt] at h
        obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [asciiDecode_flatMap l cs' hcs']
        have hn : (UInt8.ofNat c.val.toNat).toNat = c.toNat := by
          rw [UInt8.toNat_ofNat', Char.toNat_val]
          rw [← Char.toNat_val]
          omega
        rw [hn, Char.ofNat_toNat]
      all_goals
        simp only [List.cons_append, asciiDecode] at h
        rw [if_neg (by rw [UInt8.toNat_ofNat']; omega)] at h
        cases h

theorem asciiDecode_toList (s : String) (cs : List Char)
    (h : asciiDecode s.toByteArray.data.toList = some cs) : s.toList = cs := by
  rw [← String.utf8Encode_toList, utf8Encode_data_toList] at h
  exact asciiDecode_flatMap _ _ h

end Tile.Construction.Prefix.Q6ECodebook



end

-- source: Tile.Construction.Family.SelectSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectSpelling

open Tile.Checker (LocatedTree)

open Tile.Checker.CBPDescriptor (Template Private)

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The size of the positive order, from its rule (`Tile.Construction.Family.DecimalOrderWeight.filter_length`): the decimal
order lists `1, …, 2903` once each, and the four unused numbers are removed. -/
theorem stationPositiveQOrder_size : stationPositiveQOrder.size = 2899 := by
  have h := Tile.Construction.Family.DecimalOrderWeight.filter_length decimalOrderFrom
    (fun _ _ => by simp only [decimalOrderFrom]) (fun _ _ _ => by simp only [decimalOrderFrom])
    2903 (by omega) 1314 2549 2701 2841 (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [stationPositiveQOrder, usedQOrder, decimalOrder, unusedQ, List.size_toArray,
    List.length_map]
  exact h

theorem stationStateNames_size : stationStateNames.size = 2904 := by
  simp [stationStateNames, stationPositiveQOrder_size]

end Tile.Construction.Family.SelectSpelling



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- **Exactly one match.** If no match of `pat` starts in `A` or in `B`, then
`(A ++ (pat ++ B)).replace pat r = A ++ (r ++ B)`. -/
theorem replace_one (A pat B r : String) (hpat : pat ≠ "")
    (hA0 : 0 < A.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize)
    (hA : NoStartIn A pat) (hB : NoStartIn B pat) :
    (A ++ (pat ++ B)).replace pat r = A ++ (r ++ B) := by
  let s := (A ++ (pat ++ B)).toSlice
  have he : s.copy = A ++ (pat ++ B) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ B := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < A.utf8ByteSize
    exact hA0
  have hpost : finish < s.endPos := by
    change (A ++ pat).utf8ByteSize < (A ++ (pat ++ B)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ B).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (A ++ pat).toByteArray ++ B.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ B).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq hqe
    have hqi : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hqe' : q.offset.byteIdx < (A ++ pat).toByteArray.size + B.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ (pat ++ B)).utf8ByteSize := hqe
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s B _ hB _ q hqi hqe'
    intro i hi
    rw [key1, getElem?_pos ((A ++ pat).toByteArray ++ B.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos B.toByteArray i hi, ByteArray.getElem_append_right (by omega)]
    congr 2
    omega
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (A ++ (pat ++ B)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq]

/-- **No match.** -/
theorem replace_none (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoStartIn s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      apply noMatch_of_noStartIn pat hpat s.toSlice s 0 hn _ q (Nat.zero_le _)
        (by simp only [String.size_toByteArray]; omega)
      intro i hi
      rw [String.copy_toSlice, Nat.zero_add]
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- Kept prefix of a search (the kept-prefix part of the `Tile.Construction.Return.RetReplacePrefix`
argument). -/
theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, slice_concat]

/-- A search with no match in `[pos, bound)` and a match `[bound, finish)` renders the slice
`[pos, bound)`, then the replacement, then the rendering of a valid search from `finish`. -/
theorem output_hit (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound finish : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q)
    (hm : IsLongestMatchAt pat bound finish) :
    ∃ ys, IsValidSearchFrom pat finish ys ∧
      output r xs = (s.slice pos bound hb).copy ++ (r ++ output r ys) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact False.elim ((Std.not_lt_of_ge finish.le_endPos) hm.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    have hbf : b = finish := hab.eq hm
    subst hbf
    refine ⟨xs, hv, ?_⟩
    simp [output, chunk]
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨ys, hys, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨ys, hys, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      exact False.elim (hnom bound hb hlt hm.matchesAt)

/-- **Prefix kept.** No match starts in `p`, so every replacement keeps `p`. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
    rw [he, String.toByteArray_append]
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < p.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s p 0 hn _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key, Nat.zero_add,
      getElem?_pos (p.toByteArray ++ tail.toByteArray) i (by rw [ByteArray.size_append]; omega),
      getElem?_pos p.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨rest, hr⟩ := keep_from pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Hit, then prefix kept.** No match starts in `A`; `pat` follows; no match starts in `Q`.
The rendering is `A`, the replacement, then `Q` and an unknown remainder. -/
theorem replace_hit_keep (A pat Q T r : String) (hpat : pat ≠ "")
    (hA : NoStartIn A pat) (hQ : NoStartIn Q pat) :
    ∃ T', (A ++ (pat ++ (Q ++ T))).replace pat r = A ++ (r ++ (Q ++ T')) := by
  let s := (A ++ (pat ++ (Q ++ T))).toSlice
  have he : s.copy = A ++ (pat ++ (Q ++ T)) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ (Q ++ T) := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have he'' : s.copy = ((A ++ pat) ++ Q) ++ T := he'.trans (String.append_assoc ..).symm
  let bound2 := Slice.Pos.ofEqAppend he''
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hfb : finish ≤ bound2 := by
    change (A ++ pat).utf8ByteSize ≤ (A ++ pat ++ Q).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = ((A ++ pat) ++ Q).toByteArray ++ T.toByteArray := by
    rw [he'', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < bound2 → ¬ MatchesAt pat q := by
    intro q hq hq2
    have hlo : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hhi : q.offset.byteIdx < (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ pat ++ Q).utf8ByteSize := hq2
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s Q _ hQ _ q hlo hhi
    intro i hi
    have hsz : ((A ++ pat) ++ Q).toByteArray.size =
        (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      simp [String.toByteArray_append, ByteArray.size_append]
    rw [key1, getElem?_pos (((A ++ pat) ++ Q).toByteArray ++ T.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos Q.toByteArray i hi, ByteArray.getElem_append_left (by omega)]
    simp only [String.toByteArray_append]
    rw [ByteArray.getElem_append_right (by simp)]
    congr 2
    simp
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨ys, hys, hout⟩ := output_hit pat r hpat s s.startPos bound finish _ hv
    (Slice.Pos.startPos_le _) hno1 hm
  obtain ⟨T', hT'⟩ := keep_from pat r hpat s finish bound2 ys hys hfb hno2
  refine ⟨T', ?_⟩
  have hQ' : (s.slice finish bound2 hfb).copy = Q := by
    have hh := slice_concat s s.startPos finish bound2 (Slice.Pos.startPos_le _) hfb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he'').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq] at hh
    exact (String.append_right_inj (A ++ pat)).mp hh
  rw [replace_of_certificate _ pat r hpat _ hv, hout, hT', hQ', Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreSpellingGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

/-- A string whose character list has `pre` as a prefix begins with `pre`. -/
theorem prefix_of_isPrefixOf {s : String} {cs pre : List Char} (ht : s.toList = cs)
    (h : pre.isPrefixOf cs = true) : ∃ R, s = String.ofList pre ++ R := by
  obtain ⟨R, hR⟩ := List.isPrefixOf_iff_prefix.mp h
  refine ⟨String.ofList R, ?_⟩
  apply String.toList_injective
  rw [ht, ← hR]
  simp [String.toList_append]

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

theorem withTable_extras : (D.withTable kt ot).extras = D.extras := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Fan.OutLauncherSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutLauncherSpelling

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

theorem spell_launch (q : Bool) : spell (.bfLaunch q) = launchText q := by
  cases q <;> rfl

theorem launch_noFan (q : Bool) (replacement : String) :
    (launchText q).replace "FAN0" replacement = launchText q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · cases q <;> decide
  · cases q <;> decide +kernel

theorem template_launch (q : Bool) :
    (launchTemplate q).replace "{0}" "H.out" = launchText q := by
  let s := launchTemplate q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨38⟩ (by cases q <;> decide)
  let r : s.toSlice.Pos := s.toSlice.pos ⟨41⟩ (by cases q <;> decide)
  let before := if q then "c43-r1-BF0:north[north17[base,lo[o,o:k"
    else "c43-r1-BF0:north[north17[base,lo[e,e:k"
  have cert : OneMatchCert s "{0}" before ",3]]]" :=
    ⟨p, r, by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  have h := replace_of_oneMatch s "{0}" "H.out" before ",3]]]" (by decide) cert
  rw [h]
  cases q <;> decide +kernel

theorem launch_header (q : Bool) (replacement : String) :
    (launchText q).replace "BF0" replacement =
      "c43-r1-" ++ replacement ++ launchTail q := by
  let s := launchText q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨7⟩ (by cases q <;> decide)
  let r : s.toSlice.Pos := s.toSlice.pos ⟨10⟩ (by cases q <;> decide)
  have cert : OneMatchCert s "BF0" "c43-r1-" (launchTail q) :=
    ⟨p, r, by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  exact replace_of_oneMatch s "BF0" replacement "c43-r1-" (launchTail q) (by decide) cert

theorem side_noFup (side : Fin 4) (q : Bool) (replacement : String) :
    (sideText side q).replace "FUP0" replacement = sideText side q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · fin_cases side <;> cases q <;> decide
  · fin_cases side <;> cases q <;> decide +kernel

theorem launch_template_lookup (q : Bool) :
    (if q then Tile.Construction.Family.SelectSpelling.oddTemplates else
                Tile.Construction.Family.SelectSpelling.evenTemplates)[5]? =
      some (1, false, launchTemplate q) := by
  cases q <;> decide +kernel

theorem launch_station_lookup :
    Tile.Construction.Family.SelectSpelling.stationNames[1]? = some "H.out" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames,
      Tile.Construction.Family.SelectSpelling.stationStateNames]
  rw [Array.getElem?_map, Array.getElem?_append_left (by decide)]
  rfl

attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
      Tile.Construction.Family.SelectSpelling.oddPrivate

/-- OUT's native template 5 at station 1 spells the source BF launch label. -/
theorem nativeSpell_launch (q : Bool) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? q (5, [1]) =
        some (spell (.bfLaunch q)) := by
  rw [spell_launch]
  simp only [Tile.Construction.Family.SelectSpelling.nativeSpell?, launch_template_lookup]
  simp only [Bool.false_eq_true, ↓reduceIte, launch_station_lookup]
  exact congrArg some (template_launch q)

/-- The two source renderers agree on the shared BF launch constructor for
all four sides and both parities. -/
theorem labelName_launch (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q) =
      Tile.Construction.Family.SelectSpelling.spell side (q, (5, [1])) := by
  simp only [Tile.Construction.Passes.Fan.String.labelName, spell_launch,
      Tile.Construction.Passes.Fan.String.sideSpell, launch_noFan,
    Tile.Construction.Family.SelectSpelling.spell, nativeSpell_launch, Option.getD_some,
    Tile.Construction.Family.SelectSpelling.sideSpell]
  simp only [launch_header]
  change sideText side q = (sideText side q).replace "FUP0" ("FUP" ++ toString side.val)
  exact (side_noFup side q _).symm

end Tile.Construction.Passes.Fan.OutLauncherSpelling



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

/-- A station name carries no `{`, `B` or `F` byte. -/
theorem stateText_noByte (s : StateName) :
    NoByte 123 s.text ∧ NoByte 66 s.text ∧ NoByte 70 s.text := by
  cases s with
  | q n =>
    exact ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
      NoByte.append (by decide) (noByte_toString 66 (by decide) n),
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)⟩
  | sel | al | pa | out => exact ⟨by decide, by decide, by decide⟩

/-- Two lists with prefix-incomparable heads are different. -/
theorem prefix_contra {a b c d : List Char} (h : a ++ b = c ++ d) (h1 : ¬ a <+: c)
    (h2 : ¬ c <+: a) : False := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hc, -⟩ | ⟨c', ha, -⟩
  · exact h1 ⟨a', hc.symm⟩
  · exact h2 ⟨c', ha.symm⟩

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem noStartIn_append' {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoStartIn p pat) (hq : NoByte b q) :
    NoStartIn (p ++ q) pat :=
  noStartIn_append h0 hp (hb ▸ hq)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

theorem h0P0 : 0 < "{0}".toByteArray.size := by decide

theorem hbP0 : "{0}".toByteArray[0]'h0P0 = 123 := by decide

theorem h0P1 : 0 < "{1}".toByteArray.size := by decide

theorem hbP1 : "{1}".toByteArray[0]'h0P1 = 123 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

/-- A prefix with no start of `BF0` or `FUP0` is kept. -/
theorem side_keep (d : Fin 4) (P R : String) (hB : NoStartIn P "BF0")
    (hF : NoStartIn P "FUP0") : ∃ R', sideSpell d (P ++ R) = P ++ R' := by
  unfold sideSpell
  obtain ⟨R1, h1⟩ := replace_keep P R "BF0" ("BF" ++ toString d.val) (by decide) hB
  rw [h1]
  exact replace_keep P R1 "FUP0" _ (by decide) hF

/-- `c43-r1-BF0` and a head `Q` without `B`, `F`: the side changes and the head is kept. -/
theorem side_bf (d : Fin 4) (Q R : String) (hB : NoByte 66 Q) (hF : NoByte 70 Q) :
    ∃ R', sideSpell d ("c43-r1-BF0" ++ Q ++ R) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold sideSpell
  have e : "c43-r1-BF0" ++ Q ++ R = "c43-r1-" ++ ("BF0" ++ (Q ++ R)) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide]
    simp only [String.append_assoc]
  rw [e]
  obtain ⟨T1, h1⟩ := replace_hit_keep "c43-r1-" "BF0" Q R ("BF" ++ toString d.val) (by decide)
    (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF hB)
  rw [h1]
  have e2 : "c43-r1-" ++ (("BF" ++ toString d.val) ++ (Q ++ T1)) =
      ("c43-r1-" ++ ("BF" ++ toString d.val) ++ Q) ++ T1 := by
    simp only [String.append_assoc]
  rw [e2]
  exact replace_keep _ T1 "FUP0" _ (by decide)
    (noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) hF)

/-- `c43-r1-FUP0`: the side changes, keeping `c43-r1-F`. -/
theorem side_fup (d : Fin 4) (R : String) :
    ∃ R', sideSpell d ("c43-r1-FUP0" ++ R) = "c43-r1-F" ++ R' := by
  unfold sideSpell
  obtain ⟨R1, h1⟩ := replace_keep "c43-r1-FUP0" R "BF0" ("BF" ++ toString d.val) (by decide)
    (by decide +kernel)
  rw [h1]
  have e : "c43-r1-FUP0" ++ R1 = "c43-r1-" ++ ("FUP0" ++ ("" ++ R1)) := by
    rw [show ("c43-r1-FUP0" : String) = "c43-r1-" ++ "FUP0" by decide]
    simp only [String.append_assoc, String.empty_append]
  rw [e]
  obtain ⟨T1, h2⟩ := replace_hit_keep "c43-r1-" "FUP0" "" R1 ("FUP" ++ toString d.val)
    (by decide) (by decide +kernel) (by decide +kernel)
  rw [h2]
  refine ⟨"UP" ++ toString d.val ++ T1, ?_⟩
  rw [show ("c43-r1-F" : String) = "c43-r1-" ++ "F" by decide,
    show ("FUP" : String) = "F" ++ "UP" by decide]
  simp only [String.append_assoc, String.empty_append]

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

/-- What `nativeSpell?` can return. -/
theorem nativeSpell_some (odd : Bool) (l : Label) (v : String) (h : nativeSpell? odd l = some v) :
    (∃ (ar : Nat) (km : Bool) (t : String),
      (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, t) ∧
      ((ar = 0 ∧ v = t) ∨ (ar = 1 ∧ ∃ x : String, v = t.replace "{0}" x) ∨
        (ar = 2 ∧ ∃ x y : String, (km = false → x ∈ stationNames ∧ y ∈ stationNames) ∧
          v = (t.replace "{0}" x).replace "{1}" y))) ∨
    (∃ j : Nat, (if odd then oddPrivate else evenPrivate)[j]? = some v) := by
  unfold nativeSpell? at h
  generalize (if odd then oddTemplates else evenTemplates) = T at h ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P at h ⊢
  dsimp only at h
  split at h
  · rename_i ar km t ht
    left
    refine ⟨ar, km, t, ht, ?_⟩
    split at h
    · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, -, hx⟩ := h
      exact Or.inr (Or.inl ⟨rfl, x, (Option.some.inj hx).symm⟩)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, hv⟩ := h
      refine Or.inr (Or.inr ⟨rfl, x, y, fun hk => ?_, (Option.some.inj hv).symm⟩)
      subst hk
      simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
      exact ⟨Array.mem_of_getElem? hx, Array.mem_of_getElem? hy⟩
    · cases h
  · right
    split at h
    · exact ⟨_, h⟩
    · cases h

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellHead
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

/-- `nativeSpell?` at a template class returns one of its three substitution forms. -/
theorem nativeSpell_of_template (odd : Bool) (l : Label) (e : Nat × Bool × String) (v : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some e)
    (h : nativeSpell? odd l = some v) :
    v = e.2.2 ∨ (∃ x : String, v = e.2.2.replace "{0}" x) ∨
      ∃ x y : String, v = (e.2.2.replace "{0}" x).replace "{1}" y := by
  unfold nativeSpell? at h
  generalize (if odd then oddTemplates else evenTemplates) = T at h ht
  generalize (if odd then oddPrivate else evenPrivate) = P at h
  dsimp only at h
  rw [ht] at h
  obtain ⟨ar, km, t⟩ := e
  dsimp only at h ⊢
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, hx⟩ := h
    exact Or.inr (Or.inl ⟨x, (Option.some.inj hx).symm⟩)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, hv⟩ := h
    exact Or.inr (Or.inr ⟨x, y, (Option.some.inj hv).symm⟩)
  · cases h

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.ReachTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReachTable

open Tile.Construction.Select.Select

/-- A row of `D` comes from an option of its source state. -/
theorem row_opt (D : Data) (r : Row) (hr : r ∈ D.rows) :
    ∃ o ∈ D.opts r.s r.b, r.t = o.2 := by
  unfold Data.rows at hr
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  obtain ⟨s, -, b, -, o, ho, rfl⟩ := hr
  exact ⟨o, ho, rfl⟩

theorem slots_BF1e : BF1e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem slots_BF2e : BF2e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem slots_BF3e : BF3e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem keyTable_BF1e : BF1e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem keyTable_BF2e : BF2e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem keyTable_BF3e : BF3e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem n_BF1e : BF1e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem n_BF2e : BF2e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem n_BF3e : BF3e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem extras_BF1e : BF1e.data.extras = BF.data.extras := by
  simp only [BF1e.data, BF.data, BF1e.extras, BF.extras, BF1e.guardTile, BF.guardTile,
    BF1e.headALIGN, BF.headALIGN, BF1e.headPACE, BF.headPACE, BF1e.headFUP, BF.headFUP,
    BF1e.headbterm, BF.headbterm]

theorem extras_BF2e : BF2e.data.extras = BF.data.extras := by
  simp only [BF2e.data, BF.data, BF2e.extras, BF.extras, BF2e.guardTile, BF.guardTile,
    BF2e.headALIGN, BF.headALIGN, BF2e.headPACE, BF.headPACE, BF2e.headFUP, BF.headFUP,
    BF2e.headbterm, BF.headbterm]

theorem extras_BF3e : BF3e.data.extras = BF.data.extras := by
  simp only [BF3e.data, BF.data, BF3e.extras, BF.extras, BF3e.guardTile, BF.guardTile,
    BF3e.headALIGN, BF.headALIGN, BF3e.headPACE, BF.headPACE, BF3e.headFUP, BF.headFUP,
    BF3e.headbterm, BF.headbterm]

/-- A row property survives an overwrite when it holds for the new row. -/
theorem optRows_all_set (p : List (Bool × ℕ) → Bool) (t : List (List (Bool × ℕ)))
    (index : ℕ) (row : List (Bool × ℕ)) (ht : t.all p = true) (hr : p row = true) :
    (t.set index row).all p = true := by
  induction t generalizing index with
  | nil => simp
  | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ht
      cases index with
      | zero =>
          change (row :: tail).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using And.intro hr ht.2
      | succ index =>
          change (head :: tail.set index row).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using
            And.intro ht.1 (ih index ht.2)

/-- Overwrites preserve a row property that every replacement row has. -/
theorem optRows_setRows_all (p : List (Bool × ℕ) → Bool)
    (t : List (List (Bool × ℕ))) (rows : List (ℕ × List (Bool × ℕ)))
    (ht : t.all p = true) (hr : rows.all (fun row => p row.2) = true) :
    (BFSide.setRows t rows).all p = true := by
  induction rows generalizing t with
  | nil => exact ht
  | cons row rows ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hr
      change (BFSide.setRows (t.set row.1 row.2) rows).all p = true
      exact ih _ (optRows_all_set p t row.1 row.2 ht hr.1) hr.2

/-- The side-digit rewiring preserves a row property of the base table that the six
replacement rows have. -/
theorem optRows_optTable_all (p : List (Bool × ℕ) → Bool)
    (base : List (List (Bool × ℕ))) (d : ℕ) (hb : base.all p = true)
    (hzero : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (hone : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    (BFSide.optTable base d).all p = true := by
  have hzero' : (if d % 2 = 1 then BFSide.bit0Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hzero
    · rfl
  have hone' : (if d / 2 % 2 = 1 then BFSide.bit1Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hone
    · rfl
  unfold BFSide.optTable
  exact optRows_setRows_all p _ _ (optRows_setRows_all p base _ hb hzero') hone'

/-- A row property of the `BF` option table and of the six replacement rows holds on the
side-`d` option table. -/
theorem optAll_BF1e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF1e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 1 h h0 h1

theorem optAll_BF2e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF2e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 2 h h0 h1

theorem optAll_BF3e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF3e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 3 h h0 h1

end Tile.Construction.Select.ReachTable



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.StockSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

/-- Twelve fixed names, one per used state number (`stationPositiveQOrder_size`), and `halt`. -/
theorem keyNames_size : keyNames.size = 2912 := by
  have h := stationPositiveQOrder_size
  simp [stationPositiveQOrder] at h
  simp [keyNames, h]

theorem stationNames_size : stationNames.size = 2904 := by
  unfold stationNames
  rw [Array.size_map, stationStateNames_size]

/-- A label whose template has its arity (at most `2`) and whose values index the template's
name table is spelled. -/
theorem nativeSpell_isSome (odd : Bool) (l : Label) (ar : Nat) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, t))
    (hlen : l.2.length = ar) (hle : ar ≤ 2)
    (hn : ∀ a ∈ l.2, a < (if km then keyNames else stationNames).size) :
    ∃ v, nativeSpell? odd l = some v := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at hn ⊢
  obtain ⟨c, vs⟩ := l
  dsimp only at hlen hn ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
  · simp only [List.length_nil] at hlen
    subst hlen
    exact ⟨_, rfl⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    exact ⟨t.replace "{0}" N[a], by simp [Array.getElem?_eq_getElem ha]⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    have hb := hn b (by simp)
    exact ⟨(t.replace "{0}" N[a]).replace "{1}" N[b],
      by simp [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem hb]⟩
  · simp only [List.length_cons] at hlen
    omega

theorem faceOK_spec {c : ℕ} {A : List Sel} (h : faceOK c A = true) :
    ∃ ar km t, evenTemplates[c]? = some (ar, km, t) ∧ A.length = ar ∧ ar ≤ 2 ∧
      (km = true → ∀ a ∈ A, a = Sel.key) ∧ (km = false → ∀ a ∈ A, a ≠ Sel.key) := by
  unfold faceOK at h
  split at h
  · rename_i ar km t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨ar, km, t, ht, h1, h2, fun hk => ?_, fun hk => ?_⟩
    · subst hk
      simpa using h3
    · subst hk
      simpa using h3
  · cases h

/-- **Every stock label is spelled from a template.** -/
theorem stock_valid (D : Data) (hc : stockCheck D = true) (l : Label)
    (hl : ∃ s ∈ D.stock, ∃ e, s e = some l) :
    (∃ e', evenTemplates[l.1]? = some e') ∧ ∃ v, nativeSpell? false l = some v := by
  unfold stockCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, hextras⟩, hkeys⟩, hopts⟩, hn⟩ := hc
  obtain ⟨s, hs, e, hse⟩ := hl
  unfold Data.stock at hs
  rw [List.mem_toFinset, List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨r, hr, hsr⟩ | hs
  · unfold Data.stationTiles at hsr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsr
    unfold Data.tile at hse
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hse
    have hbb : (r.b, r.bp) ∈ shapes := by
      cases r.b <;> cases r.bp <;> simp [shapes]
    have h1 := hslots _ hbb x hx e (mem_directions e)
    simp only [hf] at h1
    obtain ⟨ar, km, t, ht, hlen, hle, hkm, hnkm⟩ := faceOK_spec h1
    refine ⟨⟨_, ht⟩, nativeSpell_isSome false _ ar km t (by simpa using ht)
      (by simpa using hlen) hle ?_⟩
    intro a ha
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨o, ho, hto⟩ := Tile.Construction.Select.ReachTable.row_opt D r hr
    have hrs : r.s < D.n := by
      unfold Data.rows at hr
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      obtain ⟨s', hs', b', -, o', -, rfl⟩ := hr
      exact hs'
    have hrt : r.t < 2904 := by
      rw [hto]
      unfold Data.opts at ho
      rw [List.getD_eq_getElem?_getD] at ho
      cases hget : D.optTable[2 * r.s + r.b.toNat]? with
      | none => rw [hget] at ho; simp at ho
      | some os =>
        rw [hget] at ho
        exact hopts os (List.mem_of_getElem? hget) o ho
    cases km
    · have hne := hnkm rfl sl hsl
      simp only [Bool.false_eq_true, ↓reduceIte, stationNames_size]
      cases sl with
      | s => simp only [evalSel]; omega
      | t => simp only [evalSel]; omega
      | key => exact absurd rfl hne
    · have heq := hkm rfl sl hsl
      subst heq
      simp only [↓reduceIte, keyNames_size, evalSel]
      unfold Data.keyOf
      rw [List.getD_eq_getElem?_getD]
      cases hget : D.keyTable[r.t]? with
      | none => simp
      | some k => simpa using hkeys k (List.mem_of_getElem? hget)
  · have h1 := hextras s hs e (mem_directions e)
    rw [hse] at h1
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h1
    exact h1

/-- `spell_head` when `nativeSpell?` succeeds. -/
theorem spell_head_some (odd : Bool) (d : Fin 4) (l : Label) (Q R : String) (ar : Nat)
    (km : Bool) (ht : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some (ar, km, "c43-r1-BF0" ++ Q ++ R))
    (hQ : NoB Q) (v : String) (hv : nativeSpell? odd l = some v) :
    ∃ R', spell d (odd, l) = "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold spell
  rw [hv, Option.getD_some]
  have hn : NoByte 123 ("c43-r1-BF0" ++ Q) := NoByte.append (by decide) hQ.1
  have n0 := noStartIn_of_noByte' 123 h0P0 hbP0 hn
  have n1 := noStartIn_of_noByte' 123 h0P1 hbP1 hn
  have hkeep : ∃ R1, v = "c43-r1-BF0" ++ Q ++ R1 := by
    rcases nativeSpell_of_template odd l _ v ht hv with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · exact ⟨R, rfl⟩
    · exact replace_keep _ R "{0}" x (by decide) n0
    · obtain ⟨R1, h1⟩ := replace_keep _ R "{0}" x (by decide) n0
      rw [h1]
      exact replace_keep _ R1 "{1}" y (by decide) n1
  obtain ⟨R1, rfl⟩ := hkeep
  exact side_bf d Q R1 hQ.2.1 hQ.2.2

theorem stockCheck_BF : stockCheck BF.data = true := by decide +kernel

/-- `stockCheck` reads the shapes, the extras, the key table, the state count and the option
targets: it holds on a data with the stock and key table of a checked data whose option targets
are states. -/
theorem stockCheck_of_stock {D E : Data} (hs : D.slots = E.slots) (he : D.extras = E.extras)
    (hk : D.keyTable = E.keyTable) (hn : D.n = E.n)
    (ho : D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true)
    (hE : stockCheck E = true) : stockCheck D = true := by
  unfold stockCheck at hE ⊢
  rw [hs, he, hk, hn, ho, Bool.and_true]
  simp only [Bool.and_eq_true] at hE ⊢
  exact ⟨hE.1.1, hE.2⟩

/-- The option-target part of `stockCheck`. -/
theorem stockCheck_opts {D : Data} (h : stockCheck D = true) :
    D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true := by
  unfold stockCheck at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- The six replacement rows of the side digit target states. -/
theorem sideRows_targets :
    BFSide.bit0Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true ∧
      BFSide.bit1Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true := by
  decide

theorem stockCheck_BF1e : stockCheck BF1e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF1e
      Tile.Construction.Select.ReachTable.extras_BF1e
    Tile.Construction.Select.ReachTable.keyTable_BF1e Tile.Construction.Select.ReachTable.n_BF1e
    (Tile.Construction.Select.ReachTable.optAll_BF1e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF2e : stockCheck BF2e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF2e
      Tile.Construction.Select.ReachTable.extras_BF2e
    Tile.Construction.Select.ReachTable.keyTable_BF2e Tile.Construction.Select.ReachTable.n_BF2e
    (Tile.Construction.Select.ReachTable.optAll_BF2e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF3e : stockCheck BF3e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF3e
      Tile.Construction.Select.ReachTable.extras_BF3e
    Tile.Construction.Select.ReachTable.keyTable_BF3e Tile.Construction.Select.ReachTable.n_BF3e
    (Tile.Construction.Select.ReachTable.optAll_BF3e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true :=
  BF.data_opts

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1o.keyTable = BF0o.keyTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 1 base bit0 bit1

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by
  apply data_optAll
  · exact BF0o.data_opts
  · change (BFSide.bit0Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide
  · change (BFSide.bit1Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 2 base bit0 bit1

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by
  apply data_optAll
  · exact BF0o.data_opts
  · change (BFSide.bit0Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide
  · change (BFSide.bit1Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3o.keyTable = BF0o.keyTable := id rfl

/-- Any row invariant transfers through the three source-side rewires. -/
theorem data_optAll (p : List (Bool × Nat) → Bool)
    (base : BF.data.optTable.all p = true)
    (bit0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (bit1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    data.optTable.all p = true :=
  BFSide.optTable_all p BF.optTable 3 base bit0 bit1

theorem data_opts : data.optTable.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
    l.all fun o => decide (o.2 < data.n)) = true := by
  apply data_optAll
  · exact BF0o.data_opts
  · change (BFSide.bit0Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide
  · change (BFSide.bit1Rows.all fun row =>
      decide (1 ≤ row.2.length) && decide (row.2.length ≤ 2) &&
        row.2.all fun o => decide (o.2 < 2904)) = true
    decide

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem stock_cbpFamily (De Do : Data) :
    (cbpFamily De Do).stock =
      De.stock.image (GlueLift.liftTile fun l => (false, l)) ∪
        Do.elbow.stock.image (GlueLift.liftTile fun l => (true, l)) := by
  simp only [cbpFamily, Tile.Construction.Family.Family.stock_union,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_ofFinset]

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Family.Select
section

set_option autoImplicit false

namespace Tile.Construction.Family.Select

open Tile.ATAM Tile.Construction.Select.Select

theorem cbp_data (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbp d = Tile.Construction.Passes.Cbp.Elbow.cbpFamily
        (evenData d) (oddData d) := by
  fin_cases d <;> rfl

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.OddSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

theorem faceOKP_spec {odd : Bool} {c : ℕ} {A : List Sel} (h : faceOKP odd c A = true) :
    ∃ ar km t, (if odd then oddTemplates else evenTemplates)[c]? = some (ar, km, t) ∧ A.length =
        ar ∧ ar ≤ 2 ∧
      (km = true → ∀ a ∈ A, a = Sel.key) ∧ (km = false → ∀ a ∈ A, a ≠ Sel.key) := by
  unfold faceOKP at h
  split at h
  · rename_i ar km t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨ar, km, t, ht, h1, h2, fun hk => ?_, fun hk => ?_⟩
    · subst hk
      simpa using h3
    · subst hk
      simpa using h3
  · cases h

/-- **Every stock label is spelled from a template** (either parity). -/
theorem stock_validP (odd : Bool) (D : Data) (hc : stockCheckP odd D = true) (l : Label)
    (hl : ∃ s ∈ D.stock, ∃ e, s e = some l) :
    (∃ e', (if odd then oddTemplates else evenTemplates)[l.1]? = some e') ∧ ∃ v,
        nativeSpell? odd l = some v := by
  unfold stockCheckP at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, hextras⟩, hkeys⟩, hopts⟩, hn⟩ := hc
  obtain ⟨s, hs, e, hse⟩ := hl
  unfold Data.stock at hs
  rw [List.mem_toFinset, List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨r, hr, hsr⟩ | hs
  · unfold Data.stationTiles at hsr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsr
    unfold Data.tile at hse
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hse
    have hbb : (r.b, r.bp) ∈ shapes := by
      cases r.b <;> cases r.bp <;> simp [shapes]
    have h1 := hslots _ hbb x hx e (mem_directions e)
    simp only [hf] at h1
    obtain ⟨ar, km, t, ht, hlen, hle, hkm, hnkm⟩ := faceOKP_spec h1
    refine ⟨⟨_, ht⟩, nativeSpell_isSome odd _ ar km t ht
      (by simpa using hlen) hle ?_⟩
    intro a ha
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨o, ho, hto⟩ := Tile.Construction.Select.ReachTable.row_opt D r hr
    have hrs : r.s < D.n := by
      unfold Data.rows at hr
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      obtain ⟨s', hs', b', -, o', -, rfl⟩ := hr
      exact hs'
    have hrt : r.t < 2904 := by
      rw [hto]
      unfold Data.opts at ho
      rw [List.getD_eq_getElem?_getD] at ho
      cases hget : D.optTable[2 * r.s + r.b.toNat]? with
      | none => rw [hget] at ho; simp at ho
      | some os =>
        rw [hget] at ho
        exact hopts os (List.mem_of_getElem? hget) o ho
    cases km
    · have hne := hnkm rfl sl hsl
      simp only [Bool.false_eq_true, ↓reduceIte, stationNames_size]
      cases sl with
      | s => simp only [evalSel]; omega
      | t => simp only [evalSel]; omega
      | key => exact absurd rfl hne
    · have heq := hkm rfl sl hsl
      subst heq
      simp only [↓reduceIte, keyNames_size, evalSel]
      unfold Data.keyOf
      rw [List.getD_eq_getElem?_getD]
      cases hget : D.keyTable[r.t]? with
      | none => simp
      | some k => simpa using hkeys k (List.mem_of_getElem? hget)
  · have h1 := hextras s hs e (mem_directions e)
    rw [hse] at h1
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h1
    exact h1

theorem stockCheckP_BF0o : stockCheckP true BF0o.data.elbow = true := by decide +kernel

/-- **The stock check with other machine tables.**  The check reads the shapes and the extras
(kept by `Data.withTable`), the key table (here the base's), the option targets and the size; the
option targets of the new table are bounded by the size, and the base check bounds the size. -/
theorem stockCheckP_withTable (odd : Bool) (D : Data) (kt : List ℕ)
    (ot : List (List (Bool × ℕ))) (hD : stockCheckP odd D.elbow = true) (hk : kt = D.keyTable)
    (ho : ot.all (fun l => decide (1 ≤ l.length) && decide (l.length ≤ 2) &&
      l.all fun o => decide (o.2 < D.n)) = true) :
    stockCheckP odd (D.withTable kt ot).elbow = true := by
  subst hk
  unfold stockCheckP at hD ⊢
  simp only [Bool.and_eq_true] at hD ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩ := hD
  have hn : D.n ≤ 2904 := of_decide_eq_true h5
  refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, h5⟩
  rw [List.all_eq_true] at ho ⊢
  intro os hos
  have h := ho os hos
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro o hoo
  have := h.2 o hoo
  omega

/-- The sides `1`, `2`, `3` are the `BF0o` stock with their own machine tables
(`BF{d}o.data_eq`, `keyTable_eq`, `data_opts`). -/
theorem stockCheckP_BF1o : stockCheckP true BF1o.data.elbow = true := by
  rw [BF1o.data_eq]
  exact stockCheckP_withTable true _ _ _ stockCheckP_BF0o BF1o.keyTable_eq BF1o.data_opts

theorem stockCheckP_BF2o : stockCheckP true BF2o.data.elbow = true := by
  rw [BF2o.data_eq]
  exact stockCheckP_withTable true _ _ _ stockCheckP_BF0o BF2o.keyTable_eq BF2o.data_opts

theorem stockCheckP_BF3o : stockCheckP true BF3o.data.elbow = true := by
  rw [BF3o.data_eq]
  exact stockCheckP_withTable true _ _ _ stockCheckP_BF0o BF3o.keyTable_eq BF3o.data_opts

theorem tmplHeads5 : tmplHeadsOK true heads5 = true := by decide +kernel

theorem privHeads5 : privHeadsOK true heads5 exc5 = true := by decide +kernel

theorem heads5_noB : ∀ h ∈ heads5, NoB (String.ofList h) := by decide +kernel

theorem headListOK_spec {s : String} {cs : List Char} {heads : List (List Char)}
    (ht : s.toList = cs) (h : headListOK heads cs = true) :
    ∃ hd ∈ heads, ∃ R, s = "c43-r1-BF0" ++ String.ofList hd ++ R := by
  obtain ⟨hd, hm, hp⟩ := List.any_eq_true.mp h
  obtain ⟨R, hR⟩ := List.isPrefixOf_iff_prefix.mp hp
  refine ⟨hd, hm, String.ofList R, ?_⟩
  apply String.toList_injective
  rw [ht, ← hR]
  simp [String.toList_append, bf0Chars]

/-- **A valid spelling** begins `c43-r1-BF<d>` and a listed head, or `c43-r1-F`, or `c43-r1-n`,
or is the side spelling of an exception. -/
theorem spell_cases (odd : Bool) (heads : List (List Char)) (exc : List String)
    (htm : tmplHeadsOK odd heads = true) (hpr : privHeadsOK odd heads exc = true)
    (hn : ∀ h ∈ heads, NoB (String.ofList h)) (d : Fin 4) (l : Label) (v : String)
    (hv : nativeSpell? odd l = some v) :
    (∃ h ∈ heads, ∃ R', spell d (odd, l) =
        "c43-r1-" ++ ("BF" ++ toString d.val) ++ String.ofList h ++ R') ∨
      (∃ R, spell d (odd, l) = "c43-r1-F" ++ R) ∨ (∃ R, spell d (odd, l) = "c43-r1-n" ++ R) ∨
      (v ∈ exc ∧ spell d (odd, l) = sideSpell d v) := by
  have hsp : spell d (odd, l) = sideSpell d v := by
    unfold spell
    rw [hv, Option.getD_some]
  rcases nativeSpell_some odd l v hv with ⟨ar, km, t, htm', -⟩ | ⟨j, hj⟩
  · left
    unfold tmplHeadsOK at htm
    have hmem : (ar, km, t) ∈ (if odd then oddTemplates else evenTemplates).toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? htm')
    have h1 := List.all_eq_true.mp htm _ hmem
    dsimp only at h1
    split at h1
    · cases h1
    · rename_i cs hcs
      obtain ⟨hd, hm, R, hR⟩ := headListOK_spec (asciiDecode_toList t cs hcs) h1
      subst hR
      exact ⟨hd, hm, spell_head_some odd d l _ R ar km htm' (hn hd hm) v hv⟩
  · unfold privHeadsOK at hpr
    have hmem : v ∈ (if odd then oddPrivate else evenPrivate).toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj)
    have h1 := List.all_eq_true.mp hpr _ hmem
    rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
    · exact Or.inr (Or.inr (Or.inr ⟨of_decide_eq_true h2, hsp⟩))
    · split at h2
      · cases h2
      · rename_i cs hcs
        have ht := asciiDecode_toList v cs hcs
        rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
        · rcases Bool.or_eq_true_iff.mp h3 with h4 | h4
          · left
            obtain ⟨hd, hm, R, rfl⟩ := headListOK_spec ht h4
            rw [hsp]
            exact ⟨hd, hm, side_bf d _ R (hn hd hm).2.1 (hn hd hm).2.2⟩
          · right; left
            obtain ⟨R, hR⟩ := prefix_of_isPrefixOf ht h4
            rw [hsp, hR]
            exact side_fup d R
        · right; right; left
          obtain ⟨R, hR⟩ := prefix_of_isPrefixOf ht h3
          rw [hsp, hR]
          exact side_keep d _ R (by decide +kernel) (by decide +kernel)

/-- **A valid odd spelling separated by its heads** from an even spelling with head `P` is an
exception. -/
theorem sep_or_exc (odd : Bool) (heads : List (List Char)) (exc : List String)
    (htm : tmplHeadsOK odd heads = true) (hpr : privHeadsOK odd heads exc = true)
    (hn : ∀ h ∈ heads, NoB (String.ofList h))
    (P : String) (hP : ∀ h ∈ heads, ¬ h <+: P.toList ∧ ¬ P.toList <+: h)
    (d : Fin 4) (l : Label) (v : String) (hv : nativeSpell? odd l = some v) (X : String)
    (h : spell d (odd, l) = "c43-r1-" ++ ("BF" ++ toString d.val) ++ P ++ X) :
    v ∈ exc ∧ spell d (odd, l) = sideSpell d v := by
  have hhead : (("c43-r1-" : String) ++ ("BF" ++ toString d.val) ++ P ++ X).toList =
      ['c', '4', '3', '-', 'r', '1', '-', 'B'] ++ ('F' :: ((toString d.val).toList ++
        (P.toList ++ X.toList))) := by
    simp [String.toList_append]
  rcases spell_cases odd heads exc htm hpr hn d l v hv with
    ⟨hd, hm, R', hR'⟩ | ⟨R, hR⟩ | ⟨R, hR⟩ | hex
  · exfalso
    have hl := congrArg String.toList (hR'.symm.trans h)
    simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
    obtain ⟨h1, h2⟩ := hP hd hm
    exact prefix_contra (List.append_cancel_left (List.append_cancel_left
      (List.append_cancel_left hl))) h1 h2
  · exfalso
    have hl := congrArg String.toList (hR.symm.trans h)
    rw [hhead, String.toList_append] at hl
    exact prefix_contra hl (by decide) (by decide)
  · exfalso
    have hl := congrArg String.toList (hR.symm.trans h)
    rw [hhead, String.toList_append] at hl
    exact prefix_contra hl (by decide) (by decide)
  · exact hex

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1e.extras_eq : BF1e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF1e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF2e.extras_eq : BF2e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF2e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF3e.extras_eq : BF3e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF3e.data_eq).trans (Data.withTable_extras _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

theorem evenData_extras : ∀ i : Fin 4, (evenData i).extras = BF.data.extras
  | 0 => rfl
  | 1 => BF1e.extras_eq
  | 2 => BF2e.extras_eq
  | 3 => BF3e.extras_eq

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stateName_text_ne_q (n : Nat) (s : String) (hs : s.toList.head? = some 'H') :
    StateName.text (.q n) ≠ s := by
  intro h
  have := congrArg (fun x : String => x.toList.head?) h
  simp [StateName.text, String.toList_append, hs] at this

theorem stationStateNames_hdr_index (n : Nat) (a : StateName) (ha : ∀ k, a ≠ .q k)
    (h : stationStateNames[n]? = some a) : n < 5 := by
  change (#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    stationPositiveQOrder.map (fun k => StateName.q (k + 1)))[n]? = _ at h
  by_contra hn
  have hn' : 5 ≤ n := Nat.le_of_not_gt hn
  rw [Array.getElem?_append_right (by simpa using hn')] at h
  simp only [Array.getElem?_map] at h
  obtain ⟨k, -, heq⟩ := Option.map_eq_some_iff.mp h
  exact ha _ heq.symm

theorem stationNames_al (n : Nat) (h : stationNames[n]? = some "H.al") : n = 0 := by
  simp only [stationNames, Array.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, ht⟩ := h
  have hal : a = .al := by
    cases a with
    | q k => exact absurd ht (stateName_text_ne_q k _ (by decide))
    | al => rfl
    | sel | pa | out => simp [StateName.text] at ht
  subst hal
  have hn := stationStateNames_hdr_index n .al (fun k h => by cases h) ha
  change (#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    stationPositiveQOrder.map (fun k => StateName.q (k + 1)))[n]? = _ at ha
  rw [Array.getElem?_append_left (by simpa using hn)] at ha
  interval_cases n <;> simp at ha ⊢

theorem stationNames_pa (n : Nat) (h : stationNames[n]? = some "H.pa") : n = 2 := by
  simp only [stationNames, Array.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, ht⟩ := h
  have hpa : a = .pa := by
    cases a with
    | q k => exact absurd ht (stateName_text_ne_q k _ (by decide))
    | pa => rfl
    | sel | al | out => simp [StateName.text] at ht
  subst hpa
  have hn := stationStateNames_hdr_index n .pa (fun k h => by cases h) ha
  change (#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    stationPositiveQOrder.map (fun k => StateName.q (k + 1)))[n]? = _ at ha
  rw [Array.getElem?_append_left (by simpa using hn)] at ha
  interval_cases n <;> simp at ha ⊢

theorem stationName_noB (n : Nat) (h : n < stationNames.size) : NoB (stationNames[n]'h) := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_noByte _

theorem evenTemplates_5 :
    evenTemplates[5]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",3]]]")) := by
  decide +kernel

/-- `nativeSpell_one` with station names. -/
theorem nativeSpell_one_station (odd : Bool) (c a : ℕ) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, false, t))
    (ha : a < stationNames.size) :
    nativeSpell? odd (c, [a]) = some (t.replace "{0}" (stationNames[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize stationNames = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- `nativeSpell?` at an arity-one template and an index out of range. -/
theorem nativeSpell_one_none (odd : Bool) (c a : ℕ) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, km, t))
    (ha : ¬ a < (if km then keyNames else stationNames).size) :
    nativeSpell? odd (c, [a]) = none := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at ha ⊢
  simp [Array.getElem?_eq_none (Nat.le_of_not_gt ha)]

/-- The side spelling of `c43-r1-BF0` + `P` + `y` (no `B`, `F` in `P`, `y`). -/
theorem side_exact (d : Fin 4) (P y : String) (hP : NoB P) (hy : NoB y)
    (hP0 : 0 < P.utf8ByteSize) :
    sideSpell d ("c43-r1-BF0" ++ (P ++ y)) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ y)) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" _ _ (by decide) (by decide) (pos_append_left _ hP0)
      (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF (hP.append hy).2.1)]
  apply replace_none _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) (hP.append hy).2.2

/-- The side spelling of an arity-one template `c43-r1-BF0` + `P` + `{0}` + `B` at `x`. -/
theorem spell_one_exact (d : Fin 4) (P B x : String) (hP : NoB P) (hB : NoB B) (hx : NoB x)
    (hP0 : 0 < P.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize) :
    sideSpell d ((("c43-r1-BF0" ++ P) ++ ("{0}" ++ B)).replace "{0}" x) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ (x ++ B))) := by
  rw [replace_one _ "{0}" B x (by decide) (pos_append_left _ (by decide)) hB0
    (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP.1))
    (noStartIn_of_noByte' 123 h0P0 hbP0 hB.1), String.append_assoc]
  exact side_exact d P (x ++ B) hP (hx.append hB) hP0

theorem P5_noB : NoB P5 := by decide

/-- **The even launch, spelled**, for a station index in range. -/
theorem launch_exact (k : Fin 4) (t : Nat) (ht : t < stationNames.size) :
    spell k (false, (5, [t])) =
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (stationNames[t] ++ ",3]]]"))) := by
  unfold spell
  rw [nativeSpell_one_station false 5 t _ (by simpa using evenTemplates_5) ht,
    Option.getD_some]
  exact spell_one_exact k P5 ",3]]]" _ P5_noB (by decide) (stationName_noB t ht)
    (by decide) (by decide)

/-- An invalid arity-one label spells with a leading `~`. -/
theorem invalid_tilde (odd : Bool) (k : Fin 4) (c a : Nat) (h : nativeSpell? odd (c, [a]) = none) :
    ∃ R, spell k (odd, (c, [a])) = "~" ++ R := by
  unfold spell
  rw [h, Option.getD_none,
    show ("~CBP-invalid:" : String) = "~" ++ "CBP-invalid:" by decide, String.append_assoc]
  exact side_keep k "~" _ (by decide +kernel) (by decide +kernel)

theorem sep5 : ∀ h ∈ heads5, ¬ h <+: P5.toList ∧ ¬ P5.toList <+: h := by decide +kernel

/-- A valid odd spelling begins with `c43-r1-`. -/
theorem odd_spell_c (heads : List (List Char)) (exc : List String)
    (htm : tmplHeadsOK true heads = true) (hpr : privHeadsOK true heads exc = true)
    (hn : ∀ h ∈ heads, NoB (String.ofList h)) (hexc : ∀ w ∈ exc, ∃ R, w = "c43-r1-" ++ R)
    (d : Fin 4) (l : Label) (v : String) (hv : nativeSpell? true l = some v) :
    ∃ R, spell d (true, l) = "c43-r1-" ++ R := by
  rcases spell_cases true heads exc htm hpr hn d l v hv with
    ⟨hd, -, R', hR'⟩ | ⟨R, hR⟩ | ⟨R, hR⟩ | ⟨hm, hsp⟩
  · exact ⟨("BF" ++ toString d.val) ++ String.ofList hd ++ R', by
      rw [hR']; simp only [String.append_assoc]⟩
  · exact ⟨"F" ++ R, by rw [hR, show ("c43-r1-F" : String) = "c43-r1-" ++ "F" by decide,
      String.append_assoc]⟩
  · exact ⟨"n" ++ R, by rw [hR, show ("c43-r1-n" : String) = "c43-r1-" ++ "n" by decide,
      String.append_assoc]⟩
  · obtain ⟨R0, rfl⟩ := hexc v hm
    rw [hsp]
    exact side_keep d "c43-r1-" R0 (by decide +kernel) (by decide +kernel)

theorem c_ne_tilde (R R' : String) : ("c43-r1-" : String) ++ R ≠ "~" ++ R' := by
  intro h
  have := congrArg (fun x : String => x.toList.head?) h
  simp [String.toList_append] at this

theorem exc5_c : ∀ w ∈ exc5, ∃ R, w = "c43-r1-" ++ R := by
  intro w hw
  simp only [exc5, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨_, (show _ = "c43-r1-" ++ "BF0:north[north17[base,lo[e,e:kH.al,3]]]" by decide)⟩
  · exact ⟨_, (show _ = "c43-r1-" ++ "BF0:north[north17[base,lo[e,e:kH.pa,3]]]" by decide)⟩

/-- **`launchSep.noOdd`**: no valid odd label spells the even launch of `t ≠ 0, 2`. -/
theorem launch_noOdd (k : Fin 4) (t : Nat) (h0 : t ≠ 0) (h2 : t ≠ 2) (l : Label) (v : String)
    (hv : nativeSpell? true l = some v) : spell k (true, l) ≠ spell k (false, (5, [t])) := by
  intro h
  by_cases ht : t < stationNames.size
  · rw [launch_exact k t ht] at h
    have h' : spell k (true, l) =
        "c43-r1-" ++ ("BF" ++ toString k.val) ++ P5 ++ (stationNames[t] ++ ",3]]]") := by
      rw [h]; simp only [String.append_assoc]
    obtain ⟨hexc, hsp⟩ := sep_or_exc true heads5 exc5 tmplHeads5 privHeads5 heads5_noB P5 sep5
      k l v hv _ h'
    simp only [exc5, List.mem_cons, List.not_mem_nil, or_false] at hexc
    rcases hexc with rfl | rfl
    · rw [hsp, show ("c43-r1-BF0:north[north17[base,lo[e,e:kH.al,3]]]" : String) =
          "c43-r1-BF0" ++ (P5 ++ ("H.al" ++ ",3]]]")) by decide,
        side_exact k P5 _ P5_noB (by decide) (by decide)] at h
      simp only [String.append_right_inj, String.append_left_inj] at h
      exact h0 (stationNames_al t (by rw [Array.getElem?_eq_getElem ht, ← h]))
    · rw [hsp, show ("c43-r1-BF0:north[north17[base,lo[e,e:kH.pa,3]]]" : String) =
          "c43-r1-BF0" ++ (P5 ++ ("H.pa" ++ ",3]]]")) by decide,
        side_exact k P5 _ P5_noB (by decide) (by decide)] at h
      simp only [String.append_right_inj, String.append_left_inj] at h
      exact h2 (stationNames_pa t (by rw [Array.getElem?_eq_getElem ht, ← h]))
  · obtain ⟨R', hR'⟩ := invalid_tilde false k 5 t
      (nativeSpell_one_none false 5 t false _ (by simpa using evenTemplates_5) (by simpa using ht))
    obtain ⟨R, hR⟩ := odd_spell_c heads5 exc5 tmplHeads5 privHeads5 heads5_noB exc5_c k l v hv
    exact c_ne_tilde R R' (hR.symm.trans (h.trans hR'))

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Out.LaunchForkUniform
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LaunchForkUniform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

section Launcher

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Fan.Core (bfLauncherTile)

theorem frame_eq (side : Fin 4) : Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
    Tile.Construction.Passes.Fan.String.outerFrame side := by
  fin_cases side <;> rfl

end Launcher

end Tile.Construction.Passes.Out.LaunchForkUniform



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

theorem liftTile_comp {A B C : Type} (g : B → C) (h : A → B) (s : PhysicalTile 3 A) :
    GlueLift.liftTile g (GlueLift.liftTile h s) = GlueLift.liftTile (g ∘ h) s := by
  funext d; simp [GlueLift.liftTile, Option.map_map]

/-- The pinned renderer of an even tile is the installed even-leaf image. -/
theorem render_eq (k : Fin 4) (s : PTile) :
    renderSelect k false s = Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (GlueLift.liftTile (spell k) (GlueLift.liftTile (fun l => (false, l)) s)) := by
  rw [liftTile_comp]; rfl

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem σk_opp (d : Direction 3) : (σk k d).opposite = σk k d.opposite :=
  (Geometry.QuarterTurn.rotateDirection_opposite _ d).symm

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Orientation.SelectOccurrence
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOccurrence

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

namespace Occurrence

variable {D : Data}

theorem slot_mem (o : Occurrence D) : o.slot ∈ D.slots o.row.b o.row.bp :=
  List.mem_of_getElem? o.slot_at

theorem source_mem (o : Occurrence D) : o.sourceTile ∈ D.stock :=
  D.tile_mem_stock o.row o.row_mem o.slot o.slot_mem

end Occurrence

/-- Exact source coverage: all actual station occurrences, plus the actual
extras. This does not remove the extras or replace them with a closure premise. -/
theorem stock_coverage (D : Data) (v : PTile) :
    v ∈ D.stock ↔ (∃ o : Occurrence D, v = o.sourceTile) ∨ v ∈ D.extras := by
  constructor
  · intro hv
    rcases (D.mem_stock v).mp hv with ⟨r, hr, x, hx, hvx⟩ | he
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      exact Or.inl ⟨⟨r, hr, j, x, hj⟩, hvx⟩
    · exact Or.inr he
  · rintro (⟨o, rfl⟩ | he)
    · exact o.source_mem
    · exact (D.mem_stock v).mpr (Or.inr he)

namespace EvenOccurrence

variable {k : Fin 4}

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



end

-- source: Tile.Construction.Select.Fibres
section

set_option autoImplicit false

namespace Tile.Construction.Select.Fibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Select.Select (Label PTile Data)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp render_eq liftTile_comp DigitBF)

theorem render_face_opp (k : Fin 4) (odd : Bool) (s : PTile) (e : Direction 3) :
    renderSelect k odd s (σk k e).opposite =
      (s e.opposite).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (spell k (odd, l))) := by
  rw [σk_opp]
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

end Tile.Construction.Select.Fibres



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by
  cases b <;> cases bp <;> decide

theorem launchAll_eq (i : Fin 4) : launchAll (Tile.Construction.Family.Select.evenData i) =
    true := by
  have h : launchAll (Tile.Construction.Family.Select.evenData i) =
      launchAll Tile.Construction.Select.Select.BF.data := by
    unfold launchAll
    rw [Tile.Construction.Family.Select.evenData_slots i,
        Tile.Construction.Family.Select.evenData_extras i]
  rw [h]
  decide +kernel

end Tile.Construction.Select.ShapeFacts



end

-- source: Tile.Construction.Select.ShapeIdx
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (shapes mem_shapes boundary after cls recvOK recvAll launchAll commitAll)

theorem mem_zipIdx {l : List Slot} {j : ℕ} {y : Slot} (h : l[j]? = some y) : (y, j) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 h

/-- Launch facts: class `5` on `+z` only at the last slot, on `-z` only at `LU`; no slot has
class `37` on `-y`; extras carry no class `5` on `±z`, and class `37` on `-y` only with one value
below `4`. -/
theorem launch_zm (i : Fin 4) {bb bp : Bool} {j : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some z)
        (hc : cls z.2.1 zm = some 5) :
    j = 0 ∧ z.1 = pos (-1) 1 1 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 (bb, bp) (mem_shapes bb bp) (z, j) (mem_zipIdx hz)
  simp only [hc, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h1
  exact h1.1.2

theorem extra_launch (i : Fin 4) (t : PTile) (ht : t ∈
    (Tile.Construction.Family.Select.evenData i).extras) :
    (t zp).map (fun x => canon x.1) ≠ some 5 ∧ (t zm).map (fun x => canon x.1) ≠ some 5 ∧
      ∀ c A, t ym = some (c, A) → c = 37 → ∃ v, A = [v] ∧ v < 4 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.2 t ht
  obtain ⟨⟨a1, a2⟩, a3⟩ := h1
  refine ⟨by simpa using a1, by simpa using a2, ?_⟩
  intro c A hA hc
  rw [hA] at a3
  simp only [hc, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq] at a3
  obtain ⟨hl, hall⟩ := a3
  match A, hl with
  | [v], _ => exact ⟨v, rfl, hall v (by simp)⟩

end Tile.Construction.Select.ShapeIdx



end

-- source: Tile.Construction.Select.Confine
section

set_option autoImplicit false

namespace Tile.Construction.Select.Confine

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp evalSel)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Fibres (canon rlab StockLabel)

open Tile.Construction.Select.BondGraph (shapeLen)

open Tile.Construction.Select.ShapeFacts (boundary after cls)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp DigitBF BStem)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock in
/-- **Receivers inside the SELECT family**: a side-`k` SELECT tile carrying, on the opposite of
the turned face `f`, the glue of an even stock label `l` is a rendered even stock tile with the same
values and canonical class, or an elbowed odd tile, or a keyed-return tile spelling the same. -/
theorem receiver_cbp (k : Fin 4) (H1 : Tile.Construction.Select.Fibres.SpellInjCanon k) (l : Label)
    (hsl : StockLabel k l) (f : Direction 3) (u : TileType 3 (GluePort String))
    (hfam : u ∈ (Tile.Construction.Family.Select.physicalFamily k).stock)
    (hul : u (σk k f).opposite = some (rlab k l)) :
    (∃ s' ∈ (Tile.Construction.Family.Select.evenData k).stock, ∃ l', s' f.opposite = some l' ∧
      canon l'.1 = canon l.1 ∧ l'.2 = l.2 ∧ u = renderSelect k false s') ∨
    ¬ NoOddKeyed k f l := by
  have hfam'' := hfam
  rw [Tile.Construction.Family.Select.stock_physicalFamily] at hfam''
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hfam''
  rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hv
  rcases hv with hv | hv
  · rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Select.cbp_data,
      Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre :
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
          (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell k)
            (GlueLift.liftTile (fun l => (false, l)) s')) = renderSelect k false s' :=
        (Tile.Construction.Labels.SelExhaustion.render_eq k s').symm
      rw [hre] at hul ⊢
      rw [Tile.Construction.Select.Fibres.render_face_opp] at hul
      obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
      have hsp := Tile.Construction.Frames.Frozen.label_injective _ hL'
      obtain ⟨hc, hv⟩ := H1 l l' hsl ⟨s', hs', _, hl'⟩ hsp
      exact Or.inl ⟨s', hs', l', hl', hc, hv, rfl⟩
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre :
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
          (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell k)
            (GlueLift.liftTile (fun l => (true, l)) s')) = renderSelect k true s' := by
        rw [Tile.Construction.Labels.SelExhaustion.liftTile_comp]; rfl
      rw [hre] at hul
      rw [Tile.Construction.Select.Fibres.render_face_opp] at hul
      obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
      exact Or.inr fun h => h.noOdd s' hs' l' hl' (Tile.Construction.Frames.Frozen.label_injective _
          hL')
  · obtain ⟨idx, hidx⟩ := Tile.Construction.Family.Family.mem_stock.mp hv
    subst hidx
    change ((Tile.Construction.Family.SelectKeyedRoute.sourceTile k idx) _).map _ = _ at hul
    obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp hul
    obtain ⟨pt, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact Or.inr fun h => h.noKeyed idx.parity idx.key pt
        (Tile.Construction.Frames.Frozen.label_injective _ hL')

section Native

variable (code : CanonicalTargetCode 2)

end Native

theorem canon_eq_five {c : ℕ} (h : canon c = 5) : c = 5 := by
  unfold canon at h; split_ifs at h <;> omega

theorem canon_five : canon 5 = 5 := by decide

section Step

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (d : Fin 4) (EvenBlock : Position 3 → Prop)
  {W : Position 3 → ℕ → Bool}

end Step

end Tile.Construction.Select.Confine



end

-- source: Tile.Construction.Select.StaticProved
section

set_option autoImplicit false

namespace Tile.Construction.Select.StaticProved

open Tile.Construction.Select.Select (Data Row)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

theorem evenData_stockCheck (k : Fin 4) :
    Tile.Construction.Select.StoreSpelling.stockCheck (Tile.Construction.Family.Select.evenData k) =
        true :=
  match k with
  | 0 => Tile.Construction.Select.StoreSpelling.stockCheck_BF
  | 1 => Tile.Construction.Select.StoreSpelling.stockCheck_BF1e
  | 2 => Tile.Construction.Select.StoreSpelling.stockCheck_BF2e
  | 3 => Tile.Construction.Select.StoreSpelling.stockCheck_BF3e

theorem oddData_stockCheck (k : Fin 4) :
    Tile.Construction.Select.StoreSpelling.stockCheckP true
        (Tile.Construction.Family.Select.oddData k).elbow = true :=
  match k with
  | 0 => Tile.Construction.Select.StoreSpelling.stockCheckP_BF0o
  | 1 => Tile.Construction.Select.StoreSpelling.stockCheckP_BF1o
  | 2 => Tile.Construction.Select.StoreSpelling.stockCheckP_BF2o
  | 3 => Tile.Construction.Select.StoreSpelling.stockCheckP_BF3o

section GateKinds

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Slot PTile)

open Tile.Construction.Select.Confine (selPortE Fam ED rtile)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp render_eq liftTile_comp)

open Tile.Construction.Select.Fibres (render_face_opp)

open Tile.Construction.Native.SelectClassifier (renderSelect)

end GateKinds

section PathSep

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Slot Sel evalSel)

open Tile.Construction.Select.Confine (ED NoOddKeyed)

open Tile.Construction.Select.ShapeFacts (boundary)

end PathSep

end Tile.Construction.Select.StaticProved



end

-- source: Tile.Construction.Select.SpellInjProved
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInjProved

/-- **H1 (`Facts.h1`).** -/
theorem h1 (k : Fin 4) : Tile.Construction.Select.Fibres.SpellInjCanon k := by
  intro l l' hl hl' h
  obtain ⟨hT, hv⟩ :=
    Tile.Construction.Select.StoreSpelling.stock_valid _
        (Tile.Construction.Select.StaticProved.evenData_stockCheck k) l hl
  obtain ⟨hT', hv'⟩ :=
    Tile.Construction.Select.StoreSpelling.stock_valid _
        (Tile.Construction.Select.StaticProved.evenData_stockCheck k) l' hl'
  exact Tile.Construction.Select.SpellInj.spellInjU k l l' hT hv hT' hv' h

end Tile.Construction.Select.SpellInjProved



end

-- source: Tile.Construction.Orientation.SelectSourceContact
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectSourceContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Orientation.SelectOccurrence

open Tile.Construction.Select.ShapeFacts (boundary cls)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A rendered symbolic face retains its canonical source class. -/
theorem class_of_tile_face (D : Data) (kind : Kind) (r : Row)
    (e : Direction 3) (l : Label) (h : D.tile kind r e = some l) :
    cls kind e = some (Tile.Construction.Select.Fibres.canon l.1) := by
  change (kind.face e).map _ = some l at h
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
  rw [cls, hg]
  exact congrArg (fun L : Label => some (Tile.Construction.Select.Fibres.canon L.1)) he

end Tile.Construction.Orientation.SelectSourceContact



end

-- source: Tile.Construction.Orientation.SelectHeader
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeader

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

theorem source_header_kind (k : Fin 4) :
    (tab k).base.data.luKind =
      ⟨none, some (4, [.s]), none, none, some (5, [.s]), none⟩ := by
  fin_cases k <;> rfl

end Tile.Construction.Orientation.SelectHeader



end

-- source: Tile.Construction.Passes.Out.WholeReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.FanOutGateWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.OutGateString

open Tile.Construction.Labels.StringReplaceCertificate

attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
  Tile.Construction.Family.SelectSpelling.oddPrivate

end Tile.Construction.Passes.Out.FanOutGateWhole

namespace Tile.Construction.Passes.Out.FanOutOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.FanOutOwner

namespace Tile.Construction.Passes.Out.FanOutEven

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Select.Select

open Tile.Construction.Labels.SelExhaustion (tab σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

open Tile.Construction.Select.Fibres (StockLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  simpa only [Tile.Construction.Orientation.CertSelNativeProved.tab_data] using (tab side).base.wf

/-- This is the one source LU kind with its source-state parameter symbolic. -/
theorem even_lu_zm (side : Fin 4) (s : Nat) :
    (Tile.Construction.Family.Select.evenData side).luTile s Tile.Construction.Select.Select.zm =
        some (5, [s]) := by
  have hk := Tile.Construction.Orientation.SelectHeader.source_header_kind side
  rw [Tile.Construction.Orientation.CertSelNativeProved.tab_data] at hk
  change ((Tile.Construction.Family.Select.evenData side).tile
      (Tile.Construction.Family.Select.evenData side).luKind
    ⟨s, false, false, 0⟩) Tile.Construction.Select.Select.zm = _
  rw [hk]
  rfl

/-- A numerical launch receiver is the same complete source LU.
The old launch_zm/extra_launch facts retain the actual slot or extra. -/
theorem even_numeric_launch1_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock)
    (face : t Tile.Construction.Select.Select.zm = some (5, [1])) :
    t = (Tile.Construction.Family.Select.evenData side).luTile 1 := by
  let D := Tile.Construction.Family.Select.evenData side
  have hw : D.WF := even_wf side
  rcases (Tile.Construction.Orientation.SelectOccurrence.stock_coverage D t).mp ht with
      ⟨o, rfl⟩ | he
  · have hclass : Tile.Construction.Select.ShapeFacts.cls o.slot.2.1
      Tile.Construction.Select.Select.zm = some 5 := by
      simpa only [Tile.Construction.Select.Confine.canon_five] using
        (Tile.Construction.Orientation.SelectSourceContact.class_of_tile_face
          D o.slot.2.1 o.row Tile.Construction.Select.Select.zm (5, [1]) face)
    have hj : o.index = 0 :=
      (Tile.Construction.Select.ShapeIdx.launch_zm side o.slot_at hclass).1
    have hfirst := hw.head o.row.b o.row.bp
    rw [List.head?_eq_getElem?] at hfirst
    change (D.slots o.row.b o.row.bp)[0]? =
      some (Tile.Construction.Select.Select.pos (-1) 1 1, D.luKind, Mode.plain) at hfirst
    have hslot : o.slot = (Tile.Construction.Select.Select.pos (-1) 1 1, D.luKind, Mode.plain) := by
      have h := o.slot_at
      rw [hj, hfirst] at h
      exact (Option.some.inj h).symm
    have heq : o.sourceTile = D.luTile o.row.s := by
      change D.tile o.slot.2.1 o.row = _
      rw [hslot]
      exact hw.tile_lu o.row
    rw [heq, even_lu_zm] at face
    have hs : o.row.s = 1 := by
      simpa only [Option.some.injEq, Prod.mk.injEq, true_and,
        List.cons.injEq, and_true] using face
    rw [heq, hs]
  · have hno := (Tile.Construction.Select.ShapeIdx.extra_launch side t he).2.1
    apply False.elim
    apply hno
    simp only [face, Option.map_some, Tile.Construction.Select.Confine.canon_five]

theorem even_launch1_stockLabel (side : Fin 4) : StockLabel side (5, [1]) := by
  refine ⟨(Tile.Construction.Family.Select.evenData side).luTile 1,
    (even_wf side).luTile_mem 1 ?_, Tile.Construction.Select.Select.zm, even_lu_zm side 1⟩
  have h := Tile.Construction.Select.SeamReification.evenData_three side
  omega

theorem launch1_noOddKeyed (side : Fin 4) :
    Tile.Construction.Select.Confine.NoOddKeyed side Tile.Construction.Select.Select.zp
        (5, [1]) := by
  constructor
  · intro t ht l hl
    obtain ⟨_, v, hv⟩ := Tile.Construction.Select.StoreSpelling.stock_validP true _
      (Tile.Construction.Select.StaticProved.oddData_stockCheck side) l ⟨t, ht, _, hl⟩
    exact Tile.Construction.Select.StoreSpelling.launch_noOdd side 1 (by decide) (by decide) l v hv
  · intro parity key p
    exact Tile.Construction.Select.StoreSpelling.launch_noKeyed side 1 (by decide) (by decide)
      parity key p

/-- Full physical-family inverse. Ownership will be derived by star_owning. -/
theorem even_owned_inv_proof (side : Fin 4) (u : PhysicalTile 3 String)
    (own : u ∈ (Tile.Construction.Family.Select.physicalFamily side).stock)
    (face : u Tile.Checker.TreeStock.zm = some (launchLabel side false)) :
    u = Tile.Construction.Passes.Fan.OutGateString.installedOutLU side false := by
  have hz : (σk side Tile.Construction.Select.Select.zp).opposite = Tile.Checker.TreeStock.zm := by
    fin_cases side <;> rfl
  have hlab : launchLabel side false = Tile.Construction.Select.Fibres.rlab side (5, [1]) := by
    unfold launchLabel Tile.Construction.Select.Fibres.rlab
    rw [← Tile.Construction.Passes.Out.LaunchForkUniform.frame_eq,
        Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch]
  have hface : u (σk side Tile.Construction.Select.Select.zp).opposite =
      some (Tile.Construction.Select.Fibres.rlab side (5, [1])) := by
    simpa only [hz, hlab] using face
  rcases Tile.Construction.Select.Confine.receiver_cbp side
      (Tile.Construction.Select.SpellInjProved.h1 side)
      (5, [1]) (even_launch1_stockLabel side) Tile.Construction.Select.Select.zp u own hface with
      ⟨t, ht, l, hf, hc, hv, hu⟩ | hn
  · have hc5 : l.1 = 5 := Tile.Construction.Select.Confine.canon_eq_five
      (by simpa only [Tile.Construction.Select.Confine.canon_five] using hc)
    have hl : l = (5, [1]) := Prod.ext hc5 hv
    have ht1 : t Tile.Construction.Select.Select.zm = some (5, [1]) := by
      change t Tile.Construction.Select.Select.zm = some l at hf
      simpa only [hl] using hf
    have htile := even_numeric_launch1_inv side t ht ht1
    rw [hu, htile]
    exact Tile.Construction.Labels.SelExhaustion.render_eq side
        ((Tile.Construction.Family.Select.evenData side).luTile 1)
  · exact (hn (launch1_noOddKeyed side)).elim

end Tile.Construction.Passes.Out.FanOutEven

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

namespace Tile.Construction.Passes.Out.FanOutOddKeyed

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

end Tile.Construction.Passes.Out.FanOutOddKeyed

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.FanOutWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.FanOutWhole



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.FanOutEven in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.OutGateString in
open Tile.Construction.Labels.StringReplaceCertificate in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Labels.Inventory in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace (PhysicalTile) in
open Tile.Construction.Select.Select in
open Tile.Construction.Labels.SelExhaustion (tab σk) in
open Tile.Construction.Native.SelectClassifier (renderSelect) in
open Tile.Construction.Passes.Out.FanOutOwner (launchLabel) in
open Tile.Construction.Select.Fibres (StockLabel) in
theorem solution :
    ∀ (side : Fin 4) (u : PhysicalTile 3 String)
    (own : u ∈ (Tile.Construction.Family.Select.physicalFamily side).stock)
    (face : u Tile.Checker.TreeStock.zm = some (launchLabel side false)),
    u = Tile.Construction.Passes.Fan.OutGateString.installedOutLU side false :=
  @Tile.Construction.Passes.Out.FanOutEven.even_owned_inv_proof
end
