-- Prove2me | solution 1 for Tile.Construction.Intake.WholePrefixParents.pre_head_linked_of_bond
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:56:12.584569+00:00
-- url     : https://prove2.me/submissions/239f9241-ec7b-4002-84c7-4c457a7419aa

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Theorems.hex_30.hex_29.Thm_Tile_Construction_Arm_Serial_armMoves_serial
import Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
import Theorems.hex_9d.hex_a2.Thm_Tile_Construction_Intake_ProductiveOut_outExit_of_bond
import Theorems.hex_29.hex_a4.Thm_Tile_Construction_Intake_DeliveryPrefixParents_trunkMoves_serial
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
import Theorems.hex_24.hex_64.Thm_Tile_Construction_Return_KeyedReturnLinks_body_chain
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf
import Definitions.hex_49.hex_3b.Def_Tile_Construction_Transport_ReceiverGeometry
import Definitions.hex_6a.hex_78.Def_Tile_Construction_Native_SeedGate_grp
import Theorems.hex_fd.hex_36.Thm_Tile_Construction_Passes_Out_Word_bterm_output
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

-- source: Tile.Construction.Passes.Delay.Transducer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Transducer

theorem length_delayRow (m : ℕ) (w : List Bool) (hm : m ≤ w.length) :
    (delayRow m w).length = w.length := by
  simp [delayRow, List.length_take]; omega

theorem dropLast_take (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    (w.take k).dropLast = w.take (k - 1) := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1; omega

/-- The row that the pass of output `m` reads, with its last bit removed. -/
theorem dropLast_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    (delayRow m w).dropLast = List.replicate m false ++ w.take (w.length - 1 - m) := by
  unfold delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.dropLast_append_of_ne_nil hne, dropLast_take _ _ (by omega)]
  congr 2; omega

/-- One output pass takes the row of output `m` to the row of output `m + 1`. -/
theorem shift_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    shift (delayRow m w) = delayRow (m + 1) w := by
  unfold shift
  rw [dropLast_delayRow m w hm]
  simp [delayRow, List.replicate_succ]
  omega

/-- Output `m` deposits the input bit `w[L−1−m]`: the column is the word reversed. -/
theorem fallen_bit (w : List Bool) (m : ℕ) (hm : m < w.length) :
    fallen (delayRow m w) = w[w.length - 1 - m]? := by
  unfold fallen delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_getElem?, List.length_take,
    List.getElem?_take]
  rw [if_pos (by omega)]
  congr 1; omega

/-- **Fact 2 (final key).**  If the header bit is `1`, the final test on the row of output
`m < L` fires exactly at `m = L − 1`; no earlier output pass can be final.  The only bit that can
stand before an all-zero prefix at the last station is the header. -/
theorem final_iff (w : List Bool) (hw : w.head? = some true) (m : ℕ) (hm : m < w.length) :
    finalTest (delayRow m w) = true ↔ m = w.length - 1 := by
  unfold finalTest
  rw [dropLast_delayRow m w hm]
  simp only [List.all_append, List.all_replicate, Bool.not_false, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨_, h⟩
    by_contra hne
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hm
      | cons b w' => exact ⟨b, w', rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    have hk : (true :: w').length - 1 - m = (w'.length - m - 1) + 1 := by
      simp only [List.length_cons] at hne hm ⊢; omega
    have := h true (by rw [hk, List.take_succ_cons]; simp)
    simp at this
  · intro h
    refine ⟨by cases m <;> simp, ?_⟩
    have : w.length - 1 - m = 0 := by omega
    simp [this]

end Tile.Construction.Passes.Delay.Transducer



end

-- source: Tile.Construction.Passes.Delay.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Word

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Transducer

theorem run_length : ∀ (s : DState) (w : List Bool),
    (run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp [run, run_length (delta s b).2 w]

theorem delta_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) (b : Bool) : delta s b = (b, s) := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase => rfl
  | output phase first held seen => simp [idlePhase] at h

theorem run_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : ∀ w, run s w = (w, s)
  | [] => rfl
  | b :: w => by
      simp [run, delta_idle_info s ph h b, run_idle_info s ph h w]

theorem idle_key (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : keyOf s = .idle ph := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase =>
      simp only [idlePhase, Option.some.injEq] at h
      subst ph
      rfl
  | output phase first held seen => simp [idlePhase] at h

theorem delta_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen read : Bool) :
    delta (mkOutput phase h first held seen) read =
      (held, mkOutput phase h first read (seen || held)) := by
  simp [mkOutput, delta]

theorem any_cons_dropLast (held b : Bool) (w : List Bool) :
    (held :: b :: w).dropLast.any id =
      (held || (b :: w).dropLast.any id) := by
  simp [List.dropLast_cons_cons]

/-- The source output state writes its held bit and retains the last read bit.
This is the word-level fact consumed by the DELAY stage. -/
theorem run_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) : ∀ w,
    (run (mkOutput phase h first held seen) w).1 = (held :: w).dropLast ∧
    (run (mkOutput phase h first held seen) w).2 =
      mkOutput phase h first (lastOr held w)
        (seen || (held :: w).dropLast.any id)
  | [] => by simp [run, lastOr]
  | b :: w => by
      have ih := run_output phase h first b (seen || held) w
      simp [run, delta_output phase h first held seen b,
        ih.1, ih.2, lastOr, any_cons_dropLast, Bool.or_assoc]

theorem not_all_not (l : List Bool) : (!(l.all fun b => !b)) = l.any id := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

theorem lastOr_fallen (held : Bool) (u : List Bool) (hu : u ≠ []) :
    fallen u = some (lastOr held u) := by
  induction u generalizing held with
  | nil => exact absurd rfl hu
  | cons b u ih =>
      cases u with
      | nil => rfl
      | cons c u =>
          unfold fallen at ih ⊢
          rw [List.getLast?_cons_cons, ih b (by simp)]
          rfl

/-- An output pass started with no held/seen bit is exactly the source
delay-by-one transducer. -/
theorem run_outStart (phase : Fin 32) (h : outputPhase phase = true)
    (first : Bool) (u : List Bool) (hu : u ≠ []) :
    (run (mkOutput phase h first false false) u).1 = shift u ∧
    (run (mkOutput phase h first false false) u).2 =
      mkOutput phase h first (lastOr false u) (!finalTest u) := by
  obtain ⟨hout, hend⟩ := run_output phase h first false false u
  obtain ⟨b, v, rfl⟩ : ∃ b v, u = b :: v := by
    cases u with
    | nil => exact absurd rfl hu
    | cons b v => exact ⟨b, v, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [shift] using hout
  · rw [hend]
    simp [finalTest, not_all_not]

theorem stageRow_length (w : List Bool) : ∀ g,
    (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

theorem phase_table :
    ∀ r < 32, (phasePass (outsBefore r) = r ↔ isOutPhase r = true) := by decide

/-- Pass `g` is an output pass exactly when its phase is an output phase. -/
theorem outsBefore_add (g : ℕ) : outsBefore (g + 32) = outsBefore g + 17 := by
  unfold outsBefore; omega

theorem phasePass_add (m : ℕ) : phasePass (m + 17) = phasePass m + 32 := by
  unfold phasePass; omega

/-- The phase schedule is periodic: 32 passes carry 17 outputs. -/
theorem phasePass_outsBefore_shift (r q : ℕ) :
    phasePass (outsBefore (r + 32 * q)) = phasePass (outsBefore r) + 32 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 32 * (q + 1) = (r + 32 * q) + 32 by ring, outsBefore_add, phasePass_add, ih]
      ring

theorem output_iff (g : ℕ) : phasePass (outsBefore g) = g ↔ isOutPhase (g % 32) = true := by
  rw [← phase_table (g % 32) (Nat.mod_lt _ (by omega))]
  have key := phasePass_outsBefore_shift (g % 32) (g / 32)
  rw [Nat.mod_add_div] at key
  rw [key]
  have := Nat.mod_add_div g 32
  constructor <;> intro h <;> omega

theorem outsBefore_ge (g : ℕ) : g ≤ phasePass (outsBefore g) := by
  unfold phasePass outsBefore; omega

theorem outsBefore_succ_out (g : ℕ) (h : phasePass (outsBefore g) = g) :
    outsBefore (g + 1) = outsBefore g + 1 := by
  unfold phasePass outsBefore at *; omega

theorem outsBefore_succ_idle (g : ℕ) (h : phasePass (outsBefore g) ≠ g) :
    outsBefore (g + 1) = outsBefore g := by
  have := outsBefore_ge g
  unfold phasePass outsBefore at *; omega

theorem outsBefore_phasePass (m : ℕ) : outsBefore (phasePass m) = m := by
  unfold phasePass outsBefore; omega

theorem startOK_all : ∀ r < 32, 0 < r → startOK r = true := by decide

theorem start_table :
    ∀ r < 32, 0 < r →
      (isOutPhase r = true →
        startOf r false = outState r false false false ∧
        outInfo (outState r false false false) = some (r, false, false, false)) ∧
      (isOutPhase r = false → idlePhase (startOf r false) = some r) := by
  intro r hr hpos
  have h := startOK_all r hr hpos
  unfold startOK at h
  constructor
  · intro ho
    simpa [ho] using h
  · intro ho
    simpa [ho] using h

theorem initial_table :
    initial = outState 0 true false false ∧
    outInfo (outState 0 true false false) = some (0, true, false, false) ∧
    isOutPhase 0 = true := by decide

theorem start_table_zero :
    startOf 0 false = outState 0 false false false ∧
    outInfo (outState 0 false false false) = some (0, false, false, false) := by decide

/-- The start state of an output pass. -/
theorem passStart_out (g : ℕ) (h : isOutPhase (g % 32) = true) :
    passStart g = outState (g % 32) (decide (g = 0)) false false ∧
    outInfo (outState (g % 32) (decide (g = 0)) false false) =
      some (g % 32, decide (g = 0), false, false) := by
  unfold passStart
  by_cases hg : g = 0
  · subst hg
    rw [if_pos rfl]
    exact ⟨initial_table.1, initial_table.2.1⟩
  · have hgb : decide (g = 0) = false := decide_eq_false hg
    rw [if_neg hg, hgb]
    by_cases hr : g % 32 = 0
    · rw [hr]; exact start_table_zero
    · exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).1 h

/-- The start state of an idle pass. -/
theorem passStart_idle (g : ℕ) (h : isOutPhase (g % 32) = false) :
    idlePhase (passStart g) = some (g % 32) := by
  unfold passStart
  have hr : g % 32 ≠ 0 := by
    intro h0; rw [h0] at h; exact absurd h (by decide)
  have hg : g ≠ 0 := by intro h0; subst h0; exact hr rfl
  rw [if_neg hg]
  exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).2 h

theorem outState_eq (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) :
    outState phase.val first held seen = mkOutput phase h first held seen := by
  simp [outState, phase.isLt, h]

theorem delayRow_ne_nil (w : List Bool) (m : ℕ) (hm : m < w.length) :
    delayRow m w ≠ [] := by
  intro he
  have hlen := congrArg List.length he
  rw [length_delayRow m w (by omega), List.length_nil] at hlen
  omega

/-- Before pass `g`, the semantic control has applied precisely the output
passes preceding `g`. -/
theorem stageRow_eq (w : List Bool) :
    ∀ g, outsBefore g ≤ w.length → stageRow w g = delayRow (outsBefore g) w := by
  intro g
  induction g with
  | zero => intro _; simp [stageRow, outsBefore, delayRow]
  | succ g ih =>
      intro hle
      by_cases hout : phasePass (outsBefore g) = g
      · have hs := outsBefore_succ_out g hout
        have hlt : outsBefore g < w.length := by omega
        have hphase := (output_iff g).1 hout
        obtain ⟨hstart, _⟩ := passStart_out g hphase
        let phase : Fin 32 := ⟨g % 32, Nat.mod_lt _ (by omega)⟩
        have ho : outputPhase phase = true := by
          simpa [isOutPhase, phase.isLt, phase] using hphase
        simp only [stageRow]
        rw [ih (by omega), hstart, outState_eq phase ho,
          (run_outStart phase ho (decide (g = 0)) _ (delayRow_ne_nil w _ hlt)).1,
          hs, shift_delayRow _ _ hlt]
      · have hs := outsBefore_succ_idle g hout
        have hphase : isOutPhase (g % 32) = false := by
          cases hh : isOutPhase (g % 32)
          · rfl
          · exact absurd ((output_iff g).2 hh) hout
        simp only [stageRow]
        rw [ih (by omega), run_idle_info _ _ (passStart_idle g hphase), hs]

theorem outsBefore_le_last (w : List Bool) (g : ℕ) (hg : g ≤ phasePass (w.length - 1)) :
    outsBefore g ≤ w.length - 1 := by
  unfold phasePass outsBefore at *; omega

/-- **The keys of the DELAY stage.**  For a word with header `1` and length
`L ≥ 2`: output `m < L` happens at pass `p_m` and exposes the deposit key of
the bit `w[L-1-m]`, first exactly at `m = 0`, final exactly at `m = L - 1`;
every other pass up to `p_{L-1}` is idle. -/
theorem stage_keys (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ m < w.length, passKey w (phasePass m) =
      .deposit (phasePass m % 32) ((w[w.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = w.length - 1))) ∧
    (∀ g ≤ phasePass (w.length - 1), phasePass (outsBefore g) ≠ g →
      passKey w g = .idle (g % 32)) := by
  constructor
  · intro m hm
    have hob := outsBefore_phasePass m
    have hphase := (output_iff (phasePass m)).1 (by rw [hob])
    obtain ⟨hstart, _⟩ := passStart_out _ hphase
    have hrow := stageRow_eq w (phasePass m) (by rw [hob]; omega)
    rw [hob] at hrow
    have hne := delayRow_ne_nil w m hm
    let phase : Fin 32 := ⟨phasePass m % 32, Nat.mod_lt _ (by omega)⟩
    have ho : outputPhase phase = true := by
      simpa [isOutPhase, phase.isLt, phase] using hphase
    unfold passKey
    rw [hrow, hstart, outState_eq phase ho,
      (run_outStart phase ho (decide (phasePass m = 0)) _ hne).2]
    have hfall := lastOr_fallen false _ hne
    rw [fallen_bit w m hm] at hfall
    have hlast : lastOr false (delayRow m w) = (w[w.length - 1 - m]?).getD false := by
      rw [hfall]; rfl
    have hzero : decide (phasePass m = 0) = decide (m = 0) :=
      decide_eq_decide.mpr (by unfold phasePass; constructor <;> intro h <;> omega)
    rw [hlast, hzero]
    simp only [keyOf]
    by_cases hfin : m = w.length - 1
    · have hft : finalTest (delayRow m w) = true := (final_iff w hw m hm).2 hfin
      have hhead : (w[w.length - 1 - m]?).getD false = true := by
        have : w.length - 1 - m = 0 := by omega
        rw [this, ← List.head?_eq_getElem?, hw]; rfl
      have hm0 : decide (m = 0) = false := decide_eq_false (by omega)
      have hd : decide (m = w.length - 1) = true := decide_eq_true hfin
      simp [mkOutput, phase, hft, hhead, hm0, hd]
    · have hft : finalTest (delayRow m w) = false := by
        cases h : finalTest (delayRow m w)
        · rfl
        · exact absurd ((final_iff w hw m hm).1 h) hfin
      have hd : decide (m = w.length - 1) = false := decide_eq_false hfin
      simp [mkOutput, phase, phasePass, hft, hd]
      intro hm0
      subst m
      decide
  · intro g _ hout
    have hphase : isOutPhase (g % 32) = false := by
      cases h : isOutPhase (g % 32)
      · rfl
      · exact absurd ((output_iff g).2 h) hout
    have hidle := passStart_idle g hphase
    unfold passKey
    rw [run_idle_info _ _ hidle]
    exact idle_key _ _ hidle

/-- **The stage stops exactly at pass `p_{L-1}`.**  Every earlier pass exposes
a continuing key (idle, or a non-final deposit); pass `p_{L-1}` exposes the
final deposit of the header bit `1`.  The stage has `delayPasses L` passes. -/
theorem stage_stop (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ g < phasePass (w.length - 1), ∃ ph,
      passKey w g = .idle ph ∨ ∃ b f, passKey w g = .deposit ph b f false) ∧
    passKey w (phasePass (w.length - 1)) =
      .deposit (phasePass (w.length - 1) % 32) true false true := by
  obtain ⟨hdep, hidle⟩ := stage_keys w hw hL
  constructor
  · intro g hg
    by_cases hout : phasePass (outsBefore g) = g
    · have hm : outsBefore g < w.length - 1 := by
        have := outsBefore_le_last w g hg.le
        rcases Nat.lt_or_eq_of_le this with h | h
        · exact h
        · exfalso; rw [h] at hout; omega
      have hk := hdep (outsBefore g) (by omega)
      rw [hout] at hk
      have hd : decide (outsBefore g = w.length - 1) = false := decide_eq_false (by omega)
      rw [hd] at hk
      exact ⟨g % 32, Or.inr ⟨_, _, hk⟩⟩
    · exact ⟨g % 32, Or.inl (hidle g hg.le hout)⟩
  · have := hdep (w.length - 1) (by omega)
    rw [this]
    have h0 : w.length - 1 - (w.length - 1) = 0 := by omega
    have hm0 : decide (w.length - 1 = 0) = false := decide_eq_false (by omega)
    rw [h0, ← List.head?_eq_getElem?, hw, hm0]
    simp

end Tile.Construction.Passes.Delay.Word



end

-- source: Tile.Construction.Travel.RouteOK
section

set_option autoImplicit false

namespace Tile.Construction.Travel.RouteOK

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl (State written step finalKey initial FinalKey)

@[simp] theorem kind_bitS (v : Bool) : kind (bitS v) = .bit := by cases v <;> rfl

@[simp] theorem kind_sS (m : Bool) : kind (sS m) = .S := by cases m <;> rfl

@[simp] theorem kind_dS (x : Bool) : kind (dS x) = .D := by cases x <;> rfl

theorem runQ_cons (q : Q) (s : Sym) (l : List Sym) :
    runQ q (s :: l) = ((stepQ q s).1 :: (runQ (stepQ q s).2 l).1, (runQ (stepQ q s).2 l).2) := rfl

theorem cbSyms_append (a b : List Ctr) : cbSyms (a ++ b) = cbSyms a ++ cbSyms b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [cbSyms, ih]

theorem postSafe_append {l₁ l₂ : List Sym} (h₁ : PostSafe l₁) (h₂ : PostSafe l₂) :
    PostSafe (l₁ ++ l₂) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h₁ s h
  · exact h₂ s h

theorem postSafe_ctr (c : Ctr) : PostSafe (ctrSyms c) := by
  induction c with
  | nil => intro s hs; simp [ctrSyms] at hs
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    intro s hs
    simp only [ctrSyms, List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · simp
    · simp
    · exact ih s hs

theorem postSafe_sS_false : PostSafe [sS false] := by
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  simp

/-- `post` copies a post-safe list. -/
theorem run_post (k : Key) (l r : List Sym) (h : PostSafe l) :
    runQ (.post k) (l ++ r) = (l ++ (runQ (.post k) r).1, (runQ (.post k) r).2) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have hs := h s (List.mem_cons_self ..)
    have ht : PostSafe l := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hstep : stepQ (.post k) s = (s, .post k) := by
      obtain ⟨h1, h2, h3⟩ := hs
      simp only [stepQ]
      cases hk : kind s <;> simp_all
    rw [List.cons_append, runQ_cons, hstep, ih ht]
    rfl

/-- `fin` copies everything. -/
theorem run_fin (k : Key) (l : List Sym) : runQ (.fin k) l = (l, .fin k) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [runQ, stepQ, ih]

theorem run_post_tail (k : Key) (tl : List Sym) (h : TailOK tl) :
    runQ (.post k) tl = (tl, .fin k) := by
  obtain ⟨r, rest, rfl, hr⟩ := h
  rw [run_post k r _ hr, runQ_cons]
  simp [stepQ, run_fin]

theorem step_pre_bit (st : Mode) (n : ℕ) (b : Bool) :
    stepQ (.pre st n) (bitS b) = (bitS b, .pre st n) := by cases b <;> rfl

theorem step_dec0 (idx : ℕ) (bor nz b : Bool) :
    stepQ (.dec idx bor false nz) (bitS b) = (bitS b, .dec idx bor true nz) := by
  cases b <;> rfl

theorem step_dec1 (idx : ℕ) (bor nz a : Bool) :
    stepQ (.dec idx bor true nz) (bitS a) =
      (bitS (if bor then !a else a), .dec idx (bor && !a) false (nz || if bor then !a else a)) := by
  cases a <;> cases bor <;> rfl

theorem step_term0 (idx : ℕ) (b : Bool) :
    stepQ (.term idx false) (bitS b) = (bitS b, .term idx true) := by cases b <;> rfl

theorem step_term1 (idx : ℕ) :
    stepQ (.term idx true) (bitS false) = (bitS false, .term idx false) := rfl

theorem step_scan0 (k : PK) (nz b : Bool) :
    stepQ (.scan k false nz) (bitS b) = (bitS b, .scan k true nz) := by
  cases b <;> cases nz <;> rfl

theorem step_scan1 (k : PK) (nz a : Bool) :
    stepQ (.scan k true nz) (bitS a) = (bitS a, .scan k false (nz || a)) := by
  cases a <;> cases nz <;> rfl

/-- The `pre` phase skips unstarred counters. -/
theorem run_pre (st : Mode) (cnt : ℕ) (cs : List Ctr) (r : List Sym)
    (hc : cnt + cs.length ≤ 15) :
    runQ (.pre st cnt) (cbSyms cs ++ r) =
      (cbSyms cs ++ (runQ (.pre st (cnt + cs.length)) r).1,
        (runQ (.pre st (cnt + cs.length)) r).2) := by
  induction cs generalizing cnt with
  | nil => rfl
  | cons c cs ih =>
    have hbits : ∀ (d : Ctr) (r' : List Sym) (n : ℕ),
        runQ (.pre st n) (ctrSyms d ++ r') = (ctrSyms d ++ (runQ (.pre st n) r').1,
          (runQ (.pre st n) r').2) := by
      intro d r' n
      induction d with
      | nil => rfl
      | cons x d ihd =>
        obtain ⟨b, a⟩ := x
        simp only [ctrSyms, List.cons_append, runQ_cons, step_pre_bit, ihd]
    simp only [List.length_cons] at hc
    have hlt : ¬ 15 < cnt + 1 := by omega
    simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons, stepQ, kind_sS, hlt,
      if_false, sS_a4, Bool.not_false, if_true]
    rw [hbits, ih (cnt + 1) (by omega)]
    simp only [List.length_cons]
    rw [show cnt + 1 + cs.length = cnt + (cs.length + 1) by omega]

/-- The `dec` phase decrements a counter. -/
theorem run_dec (idx : ℕ) (c : Ctr) (bor nz : Bool) (r : List Sym) :
    runQ (.dec idx bor false nz) (ctrSyms c ++ r) =
      (ctrSyms (decGo bor c).1 ++
          (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).1,
        (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).2) := by
  induction c generalizing bor nz with
  | nil => simp [ctrSyms, decGo, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_dec0, step_dec1, decGo, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The `term` phase copies a zero counter. -/
theorem run_term (idx : ℕ) (c : Ctr) (hz : anyW c = false) (r : List Sym) :
    runQ (.term idx false) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.term idx false) r).1, (runQ (.term idx false) r).2) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [anyW, Bool.or_eq_false_iff] at hz
    obtain ⟨ha, hc⟩ := hz
    subst ha
    simp only [ctrSyms, List.cons_append, runQ_cons, step_term0, step_term1, ih hc]

/-- The `scan` phase copies a counter and records a nonzero working digit. -/
theorem run_scan (k : PK) (c : Ctr) (nz : Bool) (r : List Sym) :
    runQ (.scan k false nz) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.scan k false (nz || anyW c)) r).1,
        (runQ (.scan k false (nz || anyW c)) r).2) := by
  induction c generalizing nz with
  | nil => simp [ctrSyms, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_scan0, step_scan1, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The unstarred counters after the current one, then the separator `S`,
start with an unmarked `S` followed by post-safe symbols. -/
theorem cb_sep (cs : List Ctr) (tl : List Sym) :
    ∃ m, cbSyms cs ++ sS false :: tl = sS false :: (m ++ tl) ∧ PostSafe m := by
  induction cs with
  | nil => exact ⟨[], rfl, fun s hs => by simp at hs⟩
  | cons c cs ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨ctrSyms c ++ sS false :: m, ?_, ?_⟩
    · simp only [cbSyms, List.cons_append, List.append_assoc, hm]
    · exact postSafe_append (postSafe_ctr c)
        (postSafe_append (l₁ := [sS false]) postSafe_sS_false hs)

theorem run_head (μ : Mode) (x y : Bool) (r : List Sym) :
    runQ (.d μ false) ([dS x, dS y] ++ r) =
      ([dS x, dS y] ++ (runQ (.pre μ 0) r).1, (runQ (.pre μ 0) r).2) := by
  simp [runQ, stepQ]

/-- **A `D`-mode pass**: on the starred counter `c` (index `|pre| + 1 ≤ 15`)
with no final borrow (value `≥ 1`), the pass writes the decremented counter
and ends with `contD` if the result is nonzero, `contT` if it is zero. -/
theorem dec_pass (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (hpre : pre.length < 15) (hb : (decGo true c).2 = false) (htl : TailOK tl) :
    runQ (.d .D false) (trvWord x y pre c post tl) =
      (trvWord x y pre (decGo true c).1 post tl,
        .fin (if anyW (decGo true c).1 then .contD else .contT)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .D x y, run_pre .D 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_dec, hm, runQ_cons]
  simp only [stepQ, kind_sS, hb, Bool.false_or, sS_a4, Bool.or_false, if_false,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, hm]

/-- **A `T`-mode pass ending the stage at a TDN key**: on a zero counter whose
program key is `tdn*`, the pass erases the star and ends with that key. -/
theorem term_pass_tdn (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = true) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c post tl) =
      (trvWord0 x y pre c post tl, .fin (exitKey k false)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz, hm, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn, if_true,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord0, hm]

/-- **A `T`-mode pass moving to the next counter**: on a zero counter whose
program key `k` is not a TDN key, the pass erases the star, stars the next
counter `c'`, and ends with `exitKey k (c' ≠ 0)`. -/
theorem term_pass_move (x y : Bool) (pre : List Ctr) (c c' : Ctr) (post : List Ctr)
    (tl : List Sym) (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = false) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c (c' :: post) tl) =
      (trvWord x y (pre ++ [c]) c' post tl, .fin (exitKey k (anyW c'))) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz]
  simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn,
    Bool.false_eq_true]
  rw [run_scan, hm, runQ_cons]
  simp only [stepQ, kind_sS, if_false, Bool.false_or, Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, cbSyms_append, cbSyms, hm]

/-- **Binary decrement**: a counter of value `1 ≤ x < 2^w` decrements to the
counter of value `x - 1`, with no final borrow. -/
theorem decGo_ctrOf (pb : List Bool) (x : ℕ) (h1 : 1 ≤ x) (h2 : x < 2 ^ pb.length) :
    decGo true (ctrOf pb x) = (ctrOf pb (x - 1), false) := by
  induction pb generalizing x with
  | nil => simp at h2; omega
  | cons b pb ih =>
    simp only [List.length_cons, pow_succ] at h2
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hq : 1 ≤ x / 2 := by omega
      have hb : (x % 2 == 1) = false := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = true := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 - 1 := by omega
      simp only [ctrOf, decGo, hb, Bool.not_false, Bool.and_self, if_true, e1, e2]
      rw [ih (x / 2) hq (by omega)]
    · have hb : (x % 2 == 1) = true := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = false := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 := by omega
      have hrest : ∀ c : Ctr, decGo false c = (c, false) := by
        intro c
        induction c with
        | nil => rfl
        | cons y c ihc => obtain ⟨b', a'⟩ := y; simp [decGo, ihc]
      simp only [ctrOf, decGo, hb, Bool.not_true, Bool.and_false, if_true, e1, e2, hrest]

/-- **The decrement passes**: before pass `i < v` the leg is in mode `D` on
the word of value `v - i`, and pass `i` emits `contD` (`v - i - 1 ≠ 0`) or
`contT` (`= 0`), writing the word of value `v - i - 1`. -/
theorem leg_run (S : Stage) (v : ℕ) (hS : StageOK S v) :
    ∀ i, i ≤ v → legState S v i = (modeAt v i, S.word (v - i))
  | 0, _ => rfl
  | i + 1, h => by
    have ih := leg_run S v hS i (by omega)
    have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
      (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)])
      hS.tail
    rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
      anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
    have hmi : modeAt v i = .D := by simp [modeAt]; omega
    simp only [legState, ih, hmi]
    rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
      from rfl, hpass]
    simp only [finKey, Option.getD_some]
    refine Prod.ext ?_ ?_
    · by_cases h0 : v - i - 1 = 0
      · have : ¬ i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
      · have : i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
    · show trvWord _ _ _ _ _ _ = trvWord _ _ _ _ _ _
      rw [show v - i - 1 = v - (i + 1) by omega]

/-- **Keys of the decrement passes**: pass `i < v` emits `cont`, `contT`
exactly on the pass whose result is zero. -/
theorem leg_keys_cont (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ) (hi : i < v) :
    legKey S v i = some (if v - i - 1 ≠ 0 then .contD else .contT) := by
  rw [legKey, leg_run S v hS i hi.le]
  have hmi : modeAt v i = .D := by simp [modeAt, hi]
  have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
    (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)]) hS.tail
  rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
    anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
  simp only [hmi]
  rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
    from rfl, hpass]
  by_cases h0 : v - i - 1 = 0 <;> simp [finKey, h0]

/-- The zero counter of width `w`. -/
theorem anyW_ctrOf_zero (pb : List Bool) : anyW (ctrOf pb 0) = false := by
  induction pb with
  | nil => rfl
  | cons b pb ih => simp [ctrOf, anyW, ih]

/-- **The exit pass, next stage**: pass `v` emits `exitKey k (c' ≠ 0)` for
the stage's program key `k` and the next counter `c'`, and stars `c'`. -/
theorem leg_key_exit_move (S : Stage) (v : ℕ) (hS : StageOK S v) (k : PK) (c' : Ctr)
    (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    legKey S v v = some (exitKey k (anyW c')) ∧
      (runQ (.d (legState S v v).1 false) (legState S v v).2).1 =
        trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl := by
  rw [legKey, leg_run S v hS v le_rfl]
  have hmv : modeAt v v = .T := by simp [modeAt]
  simp only [hmv, Nat.sub_self]
  rw [show (Stage.word S 0) = trvWord S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl from rfl, hpost,
    term_pass_move _ _ _ _ _ _ _ k hS.pre_lt (anyW_ctrOf_zero _) hk htdn hS.tail]
  exact ⟨rfl, rfl⟩

theorem tRun_append (s : State) (l₁ l₂ : List Bool) :
    tRun s (l₁ ++ l₂) = ((tRun s l₁).1 ++ (tRun (tRun s l₁).2 l₂).1,
        (tRun (tRun s l₁).2 l₂).2) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons b l ih => simp [tRun, ih]

theorem stepQ_bad (s : Sym) : stepQ .bad s = (s, .bad) := rfl

theorem runQ_bad (l : List Sym) : (runQ .bad l).2 = .bad := by
  induction l with
  | nil => rfl
  | cons s l ih => simpa [runQ, stepQ_bad] using ih

/-- Under the codebook, the table simulates every non-failing structural run. -/
theorem tRun_sim (φ : Q → State)
    (hφ : ∀ (q : Q) (s : Sym), Reach q → (stepQ q s).2 ≠ .bad →
      tRun (φ q) s.bits = ((stepQ q s).1.bits, φ (stepQ q s).2)) :
    ∀ (l : List Sym) (q : Q), Reach q → (runQ q l).2 ≠ .bad →
      tRun (φ q) (symBits l) = (symBits (runQ q l).1, φ (runQ q l).2)
  | [], _, _, _ => rfl
  | s :: l, q, hq, hne => by
    have hs : (stepQ q s).2 ≠ .bad := by
      intro hb
      apply hne
      rw [runQ_cons]
      simp only
      rw [hb]
      exact runQ_bad l
    have ih := tRun_sim φ hφ l (stepQ q s).2 (Reach.next s hq hs)
      (by rw [runQ_cons] at hne; exact hne)
    simp only [symBits, List.flatMap_cons] at ih ⊢
    rw [tRun_append, hφ q s hq hs, ih, runQ_cons]
    rfl

/-- **One pass in the table**: under the codebook, if the structural pass in
mode `μ` on the word `l` ends with key `k`, the table started at the header
state `initial μ` on `1 · bits l` outputs `1 · bits` of the structural output
and ends at a final state of live key `k`. -/
theorem table_pass (hC : TrvCodebook) (μ : Mode) (l : List Sym) (k : Key)
    (hk : (runQ (.d μ false) l).2 = .fin k) :
    (tRun (initial μ) (true :: symBits l)).1 = true :: symBits (runQ (.d μ false) l).1 ∧
      finalKey (tRun (initial μ) (true :: symBits l)).2 = some (.live k) := by
  obtain ⟨φ, h0, h1, h2⟩ := hC
  have hsim := tRun_sim φ h1 l (.d μ false) (Reach.start μ) (by rw [hk]; simp)
  have e : tRun (initial μ) (true :: symBits l) =
      (true :: symBits (runQ (.d μ false) l).1, φ (.fin k)) := by
    simp only [tRun, (h0 μ).1, (h0 μ).2, hsim, hk]
  rw [e]
  exact ⟨rfl, h2 k⟩

/-- **The whole leg in the table** (modulo `TrvCodebook`): for a stage with
counter value `v`, the table's final key of pass `i < v` is `cont` (`contD`
while the decremented counter is nonzero, `contT` on the pass reaching zero),
and every pass writes the next pass's word. -/
theorem leg_keys_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ)
    (hi : i < v) :
    tableKey S v i = some (.live (if v - i - 1 ≠ 0 then .contD else .contT)) ∧
      (tRun (initial (legState S v i).1) (true :: symBits (legState S v i).2)).1 =
        true :: symBits (legState S v (i + 1)).2 := by
  have hk := leg_keys_cont S v hS i hi
  unfold legKey at hk
  have hfin : (runQ (.d (legState S v i).1 false) (legState S v i).2).2 =
      .fin (if v - i - 1 ≠ 0 then .contD else .contT) := by
    revert hk
    cases (runQ (.d (legState S v i).1 false) (legState S v i).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, h1⟩

/-- **The exit pass in the table, next stage** (modulo `TrvCodebook`): the
key is `exitKey k (c' ≠ 0)` and the output word stars the next counter. -/
theorem leg_exit_move_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v)
    (k : PK) (c' : Ctr) (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    tableKey S v v = some (.live (exitKey k (anyW c'))) ∧
      (tRun (initial (legState S v v).1) (true :: symBits (legState S v v).2)).1 =
        true :: symBits (trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl) := by
  obtain ⟨h, hw⟩ := leg_key_exit_move S v hS k c' post' hpost hk htdn
  unfold legKey at h
  have hfin : (runQ (.d (legState S v v).1 false) (legState S v v).2).2 =
      .fin (exitKey k (anyW c')) := by
    revert h
    cases (runQ (.d (legState S v v).1 false) (legState S v v).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, by rw [h1, hw]⟩

end Tile.Construction.Travel.RouteOK



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Construction.Passes.Fan.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Core

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem gate_launcher_bond (p : Parity) (k : Bay) :
    gateTile p k zp = bfLauncherTile (!p) zm := by
  simp [gateTile, bfLauncherTile, zp, zm]

end Tile.Construction.Passes.Fan.Core

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralMachine

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStateCode

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralStateCode



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

end Data

namespace Data

variable (D : Data)

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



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

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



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

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (Tile.Construction.Model.Scale.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

end Tile.Construction.Chain.RetentionCommit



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

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem tile_elbow (D : Data) (κ : Kind) (r : Row) : D.elbow.tile κ r = D.tile κ r := rfl

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stationName_noB (n : Nat) (h : n < stationNames.size) : NoB (stationNames[n]'h) := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_noByte _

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

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- A piece admitting no start, then a piece with no occurrence. -/
theorem noOcc_append {p q pat : String} (hp : NoStartIn p pat) (hq : NoOcc q pat) :
    NoOcc (p ++ q) pat := by
  intro i hi hlen
  simp only [String.toByteArray_append, ByteArray.size_append] at hi hlen ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hne⟩ := hq (i - p.toByteArray.size) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hik : i - p.toByteArray.size + k < q.toByteArray.size := by omega
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- **No match** (weak form of `replace_none`). -/
theorem replace_none_occ (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoOcc s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq hm
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
      have hlen' : q.offset.byteIdx + pat.toByteArray.size ≤ s.toByteArray.size := by
        simpa using hlen
      obtain ⟨k, hk, hne⟩ := hn q.offset.byteIdx (by simpa using hq') hlen'
      have h2 : s.toSlice.copy.toByteArray[q.offset.byteIdx + k]? = pat.toByteArray[k]? := by
        rw [getElem?_pos s.toSlice.copy.toByteArray _ (by omega),
          getElem?_pos pat.toByteArray _ hk, hb k hk]
      rw [String.copy_toSlice] at h2
      exact hne h2
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- The side spelling of `c43-r1-BF0 ++ T`. -/
theorem side_tail (k : Fin 4) (T : String) (hT0 : 0 < T.utf8ByteSize) (hB : NoByte 66 T)
    (hF : NoOcc T "FUP0") :
    sideSpell k ("c43-r1-BF0" ++ T) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ T) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" T _ (by decide) (by decide) hT0 (by decide +kernel)
      (noStartIn_of_noByte' 66 h0BF hbBF hB)]
  apply replace_none_occ _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noOcc_append (prefix_noFUP k.val k.isLt) hF

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

theorem refSys_tileSet : refSys.tileSet = refStock := rfl

theorem bond_pos_iff (a : GluePort Port) (p : Port) :
    0 < refSys.glue.interactionLaw.strength a (some p) ↔ a = some p := by
  cases a with
  | none => simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = p
    · subst h
      simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPh]
    · simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- **The receivers of a producing face are exactly the port's receiver**
(no stock enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (t : RT) (d : Direction 3) (p : Port) (ht : tileOf t d = some p)
    (hd : d = (inDir p).opposite) :
    incomingTiles refSys (tileOf t) d = {tileOf (recvR p)} := by
  ext u
  rw [mem_incomingTiles, Finset.mem_singleton, ht, bond_pos_iff, refSys_tileSet]
  constructor
  · rintro ⟨hu, hf⟩
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp hu
    rcases face_spec t' _ p hf with ⟨rfl, -⟩ | h
    · rfl
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨tileOf_mem _, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact recv_face p

/-- A blank face admits nothing. -/
theorem recv_blank (t : PhysicalTile 3 Port) (d : Direction 3) (ht : t d = none) :
    incomingTiles refSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < refSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem stepB_sound (Bl : List Pt) (pred : Pt) (a b : Pt × RT) (s : Pt)
    (h : stepB Bl pred a b = true) :
    GoodStep refSys (blk s Bl) (P (pred + s)) (toMove s a) (toMove s b) := by
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h
  cases hp : tileOf a.2 d with
  | none => rw [hp] at hd; exact absurd hd (by simp)
  | some p =>
    rw [hp] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    obtain ⟨⟨⟨hdir, hrecv⟩, hcell⟩, hall⟩ := hd
    refine ⟨d, ?_, ?_, fun e he => ?_⟩
    · simp only [toMove]; rw [nbr_P, mv_add, hcell]
    · simp only [toMove]; rw [recv_out a.2 d p hp hdir, hrecv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      simp only [toMove]
      rcases this with ((h1 | h2) | h3) | h4
      · exact absurd h1 he
      · exact Or.inr (Or.inr (recv_blank _ _ h2))
      · left; rw [nbr_P, mv_add, h3]
      · right; left
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h4)

theorem routeB_sound (Bl : List Pt) (s : Pt) :
    ∀ (pred : Pt) (xs : List (Pt × RT)), routeB Bl pred xs = true →
      GoodRoute refSys (blk s Bl) (P (pred + s)) (xs.map (toMove s))
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
    simp only [routeB, Bool.and_eq_true] at h
    exact ⟨stepB_sound Bl pred a b s h.1, routeB_sound Bl s a.1 (b :: rest) h.2⟩

/-- The tail (after the `bterm` head) into the first lower path: checked
against the guide cell above the first fork. -/
theorem tail_checked :
    routeB [(0, 8, 6)] (0, 2, 0) (tailPiece ++ [((0, 8, 4), .role (.lower .first 0))]) = true := by
  decide

/-- A segment followed by another segment: its fork's upper branch is blocked
by the guide cell `(-32, 8, 6)`. -/
theorem seg_checked_cont (ph : Phase) :
    routeB [(-32, 8, 6)] (0, 8, 5)
      (segPiece ph ++ [((-32, 8, 4), .role (.lower .middle 0))]) = true := by
  cases ph <;> decide

/-- The last segment, followed by the head: its fork's lower branch is blocked
by the head guard `(-32, 8, 4)`. -/
theorem seg_checked_last (ph : Phase) :
    routeB [(-32, 8, 4)] (0, 8, 5) (segPiece ph ++ [((-32, 8, 6), .role (.head 0))]) = true := by
  cases ph <;> decide

/-- The head path, ending with LIFT_1's LU. -/
theorem head_checked : routeB [] (0, 8, 5) (headPiece ++ [luEntry]) = true := by
  decide

theorem segPiece_cons (ph : Phase) :
    segPiece ph = ((0, 8, 4), .role (.lower ph 0)) :: (segPiece ph).tail := by
  cases ph <;> rfl

theorem headPiece_cons : headPiece = ((0, 8, 6), .role (.head 0)) :: headPiece.tail := rfl

theorem tailPiece_cons : tailPiece = ((0, 2, 1), .role (.tailRest 0)) :: tailPiece.tail := rfl

theorem toMove_shift (y z : ℤ) (t : RT) (k : ℕ) :
    toMove (sh (k + 1)) ((-32, y, z), t) = toMove (sh k) ((0, y, z), t) := by
  simp only [toMove, sh]
  congr 2
  ext <;> simp <;> ring

theorem getLast_map_append {α β : Type} (f : α → β) (l : List α) (a : α) :
    ∀ A0 x, (l ++ [a]).map f = A0 ++ [x] → x = f a := by
  intro A0 x h
  rw [List.map_append, List.map_singleton] at h
  have := (List.append_inj' h rfl).2
  simp at this
  exact this.symm

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

theorem segsM_headM_cons (k : ℕ) : ∃ C, segsM k ++ headM =
    (if k = 0 then toMove (sh 0) ((0, 8, 6), .role (.head 0))
      else toMove (sh k) ((0, 8, 4), .role (.lower .middle 0))) :: C := by
  cases k with
  | zero => exact ⟨_, by rw [segsM, List.nil_append, headM, headPiece_cons]; rfl⟩
  | succ k =>
    refine ⟨((segPiece .middle).tail).map (toMove (sh (k + 1))) ++ segsM k ++ headM, ?_⟩
    rw [if_neg (Nat.succ_ne_zero k), segsM]
    conv_lhs => rw [segPiece_cons]
    simp only [List.cons_append, List.map_cons, List.append_assoc]

/-- **One segment in front of a good remainder**: segment `k + 1` (either
phase), then the good remainder behind fork `k`.  The fork of segment `k + 1`
is blocked upward by `(32 k - 1, 8, 6)` if `k ≥ 1`, downward by the head guard
`(-1, 8, 4)` if `k = 0`. -/
theorem good_seg_step (ph : Phase) (k : ℕ) (B : Finset (Position 3))
    (hB6 : 1 ≤ k → P ((0, 8, 6) + sh k) ∈ B) (hB4 : k = 0 → P ((0, 8, 4) + sh 0) ∈ B)
    (hrest : GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)) :
    GoodRoute refSys B (P ((0, 8, 5) + sh (k + 1)))
      ((segPiece ph).map (toMove (sh (k + 1))) ++ (segsM k ++ headM)) := by
  obtain ⟨C, hC⟩ := segsM_headM_cons k
  rw [hC] at hrest ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh k)) _ _ ?_ hrest (by simp [segPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 1) _ _ (seg_checked_last ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 6 _ 0] at h
      rw [if_pos rfl]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB4 rfl using 2
      simp [sh]
    · have h := routeB_sound _ (sh (k + 1)) _ _ (seg_checked_cont ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 4 _ k] at h
      rw [if_neg hk]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB6 (Nat.one_le_iff_ne_zero.mpr hk) using 2
      simp only [sh]
      ext <;> simp <;> ring
  · intro A0 x hx
    rw [segPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    simp only [toMove, sh]
    congr 1
    ext <;> simp <;> ring

/-- The middle segments `k, …, 1` and the head are a good route behind the
fork of segment `k`. -/
theorem good_segs (B : Finset (Position 3)) (hB4 : P ((0, 8, 4) + sh 0) ∈ B) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ k → P ((0, 8, 6) + sh j) ∈ B) →
      GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)
  | 0, _ => by
    have h := routeB_sound [] (sh 0) _ _ head_checked
    exact GoodRoute.mono (blk_sub (by simp)) _ _ h
  | k + 1, hB6 => by
    rw [segsM, List.append_assoc]
    exact good_seg_step .middle k B (fun hk => hB6 k hk (Nat.le_succ k)) (fun _ => hB4)
      (good_segs B hB4 k fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))

theorem mem_blockers (m : ℕ) (c : Pt) : P c ∈ blockers m ↔ c ∈ blockersL m := by
  simp only [blockers, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', h⟩
    exact P_injective h ▸ hc'
  · intro h
    exact ⟨c, h, rfl⟩

/-- **The keyed return is a good route of the reference system** behind the
station's handoff head, against the blockers. -/
theorem good_route (m : ℕ) : GoodRoute refSys (blockers m) (P (headCell m)) (routeM m) := by
  have hB4 : P ((0, 8, 4) + sh 0) ∈ blockers m := by
    rw [mem_blockers]; simp [blockersL]
  have hB6 : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → P ((0, 8, 6) + sh j) ∈ blockers m := by
    intro j h1 h2
    rw [mem_blockers]
    simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range]
    right; right
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
  have hfirst := good_seg_step .first m (blockers m) (fun h => hB6 m h (Nat.le_succ m))
    (fun _ => hB4) (good_segs _ hB4 m fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))
  rw [routeM]
  have hcons : (segPiece .first).map (toMove (sh (m + 1))) ++ (segsM m ++ headM) =
      toMove (sh (m + 1)) ((0, 8, 4), .role (.lower .first 0)) ::
        (((segPiece .first).tail).map (toMove (sh (m + 1))) ++ (segsM m ++ headM)) := by
    conv_lhs => rw [segPiece_cons]
    rfl
  rw [hcons] at hfirst ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh (m + 1))) _ _ ?_ hfirst (by simp [tailPiece]) ?_
  · have h := routeB_sound _ (sh (m + 1)) _ _ tail_checked
    rw [List.map_append, List.map_singleton] at h
    refine GoodRoute.mono (blk_sub ?_) _ _ h
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact hB6 (m + 1) (by omega) le_rfl
  · intro A0 x hx
    rw [tailPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    rfl

section Joint

variable {L' : Type} [DecidableEq L']

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

/-- **Composition**: a linked first part, then a part linked to the context or to the first
part. -/
theorem Linked.append {ctx : Move → Prop} {l₁ l₂ : List Move} (h₁ : Linked ctx l₁)
    (h₂ : Linked (fun a => ctx a ∨ a ∈ l₁) l₂) : Linked ctx (l₁ ++ l₂) := by
  intro i
  by_cases hi : i.val < l₁.length
  · have hget : (l₁ ++ l₂).get i = l₁.get ⟨i.val, hi⟩ := by
      simp only [List.get_eq_getElem]; exact List.getElem_append_left hi
    rcases h₁ ⟨i.val, hi⟩ with ⟨j, hj, hl⟩ | ⟨a, ha, hl⟩
    · left
      refine ⟨⟨j.val, by rw [List.length_append]; omega⟩, hj, ?_⟩
      have hgj : (l₁ ++ l₂).get ⟨j.val, by rw [List.length_append]; omega⟩ = l₁.get j := by
        simp only [List.get_eq_getElem]; exact List.getElem_append_left j.isLt
      rw [hget, hgj]; exact hl
    · right; exact ⟨a, ha, by rw [hget]; exact hl⟩
  · have hk : i.val - l₁.length < l₂.length := by
      have := i.isLt; simp only [List.length_append] at this; omega
    have hget : (l₁ ++ l₂).get i = l₂.get ⟨i.val - l₁.length, hk⟩ := by
      simp only [List.get_eq_getElem]; exact List.getElem_append_right (by omega)
    rcases h₂ ⟨i.val - l₁.length, hk⟩ with ⟨j, hj, hl⟩ | ⟨a, ha | ha, hl⟩
    · left
      refine ⟨⟨j.val + l₁.length, by rw [List.length_append]; omega⟩, by simp only at hj ⊢; omega,
          ?_⟩
      have hgj : (l₁ ++ l₂).get ⟨j.val + l₁.length, by rw [List.length_append]; omega⟩ =
          l₂.get j := by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hget, hgj]; exact hl
    · right; exact ⟨a, ha, by rw [hget]; exact hl⟩
    · left
      obtain ⟨k, hk', hka⟩ := List.getElem_of_mem ha
      refine ⟨⟨k, by rw [List.length_append]; omega⟩, by simp only; omega, ?_⟩
      have hgk : (l₁ ++ l₂).get ⟨k, by rw [List.length_append]; omega⟩ = a := by
        simp only [List.get_eq_getElem]; rw [List.getElem_append_left hk']; exact hka
      rw [hget, hgk]; exact hl

theorem linked_of_serial {ctx : Move → Prop} {l : List Move} (hs : Serial l)
    (hfirst : ∀ h : 0 < l.length, ∃ a, ctx a ∧ SLink a (l[0]'h)) : Linked ctx l := by
  intro i
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => right; exact hfirst hk
  | succ k =>
    left
    exact ⟨⟨k, by omega⟩, by simp, hs k hk⟩

theorem serial_singleton (a : Move) : Serial [a] := fun _ h => absurd h (by simp)

/-- Two serial chains joined at a link of the last entry to the first. -/
theorem Serial.append {l₁ l₂ : List Move} (h₁ : Serial l₁) (h₂ : Serial l₂)
    (hj : ∀ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length),
      SLink (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h₂)) : Serial (l₁ ++ l₂) := by
  intro i h
  rw [List.length_append] at h
  by_cases hi : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
    exact h₁ i hi
  · by_cases hi' : i < l₁.length
    · have he : i = l₁.length - 1 := by omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      have h0 : i + 1 - l₁.length = 0 := by omega
      simp only [h0]
      subst he
      exact hj (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h3 : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [h3]
      exact h₂ (i - l₁.length) (by omega)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem head?_append_of {l m : List Move} {y : Move} (h : l.head? = some y) :
    (l ++ m).head? = some y := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

theorem head?_flatMap {n : Nat} (hn : 0 < n) (g : Fin n → List Move) {y : Move}
    (h : (g ⟨0, hn⟩).head? = some y) : ((List.finRange n).flatMap g).head? = some y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [List.finRange_succ, List.flatMap_cons]
  have h0 : (⟨0, hn⟩ : Fin (m+1)) = 0 := Fin.ext (by simp)
  rw [h0] at h
  exact head?_append_of h

section Root

variable (root : Root)

theorem seam_congr {l l' m m' : List Move} (h : Seam l m) (hl : l'.getLast? = l.getLast?)
    (hm : m'.head? = m.head?) : Seam l' m' := by
  intro a b ha hb
  rw [hl] at ha; rw [hm] at hb
  exact h a b ha hb

theorem serial_append_of_seam {l m : List Move} (hl : Serial l) (hm : Serial m)
    (hs : Seam l m) : Serial (l ++ m) := by
  refine Tile.Construction.Intake.DeliveryLinks.Serial.append hl hm ?_
  intro h₁ h₂
  apply hs
  · rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  · cases m with
    | nil => simp at h₂
    | cons b t => rfl

theorem ne_nil_of_head? {l : List Move} {y : Move} (h : l.head? = some y) : l ≠ [] := by
  rintro rfl; simp at h

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

/-- On `Tile.Construction.Encoding.GridLayout.slice` the planar step embeds as `vec (dirOf s)`. -/
theorem embed_sideStep (s : Side) : slice.embed (sideStep s) = vec (dirOf s) := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

/-- **The destination is the geometric neighbour across the face** used by
`Tile.Construction.Chain.RetentionCommit.transit_strip`. -/
theorem embed_destination (e : Edge) :
    slice.embed (destination e) = slice.embed e.1 + vec (dirOf e.2) := by
  simp only [destination, Position.translate, map_add, embed_sideStep]
  exact add_comm _ _

theorem rot_eq_rotSide (s : Side) (p : Pt) : rot p s.val = rotSide s p := by
  fin_cases s
  · rfl
  · rfl
  · rfl
  · show (-p.2.1, -(-p.1), p.2.2) = (-p.2.1, p.1, p.2.2)
    rw [neg_neg]

/-- Chain 0's final landing (`leg n .c0tdn).landing 12`) in the sender's
unrotated frame: `(px L − 1, 17h + 285, 0)`. -/
theorem landing12_eq (n : ℕ) :
    (leg n .c0tdn).landing 12 = (-32 * Lz n - 18, 17 * hz n + 285, 0) := by
  simp only [leg, Leg.landing, rot, Nat.zero_mod, Function.iterate_zero, id,
    Tile.Construction.Model.Scale.px]
  ext <;> simp <;> ring

theorem recv_rotSide (n : ℕ) (s : Side) (z : ℤ) :
    recv (Tile.Construction.Model.Scale.scaleR5 n) s (rotSide s
        (-32 * Lz n - 18, 17 * hz n + 285, z)) =
      rotSide s (gX n, gY n, z) := by
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  fin_cases s <;>
    simp only [recv, rotSide, dirOf, gX, gY,
      Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The gate as a cube offset of the destination block. -/
theorem gateCell_eq_at (n : ℕ) (b : Macro) (s : Side) :
    gateCell n b s = at_ n (slice.embed (destination (b, s))) (rotSide s (gX n, gY n, 0)) := by
  rw [gateCell, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n _ s,
    embed_destination, rot_eq_rotSide, landing12_eq, recv_rotSide]

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Intake.Lane
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Lane

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

theorem laneCell_gate (n : ℕ) (e : Edge) {q : Position 3} (h0 : q 0 = -1) (h1 : q 1 = 1)
    (h2 : q 2 = 0) : laneCell n e q = gateCell n e.1 e.2 := by
  rw [gateCell_eq_at, laneCell, lanePt, h0, h1, h2]
  have : ((gX n + -1 + 1, gY n + 1 - 1, (0 : ℤ)) : Pt) = (gX n, gY n, 0) :=
    Prod.ext (by ring) (Prod.ext (by ring) rfl)
  rw [this]

variable {SL : Type} [DecidableEq SL]

section Cube

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

end Cube

end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane

end Tile.Construction.Intake.Lane



end

-- source: Tile.Construction.Chain.Word
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Word

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Chain.MarkedCounter (Stage)

open Tile.Construction.Chain.MarkedCounter.V2

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

open Tile.Construction.Select.Select (encF enc)

theorem recsFrom_cb (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) :
    ∀ (k r : ℕ), recsFrom { c with cb := x } mk r k = recsFrom c mk r k
  | 0, _ => rfl
  | k + 1, r => by simp only [recsFrom, recsFrom_cb c mk x k (r + 1)]; rfl

section Codec

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe seedWord seedContent seedMarks)

open Tile.Construction.Model.WordCodec (tileIdx)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) (hn : code.tiles.length = n)

end Codec

end Tile.Construction.Chain.Word



end

-- source: Tile.Construction.Passes.Fan.OutGateString
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutGateString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.String

/-- The two source roles have the same actual String glue across the
vertical gate-to-LU bond, for every side, parity and bay. -/
theorem gate_launcher_string_bond (side : Fin 4) (p : Parity) (k : Bay) :
    installedGate side p k zp = sourceLauncher side (!p) zm := by
  simp only [installedGate, sourceLauncher, Tile.Construction.Frames.Frozen.tile_apply]
  have hp : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (outerFrame side).val)).symm zp = zp := by
    fin_cases side <;> rfl
  have hm : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (outerFrame side).val)).symm zm = zm := by
    fin_cases side <;> rfl
  rw [hp, hm]
  exact congrArg (Option.map (Tile.Construction.Frames.Frozen.label (outerFrame side)))
    (congrArg (Option.map (labelName side)) (gate_launcher_bond p k))

/-- The installed OUT incoming face retains the native code before rendering. -/
theorem installedOutLU_zm_code (side : Fin 4) (q : Bool) :
    installedOutLU side q zm = some (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectSpelling.spell side (q, (5, [1])))) := by
  fin_cases side <;> cases q <;> rfl

/-- The FAN launcher incoming face is the rendered shared BF launch constructor. -/
theorem sourceLauncher_zm_code (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = some (Tile.Construction.Frames.Frozen.label (outerFrame side)
      (labelName side (.bfLaunch q))) := by
  fin_cases side <;> rfl

/-- The physical FAN/OUT incoming-face question is exactly a source-renderer
correspondence: native OUT template 5/station 1 must spell the BF launch label.
All side geometry and frame suffixes cancel from this equivalence. -/
theorem launcher_zm_iff_renderer (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = installedOutLU side q zm ↔
      labelName side (.bfLaunch q) =
        Tile.Construction.Family.SelectSpelling.spell side (q, (5, [1])) := by
  rw [sourceLauncher_zm_code, installedOutLU_zm_code, Option.some.injEq]
  have hf : Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side = outerFrame side := by
    fin_cases side <;> rfl
  rw [hf]
  exact (Tile.Construction.Frames.Frozen.label_injective (outerFrame side)).eq_iff

/-- The source shared launcher and the actual installed OUT first LU have
exactly the same incoming String glue, with no spelling premise. -/
theorem sourceLauncher_zm (side : Fin 4) (q : Bool) :
    sourceLauncher side q zm = installedOutLU side q zm :=
  (launcher_zm_iff_renderer side q).2
      (Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch side q)

/-- The installed FAN gate bonds directly to the installed OUT first LU.
This closes the String spelling seam for every side, parity, and bay. -/
theorem gate_out_string_bond (side : Fin 4) (p : Parity) (k : Bay) :
    installedGate side p k zp = installedOutLU side (!p) zm :=
  (gate_launcher_string_bond side p k).trans (sourceLauncher_zm side (!p))

end Tile.Construction.Passes.Fan.OutGateString



end

-- source: Tile.Construction.Native.KeyParams
section

set_option autoImplicit false

namespace Tile.Construction.Native.KeyParams

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (transitionLab rawNative nativeStation outerBaseMoves outerBaseMove stationBaseFamily shearedStationFamily)

open Tile.Construction.Passes.Tdm.North (tile2 sourceStoreY)

open Tile.Construction.Native.KeyData (headLen headLen_eq)

/-- The installed gate is the frame image of the source gate. -/
theorem tdnGate_eq_frameTile (s : Side) (p : Bool) :
    Tile.Construction.Native.KeyData.tdnGate s p = frameTile s
        (Tile.Construction.Native.KeyData.gateSource p) := rfl

end Tile.Construction.Native.KeyParams



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P nbr_P mv_add blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute GoodRoute.mono GoodRoute.append blk_sub)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

omit [DecidableEq L'] in
theorem map_cons_head (g : EntR → PhysicalMove 3 L') (L : List EntR) (hL : L ≠ [])
    (R : List (PhysicalMove 3 L')) : L.map g ++ R = g (headE L) :: (L.tail.map g ++ R) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x L => rfl

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem relabel_setFaceR (g : LR → String) (t : PhysicalTile 3 LR) (d : Direction 3)
    (o : Option LR) :
    relabel g (setFaceR t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceR, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem serialTile_relabel (g : LR → String) (xs : List Pt) (producer : Pt) (incoming : LR)
    (edge : ℕ → LR) (finalPort : Option (Direction 3 × LR)) (i : Fin xs.length) :
    relabel g (serialTileR xs producer incoming edge finalPort i) =
      Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) i := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile, serialTileR, relabel,
    Tile.Construction.Passes.Lift.Lft1Route.point, Tile.Construction.Passes.Lift.Lft1Route.prior,
    Tile.Construction.Passes.Tdm.RouteFamily.point, Tile.Construction.Passes.Tdm.RouteFamily.prior]
  cases finalPort with
  | none => split_ifs <;> simp_all
  | some fp => split_ifs <;> simp_all

theorem roleTileU_spell (j : Pass) (p : Bool) (r : Role) :
    relabel (spellT j p) (roleTileU r) = Tile.Construction.Passes.Tdn.Route.roleTile j p r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR,
        Tile.Construction.Passes.Tdn.Route.roleTile,
      Tile.Construction.Passes.Tdn.Route.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR, Tile.Construction.Passes.Tdn.Route.roleTile,
      Tile.Construction.Passes.Tdn.Route.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR,
        Tile.Construction.Passes.Tdn.Route.roleTile,
      Tile.Construction.Passes.Tdn.Route.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

/-- **The local role tiles spelled are the TDN source role tiles**, every pass
and parity. -/
theorem roleTileL_spell (j : Pass) (p : Bool) (r : ShearedRole) :
    relabel (spellT j p) (roleTileL r) = Tile.Construction.Passes.Tdn.Route.shearedRoleTile j p
        r := by
  cases r with
  | base r =>
    have hb := roleTileU_spell j p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdn.Route.shearedRoleTile,
          Tile.Construction.Passes.Tdn.Route.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, Tile.Construction.Passes.Tdn.Route.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdn.Route.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdn.Route.shearedRoleTile,
          Tile.Construction.Passes.Tdn.Route.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, Tile.Construction.Passes.Tdn.Route.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdn.Route.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdn.Route.shearedRoleTile,
          Tile.Construction.Passes.Tdn.Route.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, Tile.Construction.Passes.Tdn.Route.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdn.Route.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    funext e
    cases c <;>
    simp only [roleTileL, bridgeRoleL, Tile.Construction.Passes.Tdn.Route.shearedRoleTile,
      Tile.Construction.Passes.Tdn.Route.bridgeTile,
          Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
      Tile.Construction.Passes.Tdm.North.tile2] <;>
    split_ifs <;> simp only
                    [relabel, tile2R,
                    Tile.Construction.Passes.Tdm.North.tile2] <;> split_ifs <;> rfl

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

theorem headE_eT : (headE eT).c = (31, 2, 0) := by decide

theorem eT_ne : eT ≠ [] := by
  have h : eT.isEmpty = false := by decide
  simpa using h

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem OutputPath.append {D : Data} {s u t : Nat} {i₁ i₂ o₁ o₂ : List Bool}
    (h₁ : OutputPath D s i₁ o₁ u) (h₂ : OutputPath D u i₂ o₂ t) :
    OutputPath D s (i₁ ++ i₂) (o₁ ++ o₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) t r hr hs hb hk (ih h₂)

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a ∧
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ Tile.Construction.Take.Prime.SemTake a z := by
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Passes.Delay.Generation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Out.OutgoingSource

/-- The outgoing source evaluator on the DELAY control is the DELAY word run. -/
theorem bitRun_delay_eq : ∀ (s : Tile.Construction.Passes.Delay.Control.DState) (w : List Bool),
    bitRun Tile.Construction.Passes.Delay.Control.delta s w =
        Tile.Construction.Passes.Delay.Word.run s w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun, Tile.Construction.Passes.Delay.Word.run, bitRun_delay_eq _ w]

/-- A DELAY run's key is the stage key of its original word and generation. -/
theorem run_key_eq (run : DelayRun) :
    run.key = Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation := by
  unfold DelayRun.key DelayRun.finalState Tile.Construction.Passes.Delay.Word.passKey
  simp only [Engine.finalState, Engine.delta, Engine.initial, DelayRun.word, DelayRun.initial]
  exact congrArg (fun x => Tile.Construction.Passes.Delay.Control.keyOf x.2) (bitRun_delay_eq _ _)

/-- At the last generation the key is the final deposit. -/
theorem key_last (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation = lastGeneration run.original.bits) :
    run.key = .deposit (lastGeneration run.original.bits % 32) true false true := by
  rw [run_key_eq, hg]
  exact (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).2

/-- An idle key is not the last generation. -/
theorem lt_of_idle (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) {phase : ℕ}
    (hk : run.key = .idle phase) : run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

/-- A continuing key is not the last generation. -/
theorem lt_of_continuing (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits)
    (hk : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

theorem bitRun_length {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool), (bitRun delta s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp only [bitRun, List.length_cons, bitRun_length delta _ w]

theorem output_length (m : Engine) (w : List Bool) : (Engine.output m w).length = w.length :=
  bitRun_length _ _ _

theorem tdm_bitRun (j : Fin 3) :
    ∀ (s : (Engine.tdm j).State) (w : List Bool), (bitRun (Engine.tdm j).delta s w).1 = w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun]
    rw [tdm_bitRun j _ w]
    rfl

theorem tdm_output (j : Fin 3) (w : List Bool) : Engine.output (.tdm j) w = w :=
  tdm_bitRun j _ w

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Transport.BayWord
section

set_option autoImplicit false

namespace Tile.Construction.Transport.BayWord

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage cursorMarks)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Fan.StructuralWord (fanRun fanInit bayBit chainDigits fan_word)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **The marks of the bay word**: the stage marks after the last ALIGN/PACE phase. -/
theorem stage_fan (lv : ℕ × Fin 4) {j n : ℕ} (hj : j < n) :
    stage lv j n (n + 1) = ⟨none, none, some (j + 1), some lv, none, some j⟩ := by
  unfold stage cursorMarks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stage_fan_sstar (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).sstar = none := by rw [stage_fan lv hj]

theorem stage_fan_bdag (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).bdag = some (j + 1) := by rw [stage_fan lv hj]

end Tile.Construction.Transport.BayWord



end

-- source: Tile.Construction.Travel.Word
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Word

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms postSyms sTarget)

open Tile.Construction.Travel.RouteOK (bitS sS eS dS ctrSyms trvWord trvWord0 symBits ctrOf anyW Stage StageOK TailOK PostSafe tRun modeAt prog exitKey PK Ctr)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedCounters pad5)

open Tile.Construction.Travel.TrvKey (Key Mode)

open Tile.Construction.Travel.TrvControl (finalKey initial FinalKey)

open Tile.Construction.Passes.Out.OutgoingSource (Engine)

theorem bitRun_travel (μ : Mode) : ∀ (s : Tile.Construction.Travel.TrvControl.State)
    (w : List Bool),
    Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.delta (.travel μ)) s w = tRun s w
  | _, [] => rfl
  | s, b :: w => by
      have ih := bitRun_travel μ (Tile.Construction.Travel.TrvControl.step s b) w
      simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun, tRun, Engine.delta]
      rw [ih]
      rfl

/-- **TravelSymBridge-1.** The installed TRAVEL engine is `tRun` from its header state. -/
theorem engine_travel_eq_tRun (μ : Mode) (w : List Bool) :
    Engine.output (.travel μ) w = (tRun (initial μ) w).1 ∧
      Engine.finalState (.travel μ) w = (tRun (initial μ) w).2 := by
  have h := bitRun_travel μ (initial μ) w
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem symBits_toT_sym (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : symBits (toT s) =
    encF s := by
  cases s <;> rfl

theorem symBits_append (l₁ l₂ : List Tile.Construction.Travel.RouteOK.Sym) :
    symBits (l₁ ++ l₂) = symBits l₁ ++ symBits l₂ := by
  simp [symBits]

/-- **TravelSymBridge-2.** -/
theorem symBits_toT (l : List Tile.Construction.Passes.Out.CarriedWord.Sym) :
    symBits (l.flatMap toT) = bits l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [List.flatMap_cons, symBits_append, ih, symBits_toT_sym,
          Tile.Construction.Select.SiteIndex.bits_cons]

theorem toT_cnts (c : List (Bool × Bool)) :
    (c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2).flatMap toT =
        ctrSyms c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
      obtain ⟨b, a⟩ := x
      rw [List.map_cons, List.flatMap_cons, ih]
      rfl

theorem toT_cbSyms_unstarred (ss : Option ℕ) : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    (∀ j, i ≤ j → j < i + cs.length → ss ≠ some j) →
    (Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i cs).flatMap toT =
        Tile.Construction.Travel.RouteOK.cbSyms cs
  | _, [], _ => rfl
  | i, c :: cs, h => by
      have hi : decide (ss = some i) = false := by
        simpa using h i le_rfl (by simp)
      have ih := toT_cbSyms_unstarred ss (i + 1) cs
        (fun j h1 h2 => h j (by omega) (by simp; omega))
      simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, hi, List.flatMap_cons,
          List.flatMap_append, toT_cnts, ih]
      rfl

theorem trvTail_eq (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) (y : Option ℕ) :
    trvTail { c with cb := x } { mk with sstar := y } = trvTail c mk := by
  simp only [trvTail, Tile.Construction.Chain.Word.recsFrom_cb,
      Tile.Construction.Chain.Word.recsFrom_sstar]
  rfl

/-- A rendered word with the star on the counter `ctr` is `trvWord`. -/
theorem render_toT_star (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = some pre.length) :
    (render c mk).flatMap toT = trvWord c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred (some pre.length) 0 pre (fun j _ h2 => by simp; omega)
  have h2 := toT_cbSyms_unstarred (some pre.length) (pre.length + 1) post
    (fun j h1 _ => by simp; omega)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    decide_true, Tile.Construction.Chain.Word.tailSyms, trvWord, trvTail, List.cons_append,
        List.append_assoc]
  rfl

/-- A rendered word with no star whose counter block is `pre ++ ctr :: post` is `trvWord0`. -/
theorem render_toT_none (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = none) :
    (render c mk).flatMap toT = trvWord0 c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred none 0 pre (fun j _ _ => by simp)
  have h2 := toT_cbSyms_unstarred none (pre.length + 1) post (fun j _ _ => by simp)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    Tile.Construction.Chain.Word.tailSyms, trvWord0, trvTail, List.cons_append, List.append_assoc]
  rfl

theorem slot_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    slot k j = Tile.Construction.Chain.Word.chainLast k := by
  unfold slot
  rcases chain_shape N k with h | h | h <;> omega

theorem ctrOf_zero : ∀ (pb : List Bool), ctrOf pb 0 = pb.map fun b => (b, false)
  | [] => rfl
  | b :: pb => by simp [ctrOf, ctrOf_zero pb]

theorem spentC_slot (N k j : ℕ) (hs : slot k j < 15) :
    spentC ((seedCB N).getD (slot k j) []) = ctrOf (pbOf N k j) 0 := by
  rw [ctrOf_zero, pbOf, spentC, List.map_map]
  rfl

theorem preCB_succ (N k j : ℕ) (hs : slot k j < 15) :
    preCB N k (j + 1) = preCB N k j ++ [ctrOf (pbOf N k j) 0] := by
  have hl := seedCB_length N
  have hd : j < ((seedCB N).drop (sTarget k)).length := by
    simp only [List.length_drop, hl]; unfold slot at hs; omega
  rw [← spentC_slot N k j hs, preCB, preCB, List.take_succ_eq_append_getElem hd, List.map_append,
    List.append_assoc, List.getElem_drop, getD_eq_getElem' (by rw [hl]; exact hs)]
  rfl

theorem postCB_succ (N k j : ℕ) (hs : slot k j + 1 < 15) :
    postCB N k j = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) := by
  have hs' : slot k (j + 1) < 15 := by unfold slot at hs ⊢; omega
  have hl := seedCB_length N
  rw [← seedCB_slot N k (j + 1) hs', postCB, postCB,
    List.drop_eq_getElem_cons (by rw [hl]; exact hs), getD_eq_getElem' (by rw [hl]; exact hs')]
  rfl

/-- The block of the first pass of stage `0` is the canonical block. -/
theorem stageCB_first (N k : ℕ) (hs : slot k 0 < 15) :
    stageCB N k 0 (stageVal N k 0) = seedCB N := by
  have hl := seedCB_length N
  rw [stageCB, ← seedCB_slot N k 0 hs, preCB, postCB, List.take_zero, List.map_nil,
    List.append_nil, getD_eq_getElem' (by rw [hl]; exact hs)]
  simp only [slot, Nat.add_zero]
  rw [← List.drop_eq_getElem_cons, List.take_append_drop]

/-- `spend` as take / spent middle / drop. -/
theorem spend_split (l : List Ctr) (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi < l.length) :
    Tile.Construction.Chain.Word.spend lo hi l =
      l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC ++
        spentC (l.getD hi []) :: l.drop (hi + 1) := by
  rw [getD_eq_getElem' hhi]
  apply List.ext_getElem
  · simp [Tile.Construction.Chain.Word.length_spend]; omega
  · intro i h1 h2
    simp only [Tile.Construction.Chain.Word.spend, List.getElem_mapIdx]
    by_cases ha : i < lo
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
      simp [show ¬ (lo ≤ i) by omega]
    · by_cases hb : i < hi
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.length_take,
          List.length_drop]
        rw [if_pos ⟨by omega, by omega⟩]
        simp only [Tile.Construction.Chain.Word.zeroW, spentC]
        congr 2
        omega
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hc : i = hi
        · subst hc
          simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
          rw [if_pos ⟨by omega, le_rfl⟩]
          have : i - (min lo l.length + min (i - lo) (l.length - lo)) = 0 := by omega
          simp only [this, List.getElem_cons_zero, Tile.Construction.Chain.Word.zeroW, spentC]
        · have hlen : (l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC).length = hi := by
            simp; omega
          obtain ⟨t, ht⟩ : ∃ t, i - hi = t + 1 := ⟨i - hi - 1, by omega⟩
          simp only [hlen, ht, List.getElem_cons_succ, List.getElem_drop]
          rw [if_neg (by omega)]
          congr 1
          omega

/-- The final block of the last stage is `spend (sTarget k) (chainLast k) (seedCB N)`. -/
theorem stageCB_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    preCB N k j ++ ctrOf (pbOf N k j) 0 :: postCB N k j =
      Tile.Construction.Chain.Word.spend (sTarget k) (Tile.Construction.Chain.Word.chainLast k)
          (seedCB N) := by
  have hs : slot k j < 15 := slot_lt N k j (by omega)
  have hlast := slot_last N k j hj
  have hl := seedCB_length N
  rw [spend_split _ _ _ (by rw [← hlast]; unfold slot; omega) (by rw [hl, ← hlast]; exact hs),
    ← hlast, ← spentC_slot N k j hs, preCB, postCB]
  simp only [slot, Nat.add_sub_cancel_left, List.append_assoc]

/-- **StageWord.** -/
theorem stageWord_eq (c : Content) (mk : Marks) (N k j q : ℕ)
    (hj : j < (chainVals N k).length) :
    stageWord c mk N k j q =
      true :: symBits ((stageOf c mk N k j).word (stageVal N k j - q)) := by
  have hs := slot_lt N k j hj
  unfold stageWord
  rw [← symBits_toT, render_toT_star _ _ (preCB N k j) (ctrOf (pbOf N k j) (stageVal N k j - q))
    (postCB N k j) rfl (by simp [preCB_length N k j hs]), trvTail_eq]
  rfl

/-- The first TRAVEL word of chain `k` is LIFT₁'s output word (§1.3). -/
theorem stageWord_first (c : Content) (mk : Marks) (N k : ℕ) (hcb : c.cb = seedCB N) :
    stageWord c mk N k 0 0 = true :: bits (render c { mk with sstar := some (sTarget k) }) := by
  have hs : slot k 0 < 15 := slot_lt N k 0 (by rcases chain_shape N k with h | h | h <;> omega)
  unfold stageWord
  rw [Nat.sub_zero, stageCB_first N k hs, ← hcb]
  rfl

/-- **W4, decrement pass.** On pass `q < V_j` of stage `j` the installed TRAVEL engine (mode
`modeAt V_j q = D`) writes the word of pass `q + 1` and ends with `contD` (`V_j - q - 1 ≠ 0`)
or `contT`. -/
theorem travel_step (c : Content) (mk : Marks) (N k j q : ℕ) (hj : j < (chainVals N k).length)
    (hq : q < stageVal N k j) :
    Engine.output (.travel (modeAt (stageVal N k j) q)) (stageWord c mk N k j q) =
        stageWord c mk N k j (q + 1) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) q))
          (stageWord c mk N k j q)) =
        some (.live (if stageVal N k j - q - 1 ≠ 0 then .contD else .contT)) := by
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_keys_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS q hq
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS q hq.le
  have h1 := Tile.Construction.Travel.RouteOK.leg_run S V hS (q + 1) hq
  rw [h0, h1] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V q) (stageWord c mk N k j q)
  rw [eo, ef, stageWord_eq c mk N k j q hj, stageWord_eq c mk N k j (q + 1) hj]
  exact ⟨hout, hkey⟩

/-- **W4, exit to the next stage.** On pass `q = V_j` of a non-final stage `j` the engine (mode
`T`) writes the first word of stage `j + 1` and ends with `exitKey pk true`
(`nextD`/`delayD`/`tdmD`), `pk` the program key of the slot. -/
theorem travel_exit (c : Content) (mk : Marks) (N k j : ℕ) (hj : j + 1 < (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = false) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) = stageWord c mk N k (j + 1) 0 ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk true)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  have hs1 : slot k j + 1 < 15 := by
    have := slot_lt N k (j + 1) hj; unfold slot at this ⊢; omega
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hpost : S.post = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) :=
    postCB_succ N k j hs1
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_exit_move_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS
    pk _ _ hpost (by rw [hpre]; exact hpk) htdn
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS V le_rfl
  rw [h0] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  have hnz : anyW (ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1))) = true := by
    have hs' : slot k (j + 1) < 15 := slot_lt N k (j + 1) hj
    have hlt : stageVal N k (j + 1) < 2 ^ (pbOf N k (j + 1)).length :=
      (stageOK_canonical c mk N k (j + 1) hj).fits
    rw [Tile.Construction.Travel.RouteOK.anyW_ctrOf _ _ hlt]
    simpa using (stageVal_pos N k (j + 1) hj).ne'
  rw [hnz] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', stageWord_eq c mk N k (j + 1) 0 hj, Nat.sub_zero]
  refine ⟨?_, hkey⟩
  rw [hout]
  show true :: symBits (trvWord c.dig.1 c.dig.2 (preCB N k j ++ [ctrOf (pbOf N k j) 0]) _ _ _) = _
  rw [← preCB_succ N k j hs]
  rfl

/-- **W4, the last exit.** On pass `q = V_j` of the last stage the engine (mode `T`) erases the
star and writes `render (spentContent k c) {mk with sstar := none}` (every working digit of the
chain's slots spent), ending with the TDN key `exitKey pk false`. -/
theorem travel_last (c : Content) (mk : Marks) (N k j : ℕ) (hcb : c.cb = seedCB N)
    (hj : j + 1 = (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = true) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) =
        true :: bits (render (Tile.Construction.Chain.Word.spentContent k c)
            { mk with sstar := none }) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk false)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hrun := Tile.Construction.Travel.RouteOK.term_pass_tdn S.x S.y S.pre (ctrOf S.pb 0) S.post
      S.tl pk
    hS.pre_lt (Tile.Construction.Travel.RouteOK.anyW_ctrOf_zero _) (by rw [hpre]; exact hpk) htdn
        hS.tail
  have hmT : modeAt V V = .T := by simp [modeAt]
  obtain ⟨hout, hkey⟩ := Tile.Construction.Travel.RouteOK.table_pass
      Tile.Construction.Travel.TrvCodebook.codebook .T
    (S.word 0) (exitKey pk false) (by rw [Tile.Construction.Travel.RouteOK.Stage.word, hrun])
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', Nat.sub_self, hmT]
  refine ⟨?_, hkey⟩
  have hcb' : (Tile.Construction.Chain.Word.spentContent k c).cb = S.pre ++ ctrOf S.pb 0 ::
      S.post := by
    simp only [Tile.Construction.Chain.Word.spentContent, hcb]
    exact (stageCB_last N k j hj).symm
  rw [hout, Tile.Construction.Travel.RouteOK.Stage.word, hrun]
  show true :: symBits (trvWord0 S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl) = _
  rw [← symBits_toT, render_toT_none _ _ S.pre (ctrOf S.pb 0) S.post hcb' rfl]
  have ht : trvTail (Tile.Construction.Chain.Word.spentContent k c) { mk with sstar := none } =
      trvTail c mk :=
    trvTail_eq c mk _ _
  rw [ht]
  rfl

end Tile.Construction.Travel.Word



end

-- source: Tile.Construction.Passes.Cbp.Keys
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Select.Select (Data)

theorem installed_liveKeys (side : Fin 4) (odd : Bool) :
    (cbpData side odd).liveKeys = [0,1,2,3] := by
  fin_cases side <;> cases odd <;> rfl

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-- A good step of the reference system is a port step (its bonds are port equality). -/
theorem portStep_of_good {B : Finset (Position 3)} {pred : Position 3}
    {a b : PhysicalMove 3 Port}
    (h : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep
      Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred a b) : PortStep a b := by
  obtain ⟨out, h1, h2, -⟩ := h
  have hm : b.2 ∈ incomingTiles Tile.Construction.Passes.Out.BtermLiftJ.refSys a.2 out := by
    rw [h2]; exact Finset.mem_singleton_self _
  rw [mem_incomingTiles] at hm
  obtain ⟨p, hb, ha, -⟩ :=
    (GluePhysics.bond_pos_iff Tile.Construction.Passes.Out.BtermLiftJ.refPh _ _).mp hm.2
  exact ⟨out, p, h1, ha, hb⟩

theorem portChain_of_good {B : Finset (Position 3)} :
    ∀ (pred : Position 3) (l : List (PhysicalMove 3 Port)),
      Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute
        Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred l → PortChain l
  | _, [], _ => fun _ h => absurd h (by simp)
  | _, [_], _ => fun _ h => absurd h (by simp)
  | _, a :: b :: rest, ⟨hs, hr⟩ => by
    intro i h
    cases i with
    | zero => exact portStep_of_good hs
    | succ i =>
      have := portChain_of_good a.1 (b :: rest) hr i
        (by simp only [List.length_cons] at h ⊢; omega)
      simpa using this

theorem PortChain.last {l : List (PhysicalMove 3 Port)} {x : PhysicalMove 3 Port}
    (h : PortChain (l ++ [x])) (i : Nat) (hi : i + 1 = l.length) :
    PortStep (l[i]'(by omega)) x := by
  have := h i (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.getElem_append_left (by omega)] at this
  have hx : (l ++ [x])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) = x := by
    rw [List.getElem_append_right (by omega)]
    simp [hi]
  rw [hx] at this
  exact this

/-- The keyed return with its LU is a port chain. -/
theorem route_chain (m : Nat) : PortChain (Tile.Construction.Passes.Out.BtermLiftJ.routeM m) :=
  portChain_of_good _ _ (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)

/-- The first body cell is the tail cell `(0,2,1)` of the last station. -/
theorem bodyM_cons (m : Nat) : ∃ C, Tile.Construction.Passes.Out.BtermLiftJ.bodyM m =
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
        (m + 1))
      ((0, 2, 1), .role (.tailRest 0)) :: C :=
  ⟨_, by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,
        Tile.Construction.Passes.Out.BtermLiftJ.tailPiece_cons]
    rfl⟩

/-- **The last body cell launches the LU**: its `+z` face is `launch`, toward `(-1,18,1)`. -/
theorem body_last (m : Nat) (i : Nat) (hi : i + 1 =
    (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).length) :
    nbr ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).1
        Tile.Construction.Family.SelectKeyedRoute.zp =
      Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
          Tile.Construction.Passes.Out.BtermLiftJ.sh 0) ∧
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).2
        Tile.Construction.Family.SelectKeyedRoute.zp = some Port.launch := by
  have hr := route_chain m
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq] at hr
  obtain ⟨out, p, h1, h2, h3⟩ := hr.last i hi
  have h3' : Tile.Construction.Passes.Out.BtermLiftJ.luTile out.opposite = some p := h3
  unfold Tile.Construction.Passes.Out.BtermLiftJ.luTile at h3'
  split_ifs at h3' with hd
  have hout : out = Tile.Construction.Family.SelectKeyedRoute.zp := by
    rw [← Direction.opposite_opposite out, hd]; rfl
  subst hout
  refine ⟨h1, ?_⟩
  rw [h2, ← Option.some.inj h3']

/-- **Frame transport of a port chain**: a port chain renamed by `g`, framed by the frozen frame
`T` of the placing frame, is a serial chain. -/
theorem serial_of_chain (f : NativeFrame) (T : Fin 4) (hT : f.turn = T) (g : Port → String)
    (l : List (PhysicalMove 3 Port)) (h : PortChain l) :
    Serial (l.map fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile T
                            (GlueLift.liftTile g m.2))) := by
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  obtain ⟨out, p, h1, h2, h3⟩ := h i hi
  subst hT
  refine frame_sLink f _ _ _ _ out.opposite ?_ (g p) ?_ ?_
  · rw [← h1]; exact nbr_nbr_opposite _ _
  · rw [GlueLift.liftTile_apply, h3]; rfl
  · rw [Direction.opposite_opposite, GlueLift.liftTile_apply, h2]; rfl

theorem placed_returnMoves {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start)
        (f : NativeFrame) :
    placed f exit.returnMoves = (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (word.bits.length - 1)).map
      fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile
                  (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            m.2)) := by
  simp only [placed, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves,
    List.map_map]
  rfl

/-- **(1) The placed keyed return is a serial chain.** -/
theorem return_serial {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
        Serial (placed f exit.returnMoves) := by
  rw [placed_returnMoves]
  exact serial_of_chain f _ hT _ _ (body_chain _)

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem nativeSpell_zero (odd : Bool) (c : Nat) (b : Bool) (T : String)
    (h : (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[c]? = some (0, b, T)) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (c, []) = some T := by
  unfold Tile.Construction.Family.SelectSpelling.nativeSpell?
  dsimp only
  rw [h]
  rfl

theorem stationNames_al : Tile.Construction.Family.SelectSpelling.stationNames[0]? =
    some "H.al" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames, Array.getElem?_map]
  change ((#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    Tile.Construction.Family.SelectSpelling.stationPositiveQOrder.map
        (fun k => StateName.q (k + 1)))[0]?).map
      StateName.text = _
  rw [Array.getElem?_append_left (by simp)]
  rfl

theorem stationNames_pa : Tile.Construction.Family.SelectSpelling.stationNames[2]? =
    some "H.pa" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames, Array.getElem?_map]
  change ((#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    Tile.Construction.Family.SelectSpelling.stationPositiveQOrder.map
        (fun k => StateName.q (k + 1)))[2]?).map
      StateName.text = _
  rw [Array.getElem?_append_left (by simp)]
  rfl

/-- A station-name lookup that succeeds is in range. -/
theorem stationName_at {n : Nat} {x : String}
    (h : Tile.Construction.Family.SelectSpelling.stationNames[n]? = some x) :
    ∃ hn : n < Tile.Construction.Family.SelectSpelling.stationNames.size,
      Tile.Construction.Family.SelectSpelling.stationNames[n]'hn = x := by
  have hn : n < Tile.Construction.Family.SelectSpelling.stationNames.size := by
    by_contra hc
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt hc)] at h
    cases h
  refine ⟨hn, ?_⟩
  rw [Array.getElem?_eq_getElem hn] at h
  exact Option.some.inj h

/-- The key-head classes `keyId key` of the exporter's template table: arity zero, the side-`0` prefix
and the structural text (one lookup per parity and key). -/
theorem tail_template (odd : Bool) (key : Key) :
    (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[keyId key]? =
      some (0, false, "c43-r1-BF0" ++ tailText odd key) := by
  cases odd <;> cases key <;> decide +kernel

/-- The side-free string facts of the text: nonempty, no `B`, no `FUP0` inside. -/
theorem tailText_ok (odd : Bool) (key : Key) :
    0 < (tailText odd key).utf8ByteSize ∧
      Tile.Construction.Select.StoreSpelling.NoByte 66 (tailText odd key) ∧
      Tile.Construction.Select.SpellInj.NoOcc (tailText odd key) "FUP0" := by
  cases odd <;> cases key <;> decide +kernel

/-- **The key heads' `+z` labels** are the keyed returns' spelled `tailEdge 0`. -/
theorem spell_head (side : Fin 4) (odd : Bool) (key : Key) :
    Tile.Construction.Family.SelectSpelling.spell side (odd, (keyId key, [])) =
      Tile.Construction.Family.SelectKeyedRoute.spell side odd key (.tailEdge 0) := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨h0, hB, hF⟩ := tailText_ok odd key
  change Tile.Construction.Family.SelectSpelling.sideSpell side
    ((Tile.Construction.Family.SelectSpelling.nativeSpell? odd (keyId key, [])).getD _) = _
  rw [nativeSpell_zero odd (keyId key) false _ (tail_template odd key), Option.getD_some,
    Tile.Construction.Select.SpellInj.side_tail side _ h0 hB hF]
  unfold Tile.Construction.Family.SelectKeyedRoute.spell
  simp only [htoString]
  rw [← show ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" by decide]
  unfold tailText
  repeat rw [String.append_assoc]

/-- The LU launch class `5` of the exporter's template table: arity one, the side-`0` prefix,
the structural head, the placeholder and `,3]]]` (one lookup per parity). -/
theorem launch_template (p : Bool) :
    (if p then Tile.Construction.Family.SelectSpelling.oddTemplates else
                Tile.Construction.Family.SelectSpelling.evenTemplates)[5]? =
      some (1, false, ("c43-r1-BF0" ++ launchHead p) ++ ("{0}" ++ ",3]]]")) := by
  cases p <;> decide +kernel

/-- The side-free string facts of the launch head: no `{`, `B`, `F`; nonempty. -/
theorem launchHead_ok (p : Bool) :
    Tile.Construction.Select.StoreSpelling.NoB (launchHead p) ∧
      0 < (launchHead p).utf8ByteSize := by
  cases p <;> decide +kernel

/-- The class-`5` label of parity `p` at station `s`, spelled, for every side. -/
theorem launch_spelled (side : Fin 4) (p : Bool) (s : Nat)
    (hs : s < Tile.Construction.Family.SelectSpelling.stationNames.size) :
    Tile.Construction.Family.SelectSpelling.spell side (p, (5, [s])) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (launchHead p ++ (Tile.Construction.Family.SelectSpelling.stationNames[s] ++
            ",3]]]"))) := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  rw [Tile.Construction.Select.StoreSpelling.nativeSpell_one_station p 5 s _ (launch_template p) hs,
    Option.getD_some]
  exact Tile.Construction.Select.StoreSpelling.spell_one_exact side (launchHead p) ",3]]]" _
    (launchHead_ok p).1 (by decide) (Tile.Construction.Select.StoreSpelling.stationName_noB s hs)
    (launchHead_ok p).2 (by decide)

/-- **The ALIGN/PACE launch labels**: the `-z` label `(5, [s])` of the LU of parity `p` at the
ALIGN (`s = 0`) / PACE (`s = 2`) start state is the launch of a return of parity `!p`. -/
theorem spell_launch (side : Fin 4) (p : Bool) :
    Tile.Construction.Family.SelectSpelling.spell side (p, (5, [0])) =
        Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .align ∧
      Tile.Construction.Family.SelectSpelling.spell side (p, (5, [2])) =
        Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .pace := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨h0, hal⟩ := stationName_at stationNames_al
  obtain ⟨h2, hpa⟩ := stationName_at stationNames_pa
  rw [launch_spelled side p 0 h0, launch_spelled side p 2 h2, hal, hpa]
  unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
  simp only [htoString, Bool.not_not]
  unfold launchHead
  constructor <;> repeat rw [String.append_assoc]

end Spell

/-- The key head's `+z` face is `(key, [])`. -/
theorem head_face (side : Fin 4) (odd : Bool) (key : Key) :
    (cbpData side odd).head (keyId key) Tile.Construction.Family.SelectKeyedRoute.zp =
      some (keyId key, []) := by
  fin_cases side <;> cases odd <;> cases key <;> decide +kernel

/-- The key head's `+z` face is the spelled `tailEdge 0` of the keyed return of that key. -/
theorem head_zp (side : Fin 4) (odd : Bool) (key : Key) :
    ((cbpData side odd).head (keyId key) Tile.Construction.Family.SelectKeyedRoute.zp).map
        (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l)) =
      some (Tile.Construction.Family.SelectKeyedRoute.spell side odd key (.tailEdge 0)) := by
  rw [head_face, Option.map_some, spell_head]

/-- The first tail cell receives `tailEdge 0` on `-z`. -/
theorem tail0_zm :
    Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))
      Tile.Construction.Family.SelectKeyedRoute.zm = some (.tailEdge 0) := by decide

/-- The LU's `-z` face is the launch class at the source state. -/
theorem lu_face (side : Fin 4) (odd : Bool) :
    (cbpData side odd).luKind.face Tile.Construction.Family.SelectKeyedRoute.zm =
      some ((cbpData side odd).launchClass, [Tile.Construction.Select.Select.Sel.s]) := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem launch_data (side : Fin 4) (odd : Bool) :
    (cbpData side odd).launchClass = 5 ∧
      (Tile.Construction.Align.Chain.sideTable side odd).alignStart = 0 ∧
      (Tile.Construction.Align.Chain.sideTable side odd).paceStart = 2 := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

/-- The ALIGN launch of a return of parity `odd` is the `-z` label of the opposite-parity LU at
the ALIGN start state. -/
theorem launch_align (side : Fin 4) (odd : Bool) :
    Tile.Construction.Family.SelectSpelling.spell side (!odd, ((cbpData side (!odd)).launchClass,
        [(Tile.Construction.Align.Chain.sideTable side (!odd)).alignStart])) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .align := by
  obtain ⟨h1, h2, -⟩ := launch_data side (!odd)
  rw [h1, h2, (spell_launch side (!odd)).1, Bool.not_not]

theorem cbp_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n = Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

theorem origin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    cbpStationOrigin side odd len c = Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [cbpStationOrigin, cbp_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem origin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    cbpStationOrigin side odd len 0 = 0 := by
  simp only [cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold NativeFrame.shift NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem getElem_zero_of_eq {α : Type} {l : List α} {y : α} {rest : List α} (h : l = y :: rest)
    (hl : 0 < l.length) : l[0]'hl = y := by
  subst h; rfl

theorem getElem_map_eq {α β : Type} {l' : List β} {l : List α} {g : α → β} (e : l' = l.map g)
    (i : Nat) (h : i < l'.length) :
    l'[i]'h = g (l[i]'(by subst e; simpa using h)) := by
  subst e; simp

/-- **(2) Head seam**: the extra tile (the key head at `(31,2,0)` of the last column) links the
first return cell `(0,2,1) + sh L` on its `+z` face. -/
theorem head_link {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
    SLink (f.place (Position.translate (cbpStationOrigin side odd word.bits.length exit.column.val)
          (Tile.Checker.TreeStock.pos 31 2 0)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
            ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t))))
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 2, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh (word.bits.length - 1 + 1))),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))))) := by
  rw [← hT]
  refine frame_sLink f _ _ _ _ Tile.Construction.Family.SelectKeyedRoute.zm ?_
    (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key (.tailEdge 0)) ?_ ?_
  · have hf := exit.final
    rw [origin_val side odd _ _ exit.column.isLt]
    show nbr (Tile.Construction.Passes.Out.BtermLiftJ.P _)
        Tile.Construction.Family.SelectKeyedRoute.zm = _
    rw [Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.mv,
        Tile.Construction.Passes.Out.BtermLiftJ.dv, Tile.Construction.Passes.Out.BtermLiftJ.sh,
        Position.translate, Tile.Checker.TreeStock.pos] <;> omega
  · rw [GlueLift.liftTile_apply, tail0_zm]; rfl
  · show ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t)
      Tile.Construction.Family.SelectKeyedRoute.zp).map _ = _
    rw [exit.live]
    exact head_zp side odd exit.key

/-- **(1)+(2) The extra tile followed by the placed keyed return is a serial chain.** -/
theorem extra_return_serial {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
    Serial (placed f (exit.extraMoves ++ exit.returnMoves)) := by
  have hsplit : placed f (exit.extraMoves ++ exit.returnMoves) =
      placed f exit.extraMoves ++ placed f exit.returnMoves := List.map_append ..
  rw [hsplit]
  refine Serial.append (serial_singleton _) (return_serial exit f hT) ?_
  intro _ h2
  obtain ⟨C, hC⟩ := bodyM_cons (word.bits.length - 1)
  have hl : placed f exit.returnMoves =
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 2, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh (word.bits.length - 1 + 1))),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))))) ::
        C.map fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile
                        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
              m.2)) := by
    rw [placed_returnMoves, hC]; rfl
  rw [getElem_zero_of_eq hl]
  exact head_link exit f hT

/-- **The last return cell launches**: for any tile `tb` whose `-z` face is the spelled launch,
the last placed return cell links `tb` at `(-1,18,1)` of the return frame. -/
theorem return_launch {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (tb : PhysicalTile 3 String)
    (htb : tb Tile.Construction.Family.SelectKeyedRoute.zm =
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key))
    (i : Nat) (hi : i + 1 = (placed f exit.returnMoves).length) :
    SLink ((placed f exit.returnMoves)[i]'(by omega))
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 18, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
            tb) := by
  have hlen : (placed f exit.returnMoves).length =
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).length := by
    rw [placed_returnMoves, List.length_map]
  rw [getElem_map_eq (placed_returnMoves exit f) i]
  obtain ⟨h1, h2⟩ := body_last (word.bits.length - 1) i (by omega)
  have := frame_sLink f
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).1
    (Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
        Tile.Construction.Passes.Out.BtermLiftJ.sh 0))
    (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2) tb
    Tile.Construction.Family.SelectKeyedRoute.zm
    (by rw [← h1]; exact nbr_nbr_opposite _ Tile.Construction.Family.SelectKeyedRoute.zp)
    (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key) htb
    (show (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2)
        Tile.Construction.Family.SelectKeyedRoute.zp = _ by rw [GlueLift.liftTile_apply, h2]; rfl)
  rw [hT] at this
  exact this

end Tile.Construction.Return.KeyedReturnLinks



end

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

end Tile.Construction.Select.ExitTake



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem step_zm : zm.step = pos 0 0 (-1) := by
  funext i; fin_cases i <;> simp [Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply]

theorem step_ym : ym.step = pos 0 (-1) 0 := by
  funext i; fin_cases i <;> simp [Direction.step, ym, pos, AxisSign.coefficient, Pi.single_apply]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem pos_ext {a b c a' b' c' : ℤ} (ha : a = a') (hb : b = b') (hc : c = c') :
    pos a b c = pos a' b' c' := by
  subst ha hb hc; rfl

theorem tpos (a b c : ℤ) : Tile.Checker.TreeStock.pos a b c = pos a b c := rfl

theorem kchain_get : ∀ (l : List Slot), KChain l →
    ∀ (i : Nat) (h : i + 1 < l.length), KLink (l[i]'(by omega)) (l[i + 1]'h)
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | x :: y :: rest, hc, i, h => by
    have hc' : KLink x y ∧ KChain (y :: rest) := hc
    cases i with
    | zero => exact hc'.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact kchain_get (y :: rest) hc'.2 i (by simp only [List.length_cons] at h ⊢; omega)

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

/-- **The installed CBP data are good**: even data by its route certificate, odd data
through the elbow rewrite. -/
theorem cbp_good (side : Fin 4) (odd : Bool) : Good (cbpData side odd) := by
  unfold cbpData
  cases odd with
  | false => exact good_of_wf (even_wf side)
  | true => exact good_elbow (odd_wf side)

theorem frame_sLink_j (f : NativeFrame) (j : Fin 4) (hj : f.turn = j) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile j ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile j tb) := by
  subst hj; exact frame_sLink f pa pb ta tb e hpos l hb ha

theorem kLink_sLink (f : NativeFrame) (j : Fin 4) (hj : f.turn = j) (O : Position 3)
    (φ : ℕ × List Sel → String)
    (ev : Kind → TileType 3 (GluePort String)) (hev : ∀ κ q, ev κ q = (κ.face q).map φ)
    {x y : Slot} (h : KLink x y) :
    SLink (f.place (Position.translate O x.1), Tile.Construction.Frames.Frozen.tile j (ev x.2.1))
      (f.place (Position.translate O y.1), Tile.Construction.Frames.Frozen.tile j (ev y.2.1)) := by
  subst hj
  obtain ⟨o, hpos, F, hx, hy⟩ := h
  refine frame_sLink f _ _ _ _ o.opposite ?_ (φ F) ?_ ?_
  · rw [← hpos]
    simp only [nbr, Position.translate, Direction.step_opposite]
    abel
  · rw [hev, hy]; rfl
  · rw [hev, Direction.opposite_opposite, hx]; rfl

theorem spell_tile (side : Fin 4) (odd : Bool) (r : Row) (κ : Kind) (q : Direction 3) :
    GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        ((cbpData side odd).tile κ r) q =
      (κ.face q).map fun F => Tile.Construction.Family.SelectSpelling.spell side
        (odd, (F.1, F.2.map (evalSel (cbpData side odd).keyOf r))) := by
  rw [GlueLift.liftTile_apply, Data.tile_apply, Option.map_map]; rfl

theorem serial_map (g : Slot → Move) (l : List Slot) (hc : KChain l)
    (hg : ∀ x y, KLink x y → SLink (g x) (g y)) : Serial (l.map g) := by
  intro i h
  simp only [List.getElem_map]
  exact hg _ _ (kchain_get l hc i (by simpa using h))

/-- **(a) Every CBP station is a serial chain.** -/
theorem station_serial (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat) (r : Row) :
    Serial (stationMoves side odd f L c r) :=
  serial_map _ _ ((cbp_good side odd).chain r.b r.bp)
    (fun _ _ h => kLink_sLink f _ hf _ _ _ (spell_tile side odd r) h)

theorem map_last {α β : Type} (g : α → β) (l : List α) (x : α) (hx : l.getLast? = some x)
    (h : 0 < (l.map g).length) : (l.map g)[(l.map g).length - 1]'(by omega) = g x := by
  have hl : (l.map g).getLast? = some (g x) := by rw [List.getLast?_map, hx]; rfl
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
  exact Option.some.inj hl

theorem map_head {α β : Type} (g : α → β) (l : List α) (y : α) (hy : l.head? = some y)
    (h : 0 < (l.map g).length) : (l.map g)[0]'h = g y := by
  cases l with
  | nil => exact absurd hy (by simp)
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy; rfl

theorem station_last (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row)
    (x : Slot) (hx : ((cbpData side odd).slots r.b r.bp).getLast? = some x)
    (h₁ : 0 < (stationMoves side odd f L c r).length) :
    (stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega) =
      (f.place (Position.translate (cbpStationOrigin side odd L c) x.1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).tile x.2.1 r))) :=
  map_last _ _ x hx h₁

theorem station_head (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row)
    (y : Slot) (hy : ((cbpData side odd).slots r.b r.bp).head? = some y)
    (h₂ : 0 < (stationMoves side odd f L c r).length) :
    (stationMoves side odd f L c r)[0]'h₂ =
      (f.place (Position.translate (cbpStationOrigin side odd L c) y.1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).tile y.2.1 r))) :=
  map_head _ _ y hy h₂

/-- **(b) Column seam**: the fork of column `c` links the launch of column `c+1`, for every
row `r'` read from the target `r.t`. -/
theorem column_seam (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat)
        (hc : c + 1 < L) (r r' : Row)
    (hs : r'.s = r.t) (h₁ : 0 < (stationMoves side odd f L c r).length)
    (h₂ : 0 < (stationMoves side odd f L (c + 1) r').length) :
    SLink ((stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega))
      ((stationMoves side odd f L (c + 1) r')[0]'h₂) := by
  obtain ⟨x, hxl, hx1, hxzp, -⟩ := (cbp_good side odd).last r.b r.bp
  obtain ⟨y, hyh, hy1, hyzm⟩ := (cbp_good side odd).head r'.b r'.bp
  rw [station_last side odd f L c r x hxl h₁, station_head side odd f L (c + 1) r' y hyh h₂]
  refine frame_sLink_j f _ hf _ _ _ _ zm ?_
    (Tile.Construction.Family.SelectSpelling.spell side
        (odd, ((cbpData side odd).launchClass, [r.t]))) ?_ ?_
  · rw [hx1, hy1, Tile.Construction.Tower.PredCell.cbpStationOrigin_val side odd L c (by omega),
      Tile.Construction.Tower.PredCell.cbpStationOrigin_val side odd L (c + 1) hc, step_zm]
    simp only [Position.translate, tpos, pos_add]
    apply pos_ext <;> push_cast <;> ring
  · rw [spell_tile, hyzm]; simp [evalSel, hs]
  · rw [spell_tile, show zm.opposite = zp from rfl, hxzp]; simp [evalSel]

/-- **(c) Exit seam**: the fork links the handoff head of its live reset key. -/
theorem exit_seam (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat) (r : Row)
    (hlive : (cbpData side odd).keyOf r.t ∈ (cbpData side odd).liveKeys)
    (h₁ : 0 < (stationMoves side odd f L c r).length) :
    SLink ((stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega))
      (headMove side odd f L c ((cbpData side odd).keyOf r.t)) := by
  obtain ⟨x, hxl, hx1, -, hxyp⟩ := (cbp_good side odd).last r.b r.bp
  rw [station_last side odd f L c r x hxl h₁]
  unfold headMove
  refine frame_sLink_j f _ hf _ _ _ _ ym ?_
    (Tile.Construction.Family.SelectSpelling.spell side
      (odd, ((cbpData side odd).resetClass, [(cbpData side odd).keyOf r.t]))) ?_ ?_
  · rw [hx1, step_ym]
    simp only [Position.translate, tpos]
    rw [add_left_comm, pos_add]
    norm_num
  · rw [GlueLift.liftTile_apply, (cbp_good side odd).headKey _ hlive]; rfl
  · rw [spell_tile, show ym.opposite = yp from rfl, hxyp]; simp [evalSel]

/-- `CbpExit.extraMoves`, placed by the frame, is the head move of the exit column. -/
theorem exit_extra {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4}
    {odd : Bool}
    {start : Nat} (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd
        start) (f : NativeFrame) :
    exit.extraMoves.map (fun m => (f.place m.1, m.2)) =
      [headMove side odd f word.bits.length exit.column.val
        ((cbpData side odd).keyOf exit.trace.row.t)] := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves, headMove,
      List.map_cons,
    List.map_nil]

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Invariant.StationTake
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationTake

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Prefix.Source

open Tile.Construction.Tower.History

open Tile.Construction.Select.Select (Row)

/-- **A TAKE source state is not keyed.**  Its source name is a `SemTake` source, while
every installed state with key id `< 4` carries one of the four live key names. -/
theorem take_source_keyed (side : Fin 4) (odd : Bool) (s : Nat) (b bp : Bool) (t : Nat)
    (hn : Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t = true) :
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s := by
  obtain ⟨a, z, hs, -, -, -, hsem⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names s t b
      bp hn
  have hlt : s < 2904 := by
    have := (Array.getElem?_eq_some_iff.mp hs).1
    rwa [Tile.Construction.Family.SelectSpelling.stationStateNames_size] at this
  obtain ⟨hnD, -, -, -, hkey, hname, -⟩ := Tile.Construction.Passes.Cbp.Keys.liveKeyTables side odd
  have hsD : s < (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).n := by
      rw [hnD]; exact hlt
  by_contra hcon
  have hk : ∃ key : Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey,
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = key.id := by
    have h4 : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s < 4 := by omega
    rcases (by omega : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 0 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 1 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 2 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s =
            3) with h | h | h | h
    · exact ⟨.align, h⟩
    · exact ⟨.fup, h⟩
    · exact ⟨.pace, h⟩
    · exact ⟨.bterm, h⟩
  obtain ⟨key, hkid⟩ := hk
  have hidx : s = key.index := ((hkey s hsD key).mp hkid)
  have hnm : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some key.name := by
    rw [hidx]; exact (hname key).1
  rw [hs] at hnm
  have ha : a = key.name := Option.some.inj hnm
  subst ha
  cases key <;> simp [Tile.Construction.Take.Prime.SemTake,
                  Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.name] at hsem

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Invariant.StationTake



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

theorem six_le_recsFrom (c : Content) (mk : Marks) : ∀ (r k : ℕ),
    6 * k ≤ (bits (recsFrom c mk r k)).length
  | _, 0 => by simp [recsFrom]
  | r, k + 1 => by
    have ih := six_le_recsFrom c mk (r + 1) k
    have h6 : (bits [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))]).length = 6 :=
      rfl
    simp only [recsFrom, recSyms, bits_append, bits_cons, List.length_append] at ih ⊢
    have : (Tile.Construction.Select.Select.encF
        (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r)))).length = 6 := rfl
    omega

theorem six_n_le_render (c : Content) (mk : Marks) : 6 * c.n ≤ (bits (render c mk)).length := by
  have h := six_le_recsFrom c mk 1 c.n
  simp only [render, bits_append, bits_cons, List.length_append]
  omega

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

/-- `parAt p m = p ⊕ [m odd]`. -/
theorem parAt_eq (p : Bool) (m : ℕ) : Tile.Construction.Passes.Fup.Stage.parAt p m =
    xor p (oddB m) := by
  induction m generalizing p with
  | zero => simp [Tile.Construction.Passes.Fup.Stage.parAt, oddB]
  | succ m ih =>
      rw [Tile.Construction.Passes.Fup.Stage.parAt, ih, oddB_succ]
      cases p <;> cases oddB m <;> rfl

@[simp] theorem toBool_ofBool (b : Bool) : (Parity.ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem flip_flip (p : Parity) : p.flip.flip = p := by
  cases p <;> rfl

/-- **UNIFORM relaunch.**  The final DELAY deposit relaunches TRAVEL at the
entry parity. -/
theorem delayNew_launch (run : DelayRun) {phase : ℕ} {b f : Bool}
    (hk : run.key = .deposit phase b f true) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) :
    uniformLaunch run.parity phase = run.entryParity := by
  have hG : run.generation = lastGeneration run.original.bits := by
    rcases Nat.lt_or_eq_of_le hg with hlt | heq
    · exfalso
      obtain ⟨ph, hph⟩ := (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).1 _ hlt
      rw [← run_key_eq, hk] at hph
      rcases hph with h | ⟨_, _, h⟩ <;> cases h
    · exact heq
  have hk' := key_last run hw hG
  rw [hk] at hk'
  injection hk' with hph
  have hmod : lastGeneration run.original.bits % 32 % 2 =
      lastGeneration run.original.bits % 2 := Nat.mod_mod_of_dvd _ (by decide)
  unfold uniformLaunch DelayRun.parity
  rw [hph, hmod, hG]
  rcases Nat.mod_two_eq_zero_or_one (lastGeneration run.original.bits) with h | h <;>
    simp [h]

theorem flips_append (l l' : List Arm) : flips (l ++ l') = flips l + flips l' := by
  simp [flips]

theorem flips_replicate (n : ℕ) (a : Arm) :
    flips (List.replicate n a) = n * (if a.flip then 1 else 0) := by
  simp [flips, List.map_replicate, List.sum_replicate]

theorem flips_delayArms (g : ℕ) : flips (delayArms g) = 0 := by
  simp [delayArms, flips_append, flips_replicate, Arm.flip, flips]

theorem flips_travelArms (v : ℕ) : flips (travelArms v) = v + 1 := by
  simp [travelArms, flips_replicate, Arm.flip]

theorem flips_tdnArms (off : ℕ) : flips (tdnArms off) = 11 - off := by
  simp [tdnArms, flips_replicate, Arm.flip]

theorem flips_liftArms : flips liftArms = 4 := by
  simp [liftArms, flips, Arm.flip]

/-- The source-correct flip count from OUT to `tdnRoute _ 11 _`. -/
theorem flips_schedule (g₁ g₂ g₃ : ℕ) (k : ℕ) (V : List ℕ)
    (hk : k ∈ Tile.Construction.Model.Scale.chains)
    (hV : V.length = (Tile.Construction.Model.Scale.counters 0 0 0 k).length) :
    flips (schedule g₁ g₂ g₃ k V) =
      4 + (V.map (· + 1)).sum + (if k = 3 then 3 else 0) + (11 - tdnOffset k) := by
  simp only [Tile.Construction.Model.Scale.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · match V, hV with
    | [a, b], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms]
        simp; omega
  · match V, hV with
    | [a, b, c], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms,
          flips_delayArms]
        simp; omega
  · match V, hV with
    | [a, b, c, d, e], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms,
          flips_delayArms, flips_replicate]
        simp [Arm.flip]; omega

/-- **The arithmetic of ParityOdd**: on the solved counters, for every `n`,
widths and chain, the parity reached at `tdnRoute _ 11 _` from OUT parity
`!parAt false (n+11)` is `false`. -/
theorem tdn11_parity_false (n w wh g₁ g₂ g₃ k : ℕ) (hk : k ∈ Tile.Construction.Model.Scale.chains) :
    xor (!Tile.Construction.Passes.Fup.Stage.parAt false (n + 11))
      (oddB (flips (schedule g₁ g₂ g₃ k (Tile.Construction.Model.Scale.counters n w wh k)))) =
          false := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n w wh
  have key : ∀ t : ℕ, t % 2 = n % 2 →
      xor (!Tile.Construction.Passes.Fup.Stage.parAt false (n + 11)) (oddB t) = false := by
    intro t ht
    rw [parAt_eq]
    unfold oddB
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h1 : (n + 11) % 2 = 1 := by omega
      simp [h1, ht, hn]
    · have h1 : (n + 11) % 2 = 0 := by omega
      simp [h1, ht, hn]
  apply key
  simp only [Tile.Construction.Model.Scale.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [Tile.Construction.Model.Scale.passRows] at hR
  rcases hk with rfl | rfl | rfl
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, tdnOffset, Tile.Construction.Model.Scale.passRows]
    omega
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, flips_delayArms, tdnOffset, Tile.Construction.Model.Scale.passRows]
    omega
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, flips_delayArms, flips_replicate, tdnOffset,
          Tile.Construction.Model.Scale.passRows]
    simp only [Arm.flip, if_true, mul_one]
    omega

/-- The FAN parity of an even root is `parAt false (n+11)`. -/
theorem fanParity_eq (root : Dispatch.Root) (h : root.parity = false) :
    root.fanParity = Tile.Construction.Passes.Fup.Stage.parAt false (root.content.n + 11) := by
  simp only [Dispatch.Root.fanParity, Dispatch.Root.fupFirstParity, h, parAt_eq]
  rw [Bool.xor_assoc, ← oddB_add]

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **Next pass of a leg**: shifting a pass frame by `(0, 17k, dz·k)` gives pass `i + k`. -/
theorem legFrame_advance (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i k : ℤ) :
    (legFrame n b s ℓ i).shift (Tile.Checker.TreeStock.pos 0 (17 * k) (ℓ.dz * k)) =
      legFrame n b s ℓ (i + k) := by
  refine eq_legFrame (fun p => ?_) rfl
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply]
  congr 2 <;> simp [Tile.Checker.TreeStock.pos] <;> ring

/-- **A leg seam with the same rotation**: the frame after pass `i` of `ℓ`, shifted by
`v`, is pass `0` of `ℓ'`. -/
theorem legFrame_seam (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (i : ℤ) (v : Position 3)
    (hj : ℓ'.j = ℓ.j) (hT : ℓ'.T = ℓ.T) (hx : ℓ.ox + v 0 = ℓ'.ox)
    (hy : ℓ.y + 17 * i + v 1 = ℓ'.y) (hz : ℓ.z + ℓ.dz * i + v 2 = ℓ'.z) :
    (legFrame n b s ℓ i).shift v = legFrame n b s ℓ' 0 := by
  refine eq_legFrame (fun p => ?_) (by rw [hj]; rfl)
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply, hj, hT, ← hx, ← hy, ← hz]
  congr 2 <;> simp <;> ring

/-- **A DELAY turn**: the turned frame `⟨F₀.place K, 1 + F₀.turn⟩` of a pass-0 leg frame
is pass 0 of the next leg, turned once more, when the seam point matches. -/
theorem legFrame_turn (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (K : Position 3)
    (hj : ℓ'.j = ℓ.j + 1) (ho : ℓ.place 0 (ptOf K) = ℓ'.place 0 (0, 0, 0)) :
    (⟨(legFrame n b s ℓ 0).place K, 1 + (legFrame n b s ℓ 0).turn⟩ : NativeFrame) =
      legFrame n b s ℓ' 0 := by
  apply frame_ext
  · show (legFrame n b s ℓ 0).place K = place n b s (ℓ'.place 0 (0, 0, 0))
    rw [legFrame_place, ho]
  · apply Fin.ext
    simp only [legFrame, Fin.val_add, hj]
    show (1 % 4 + (ℓ.j + s) % 4) % 4 = (ℓ.j + 1 + s) % 4
    omega

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- **TurnSeam**: a DELAY run entered at pass 0 of `ℓ` turns into pass 0 of `ℓ'`. -/
theorem delay_turn (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ ℓ' : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0)
    (hL : (run.original.bits.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n)
        (hj : ℓ'.j = ℓ.j + 1)
    (ho : ℓ.place 0 (ptOf (turnPoint n)) = ℓ'.place 0 (0, 0, 0)) :
    run.turnedFrame = legFrame n b s ℓ' 0 := by
  rw [← legFrame_turn n b s (turnPoint n) hj ho, ← hF]
  unfold Tile.Construction.Passes.Out.OutgoingSource.DelayRun.turnedFrame turnPoint
  rw [hL]

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame legFrame_seam turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem out_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .out) :
    idx = 0 ∧ (legAt n bay idx).hi = 0 ∧ (legAt n bay idx).dz = 0 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem lift_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .lift) :
    idx = 1 ∧ (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = 7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem tdm_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .tdm j) :
    (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz =
        -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [tdnOff, len, segs]

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- TRAVEL legs: pass range `[0, V_j]` (`V_j = stageVal n k j`), no `z` step. -/
theorem trv_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    j < (chainVals n (chainK bay)).length ∧
      (legAt n bay idx).hi = (stageVal n (chainK bay) j : ℤ) ∧ (legAt n bay idx).dz = 0 := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs
       subst hs
       refine ⟨?_, ?_, rfl⟩
       · simp [chainVals, Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId]
       · rw [Tile.Construction.Travel.Word.stageVal_eq_chain n _ _
           (by simp [chainVals, Tile.Construction.Model.Scale.counters,
               Tile.Construction.Passes.Fan.StructuralWord.chainId])]
         simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, chainVals,
             Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId, Rz, hz,
               Tile.Construction.Model.Scale.heightR5]
         all_goals omega)

/-- **Seam**: a non-DELAY leg's pass `hi + 1` (the source handoff shift `(0, 17, dz)` of its
last pass) is the next leg's pass `0`. -/
theorem seam (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) (b : Position 3) (s : ℕ) :
    (legFrame n b s (legAt n bay idx) (legAt n bay idx).hi).shift
        (Tile.Checker.TreeStock.pos 0 17 (legAt n bay idx).dz) =
      legFrame n b s (legAt n bay (idx + 1)) 0 := by
  have h' : idx ≤ len bay - 2 := by omega
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h' <;>
          interval_cases idx)))
  all_goals first
    | exact absurd rfl (hd _)
    | (apply legFrame_seam <;>
        simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, Tile.Checker.TreeStock.pos,
          yF, Rz, hz] <;> ring)

/-- **DELAY turn**: a DELAY leg turns into the next leg
(`Tile.Construction.Passes.Out.OutgoingFrames.delay_turn`'s two premises). -/
theorem dly_turn (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ (legAt n bay (idx + 1)).j = (legAt n bay idx).j + 1 ∧
      (legAt n bay idx).place 0 (ptOf (turnPoint n)) = (legAt n bay (idx + 1)).place 0
          (0, 0, 0) := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (refine ⟨by simp [len, segs], by simp only [legAt, chainLegAt, chainOf, chain1, chain3,
          List.getD_cons_succ, List.getD_cons_zero], ?_⟩
       simp only [legAt, chainLegAt, chainOf, chain1, chain3, List.getD_cons_succ,
          List.getD_cons_zero]
       refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
         simp [Leg.place, ptOf, turnPoint, Tile.Checker.TreeStock.pos,
             Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
           Tile.Construction.Model.Scale.px, T1, T31, T32, T33] <;> ring)

theorem seg_one (bay : Fin 3) : segAt bay 1 = .lift := by fin_cases bay <;> rfl

theorem seg_two (bay : Fin 3) : segAt bay 2 = .trv 0 := by fin_cases bay <;> rfl

/-- After DELAY `j` comes TRAVEL stage `j`. -/
theorem next_dly (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .trv j := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.dly.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TDM `j` comes DELAY `j`. -/
theorem next_tdm (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .tdm j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .dly j := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.tdm.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TRAVEL stage `j`: the program key of slot `slot k j + 1` names the next leg (a
non-final stage) or the stage is the chain's last and TDN follows. -/
theorem next_trv (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    idx + 1 < len bay ∧
      ((j + 1 < (chainVals n (chainK bay)).length ∧
          ((prog (slot (chainK bay) j + 1) = some .n ∧ segAt bay (idx + 1) = .trv (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .dly ∧ segAt bay (idx + 1) = .dly (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .tdm ∧ segAt bay (idx + 1) = .tdm (j + 1)))) ∨
       (j + 1 = (chainVals n (chainK bay)).length ∧ segAt bay (idx + 1) = .tdn ∧
          ∃ pk, prog (slot (chainK bay) j + 1) = some pk ∧ pk.isTdn = true ∧
            ∃ hoff : tdnOff bay < 12,
              Tile.Construction.Travel.TrvKey.receiver (Tile.Construction.Travel.RouteOK.exitKey pk
                  false) =
                .tdn ⟨tdnOff bay, hoff⟩)) := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs;
       subst hs
       refine ⟨by simp [len, segs], ?_⟩
       first
         | (left; refine ⟨by simp [chainVals, Tile.Construction.Model.Scale.counters,
              Tile.Construction.Passes.Fan.StructuralWord.chainId], ?_⟩
            first
              | (left; exact ⟨rfl, rfl⟩)
              | (right; left; exact ⟨rfl, rfl⟩)
              | (right; right; exact ⟨rfl, rfl⟩))
         | (right; exact ⟨by simp [chainVals, Tile.Construction.Model.Scale.counters,
              Tile.Construction.Passes.Fan.StructuralWord.chainId], rfl, _, rfl, rfl, by
                  decide, rfl⟩))

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Return.Take
section

set_option autoImplicit false

namespace Tile.Construction.Return.Take

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem outputPath_unique {D : Tile.Construction.Select.Select.Data} (hW : D.WF) :
    ∀ {s : Nat} {input out : List Bool} {t : Nat}, OutputPath D s input out t →
      ∀ {out' : List Bool} {t' : Nat}, OutputPath D s input out' t' → out = out' → t = t' := by
  intro s input out t h
  induction h with
  | nil s => intro out' t' h' _; cases h'; rfl
  | cons s b bs out t r hr hs hb hk h ih =>
    intro out' t' h' hout
    cases h' with
    | cons _ _ _ out₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst heq
      exact ih h₂ (List.cons.inj hout).2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end

end Tile.Construction.Return.Take



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

theorem phiBase_succ (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    phiBase n bay (idx + 1) = phiBase n bay idx + segFlips n bay (segAt bay idx) := by
  unfold phiBase segAt
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp [List.getElem?_eq_getElem h]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem canonical_n {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) :
    ρ.content.n = code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.1

theorem canonical_cb {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode
    ρ) :
    ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.2.2.1

theorem framed_cK (ρ : Root) (bay : Fin 3) : Framed (cK ρ bay) := ρ.framed

theorem cK_cb (ρ : Root) (bay : Fin 3) : (cK ρ bay).cb = ρ.content.cb := rfl

theorem digVal_cK (ρ : Root) (bay : Fin 3) : digVal (cK ρ bay).dig = chainId bay :=
  Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits bay

theorem chainId_cases (bay : Fin 3) : chainId bay = 0 ∨ chainId bay = 1 ∨ chainId bay = 3 := by
  fin_cases bay <;> simp [chainId]

theorem anchored_parity {ρ : Root} (h : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ) :
    ρ.parity = false := by
  obtain ⟨_, before, -, -, hodd, -, -, -, -, hp, -⟩ := h
  rw [hp, hodd]

theorem copy_bitRun (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) :
    ∀ (st : (Engine.copy j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.copy j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [copy_bitRun j _ w]
    rfl

theorem copy_output (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (w : List Bool) :
    Engine.output (.copy j) w = w :=
  copy_bitRun j _ w

theorem tdn_bitRun (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    ∀ (st : (Engine.tdn j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.tdn j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [tdn_bitRun j _ w]
    rfl

theorem tdn_output (j : Tile.Construction.Passes.Tdn.Core.Pass) (w : List Bool) :
    Engine.output (.tdn j) w = w :=
  tdn_bitRun j _ w

/-- The next pass of a leg with step `d`. -/
theorem advance (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Tile.Construction.Chain.RetentionHome.Leg}
    {d : ℤ} (hd : ℓ.dz = d)
    (i : ℕ) :
    (legFrame n b s ℓ (i : ℤ)).shift (Tile.Checker.TreeStock.pos 0 17 d) =
      legFrame n b s ℓ ((i + 1 : ℕ) : ℤ) := by
  have h := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n b s ℓ i 1
  rw [hd, mul_one, mul_one] at h
  rw [h]; push_cast; rfl

/-- The last pass of a non-DELAY leg hands to pass `0` of the next leg. -/
theorem seam' (n : ℕ) (ρ : Root) (bay : Fin 3) (s : ℕ) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) {i : ℕ} (hi : (legAt n bay idx).hi = (i : ℤ)) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s (idx + 1) 0 := by
  have := Tile.Construction.Passes.Out.OutgoingLegs.seam n bay h hd
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
  rw [hi, hdz] at this
  unfold fr; rw [this]; rfl

theorem fr_succ (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s idx (i + 1) :=
  advance n _ s hdz i

/-- A generation-`0` DELAY run sits at its entry frame. -/
theorem run_frame_zero (run : DelayRun) (h : run.generation = 0) : run.frame = run.entryFrame := by
  unfold DelayRun.frame
  rw [h]
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ rfl
  show run.entryFrame.place _ = run.entryFrame.origin
  rw [show Tile.Checker.TreeStock.pos 0 (17 * ((0 : ℕ) : ℤ)) 0 = 0 by
    funext k; fin_cases k <;> simp [Tile.Checker.TreeStock.pos]]
  exact Tile.Construction.Passes.Out.OutgoingFrames.place_zero _

theorem bit_flip {r x : Bool} {m : ℕ} (h : r = xor x (oddB m)) : (!r) = xor x (oddB (m + 1)) := by
  rw [Tile.Construction.Passes.Out.OutgoingParity.oddB_succ, h]; cases x <;> cases oddB m <;> rfl

theorem toBool_flip' (p : Tile.Construction.Passes.Delay.Control.Parity) : p.flip.toBool =
    !p.toBool := by
  cases p <;> rfl

theorem word_write_bits (w : WordVersion) (b : List Bool) : (w.write b).bits = b := rfl

theorem render_len (c : Content) (mk mk' : Marks) :
    (true :: bits (render c mk)).length = (true :: bits (render c mk')).length := by
  simp only [List.length_cons, Tile.Construction.Dispatch.Cube.len_render c mk mk']

theorem stoppable_of_render (c : Content) (mk : Marks) :
    Tile.Construction.Passes.Delay.Generation.Stoppable (true :: bits (render c mk)) := by
  refine ⟨rfl, ?_⟩
  have := Tile.Construction.Dispatch.Cube.six_n_le_render c mk
  simp only [List.length_cons]
  have h6 : 6 ≤ (bits (render c mk)).length := by
    simp only [render, Tile.Construction.Select.SiteIndex.bits_append,
        Tile.Construction.Select.SiteIndex.bits_cons,
      List.length_append]
    have : ∀ a b : Bool, (Tile.Construction.Select.Select.encF
        (Tile.Construction.Passes.Out.CarriedWord.Sym.B a b)).length = 6 := by
      intro a b; cases a <;> cases b <;> rfl
    have := this (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))
    omega
  omega

theorem phi_one (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 1 i = 1 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_one, passFlips]
  congr 1
  fin_cases bay <;> rfl

theorem phi_two (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 2 i = 4 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_two, passFlips]
  congr 1
  fin_cases bay <;> rfl

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem not_dly_out {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .out) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_lift {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .lift) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_trv {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .trv j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_tdm {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .tdm j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

/-- **OUT → LIFT₁** (`bterm`), with W2. -/
theorem handoff_out {piece : SourcePiece} (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .out) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    At n ρ bay s 1 0 ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨rfl, hfr, hkind, hbits⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg
  cases piece
  case bterm word side odd exit =>
    simp only [SourcePiece.context, RunKind.out.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hout := Tile.Construction.Passes.Out.Word.bterm_output (side := ρ.side)
        (odd := !ρ.fanParity) word (cK ρ bay)
      (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1)) (ρ.chosen.val + 1) hbits
      (framed_cK ρ bay) (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ ρ.chosen.isLt)
      (Tile.Construction.Transport.BayWord.stage_fan_bdag _ _ _ ρ.chosen.isLt) (Nat.succ_pos _)
          ρ.chosen.isLt exit
    refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, hsend, ?_, ?_,
        ?_⟩
    · rw [word_write_bits, hout, ← hlen, hbits]; exact render_len _ _ _
    · rw [phi_one]
      simp only [runBit, Tile.Construction.Passes.Out.OutgoingParity.toBool_ofBool]
      cases ρ.fanParity <;> rfl
    · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_one]
      refine ⟨?_, Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩⟩
      · rw [hfr]
        exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                    bay; omega)
          (not_dly_out hseg) hhi hdz
      · rw [word_write_bits, hout]; rfl
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem dig3 (ρ : Root) (bay : Fin 3) :
    digVal (cK ρ bay).dig = 0 ∨ digVal (cK ρ bay).dig = 1 ∨ digVal (cK ρ bay).dig = 3 := by
  rw [digVal_cK]; exact chainId_cases bay

theorem stageVal_pos' (n : ℕ) (bay : Fin 3) {j : ℕ} (hj : j < (chainVals n (chainId bay)).length) :
    modeAt (stageVal n (chainId bay) j) 0 = .D := by
  simp [modeAt, Tile.Construction.Travel.Word.stageVal_pos n _ j hj]

theorem phi_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .trv j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_succ_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hidx : idx < len bay)
    (hseg : segAt bay idx = .trv j) :
    phi n bay (idx + 1) 0 = phi n bay idx (stageVal n (chainId bay) j) + 1 := by
  rw [phi_trv hseg]
  simp only [phi, phiBase_succ n bay hidx, hseg, segFlips]
  cases segAt bay (idx + 1) <;> simp [passFlips] <;> omega

/-- The DELAY run started at generation `0` by a handoff. -/
theorem dly_entry_clause {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx j : ℕ} (run : DelayRun)
    (hg : run.generation = 0) (hm : run.mode = .D) (hF : run.entryFrame = fr n ρ bay s idx 0)
    (hw : run.original.bits = wTrv n ρ bay j 0) :
    Clause n ρ bay s idx 0 ⟨run.word, .delay run⟩ run.entryFrame (.dly j) :=
  ⟨run, rfl, (run_frame_zero run hg).symm, hF, hg, hm, hw, by rw [hg]; exact Nat.zero_le _⟩

theorem phi_dly {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .dly j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx := by
  simp [phi, hseg, passFlips]

theorem phi_tdm {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .tdm j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_tdn {n : ℕ} {bay : Fin 3} {idx : ℕ} (hseg : segAt bay idx = .tdn) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

end Handoff

/-- `φ` at the last TDN pass is the flip count of the chain's schedule. -/
theorem phi_last (n : ℕ) (bay : Fin 3) :
    phi n bay (len bay - 1) (11 - tdnOff bay) =
      Tile.Construction.Passes.Out.OutgoingParity.flips
          (Tile.Construction.Passes.Out.OutgoingParity.schedule 0 0 0 (chainId bay)
        (Tile.Construction.Model.Scale.counters n (Tile.Construction.Model.Scale.widths n).1
            (Tile.Construction.Model.Scale.widths n).2 (chainId bay))) := by
  have hk : chainId bay ∈ Tile.Construction.Model.Scale.chains := by
    rcases chainId_cases bay with h | h | h <;> simp [h, Tile.Construction.Model.Scale.chains]
  rw [Tile.Construction.Passes.Out.OutgoingParity.flips_schedule 0 0 0 _ _ hk (by
    rcases chainId_cases bay with h | h | h <;> simp [h, Tile.Construction.Model.Scale.counters])]
  have hv : ∀ j, j < (chainVals n (chainId bay)).length →
      stageVal n (chainId bay) j = (chainVals n (chainId bay)).getD j 0 :=
    fun j hj => Tile.Construction.Travel.Word.stageVal_eq_chain n _ j hj
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  fin_cases bay
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1]
    omega
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h2 := hv 2 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1 h2
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1, h2]
    omega
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h2 := hv 2 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h3 := hv 3 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h4 := hv 4 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1 h2 h3 h4
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1, h2, h3, h4]
    omega

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Intake.DeliveryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz)

open Tile.Construction.Model.ServiceInstallLayout (sideStep destination incoming opp exitSide)

variable {code : CanonicalTargetCode 2}

/-- **LanePlace.** The first native frame of a receiver context places every local point at its
lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (incoming c.receiver c.side) v 0
  rw [show Position.translate v (0 : Position 3) = v from add_zero v] at h
  show Position.translate (c.place 0) _ = Tile.Construction.Intake.Lane.laneCell _ _ v
  rw [h]
  show c.place 0 + _ = Tile.Construction.Family.FamNativeIntake.laneRot _ v + c.place 0
  rw [add_comm]
  rfl

theorem exitSide_eq (w : Fin 4) (bay : Fin 3) :
    (exitSide w bay).val = (w.val + chainId bay) % 4 := by
  fin_cases bay <;> fin_cases w <;> rfl

/-- **The landing of the last TDN pass**: one pass `(0, 17, -7)` past the last TDN pass of the
chain `k = chainId bay` is the point `rot (-32L-17, 17h+284, 0) k`. -/
theorem tdn_landing (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay)
    (hs : segAt bay idx = .tdn) :
    (legAt n bay idx).place (legAt n bay idx).hi (0, 17, -7) =
      Tile.Construction.Model.Scale.rot (-32 * Lz n - 17, 17 * hz n + 284, 0) (chainId bay) := by
  (open Tile.Construction.Passes Tile.Construction.Passes.Out Tile.Construction.Chain.Footprint Tile.Construction.Passes.Out.OutgoingFrames Tile.Construction.Travel.Word Tile.Construction.Travel.RouteOK in (
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;>
    simp only [Leg.place, Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.px,
        chainId,
      Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T33] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Tile.Construction.Model.Scale.rot1] <;> ring

/-- The lane cell of edge `(b, e')` at the origin, as a block placement of `b` on side `e'`. -/
theorem laneCell_zero (n : ℕ) (b : Position 2) (e' : Fin 4) :
    Tile.Construction.Intake.Lane.laneCell n (b, e') 0 =
      Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed b) e'.val
        (-32 * Lz n - 17, 17 * hz n + 284, 0) := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate n (b, e')
      (Tile.Construction.Chain.RetentionHome.vec (1, -1, 0))
    (Tile.Checker.TreeStock.pos (-1) 1 0)
  have h0 : Position.translate (Tile.Construction.Chain.RetentionHome.vec (1, -1, 0))
      (Tile.Checker.TreeStock.pos (-1) 1 0) = 0 := by
    funext k; fin_cases k <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
      Tile.Checker.TreeStock.pos]
  rw [h0, Tile.Construction.Intake.Lane.laneCell_gate (q := Tile.Checker.TreeStock.pos (-1) 1 0) _ _
      rfl rfl rfl] at h
  rw [h]
  have hp : Tile.Construction.Chain.RetentionHome.place n
      (Tile.Construction.Encoding.GridLayout.slice.embed b) e'.val
        (-32 * Lz n - 17, 17 * hz n + 284, 0) =
      Position.translate (Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed b) e'.val
        (-32 * Lz n - 18, 17 * hz n + 285, 0))
        (Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Model.Scale.rot (1, -1, 0)
            e'.val)) := by
    have he : ((-32 * Lz n - 17, 17 * hz n + 284, 0) : Tile.Construction.Model.Scale.Pt) =
        (((-32 * Lz n - 18, 17 * hz n + 285, 0) : Tile.Construction.Model.Scale.Pt).1 +
            ((1, -1, 0) : Tile.Construction.Model.Scale.Pt).1,
          ((-32 * Lz n - 18, 17 * hz n + 285, 0) : Tile.Construction.Model.Scale.Pt).2.1 +
              ((1, -1, 0) : Tile.Construction.Model.Scale.Pt).2.1,
          ((-32 * Lz n - 18, 17 * hz n + 285, 0) : Tile.Construction.Model.Scale.Pt).2.2 +
              ((1, -1, 0) : Tile.Construction.Model.Scale.Pt).2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
    rw [he, Tile.Construction.Passes.Out.OutgoingFrames.place_add]
  rw [hp, Tile.Construction.Model.ServiceInstallLayout.gateCell,
      Tile.Construction.Model.ServiceInstallLayout.landing12_eq,
    Tile.Construction.Passes.Out.OutgoingFrames.vec_rot, Nat.mod_eq_of_lt e'.isLt]
  show _ + _ = _ + _
  rw [add_comm]
  rfl

/-- **TdnFrameLanding.** The frame handed on by the last TDN pass of the chain of bay `bay` in
block `b`, side `s`, is the lane frame of the edge `(b, e')`, `e' = (chainId bay + s) % 4`. -/
theorem tdnFrameLanding (n : ℕ) (b : Position 2) (s : ℕ) (bay : Fin 3) {idx : ℕ}
    (h : idx < len bay) (hs : segAt bay idx = .tdn) (e' : Fin 4)
    (he : e'.val = (chainId bay + s) % 4) :
    (Tile.Construction.Passes.Out.OutgoingFrames.legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed b) s (legAt n bay idx)
        (legAt n bay idx).hi).shift (Tile.Checker.TreeStock.pos 0 17 (-7)) =
      ⟨Tile.Construction.Intake.Lane.laneCell n (b, e') 0, e'⟩ := by
  have hj := Tile.Construction.Transport.ReceiverGeometry.tdn_leg_j n bay h hs
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ ?_
  · show (Tile.Construction.Passes.Out.OutgoingFrames.legFrame _ _ _ _ _).place _ = _
    rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place, laneCell_zero]
    have hpt : Tile.Construction.Passes.Out.OutgoingFrames.ptOf
        (Tile.Checker.TreeStock.pos 0 17 (-7)) = (0, 17, -7) := rfl
    rw [hpt, tdn_landing n bay h hs]
    unfold Tile.Construction.Chain.RetentionHome.place
    funext k
    congr 2
    rw [Tile.Construction.Passes.Out.OutgoingFrames.rot_rot,
        Tile.Construction.Passes.Out.OutgoingFrames.rot_mod _ (chainId bay + s),
      Tile.Construction.Passes.Out.OutgoingFrames.rot_mod _ e'.val, he, Nat.mod_mod]
  · apply Fin.ext
    show ((legAt n bay idx).j + s) % 4 = e'.val
    rw [hj, he]

/-- A receiver context on `destination (b, e')`, side `opp e'`, has the lane frame of `(b, e')`
as its first frame. -/
theorem firstFrame_of_edge (c : ReceiverContext code) (b : Position 2) (e' : Fin 4)
    (hr : c.receiver = destination (b, e')) (hs : c.side = opp e') :
    c.firstFrame = ⟨Tile.Construction.Intake.Lane.laneCell code.tiles.length (b, e') 0, e'⟩ := by
  have hin : incoming c.receiver c.side = (b, e') := by
    rw [hr, hs]
    exact Tile.Construction.Model.ServiceInstallLayout.incoming_destination (b, e')
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ ?_
  · show Tile.Construction.Intake.Lane.laneCell _ (incoming c.receiver c.side) 0 = _
    rw [hin]
  · show c.side + 2 = e'
    rw [hs]
    show e' + 2 + 2 = e'
    fin_cases e' <;> rfl

variable {hcode : code.Valid} {hseed : code.seed.length = 1}

end Tile.Construction.Intake.DeliveryGeometry



end

-- source: Tile.Construction.Select.Tail
section

set_option autoImplicit false

namespace Tile.Construction.Select.Tail

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn WordVersion)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

section Generic

variable {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}

theorem colTrace_prefix (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    (colTrace exit c hc).writtenPrefix = exit.output.take c :=
  (Classical.choose_spec (col_exists exit c hc)).1

theorem colTrace_bp (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    (colTrace exit c hc).row.bp = exit.output[c]'(by rw [output_length]; exact hc) :=
  (Classical.choose_spec (col_exists exit c hc)).2.1

theorem colTrace_keyed (exit : CbpExit word side odd start) (c : Nat)
    (hc : c + 1 < word.bits.length) :
    4 ≤ (cbpData side odd).keyOf (colTrace exit c (by omega)).state :=
  (Classical.choose_spec (col_exists exit c (by omega))).2.2 hc

variable (hW : (cbpData side odd).WF)

include hW

/-- **Station seam**: a keyed column trace at `c` agreeing with the exit output is continued
by the column trace of `c + 1`. -/
theorem station_next (exit : CbpExit word side odd start) {c : Nat} {hc : c < word.bits.length}
    (tr : CbpColumn side odd start word.bits ⟨c, hc⟩)
    (hk : 4 ≤ (cbpData side odd).keyOf tr.state)
    (hpre : tr.writtenPrefix ++ [tr.row.bp] = exit.output.take (c + 1))
    (hc' : c + 1 < word.bits.length) :
    (colTrace exit (c + 1) hc').state = tr.row.t ∧
      (colTrace exit (c + 1) hc').writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
  have hP : OutputPath (cbpData side odd) start (word.bits.take c ++ [word.bits[c]'hc])
      (tr.writtenPrefix ++ [tr.row.bp]) tr.row.t :=
    tr.path.append (.cons tr.state _ [] [] tr.row.t tr.row tr.row_mem tr.source_eq tr.read_eq hk
      (.nil _))
  rw [← List.take_succ_eq_append_getElem hc] at hP
  have hQ := (colTrace exit (c + 1) hc').path
  have hpre' : (colTrace exit (c + 1) hc').writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
    rw [colTrace_prefix, hpre]
  refine ⟨?_, hpre'⟩
  exact (Tile.Construction.Return.Take.outputPath_unique hW hP hQ hpre'.symm).symm

/-- At the last column a trace agreeing with the exit output has the exit row. -/
theorem station_last_row (exit : CbpExit word side odd start) {c : Nat} {hc : c < word.bits.length}
    (tr : CbpColumn side odd start word.bits ⟨c, hc⟩)
    (hpre : tr.writtenPrefix = exit.output.take c)
    (hbp : tr.row.bp = exit.output[c]'(by rw [output_length]; exact hc))
    (hlast : c + 1 = word.bits.length) : tr.row = exit.trace.row := by
  have hcol : exit.column.val = c := by have := exit.final; omega
  have hQ := exit.trace.path
  rw [hcol] at hQ
  have hwp : exit.trace.writtenPrefix = exit.output.take c := by
    rw [output_eq, List.take_append_of_le_length (by rw [prefix_length]; omega),
      List.take_of_length_le (by rw [prefix_length]; omega)]
  have hst : tr.state = exit.trace.state :=
    Tile.Construction.Return.Take.outputPath_unique hW tr.path hQ (hpre.trans hwp.symm)
  have hb : exit.trace.row.bp = exit.output[c]'(by rw [output_length]; exact hc) := by
    simp only [output_eq]
    rw [List.getElem_append_right (by rw [prefix_length]; omega)]
    simp [prefix_length]
  refine (Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop exit.trace.row
      tr.row
    exit.trace.row_mem tr.row_mem ?_ ?_ (hbp.trans hb.symm))
  · rw [tr.source_eq, exit.trace.source_eq, hst]
  · rw [tr.read_eq, exit.trace.read_eq]
    simp only [hcol]

theorem colTrace_succ (exit : CbpExit word side odd start) (c : Nat)
    (hc : c + 1 < word.bits.length) :
    (colTrace exit (c + 1) hc).state = (colTrace exit c (by omega)).row.t ∧
      (colTrace exit (c + 1) hc).writtenPrefix =
        (colTrace exit c (by omega)).writtenPrefix ++ [(colTrace exit c (by omega)).row.bp] := by
  apply station_next hW exit _ (colTrace_keyed exit c hc)
  rw [colTrace_prefix, colTrace_bp, ← List.take_succ_eq_append_getElem]

theorem colTrace_last_row (exit : CbpExit word side odd start) (c : Nat)
    (hc : c + 1 = word.bits.length) :
    (colTrace exit c (by omega)).row = exit.trace.row :=
  station_last_row hW exit _ (colTrace_prefix exit c _) (colTrace_bp exit c _) hc

end Generic

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

theorem sel_wf (sel : SourceSelection cert x u) :
    (cbpData sel.role.side sel.role.odd).WF := by
  rw [sel.even]
  exact Tile.Construction.Select.ExitTake.evenData_wf sel.role.side

theorem take_keyed (sel : SourceSelection cert x u) :
    4 ≤ (cbpData sel.role.side sel.role.odd).keyOf sel.role.trace.state := by
  rw [← sel.role.trace.source_eq]
  exact Tile.Construction.Invariant.StationTake.take_source_keyed sel.role.side sel.role.odd _ _ _ _
      sel.is_take.2

theorem take_prefix (sel : SourceSelection cert x u) :
    sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] =
      sel.exit.output.take (sel.role.column.val + 1) := by
  obtain ⟨tl, htl⟩ := sel.exit_prefix
  have hlen : (sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp]).length =
      sel.role.column.val + 1 := by
    rw [List.length_append, sel.role.trace.path.length, List.length_take]
    simp only [List.length_singleton]
    have := sel.role.column.isLt
    omega
  rw [← htl, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- **The TAKE is continued** by the column trace of the next column. -/
theorem take_next (sel : SourceSelection cert x u)
    (hc : sel.role.column.val + 1 < sel.role.word.bits.length) :
    (colTrace sel.exit (sel.role.column.val + 1) hc).state = sel.role.trace.row.t ∧
      (colTrace sel.exit (sel.role.column.val + 1) hc).writtenPrefix =
        sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] :=
  station_next (sel_wf sel) sel.exit sel.role.trace (take_keyed sel) (take_prefix sel) hc

/-- A TAKE at the last column has the exit row. -/
theorem take_last_row (sel : SourceSelection cert x u)
    (hc : sel.role.column.val + 1 = sel.role.word.bits.length) :
    sel.role.trace.row = sel.exit.trace.row := by
  have hp := take_prefix sel
  have hlen : sel.role.trace.writtenPrefix.length = sel.role.column.val := by
    rw [sel.role.trace.path.length, List.length_take]; have := sel.role.column.isLt; omega
  apply station_last_row (sel_wf sel) sel.exit sel.role.trace
  · have := congrArg (List.take sel.role.column.val) hp
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.take_take, Nat.min_eq_left (by omega)] at this
    exact this
  · have hidx : sel.role.trace.row.bp =
        (sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp])[sel.role.column.val]'(by
          simp [hlen]) := by
      rw [List.getElem_append_right (by omega)]; simp [hlen]
    rw [hidx]
    simp only [hp, List.getElem_take]
  · exact hc

end Selection

end

end Tile.Construction.Select.Tail



end

-- source: Tile.Construction.Intake.ProspectiveReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.SourceSelection

open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide exitSide)

open Tile.Construction.Passes.Out.CarriedWord (outMarks)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId digVal_chainDigits)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}

variable {x : Position 2} {u : TileType 2 (GluePort code.Label)}

theorem context_frame (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) :
    (context sel bay futureGate futureHead futureVersion).firstFrame =
      ⟨Tile.Construction.Intake.Lane.laneCell code.tiles.length (edge sel bay) 0,
          (edge sel bay).2⟩ :=
  Tile.Construction.Intake.DeliveryGeometry.firstFrame_of_edge _ (edge sel bay).1 (edge sel bay).2
      rfl rfl

end

end Tile.Construction.Intake.ProspectiveReceiver



end

-- source: Tile.Construction.Intake.DeliveryMoves
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryMoves

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Intake.DeliveryLinks (Move)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit)

noncomputable section

section Select

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

end Select

section Trunk

variable (root : Root)

end Trunk

theorem stationRaw_eq_moves (root : Root) (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length) :
    (SourcePiece.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
        phase c)).moves =
      stationRaw root.side (root.phaseParity phase.val) (root.phaseWord phase.val).bits.length c.val
        (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.moves, stationRaw]

end

end Tile.Construction.Intake.DeliveryMoves



end

-- source: Tile.Construction.Arm.Passes
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Arm.Passes

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingEnvelope

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem adv_out {piece : SourcePiece} (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .out) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  have hi : i = 0 := by
    have hcl := hA.2.2.2.2; rw [hseg] at hcl; exact hcl.1
  obtain ⟨h0, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hA.1 hseg
  exact ⟨1, 0, Or.inr ⟨by omega, rfl⟩, handoff_out hA hseg h⟩

theorem adv_lift (W3o : Lift1Output) (W3k : Lift1Key)
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .lift) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hcases⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg
  rw [phi_one] at hbit
  rcases hcases with ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩
  · cases piece
    case lift1 word p' key live =>
      simp only [SourcePiece.context, RunKind.lift1.injEq] at hkind hsend hlen hbits hbit
      subst hkind
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ho := W3o (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      have hk := W3k (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      rw [digVal_cK] at ho hk
      rw [cK_cb, hcb, firstModeD, if_pos rfl] at hk
      have hbits' : word.bits = true :: bits (render (cK ρ bay) (mk0 ρ bay)) := hbits
      rw [hbits', hk] at live
      have hkey : key = .D := (Option.some.inj live).symm
      subst hkey
      refine ⟨1, 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output .lift1 word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 0 hdz
        · show Engine.output .lift1 word.bits = _
          rw [hbits', ho]; rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_zero, if_true, Option.some.injEq,
        HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨1, 2, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.copy 0) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inr ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 1 hdz
        · show Engine.output (.copy 0) word.bits = _
          rw [copy_output]; exact hbits
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_one, one_ne_zero, if_false,
        Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hj : 0 < (chainVals n (chainId bay)).length := by
        rcases Tile.Construction.Travel.Word.chain_shape n (chainId bay) with h | h | h <;> omega
      refine ⟨2, 0, Or.inr ⟨rfl, rfl⟩, by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                              bay; omega, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.copy 1) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_two]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_two]
        refine ⟨?_, Nat.zero_le _, ⟨p'.flip, ?_⟩, ?_⟩
        · rw [hfr]
          exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                      bay; omega)
            (not_dly_lift hseg) hhi hdz
        · rw [stageVal_pos' n bay hj]; rfl
        · show Engine.output (.copy 1) word.bits = _
          rw [copy_output, hbits]
          unfold wTrv
          rw [Tile.Construction.Travel.Word.stageWord_first _ _ _ _ (by rw [cK_cb, hcb])]
          rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)

theorem adv_trv (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .trv j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hiV, ⟨p, hkind⟩, hbits⟩ := hcl
  obtain ⟨hj, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg
  have hcb' : (cK ρ bay).cb = Tile.Construction.Seed.MacroSeedWord.seedCB n := by rw [cK_cb, hcb]
  cases piece
  case travelRoute word p' mode key live =>
    simp only [SourcePiece.context, RunKind.travel.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq] at h
    have hbits' : word.bits = stageWord (cK ρ bay) (mk0 ρ bay) n (chainId bay) j i := hbits
    have hout : (SourcePiece.travelRoute word p' (modeAt (stageVal n (chainId bay) j) i) key
        live).output =
        Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i)) word.bits := rfl
    rw [hout] at h
    rcases Nat.lt_or_ge i (stageVal n (chainId bay) j) with hq | hq
    · -- a decrement pass
      obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_step (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j i hj hq
      rw [← hbits'] at ho hk
      rw [hk] at live
      simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] at live
      subst live
      rw [phi_trv hseg] at hbit
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i))
          word.bits).length =
          Tile.Construction.Model.Scale.wordLengthR5 n := by
              rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      split_ifs at h with hne
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_pos (by omega)]
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_neg (by omega)]
    · -- the exit pass
      obtain rfl : i = stageVal n (chainId bay) j := le_antisymm hiV hq
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j)
          (stageVal n (chainId bay) j))) word.bits).length =
              Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      have hflip : ∀ x : Bool, x = p'.flip.toBool →
          x = xor (!ρ.fanParity) (oddB (phi n bay (idx + 1) 0)) := by
        intro x hx; rw [hx, toBool_flip', phi_succ_trv hidx hseg]; exact bit_flip hbit
      obtain ⟨hidx1, hnext⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 0) = fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_trv hseg) hhi hdz
      rcases hnext with ⟨hj1, hpk⟩ | ⟨hjl, hsegn, pk, hpk, htdn, hoff, hrec⟩
      · rcases hpk with ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          refine ⟨hfr', Nat.zero_le _, ⟨p'.flip, ?_⟩, ho⟩
          rw [stageVal_pos' n bay hj1]
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, hflip _ rfl, ?_⟩
          · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
            rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact hlen'
          · rw [hsegn]
            exact dly_entry_clause _ rfl rfl hfr' ho
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          exact ⟨hfr', by norm_num, p'.flip.toBool, rfl, ho⟩
      · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_last (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j
          hcb' hjl pk hpk htdn
        rw [← hbits'] at ho hk
        rw [hk] at live
        simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
            at live
        subst live
        unfold travelReceiver at h
        rw [hrec] at h
        simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
        rw [hsegn]
        exact ⟨hfr', hoff, p'.flip.toBool, rfl, ho⟩
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem adv_dly {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .dly j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨run, hctx, hfr, hF, hg, hm, hw, hG⟩ := hcl
  have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
    rw [hw]; exact stoppable_of_render _ _
  have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
    have h1 := hlen; rw [hctx] at h1
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length =
        _ at h1
    rwa [Tile.Construction.Passes.Delay.Word.stageRow_length] at h1
  rw [hctx] at hsend hbit
  rw [phi_dly hseg] at hbit
  simp only [runBit] at hbit
  cases piece
  case delayIdle run' phase key =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_idle run' hstop hG key
    refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayTail run' dep cont =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run' hstop hG cont
    refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayNew run' dep =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff] at h
    split at h
    next phase b f hk =>
      simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := Tile.Construction.Passes.Out.OutgoingParity.delayNew_launch run' hk hstop hG
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_dly bay hidx hseg
      obtain ⟨-, hturnj, hplace⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_turn n bay hidx
          hseg
      obtain ⟨hj, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx1 hsegn
      have hF0 : run'.entryFrame = legFrame n (Tile.Construction.Encoding.GridLayout.slice.embed
          ρ.word.sender) s
          (legAt n bay idx) 0 := by rw [hF]; unfold fr; simp
      have hturn : run'.turnedFrame = fr n ρ bay s (idx + 1) 0 := by
        rw [Tile.Construction.Passes.Out.OutgoingFrames.delay_turn n run' hF0 (by rw [holen]; rfl)
            hturnj hplace]
        unfold fr; simp
      refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, ?_, ?_⟩
      · show run'.original.bits.length = _; exact holen
      · show (Tile.Construction.Passes.Delay.Control.uniformLaunch run'.parity phase).toBool = _
        rw [hl, hbit]
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
      · rw [hsegn]
        refine ⟨hturn, Nat.zero_le _, ⟨Tile.Construction.Passes.Delay.Control.uniformLaunch
            run'.parity phase, ?_⟩, hw⟩
        rw [hm, stageVal_pos' n bay hj]; rfl
    next => simp at h
  all_goals first
    | (simp [SourcePiece.context] at hctx; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem adv_tdm {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdm j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hi3, p, hkind, hbits⟩ := hcl
  obtain ⟨hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg
  rw [phi_tdm hseg] at hbit
  cases piece
  case tdmRoute word pass mode p' =>
    simp only [SourcePiece.context, RunKind.tdm.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · rw [phi_tdm hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by simp at hlt; omega, !p', rfl, ?_⟩
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hi2 : i = 2 := by simp at hlt; omega
      subst hi2
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_tdm bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7)) =
          fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_tdm hseg) (by rw [hhi]; rfl) hdz
      refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, ?_, ?_⟩
      · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
        rw [Tile.Construction.Passes.Delay.Word.stageRow_length]
        show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · show (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p')).toBool = _
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
        have hb := bit_flip hbit
        rw [show phiBase n bay idx + 3 = phiBase n bay idx + 2 + 1 by omega, ← hb]
        cases p' <;> rfl
      · rw [hsegn]
        refine dly_entry_clause _ rfl rfl hfr' ?_
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem adv_tdn {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdn) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hoff, p, hkind, hbits⟩ := hcl
  obtain ⟨-, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg
  rw [phi_tdn hseg] at hbit
  cases piece
  case tdnRoute word pass p' =>
    simp only [SourcePiece.context, RunKind.tdn.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdn _) word.bits).length = _
        rw [tdn_output, hlen]
      · rw [phi_tdn hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz,
          by first | omega | (simp at hlt; omega), !p', rfl, ?_⟩
        show Engine.output (.tdn _) word.bits = _
        rw [tdn_output]; exact hbits
    · simp at h
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

/-- **Every outgoing handoff advances the index and keeps `At`.** -/
theorem adv_at {n : ℕ} {ρ : Root} {bay : Fin 3}
    {s idx i : ℕ} {frame frame' : NativeFrame} {ctx' : RunContext}
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  cases hseg : segAt bay idx with
  | out => exact adv_out hA hseg h
  | lift => exact adv_lift lift1Output lift1Key hcb hA hseg h
  | trv j => exact adv_trv hcb hA hseg h
  | dly j => exact adv_dly hA hseg h
  | tdm j => exact adv_tdm hA hseg h
  | tdn => exact adv_tdn hA hseg h

end Handoff

section Pass

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame}

/-- Under `At`, a DELAY context is its run's context. -/
theorem at_delay {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) (run : DelayRun)
    (hk : ctx.kind = .delay run) : ctx = ⟨run.word, .delay run⟩ := by
  obtain ⟨-, -, -, -, hcl⟩ := hA
  cases hseg : segAt bay idx with
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run', hctx, -⟩ := hcl
      subst hctx
      have : run' = run := by simpa using hk
      rw [this]
  | out => rw [hseg] at hcl; rw [hcl.2.2.1] at hk; cases hk
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
        rw [hp] at hk <;> cases hk
  | trv j => rw [hseg] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk

/-- An `At` context of the OUT leg is pass `0` of leg `0`. -/
theorem at_out {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) (hseg : segAt bay idx = .out) :
    idx = 0 ∧ i = 0 := by
  have hcl := hA.2.2.2.2
  rw [hseg] at hcl
  exact ⟨(Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hA.1 hseg).1, hcl.1⟩

theorem delayEnd_context (run : DelayRun) :
    ∀ P ∈ delayEnd run, P.context = ⟨run.word, .delay run⟩ := by
  unfold delayEnd
  split
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  · intro P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · rfl
    · split at hP
      · simp only [List.mem_singleton] at hP; subst hP; rfl
      · simp at hP
  · intro P hP; simp at hP

/-- Every piece of a pass has the pass's run context. -/
theorem pass_context (ctx : RunContext)
    (hw : ∀ run, ctx.kind = .delay run → ctx = ⟨run.word, .delay run⟩) :
    ∀ P ∈ passPieces ctx, P.context = ctx := by
  obtain ⟨w, k⟩ := ctx
  cases k with
  | out side odd =>
      intro P hP
      simp only [passPieces, outPieces] at hP
      split at hP
      · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at hP
        rcases hP with ⟨c, rfl⟩ | rfl | rfl <;> rfl
      · simp at hP
  | lift1 p =>
      intro P hP
      simp only [passPieces, liftPieces] at hP
      split at hP
      · simp only [List.mem_singleton] at hP; subst hP; rfl
      · simp at hP
  | copy p pass mode =>
      intro P hP; simp only [passPieces, List.mem_singleton] at hP; subst hP; rfl
  | travel p mode =>
      intro P hP
      simp only [passPieces, travelPieces, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hP
      rcases hP with ⟨c, rfl⟩ | hP
      · rfl
      · split at hP
        · simp only [List.mem_singleton] at hP; subst hP; rfl
        · simp at hP
  | delay run =>
      have h := hw run rfl
      simp only [RunContext.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro P hP
      simp only [passPieces, delayPieces, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hP
      rcases hP with ⟨c, rfl⟩ | hP
      · rfl
      · exact delayEnd_context run P hP
  | tdm pass mode p =>
      intro P hP
      simp only [passPieces, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hP
      rcases hP with ⟨c, rfl⟩ | rfl <;> rfl
  | tdn pass p =>
      intro P hP
      simp only [passPieces, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hP
      rcases hP with ⟨c, rfl⟩ | rfl <;> rfl

/-- TRAVEL: the route key of an `At` pass is live (W4). -/
theorem trv_live (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {j : ℕ}
    (hidx : idx < len bay)
    (hseg : segAt bay idx = .trv j) (hiV : i ≤ stageVal n (chainId bay) j) :
    ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState
      (.travel (modeAt (stageVal n (chainId bay) j) i)) (wTrv n ρ bay j i)) = some (.live key) := by
  obtain ⟨hj, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg
  have hcb' : (cK ρ bay).cb = Tile.Construction.Seed.MacroSeedWord.seedCB n := by rw [cK_cb, hcb]
  rcases Nat.lt_or_ge i (stageVal n (chainId bay) j) with hq | hq
  · exact ⟨_, (Tile.Construction.Travel.Word.travel_step (cK ρ bay) (mk0 ρ bay) n (chainId bay) j i
      hj hq).2⟩
  · obtain rfl : i = stageVal n (chainId bay) j := le_antisymm hiV hq
    obtain ⟨-, hnext⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hidx hseg
    rcases hnext with ⟨hj1, hpk⟩ | ⟨hjl, -, pk, hpk, htdn, -⟩
    · rcases hpk with ⟨hpk, -⟩ | ⟨hpk, -⟩ | ⟨hpk, -⟩ <;>
        exact ⟨_, (Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n (chainId bay)
            j hj1 _
          hpk rfl).2⟩
    · exact ⟨_, (Tile.Construction.Travel.Word.travel_last (cK ρ bay) (mk0 ρ bay) n (chainId bay) j
        hcb' hjl pk
        hpk htdn).2⟩

/-- DELAY: the last piece of a bounded generation hands off to an outgoing context. -/
theorem delayEnd_last (run : DelayRun) (hstop : Tile.Construction.Passes.Delay.Generation.Stoppable
    run.original.bits)
    (hG : run.generation ≤ Tile.Construction.Passes.Delay.Generation.lastGeneration
        run.original.bits) (f : NativeFrame) :
    ∃ P, (delayEnd run).getLast? = some P ∧ ∃ ctx' f', P.handoff f = some (.outgoing ctx' f') := by
  have hkey := Tile.Construction.Passes.Delay.Generation.run_key_eq run
  rcases Nat.lt_or_eq_of_le hG with hlt | heq
  · obtain ⟨ph, hk | ⟨b, f0, hk⟩⟩ :=
      (Tile.Construction.Passes.Delay.Word.stage_stop _ hstop.1 hstop.2).1 _ hlt
    · rw [← hkey] at hk
      unfold delayEnd
      split
      next ph' h' => exact ⟨_, rfl, _, _, rfl⟩
      next ph' b' f' fin h' => rw [hk] at h'; cases h'
      next h' => rw [hk] at h'; cases h'
    · rw [← hkey] at hk
      have hc : Tile.Construction.Passes.Delay.West.continuing run.key = true := by rw [hk]; rfl
      unfold delayEnd
      split
      next ph' h' => rw [hk] at h'; cases h'
      next ph' b' f' fin h' =>
        rw [dif_pos hc]
        exact ⟨_, rfl, _, _, rfl⟩
      next h' => rw [hk] at h'; cases h'
  · have hk := Tile.Construction.Passes.Delay.Generation.key_last run hstop heq
    have hc : ¬ Tile.Construction.Passes.Delay.West.continuing run.key = true := by
      rw [hk]; simp [Tile.Construction.Passes.Delay.West.continuing]
    unfold delayEnd
    split
    next ph' h' => rw [hk] at h'; cases h'
    next ph' b' f' fin h' =>
      rw [dif_neg hc]
      refine ⟨.delayNew run ⟨ph', b', f', fin, h'⟩, rfl, ?_⟩
      simp only [SourcePiece.handoff]
      split
      next => exact ⟨_, _, rfl⟩
      next hne => exact (hne _ _ _ hk).elim
    next h' => rw [hk] at h'; cases h'

theorem travelReceiver_outgoing (w : WordVersion) (p :
    Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (frame : NativeFrame) :
    ∃ ctx' f', travelReceiver w p key frame = .outgoing ctx' f' := by
  unfold travelReceiver
  split <;> exact ⟨_, _, rfl⟩

/-- **The last piece of an `At` pass**: its handoff is outgoing, or it is `tdnRoute 11`. -/
theorem pass_last (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {ctx : RunContext}
    (hA : At n ρ bay s idx i ctx f) (hout : segAt bay idx = .out → OutLive ctx) :
    ∃ P, (passPieces ctx).getLast? = some P ∧
      ((∃ ctx' f', P.handoff f = some (.outgoing ctx' f')) ∨
        (segAt bay idx = .tdn ∧ tdnOff bay + i = 11 ∧
          ∃ w p, P = .tdnRoute w ⟨11, by omega⟩ p)) := by
  have hA' := hA
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  obtain ⟨w, k⟩ := ctx
  cases hseg : segAt bay idx with
  | out =>
      have hex := hout hseg
      rw [hseg] at hcl
      obtain ⟨-, -, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      have hex' := hex _ _ rfl
      refine ⟨.bterm w ρ.side (!ρ.fanParity) (Classical.choice hex'), ?_, Or.inl ⟨_, _, rfl⟩⟩
      simp only [passPieces, outPieces, dif_pos hex', List.getLast?_append, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.some_or]
  | lift =>
      rw [hseg] at hcl
      obtain ⟨-, hcases⟩ := hcl
      rcases hcases with ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩ |
          ⟨rfl, ⟨p, hkind⟩, hbits⟩ <;> simp only at hkind hbits <;> subst hkind
      · have hk := lift1Key (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
        have hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
            (Engine.finalState .lift1 w.bits) = some key := by
          rw [hbits]; exact ⟨_, hk⟩
        refine ⟨.lift1 w p hex.choose hex.choose_spec, ?_, Or.inl ⟨_, _, rfl⟩⟩
        simp only [passPieces, liftPieces, dif_pos hex, List.getLast?_singleton]
      · exact ⟨.copy w p 0 false, rfl, Or.inl ⟨_, _, rfl⟩⟩
      · exact ⟨.copy w p 1 false, rfl, Or.inl ⟨_, _, rfl⟩⟩
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨-, hiV, ⟨p, hkind⟩, hbits⟩ := hcl
      simp only at hkind hbits
      subst hkind
      have hlive : ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState
          (.travel (modeAt (stageVal n (chainId bay) j) i)) w.bits) = some (.live key) := by
        rw [hbits]; exact trv_live hcb hidx hseg hiV
      refine ⟨.travelRoute w p _ hlive.choose hlive.choose_spec, ?_, Or.inl ?_⟩
      · simp only [passPieces, travelPieces, dif_pos hlive, List.getLast?_append,
          List.getLast?_singleton, Option.some_or]
      · obtain ⟨c', f'', hr⟩ := travelReceiver_outgoing
          (w.write (SourcePiece.travelRoute w p _ hlive.choose hlive.choose_spec).output) p
          hlive.choose (f.shift (Tile.Checker.TreeStock.pos 0 17 0))
        exact ⟨c', f'', by show some (travelReceiver _ _ _ _) = _; rw [hr]⟩
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, -, -, -, -, hw, hG⟩ := hcl
      simp only [RunContext.mk.injEq] at hctx
      obtain ⟨rfl, rfl⟩ := hctx
      have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
        rw [hw]; exact stoppable_of_render _ _
      obtain ⟨P, hP, hh⟩ := delayEnd_last run hstop hG f
      refine ⟨P, ?_, Or.inl hh⟩
      simp only [passPieces, delayPieces, List.getLast?_append, hP, Option.some_or]
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨-, h3, p, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      refine ⟨.tdmRoute w ⟨i, h3⟩ false p, ?_, Or.inl ?_⟩
      · simp only [passPieces, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      · simp only [SourcePiece.handoff]
        split <;> exact ⟨_, _, rfl⟩
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨-, hoff, p, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      refine ⟨.tdnRoute w ⟨tdnOff bay + i, hoff⟩ p, ?_, ?_⟩
      · simp only [passPieces, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      · by_cases h11 : tdnOff bay + i < 11
        · left
          simp only [SourcePiece.handoff]
          rw [dif_pos h11]
          exact ⟨_, _, rfl⟩
        · right
          refine ⟨rfl, by omega, w, p, ?_⟩
          have : (⟨tdnOff bay + i, hoff⟩ : Fin 12) = ⟨11, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this]

/-- The list sum bounds every entry. -/
theorem getD_le_sum : ∀ (l : List ℕ) (k : ℕ), l.getD k 0 ≤ l.sum
  | [], _ => by simp
  | a :: l, 0 => by simp
  | a :: l, k + 1 => by
      simp only [List.getD_cons_succ, List.sum_cons]
      have := getD_le_sum l k
      omega

/-- Every `At` pass index is below `passBound`. -/
theorem at_lt {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) : i < passBound n := by
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  unfold passBound
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; rw [hcl.1]; omega
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  | trv j =>
      rw [hseg] at hcl
      have hiV := hcl.2.1
      have : stageVal n (chainId bay) j ≤ (Tile.Construction.Seed.MacroSeedWord.seedCounters
          n).sum :=
        getD_le_sum _ _
      omega
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, -, -, hg, -, -, hG⟩ := hcl
      have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [hctx] at hlen
        change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
            run.generation).length = _ at hlen
        rwa [Tile.Construction.Passes.Delay.Word.stageRow_length] at hlen
      have : Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits =
          Tile.Construction.Passes.Delay.Transducer.phasePass
              (Tile.Construction.Model.Scale.wordLengthR5 n - 1) := by
        unfold Tile.Construction.Passes.Delay.Generation.lastGeneration; rw [holen]
      omega
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, -⟩ := hcl; omega
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, -⟩ := hcl; omega

theorem armFrom_go (k : ℕ) {ctx ctx' : RunContext} {f f' : NativeFrame} {P : SourcePiece}
    (hP : (passPieces ctx).getLast? = some P) (hh : P.handoff f = some (.outgoing ctx' f')) :
    armFrom (k + 1) ctx f = (passPieces ctx).map (fun P => (P, f)) ++ armFrom k ctx' f' := by
  have hnext : passNext ctx f = some (.outgoing ctx' f') := by
    unfold passNext; rw [hP]; exact hh
  rw [armFrom, hnext]

theorem armFrom_q6 (k : ℕ) {ctx : RunContext} {f : NativeFrame} {w : WordVersion} {p : Bool}
    (hP : (passPieces ctx).getLast? = some (.tdnRoute w ⟨11, by omega⟩ p)) :
    (armFrom (k + 1) ctx f).getLast? = some (.tdnRoute w ⟨11, by omega⟩ p, f) := by
  have hnext : passNext ctx f = some (.q6 (w.write
      (SourcePiece.tdnRoute w ⟨11, by omega⟩ p).output) (!p)
      (f.shift (Tile.Checker.TreeStock.pos 0 17 (-7)))) := by
    unfold passNext; rw [hP]; rfl
  rw [armFrom, hnext]
  simp only [List.append_nil, List.getLast?_map, hP, Option.map_some]

/-- **The iteration ends at `tdnRoute 11`** when the fuel covers the remaining passes. -/
theorem armFrom_last (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) (k : ℕ) :
    ∀ {idx i : ℕ} {ctx : RunContext} {f : NativeFrame},
      At n ρ bay s idx i ctx f → (segAt bay idx = .out → OutLive ctx) →
      (len bay - idx) * passBound n - i ≤ k →
      ∃ P f', (armFrom k ctx f).getLast? = some (P, f') ∧
        (∃ idx' i', At n ρ bay s idx' i' P.context f') ∧
        ∃ w p, P = .tdnRoute w ⟨11, by omega⟩ p := by
  induction k with
  | zero =>
      intro idx i ctx f hA _ hk
      exfalso
      have hi := at_lt hA
      have hidx := hA.1
      have h1 : passBound n ≤ (len bay - idx) * passBound n :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  | succ k ih =>
      intro idx i ctx f hA hout hk
      obtain ⟨P, hP, hcase⟩ := pass_last hcb hA hout
      have hPc := pass_context ctx (fun run hk => at_delay hA run hk) P (List.mem_of_getLast? hP)
      have hAP : At n ρ bay s idx i P.context f := by rw [hPc]; exact hA
      rcases hcase with ⟨ctx', f', hh⟩ | ⟨-, -, w, p, rfl⟩
      · obtain ⟨idx', i', hadv, hA'⟩ := adv_at hcb hAP hh
        have hout' : segAt bay idx' = .out → OutLive ctx' := by
          intro hs
          obtain ⟨h0, h0'⟩ := at_out hA' hs
          exfalso
          rcases hadv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · omega
        have hi := at_lt hA
        have hidx := hA.1
        have hk' : (len bay - idx') * passBound n - i' ≤ k := by
          rcases hadv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
            generalize (len bay - idx) * passBound n = M at hk ⊢
            omega
          · rw [h1, h2]
            have hm : (len bay - (idx + 1)) * passBound n + passBound n =
                (len bay - idx) * passBound n := by
              rw [← Nat.succ_mul]; congr 1; omega
            generalize (len bay - (idx + 1)) * passBound n = M' at hm ⊢
            generalize (len bay - idx) * passBound n = M at hm hk
            omega
        obtain ⟨Q, g, hQ, hrest⟩ := ih hA' hout' hk'
        refine ⟨Q, g, ?_, hrest⟩
        rw [armFrom_go k hP hh, List.getLast?_append, hQ, Option.some_or]
      · exact ⟨_, f, armFrom_q6 k hP, ⟨idx, i, hAP⟩, w, p, rfl⟩

end Pass

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **The OUT entry**: the arm's first pass is pass `0` of leg `0` of the bay's chain. -/
theorem out_at {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef) :
    ∃ s, ρ.frame.turn.val = s % 4 ∧
      At code.tiles.length ρ bay s 0 0 (outCtx ρ bay fork) (ρ.bayFrame bay) := by
  obtain ⟨s, hs⟩ := Tile.Construction.Passes.Out.OutgoingFrames.bayFrame_eq ha hc bay
  have hturn : ρ.frame.turn.val = s % 4 := by
    have := congrArg (fun f : NativeFrame => f.turn.val) hs
    simp only [legFrame, Tile.Construction.Passes.Out.OutgoingFrames.bayLeg, Nat.zero_add] at this
    exact this
  refine ⟨s, hturn, ?_⟩
  refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, rfl, ?_, ?_, ?_⟩
  · show (ρ.bayWord bay fork).bits.length = _
    rw [bayWord_length, Tile.Construction.Dispatch.Cube.anchored_length ha,
        Tile.Construction.Model.PayloadScale.r5C_add_two]
  · rw [phi_zero]; simp [runBit, oddB, outCtx]
  · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero]
    refine ⟨rfl, ?_, rfl, Tile.Construction.Transport.BayWord.bayWord_bits ρ bay _⟩
    rw [hs]
    unfold fr; rw [legAt_zero]; rfl

/-- **The arm ends at `tdnRoute 11`** (whose handoff is the `.q6` target), given the OUT exit. -/
theorem arm_last {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef)
    (hex : Nonempty (OutExit (ρ.bayWord bay fork) ρ.side (!ρ.fanParity))) :
    ∃ s, ρ.frame.turn.val = s % 4 ∧ ∃ w p f,
      (arm ρ bay fork).getLast? = some (.tdnRoute w ⟨11, by omega⟩ p, f) ∧
      ∃ idx i, At code.tiles.length ρ bay s idx i (SourcePiece.tdnRoute w ⟨11, by omega⟩ p).context
          f := by
  obtain ⟨s, hs, hA⟩ := out_at ha hc bay fork
  refine ⟨s, hs, ?_⟩
  have hk : (len bay - 0) * passBound code.tiles.length - 0 ≤ armFuel ρ.content.n bay := by
    rw [canonical_n hc]; unfold armFuel; simp
  obtain ⟨P, f, hP, hAt, w, p, rfl⟩ :=
    armFrom_last (canonical_cb hc) _ hA (fun _ side odd hk => by
      simp only [outCtx, RunKind.out.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact hex) hk
  exact ⟨w, p, f, hP, hAt⟩

end Root

end Tile.Construction.Arm.Passes



end

end

-- source: Tile.Construction.Intake.DeliveryPrefixParents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixParents

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece)

open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked)

open Tile.Construction.Passes.Fup.Links (Seam serial_append_of_seam seam_congr)

open Tile.Construction.Passes.Cbp.StationLinks (stationMoves)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- A serial list remains serial after dropping an arbitrary prefix. -/
theorem serial_drop {l : List Move} (hs : Serial l) (k : Nat) : Serial (l.drop k) := by
  intro i hi
  simp only [List.length_drop] at hi
  rw [List.getElem_drop,List.getElem_drop]
  have h := hs (k+i) (by omega)
  simpa only [Nat.add_assoc] using h

/-- Index endpoint links give the option-based seam used by trunk folds. -/
theorem seam_of_indices (l m : List Move)
    (h : ∀ (hl : 0 < l.length) (hm : 0 < m.length),
      SLink (l[l.length-1]'(by omega)) (m[0]'hm)) : Seam l m := by
  intro a b ha hb
  have hl : 0 < l.length := by
    by_contra hn
    have he : l=[] := List.length_eq_zero_iff.mp (by omega)
    simp only [he,List.getLast?_nil,reduceCtorEq] at ha
  have hm : 0 < m.length := by
    by_contra hn
    have he : m=[] := List.length_eq_zero_iff.mp (by omega)
    simp only [he,List.head?_nil,reduceCtorEq] at hb
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at ha
  have hb' : m[0]'hm=b := by
    cases m with
    | nil => simp at hm
    | cons c tail => exact Option.some.inj hb
  rw [←Option.some.inj ha,←hb']
  exact h hl hm

/-- Every installed CBP station has at least its LU slot. -/
theorem station_pos (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat)
    (r : Tile.Construction.Select.Select.Row) :
    0 < (stationMoves side odd f L c r).length := by
  obtain ⟨slot,hhead,-,-⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good side odd).head r.b
      r.bp
  obtain ⟨tail,htail⟩ := List.head?_eq_some_iff.mp hhead
  simp only [stationMoves,htail,List.length_map,List.length_cons]
  omega

/-- The delivery spelling of a station agrees with its installed link spelling. -/
theorem placed_stationRaw (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat)
    (r : Tile.Construction.Select.Select.Row) :
    placed f (stationRaw side odd L c r)=stationMoves side odd f L c r := by
  simp only [placed,stationRaw,stationMoves,List.map_map]
  rfl

/-- Each of the three source keys occurs in the literal live-key metadata.
Only key constructors and the eight side/parity data projections are used. -/
theorem key_mem (side : Fin 4) (odd : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId key∈(cbpData side odd).liveKeys := by
  rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys]
  cases key <;> simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId]

/-- The native phase spelling, with its original stations, extra and return. -/
theorem phaseMoves_eq (root : Root) (phase : Fin (root.content.n+1)) :
    phaseMoves root phase=
      ((List.finRange (root.phaseWord phase.val).bits.length).flatMap fun c =>
        stationMoves root.side (root.phaseParity phase.val) (root.phaseFrame phase.val)
          (root.phaseWord phase.val).bits.length c.val
              (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row) ++
      placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).extraMoves ++
      placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves := by
  unfold phaseMoves
  change ((List.finRange (root.phaseWord phase.val).bits.length).flatMap fun c =>
    placed (root.phaseFrame phase.val)
      (SourcePiece.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          phase c)).moves) ++
    placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
        phase).extraMoves ++
    placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
        phase).returnMoves = _
  simp only [stationRaw_eq_moves,placed_stationRaw]

/-- Every installed keyed-return body contains its first tail cell. -/
theorem return_ne_nil {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4}
    {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame) :
    placed f exit.returnMoves ≠ [] := by
  change Tile.Construction.Return.KeyedReturnLinks.placed f exit.returnMoves ≠ []
  rw [Tile.Construction.Return.KeyedReturnLinks.placed_returnMoves]
  obtain ⟨tail,htail⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons (word.bits.length-1)
  rw [htail,List.map_cons]
  exact List.cons_ne_nil _ _

/-- A nonempty final block preserves the last move under concatenation. -/
theorem last_append_nonempty {α : Type} (l r : List α) (hr : r ≠ []) :
    (l++r).getLast?=r.getLast? := by
  rw [List.getLast?_append]
  cases he : r.getLast? with
  | none => exact False.elim (hr (List.getLast?_eq_none_iff.mp he))
  | some x => rfl

/-- The first move of a nonempty first block persists under concatenation. -/
theorem head_append_nonempty (l r : List Move) (hl : l ≠ []) :
    (l++r).head?=l.head? := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x xs => rfl

/-- A nonempty first station is the first move of the whole station word. -/
theorem head_flatMap_nonempty {L : Nat} (hL : 0 < L) (g : Fin L → List Move)
    (h0 : g ⟨0,hL⟩ ≠ []) :
    ((List.finRange L).flatMap g).head?=(g ⟨0,hL⟩).head? := by
  cases he : g ⟨0,hL⟩ with
  | nil => exact False.elim (h0 he)
  | cons x xs =>
    rw [List.head?_cons]
    exact Tile.Construction.Passes.Fup.Links.head?_flatMap hL g (by rw [he];rfl)

/-- Each phase is nonempty, independently of its number of columns. -/
theorem phaseMoves_ne_nil (root : Root) (phase : Fin (root.content.n+1)) :
    phaseMoves root phase ≠ [] := by
  rw [phaseMoves_eq]
  intro he
  exact return_ne_nil (Tile.Construction.Transport.TrunkTraces.phaseExit root phase) _
      (List.append_eq_nil_iff.mp he).2

/-- The phase begins at column zero of its exact installed trace. -/
theorem phaseMoves_head (root : Root) (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length) (hc : c.val=0) :
    (phaseMoves root phase).head?=
      (pieceMoves (.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          phase c))).head? := by
  have hL := Tile.Construction.Transport.TrunkTraces.phaseWord_pos root phase.val
  have hi : c=⟨0,hL⟩ := Fin.ext hc
  subst c
  rw [phaseMoves_eq]
  let g := fun c : Fin (root.phaseWord phase.val).bits.length =>
    stationMoves root.side (root.phaseParity phase.val) (root.phaseFrame phase.val)
      (root.phaseWord phase.val).bits.length c.val
          (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row
  have hn : g ⟨0,hL⟩ ≠ [] := List.ne_nil_of_length_pos (station_pos _ _ _ _ _ _)
  have hh := head_flatMap_nonempty hL g hn
  have hnall : (List.finRange (root.phaseWord phase.val).bits.length).flatMap g ≠ [] := by
    intro he
    rw [he] at hh
    have hh' : (g ⟨0,hL⟩).head?=none := hh.symm
    cases hg : g ⟨0,hL⟩ with
    | nil => exact hn hg
    | cons x xs => simp [hg] at hh'
  rw [head_append_nonempty _ _ (by intro he; exact hnall (List.append_eq_nil_iff.mp he).1),
    head_append_nonempty _ _ hnall]
  change _=(placed (root.phaseFrame phase.val)
    (SourcePiece.cbpStation root phase ⟨0,hL⟩ (Tile.Construction.Transport.TrunkTraces.phaseTrace
        root phase ⟨0,hL⟩)).moves).head?
  rw [stationRaw_eq_moves,placed_stationRaw]
  exact hh

/-- Dropping a strict prefix preserves the existing final move. -/
theorem drop_last {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    (l.drop k).getLast?=l.getLast? := by
  have hn : l.drop k ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop];omega)
  have hh := last_append_nonempty (l.take k) (l.drop k) hn
  rw [List.take_append_drop] at hh
  exact hh.symm

/-- A finite suffix of nonempty serial blocks is serial when all of its adjacent
blocks have physical endpoint links. The original filtered index list is retained. -/
theorem serial_suffix : ∀ (L : Nat) (g : Fin L → List Move) (c : Fin L),
    (∀ d, Serial (g d)) → (∀ d,g d ≠ []) →
    (∀ i j : Fin L,c.val ≤ i.val → j.val=i.val+1 → Seam (g i) (g j)) →
    Serial (g c++((List.finRange L).filter (fun d => c.val < d.val)).flatMap g) ∧
    (g c++((List.finRange L).filter (fun d => c.val < d.val)).flatMap g).getLast?=
      (g ⟨L-1,by have := c.isLt;omega⟩).getLast?
  | 0,_,c,_,_,_ => c.elim0
  | n+1,g,c,hserial,hne,hstep => by
    by_cases hc : c.val=n
    · have hfilter : (List.finRange (n+1)).filter (fun d => c.val < d.val)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        have hnd : d.val ≤ n := by have := d.isLt;omega
        simp [hc,Nat.not_lt_of_ge hnd]
      rw [hfilter,List.flatMap_nil,List.append_nil]
      have he : c=⟨n+1-1,by omega⟩ := Fin.ext (by simpa using hc)
      exact ⟨hserial c,congrArg (fun d => (g d).getLast?) he⟩
    · have hcn : c.val < n := by have := c.isLt;omega
      let c0 : Fin n := ⟨c.val,hcn⟩
      have ih := serial_suffix n (fun d => g d.castSucc) c0
        (fun d => hserial d.castSucc) (fun d => hne d.castSucc)
        (fun i j hi hj => hstep i.castSucc j.castSucc hi hj)
      have hfilter : ((List.finRange (n+1)).filter (fun d => c.val < d.val)).flatMap g=
          ((List.finRange n).filter (fun d => c.val < d.val)).flatMap (fun d => g d.castSucc) ++
          g (Fin.last n) := by
        clear ih hstep hne hserial c0 hc
        rw [List.finRange_succ_last,List.filter_append,List.filter_map,List.flatMap_append,
          List.flatMap_map]
        simp only [Function.comp_def,Fin.last,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.lt_def,
            Fin.val_mk,
          List.filter_cons,List.filter_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          hcn,decide_true,ite_true]
      rw [hfilter,←List.append_assoc]
      have hs : Seam (g ⟨n-1,by omega⟩) (g (Fin.last n)) :=
        hstep ⟨n-1,by omega⟩ (Fin.last n) (by simp only [Fin.val_mk];omega)
          (by simp only [Fin.val_mk,Fin.val_last];omega)
      have hs' : Seam
          (g c++((List.finRange n).filter (fun d => c.val < d.val)).flatMap (fun d => g d.castSucc))
          (g (Fin.last n)) := seam_congr hs ih.2 rfl
      have he : (Fin.last n : Fin (n+1))=⟨n+1-1,by omega⟩ := Fin.ext (by simp)
      rw [←he]
      exact ⟨serial_append_of_seam ih.1 (hserial _) hs',last_append_nonempty _ _ (hne _)⟩

/-- Pointwise equality on an exact index list preserves its full concatenated blocks. -/
theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a,a ∈ l → f a=g a) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

/-- The exact trunk starts with its first phase, before every FUP/FAN move. -/
theorem trunkMoves_head (root : Root) (bay : Fin 3) :
    (trunkMoves root bay).head?=(phaseMoves root 0).head? := by
  unfold trunkMoves
  rw [List.append_assoc]
  cases he : phaseMoves root 0 with
  | nil => exact False.elim (phaseMoves_ne_nil root 0 he)
  | cons a rest =>
    have hzero : (⟨0,by omega⟩ : Fin (root.content.n+1))=0 := Fin.ext (by simp)
    have hh := Tile.Construction.Passes.Fup.Links.head?_flatMap (by omega : 0 < root.content.n+1)
      (phaseMoves root) (by rw [hzero,he];rfl)
    exact Tile.Construction.Passes.Fup.Links.head?_append_of hh

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

/-- The actual TAKE's indexed station slot is its complete positioned tile. -/
theorem take_station_get (sel : SourceSelection cert x u) :
    (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
      sel.role.column.val sel.role.trace.row)[sel.role.slot.val]'(by
        simpa only [stationMoves,List.length_map] using sel.role.slot.isLt)=
      (sel.role.position,sel.role.tile) := by
  simp only [stationMoves,List.getElem_map]
  rfl

/-- Placing source moves commutes with deleting an initial segment. -/
theorem placed_drop (f : NativeFrame) (l : List StringMove) (k : Nat) :
    placed f (l.drop k)=(placed f l).drop k := by
  exact List.map_drop

/-- The exact SELECT rest is the strict suffix of the actual TAKE station. -/
theorem takeRest_eq (sel : SourceSelection cert x u) :
    takeRest sel=(stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
      sel.role.column.val sel.role.trace.row).drop (sel.role.slot.val+1) := by
  rw [takeRest,placed_drop,placed_stationRaw]

/-- Including the existing TAKE handles even the case of an empty emitted station suffix. -/
theorem take_drop_cons (sel : SourceSelection cert x u) :
    (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
      sel.role.column.val sel.role.trace.row).drop sel.role.slot.val=
      (sel.role.position,sel.role.tile)::takeRest sel := by
  have hslot : sel.role.slot.val < (stationMoves sel.role.side sel.role.odd sel.role.frame
      sel.role.word.bits.length sel.role.column.val sel.role.trace.row).length := by
    simpa only [stationMoves,List.length_map] using sel.role.slot.isLt
  rw [List.drop_eq_getElem_cons hslot,take_station_get,takeRest_eq]

/-- Each block in the selected suffix is serial. -/
theorem selectChunk_serial (sel : SourceSelection cert x u) (d : Fin sel.role.word.bits.length) :
    Serial (selectChunk sel d) := by
  unfold selectChunk
  split_ifs with hd
  · exact serial_drop (Tile.Construction.Passes.Cbp.StationLinks.station_serial _ _ _
      sel.role.frame_eq _ _ _) _
  · exact Tile.Construction.Passes.Cbp.StationLinks.station_serial _ _ _ sel.role.frame_eq _ _ _

/-- The TAKE block includes its actual indexed TAKE; all other stations have an LU. -/
theorem selectChunk_ne_nil (sel : SourceSelection cert x u) (d : Fin sel.role.word.bits.length) :
    selectChunk sel d ≠ [] := by
  unfold selectChunk
  split_ifs with hd
  · apply List.ne_nil_of_length_pos
    simp only [List.length_drop,stationMoves,List.length_map]
    have := sel.role.slot.isLt
    omega
  · exact List.ne_nil_of_length_pos (station_pos _ _ _ _ _ _)

/-- Consecutive complete station shapes link through their installed column seam. -/
theorem station_seam (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c d : Nat)
    (r r' : Tile.Construction.Select.Select.Row) (hd : d=c+1) (hc : c+1 < L) (hs : r'.s=r.t) :
    Seam (stationMoves side odd f L c r) (stationMoves side odd f L d r') := by
  subst d
  apply seam_of_indices
  intro hl hm
  exact Tile.Construction.Passes.Cbp.StationLinks.column_seam side odd f hf L c hc r r' hs hl hm

/-- TAKE-to-next and ordinary-next traces supply the exact physical column seams. -/
theorem selectChunk_seam (sel : SourceSelection cert x u)
    (i j : Fin sel.role.word.bits.length) (hstart : sel.role.column.val ≤ i.val)
    (hnext : j.val=i.val+1) : Seam (selectChunk sel i) (selectChunk sel j) := by
  have hj : j.val ≠ sel.role.column.val := by omega
  by_cases hi : i.val=sel.role.column.val
  · have hji : j.val=sel.role.column.val+1 := by omega
    have hrow : (Tile.Construction.Select.Tail.colTrace sel.exit j.val
        j.isLt).row.s=sel.role.trace.row.t := by
      rw [(Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).source_eq]
      have hbound : sel.role.column.val+1 < sel.role.word.bits.length := by have := j.isLt;omega
      have he : j=⟨sel.role.column.val+1,hbound⟩ := Fin.ext hji
      have hh := congrArg (fun d : Fin sel.role.word.bits.length =>
        (Tile.Construction.Select.Tail.colTrace sel.exit d.val d.isLt).state) he
      exact hh.trans (Tile.Construction.Select.Tail.take_next sel hbound).1
    have hs := station_seam sel.role.side sel.role.odd sel.role.frame sel.role.frame_eq
      sel.role.word.bits.length sel.role.column.val j.val sel.role.trace.row
      (Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).row hji
          (by have := j.isLt;omega) hrow
    simp only [selectChunk,if_pos hi,if_neg hj]
    apply seam_congr hs
    · apply drop_last
      simpa only [stationMoves,List.length_map] using sel.role.slot.isLt
    · rfl
  · have hrow : (Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).row.s=
        (Tile.Construction.Select.Tail.colTrace sel.exit i.val i.isLt).row.t := by
      rw [(Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).source_eq]
      have hbound : i.val+1 < sel.role.word.bits.length := by have := j.isLt;omega
      have he : j=⟨i.val+1,hbound⟩ := Fin.ext hnext
      have hh := congrArg (fun d : Fin sel.role.word.bits.length =>
        (Tile.Construction.Select.Tail.colTrace sel.exit d.val d.isLt).state) he
      exact hh.trans (Tile.Construction.Select.Tail.colTrace_succ
          (Tile.Construction.Select.Tail.sel_wf sel)
        sel.exit i.val hbound).1
    have hs := station_seam sel.role.side sel.role.odd sel.role.frame sel.role.frame_eq
      sel.role.word.bits.length i.val j.val
      (Tile.Construction.Select.Tail.colTrace sel.exit i.val i.isLt).row
      (Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).row hnext
          (by have := j.isLt;omega) hrow
    simpa only [selectChunk,if_neg hi,if_neg hj] using hs

/-- The exact filtered later-station list is unchanged by the block presentation. -/
theorem laterStations_chunks (sel : SourceSelection cert x u) :
    laterStations sel=((List.finRange sel.role.word.bits.length).filter
      (fun d => sel.role.column.val < d.val)).flatMap (selectChunk sel) := by
  unfold laterStations
  apply flatMap_congr_mem
  intro d hd
  have hlt : sel.role.column.val < d.val := of_decide_eq_true (List.mem_filter.mp hd).2
  rw [selectChunk,if_neg (by omega),placed_stationRaw]

/-- The original TAKE and all remaining station columns form a serial chain. -/
theorem select_stations_serial (sel : SourceSelection cert x u) :
    Serial ((sel.role.position,sel.role.tile)::(takeRest sel++laterStations sel)) ∧
    ((sel.role.position,sel.role.tile)::(takeRest sel++laterStations sel)).getLast?=
      (selectChunk sel ⟨sel.role.word.bits.length-1,by
          have := sel.role.column.isLt;omega⟩).getLast? := by
  have hs := serial_suffix sel.role.word.bits.length (selectChunk sel) sel.role.column
    (selectChunk_serial sel) (selectChunk_ne_nil sel) (selectChunk_seam sel)
  have hfirst : selectChunk sel sel.role.column=(sel.role.position,sel.role.tile)::takeRest
      sel := by
    simp only [selectChunk,if_pos rfl]
    exact take_drop_cons sel
  simpa only [hfirst,←laterStations_chunks,List.cons_append] using hs

/-- At the last column, the actual TAKE row or completed tail row equals the exit row. -/
theorem selectChunk_last (sel : SourceSelection cert x u) (d : Fin sel.role.word.bits.length)
    (hlast : d.val+1=sel.role.word.bits.length) :
    (selectChunk sel d).getLast?=
      (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
        sel.exit.column.val sel.exit.trace.row).getLast? := by
  have hc : d.val=sel.exit.column.val := by have := sel.exit.final;omega
  unfold selectChunk
  split_ifs with hd
  · rw [drop_last _ _ (by simpa only [stationMoves,List.length_map] using sel.role.slot.isLt)]
    have hr := Tile.Construction.Select.Tail.take_last_row sel (by omega)
    rw [hr,←hd,hc]
  · rw [Tile.Construction.Select.Tail.colTrace_last_row (Tile.Construction.Select.Tail.sel_wf sel)
      sel.exit d.val hlast,hc]

/-- The exact SELECT continuation links positively from its existing TAKE through
all later stations, the live ALIGN extra, and the complete keyed return. -/
theorem selectContinuation_take_serial (sel : SourceSelection cert x u) :
    Serial ((sel.role.position,sel.role.tile)::selectContinuation sel) := by
  have hs := select_stations_serial sel
  have hlast := hs.2.trans (selectChunk_last sel
    ⟨sel.role.word.bits.length-1,by have := sel.role.column.isLt;omega⟩
    (by simp only [Fin.val_mk];have := sel.role.column.isLt;omega))
  have hlive : (cbpData sel.role.side sel.role.odd).keyOf sel.exit.trace.row.t ∈
      (cbpData sel.role.side sel.role.odd).liveKeys := by
    rw [sel.exit.live]
    exact key_mem _ _ _
  let extra := Tile.Construction.Passes.Cbp.StationLinks.headMove sel.role.side sel.role.odd
      sel.role.frame
    sel.role.word.bits.length sel.exit.column.val ((cbpData sel.role.side sel.role.odd).keyOf
        sel.exit.trace.row.t)
  have he : placed sel.role.frame sel.exit.extraMoves=[extra] :=
    Tile.Construction.Passes.Cbp.StationLinks.exit_extra sel.exit sel.role.frame
  have hm : placed sel.role.frame (sel.exit.extraMoves++sel.exit.returnMoves)=
      placed sel.role.frame sel.exit.extraMoves++placed sel.role.frame sel.exit.returnMoves := by
    exact List.map_append
  have hse : Seam
      (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
        sel.exit.column.val sel.exit.trace.row) [extra] := by
    apply seam_of_indices
    intro hl hsingle
    exact Tile.Construction.Passes.Cbp.StationLinks.exit_seam _ _ _ sel.role.frame_eq _ _ _ hlive hl
  have hseam : Seam ((sel.role.position,sel.role.tile)::(takeRest sel++laterStations sel))
      (placed sel.role.frame (sel.exit.extraMoves++sel.exit.returnMoves)) :=
    seam_congr hse hlast (by rw [hm,he];rfl)
  have hserial := serial_append_of_seam hs.1
    (Tile.Construction.Return.KeyedReturnLinks.extra_return_serial sel.exit sel.role.frame
        sel.role.frame_eq) hseam
  simpa only [Tile.Construction.Return.KeyedReturnLinks.placed,placed,List.map_append,
      selectContinuation,
    List.cons_append,List.append_assoc] using hserial

/-- The SELECT continuation retains its full keyed-return endpoint. -/
theorem selectContinuation_last (sel : SourceSelection cert x u) :
    (selectContinuation sel).getLast?=(placed sel.role.frame sel.exit.returnMoves).getLast? := by
  unfold selectContinuation
  exact last_append_nonempty _ _ (return_ne_nil _ _)

/-- The TAKE anchor is present in the original finite or omega source history. -/
theorem actual_take_present (sel : SourceSelection cert x u) :
    G.1 sel.role.position=some sel.role.tile := by
  have hn := (cert.ancestry.registration sel.take).node_eq
  rw [sel.take_reg] at hn
  change (sel.role.position,sel.role.tile)=
    ((cert.history.placement sel.take).position,(cert.history.placement sel.take).tile) at hn
  have hp : sel.role.position=(cert.history.placement sel.take).position := congrArg Prod.fst hn
  have ht : sel.role.tile=(cert.history.placement sel.take).tile := congrArg Prod.snd hn
  rw [hp,ht]
  exact cert.history.nodeAtFinal sel.take

/-- An existing tile anchors a serial list, even when the emitted list is empty. -/
theorem linked_of_present_cons {ctx : Move → Prop} {a : Move} {l : List Move}
    (hs : Serial (a::l)) (ha : ctx a) : Linked ctx l := by
  apply Tile.Construction.Intake.DeliveryLinks.linked_of_serial (by simpa using serial_drop hs 1)
  intro hl
  refine ⟨a,ha,?_⟩
  have hh := hs 0 (by simp only [List.length_cons];omega)
  simpa only [List.getElem_cons_zero,List.getElem_cons_succ] using hh

/-- The original SELECT ALIGN return launches the original column-zero tile of
phase zero; the source selection supplies all frame, side and parity identities. -/
theorem select_phase0_index_link (sel : SourceSelection cert x u)
    (c : Fin (sel.root.phaseWord 0).bits.length) (hc : c.val=0) (i : Nat)
    (hi : i+1=(placed sel.role.frame sel.exit.returnMoves).length)
    (h0 : 0 <
        (pieceMoves (.cbpStation sel.root 0 c (Tile.Construction.Transport.TrunkTraces.phaseTrace
        sel.root 0 c))).length) :
    SLink ((placed sel.role.frame sel.exit.returnMoves)[i]'(by omega))
      ((pieceMoves (.cbpStation sel.root 0 c (Tile.Construction.Transport.TrunkTraces.phaseTrace
          sel.root 0 c)))[0]'h0) := by
  obtain ⟨rest,hslots⟩ :=
      List.head?_eq_some_iff.mp (Tile.Construction.Return.KeyedReturnLinks.slots_head sel.root.side
    (sel.root.phaseParity 0) (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).row.b
      (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).row.bp)
  obtain ⟨tl,hl⟩ : ∃ tl,pieceMoves (.cbpStation sel.root 0 c
      (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c))=
      ((sel.root.phaseFrame 0).place (Position.translate
          (cbpStationOrigin sel.root.side (sel.root.phaseParity 0)
              (sel.root.phaseWord 0).bits.length c.val)
          (Tile.Construction.Select.Select.pos (-1) 1 1)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            sel.root.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell sel.root.side
              (sel.root.phaseParity 0,l))
            ((cbpData sel.root.side (sel.root.phaseParity 0)).tile
              (cbpData sel.root.side (sel.root.phaseParity 0)).luKind
                (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).row)))::tl := by
    refine ⟨?_,?_⟩
    rotate_left
    show List.map _ (List.map _ _)=_
    simp only [Fin.val_zero]
    rw [hslots]
    rfl
  rw [Tile.Construction.Return.KeyedReturnLinks.getElem_zero_of_eq hl]
  have hpos : (sel.root.phaseFrame 0).place (Position.translate
      (cbpStationOrigin sel.root.side (sel.root.phaseParity 0) (sel.root.phaseWord 0).bits.length
          c.val)
      (Tile.Construction.Select.Select.pos (-1) 1 1))=
      sel.role.frame.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0,18,1)+Tile.Construction.Passes.Out.BtermLiftJ.sh 0)) := by
    rw [hc,Tile.Construction.Return.KeyedReturnLinks.origin_zero]
    simp only [Root.phaseFrame,Tile.Construction.Return.KeyedReturnLinks.shift_place,sel.root_frame]
    apply congrArg (fun q : Position 3 => sel.role.frame.place q)
    funext axis
    fin_cases axis <;> simp [Tile.Construction.Passes.Out.BtermLiftJ.P,
        Tile.Construction.Passes.Out.BtermLiftJ.sh,Position.translate,
      Tile.Checker.TreeStock.pos,Tile.Construction.Select.Select.pos]
  rw [hpos]
  generalize hrow : (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).row=row
  rw [sel.root_side]
  refine Tile.Construction.Return.KeyedReturnLinks.return_launch sel.exit sel.role.frame
      sel.role.frame_eq _ ?_ i hi
  have hs : row.s=sel.root.phaseStart 0 := by
    rw [←hrow,(Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).source_eq]
    simp only [Tile.Construction.Transport.TrunkTraces.phaseTrace,
        Tile.Construction.Transport.TrunkTraces.scanColumn,hc,List.take_zero,Fin.val_zero]
    rfl
  have hstart : sel.root.phaseStart 0=
      (Tile.Construction.Align.Chain.sideTable sel.root.side
          (sel.root.phaseParity 0)).alignStart := by
    simp only [Root.phaseStart,Tile.Construction.Align.Chain.phaseT,
        Tile.Construction.Select.Select.BFTable.phaseStart,
      Nat.zero_le,ite_true,Tile.Construction.Select.Select.BFTable.alignS]
    rfl
  have hpar : sel.root.phaseParity 0= !sel.role.odd := by
    change (!sel.root.parity) = (!sel.role.odd)
    rw [sel.root_parity]
  rw [GlueLift.liftTile_apply,Tile.Construction.Select.Select.Data.tile_apply,
      Tile.Construction.Return.KeyedReturnLinks.lu_face]
  show some (Tile.Construction.Family.SelectSpelling.spell sel.role.side (sel.root.phaseParity 0,
    ((cbpData sel.role.side (sel.root.phaseParity 0)).launchClass,
      [row.s])))=_
  rw [hs,hstart,hpar,sel.root_side,sel.exit_key,
      Tile.Construction.Return.KeyedReturnLinks.launch_align]

/-- The exact SELECT continuation hands off to the full dispatch trunk. -/
theorem select_trunk_seam (sel : SourceSelection cert x u) (bay : Fin 3) :
    Seam (selectContinuation sel) (trunkMoves sel.root bay) := by
  have hL := Tile.Construction.Transport.TrunkTraces.phaseWord_pos sel.root 0
  let c : Fin (sel.root.phaseWord 0).bits.length := ⟨0,hL⟩
  have hs : Seam (placed sel.role.frame sel.exit.returnMoves)
      (pieceMoves (.cbpStation sel.root 0 c (Tile.Construction.Transport.TrunkTraces.phaseTrace
          sel.root 0 c))) := by
    apply seam_of_indices
    intro hl hm
    exact select_phase0_index_link sel c rfl _ (by omega) hm
  exact seam_congr hs (selectContinuation_last sel)
    ((trunkMoves_head sel.root bay).trans (phaseMoves_head sel.root 0 c rfl))

/-- The original existing TAKE anchors every tile of the exact delivery prefix. -/
theorem delivery_take_serial (sel : SourceSelection cert x u) (bay : Fin 3) :
    Serial ((sel.role.position,sel.role.tile)::delivery sel bay) := by
  have hs := selectContinuation_take_serial sel
  have hseam : Seam ((sel.role.position,sel.role.tile)::selectContinuation sel)
      (trunkMoves sel.root bay) := by
    apply seam_congr (select_trunk_seam sel bay)
    · have hr := return_ne_nil sel.exit sel.role.frame
      have hn : selectContinuation sel ≠ [] := by
        intro he
        have hh := selectContinuation_last sel
        rw [he] at hh
        exact hr (List.getLast?_eq_none_iff.mp hh.symm)
      cases he : selectContinuation sel with
      | nil => exact False.elim (hn he)
      | cons a rest => rfl
    · rfl
  have hh := serial_append_of_seam hs (trunkMoves_serial sel.root bay) hseam
  simpa only [delivery,List.cons_append] using hh

/-- Every exact SELECT-and-trunk delivery move has a positive earlier parent or
its actual TAKE in the original finite/omega state. -/
theorem delivery_linked (sel : SourceSelection cert x u) (bay : Fin 3) :
    Linked (fun a => G.1 a.1=some a.2) (delivery sel bay) :=
  linked_of_present_cons (delivery_take_serial sel bay) (actual_take_present sel)

end Selection

end

end Tile.Construction.Intake.DeliveryPrefixParents



end

-- source: Tile.Construction.Arm.HeadSeam
section

set_option autoImplicit false

namespace Tile.Construction.Arm.HeadSeam

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece NativeFrame WordVersion EntryRef OutExit plainTile)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At Clause fr phi_last anchored_parity canonical_n)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff)

open Tile.Construction.Intake.SourceSelection (SourceSelection)

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Exactly the SOURCE route body's last six-face tile, with the actual
TDN.12 spelling and the actual outer frame; not the alternate routeN list. -/
theorem tdn11_moves_last (w : WordVersion) (p : Bool) (j : Fin 4) :
    ((SourcePiece.tdnRoute w ⟨11, by omega⟩ p).moves j).getLast? =
      some (pos (-1) 18 (-7), Tile.Construction.Native.KeyData.tdnGate j p) := by
  obtain ⟨en, he, hc, ht⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  have hlast :
      ((SourcePiece.tdnRoute w ⟨11, by omega⟩ p).moves j).getLast? =
        some (pos (-1) 18 (-7),
          plainTile j
            (GlueLift.liftTile
              (Tile.Construction.Passes.Tdn.RouteJ.spellT ⟨11, by omega⟩ p) en.t)) := by
    simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody,
      List.getLast?_map]
    rw [Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
      (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
        (by rw [List.getLast?_map, he]; rfl))]
    simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
    rfl
  have hsource :
      GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT ⟨11, by omega⟩ p) en.t =
        Tile.Construction.Native.KeyData.gateSource p := by
    rw [ht]
    change Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Tdn.RouteJ.spellT ⟨11, by omega⟩ p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
        (.base (.head Tile.Construction.Native.KeyData.gateIdx))) =
      Tile.Construction.Passes.Tdn.Route.shearedRoleTile ⟨11, by omega⟩ p
        (.base (.head Tile.Construction.Native.KeyData.gateIdx))
    exact Tile.Construction.Passes.Tdn.RouteJ.roleTileL_spell _ _ _
  rw [hsource] at hlast
  -- plainTile and frameTile are definitionally the same installed renderer.
  change ((SourcePiece.tdnRoute w ⟨11, by omega⟩ p).moves j).getLast? =
    some (pos (-1) 18 (-7),
      Tile.Construction.Native.KeyParams.frameTile j (Tile.Construction.Native.KeyData.gateSource
          p)) at hlast
  simpa only [Tile.Construction.Native.KeyParams.tdnGate_eq_frameTile] using hlast

/-- A last arm element whose expansion has a last move yields the last
move of the *literal* flatMap. Does not assume earlier pieces nonempty. -/
theorem last_flatMap {α β : Type} (xs : List α) (F : α → List β)
    (a : α) (b : β) (ha : xs.getLast? = some a)
    (hb : (F a).getLast? = some b) :
    (xs.flatMap F).getLast? = some b := by
  have hn : xs ≠ [] := by
    intro h
    simp [h] at ha
  have hg : xs.getLast hn = a := by
    rw [List.getLast?_eq_some_getLast hn] at ha
    exact Option.some.inj ha
  have hs : xs.dropLast ++ [a] = xs := by
    simpa only [hg] using List.dropLast_concat_getLast hn
  rw [← hs, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getLast?_append, hb, Option.some_or]

/-- Placing by a NativeFrame changes the site, never the full tile. -/
theorem last_placed (f : NativeFrame) (w : WordVersion) (p : Bool) :
    (Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.tdnRoute w ⟨11, by omega⟩ p).moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        Tile.Construction.Native.KeyData.tdnGate f.turn p) := by
  simp only [Tile.Construction.Intake.DeliveryMoves.placed, List.getLast?_map,
    tdn11_moves_last, Option.map_some]

/-- Prospective version of o_parityOdd: the At invariant itself fixes p. -/
theorem at_tdn11_even
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {ρ : Root} {bay : Fin 3} {s idx i : ℕ}
    {w : WordVersion} {p : Bool} {f : NativeFrame}
    (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ)
    (hA : At code.tiles.length ρ bay s idx i
      (SourcePiece.tdnRoute w ⟨11, by omega⟩ p).context f) :
    p = false := by
  obtain ⟨hidx, -, -, hbit, hcl⟩ := hA
  have hkind : (SourcePiece.tdnRoute w ⟨11, by omega⟩ p).context.kind =
      .tdn ⟨11, by omega⟩ p := rfl
  rw [hkind] at hbit
  simp only [Tile.Construction.Passes.Out.OutgoingParity.runBit] at hbit
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl
      obtain ⟨-, -, hq, -⟩ := hcl
      rw [hkind] at hq
      cases hq
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with h | h | h <;>
        obtain ⟨-, ⟨q, hq⟩, -⟩ := h <;>
        rw [hkind] at hq <;> cases hq
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨-, -, ⟨q, hq⟩, -⟩ := hcl
      rw [hkind] at hq
      cases hq
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, -⟩ := hcl
      rw [hctx] at hkind
      cases hkind
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨-, h3, q, hq, -⟩ := hcl
      rw [hkind] at hq
      cases hq
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨-, hoff, q, hq, -⟩ := hcl
      rw [hkind] at hq
      simp only [Tile.Construction.Passes.Out.OutgoingSource.RunKind.tdn.injEq, Fin.mk.injEq] at hq
      obtain ⟨h11, rfl⟩ := hq
      obtain ⟨hlast, -, -⟩ :=
        Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg code.tiles.length bay hidx hseg
      have hidx' : idx = len bay - 1 := by omega
      have hi : i = 11 - tdnOff bay := by omega
      rw [hidx', hi, phi_last,
        Tile.Construction.Passes.Out.OutgoingParity.fanParity_eq ρ (anchored_parity ha),
        canonical_n hc] at hbit
      rw [hbit]
      have hk : Tile.Construction.Passes.Fan.StructuralWord.chainId bay ∈
          Tile.Construction.Model.Scale.chains := by
        rcases Tile.Construction.Passes.Out.OutgoingEnvelope.chainId_cases bay with h | h | h <;>
          simp [h, Tile.Construction.Model.Scale.chains]
      exact Tile.Construction.Passes.Out.OutgoingParity.tdn11_parity_false _ _ _ 0 0 0 _ hk

theorem vertical_frame_neighbor (f : NativeFrame) :
    Position.translate zm.step
      (f.place (pos (-1) 18 (-6))) =
        f.place (pos (-1) 18 (-7)) := by
  rcases f with ⟨origin, turn⟩
  unfold NativeFrame.place Position.translate
  funext d
  fin_cases turn <;> fin_cases d <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition,
      Direction.step, AxisSign.coefficient, pos, zm, Pi.single_apply,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- EXACT prospective terminal seam; the future fork is just metadata.
No proof that a future HEAD has already been placed is used. -/
theorem productive_arm_head_seam
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert x u)
    (bay : Fin 3) (fork : EntryRef)
    (hex : Nonempty
      (OutExit (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity)))
    (y : Position 2) (side : Fin 4)
    (hedge : Tile.Construction.Intake.ProspectiveReceiver.edge sel bay =
      Tile.Construction.Model.ServiceInstallLayout.incoming y side) :
    Tile.Construction.Passes.Fup.Links.Seam
      (Tile.Construction.Arm.Passes.armMoves sel.root bay fork)
      [Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y side] := by
  let ρ := sel.root
  obtain ⟨s, hs, w, p, f, hlast, idx, i, hA⟩ :=
    Tile.Construction.Arm.Passes.arm_last sel.anchored sel.canonical bay fork hex
  have hp : p = false :=
    at_tdn11_even sel.anchored sel.canonical hA
  subst p
  let v : Position 3 := pos 0 17 (-7)
  let e' : Fin 4 := (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay).2

  -- At fixes the last leg, and the literal TDN pass is 11.
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  obtain ⟨hseg, hfr⟩ := Tile.Construction.Transport.ReceiverGeometry.tdn_at hcl
  have hcl' := hcl
  rw [hseg] at hcl'
  obtain ⟨-, hoff, q, hkind, -⟩ := hcl'
  have hk : (⟨tdnOff bay + i, hoff⟩ : Fin 12) = ⟨11, by omega⟩ := by
    exact (Tile.Construction.Passes.Out.OutgoingSource.RunKind.tdn.inj hkind).1.symm
  have hi : ((i : ℕ) : ℤ) = (legAt code.tiles.length bay idx).hi := by
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg code.tiles.length bay hidx hseg).2.1]
    have hh := congrArg Fin.val hk
    simp only at hh
    omega
  have he : e'.val = (Tile.Construction.Passes.Fan.StructuralWord.chainId bay + s) % 4 := by
    change
      (Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay).val = _
    rw [Tile.Construction.Intake.DeliveryGeometry.exitSide_eq, ← ρ.frame_eq,
      hs, Nat.add_comm, Nat.add_mod_mod]
  have hland :
      f.shift v = ⟨Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) 0, e'⟩ := by
    rw [hfr]
    unfold Tile.Construction.Passes.Out.OutgoingEnvelope.fr v
    rw [hi]
    exact Tile.Construction.Intake.DeliveryGeometry.tdnFrameLanding
      code.tiles.length ρ.word.sender s bay hidx hseg e' he
  have hturn : f.turn = e' := by
    have ht := congrArg NativeFrame.turn hland
    simpa only [NativeFrame.shift] using ht

  -- The context below is prospective *metadata* only.
  let c := Tile.Construction.Intake.ProspectiveReceiver.context sel bay fork fork 0
  have hcframe : c.firstFrame = f.shift v := by
    exact (Tile.Construction.Intake.ProspectiveReceiver.context_frame sel bay fork fork 0).trans
      hland.symm
  have hrecv : c.receiver = y := by
    change Tile.Construction.Model.ServiceInstallLayout.destination
      (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y
    rw [hedge]
    exact (Tile.Construction.Model.ServiceInstallLayout.destination_incoming y side).1
  have hcside : c.side = side := by
    change Tile.Construction.Model.ServiceInstallLayout.receivingSide
      (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = side
    rw [hedge]
    exact (Tile.Construction.Model.ServiceInstallLayout.destination_incoming y side).2
  have hheadpos :
      Tile.Construction.Progress.CaseNoHead.headSite code.tiles.length y side =
        f.place (pos (-1) 18 (-6)) := by
    let q : Position 3 := pos (-1) 1 1
    calc
      Tile.Construction.Progress.CaseNoHead.headSite code.tiles.length y side =
          c.place q := by
            change Tile.Construction.Intake.Lane.laneCell code.tiles.length
              (Tile.Construction.Model.ServiceInstallLayout.incoming y side) q =
                Tile.Construction.Intake.Lane.laneCell code.tiles.length
                  (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) q
            rw [hrecv, hcside]
      _ = c.firstFrame.place q :=
        (Tile.Construction.Intake.DeliveryGeometry.firstFrame_place c q).symm
      _ = (f.shift v).place q := by rw [hcframe]
      _ = f.place (pos (-1) 18 (-6)) := by
        rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
        apply congrArg f.place
        funext d
        fin_cases d <;> rfl

  -- Last FULL source tile: this step uses roleTileL_spell, not gate_last on routeN.
  have hlastlocal :=
    tdn11_moves_last w false f.turn
  have hlastplaced :=
    last_placed f w false
  have hlastarm :
      (Tile.Construction.Arm.Passes.armMoves ρ bay fork).getLast? =
        some (f.place (pos (-1) 18 (-7)),
          Tile.Construction.Native.KeyData.tdnGate f.turn false) := by
    unfold Tile.Construction.Arm.Passes.armMoves
    apply last_flatMap (Tile.Construction.Arm.Passes.arm ρ bay fork)
      (fun z => Tile.Construction.Intake.DeliveryMoves.placed z.2 (z.1.moves z.2.turn))
      (SourcePiece.tdnRoute w ⟨11, by omega⟩ false, f)
    · exact hlast
    · exact hlastplaced

  -- Gate is adjacent to HEAD and the real two faces share nonblank loHead.
  obtain ⟨g, hg, hr⟩ :=
    Tile.Construction.Native.SeedGate.native_gate_odd_reader_port e'
  have hgate : Tile.Construction.Native.KeyData.tdnGate f.turn false zp = some g := by
    rw [hturn]
    exact hg
  have hreader :
      (Tile.Construction.Progress.CaseNoHead.headTile side) zm = some g := by
    have hs : e' = side + 2 := by
      dsimp only [e']
      rw [hedge]
      rfl
    change (Tile.Construction.Frames.Frozen.tile (side + 2)
      (Tile.Construction.Prefix.Spelling.physicalSpell
        (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu))) zm =
            some g
    rw [← hs]
    exact hr
  have hpos : Position.translate zm.step
      (Tile.Construction.Progress.CaseNoHead.headSite code.tiles.length y side) =
      f.place (pos (-1) 18 (-7)) := by
    rw [hheadpos]
    exact vertical_frame_neighbor f

  intro a b ha hb
  simp only [Tile.Construction.Intake.DeliveryScript.headEntry, List.head?_cons] at hb
  have hb' := Option.some.inj hb
  subst b
  rw [hlastarm] at ha
  have ha' := Option.some.inj ha
  subst a
  exact Tile.Construction.Intake.DeliveryLinks.sLink_of_port zm hpos g hreader hgate

end Tile.Construction.Arm.HeadSeam



end

-- source: Tile.Construction.Passes.Tdm.TdnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

/-- The original return body starts at the reset-tail entry, with its
complete spelled tile; the remaining route stays opaque. -/
theorem routeBody_head (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile g) n).head?=
      some (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,2,
          0)+Tile.Construction.Passes.Tdn.RouteJ.sh32 ((n:ℤ)-1)),
        GlueLift.liftTile g (Tile.Construction.Passes.Tdn.RouteJ.headE
            Tile.Construction.Passes.Tdn.RouteJ.eT).t) := by
  unfold Tile.Construction.Passes.Tdn.RouteJ.routeBody
  rw [Tile.Construction.Passes.Tdn.RouteJ.map_cons_head _ _
      Tile.Construction.Passes.Tdn.RouteJ.eT_ne]
  simp only [List.head?_cons,Tile.Construction.Passes.Tdn.RouteJ.mvS,
      Tile.Construction.Passes.Tdn.RouteJ.headE_eT]

end

end Tile.Construction.Passes.Tdm.TdnParents



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

end Travel

/-- The first actual finite-range index, without unfolding its payload. -/
theorem finRange_head {n : Nat} (hn : 0 < n) :
    (List.finRange n).head?=some (⟨0,hn⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ]
    simp only [List.head?_cons,Option.some.injEq]
    exact Fin.ext (by simp)

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

/-- The complete TDN return starts with its actual reset-tail entry. -/
theorem tdnRoute_head (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (f : NativeFrame) :
    (placed f ((SourcePiece.tdnRoute w j p).moves f.turn)).head?=
      some (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((31,2,0)+Tile.Construction.Passes.Tdn.RouteJ.sh32 ((w.bits.length:ℤ)-1))),
        plainTile f.turn (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT j p)
          (Tile.Construction.Passes.Tdn.RouteJ.headE
              Tile.Construction.Passes.Tdn.RouteJ.eT).t)) := by
  simp only [SourcePiece.moves,placed,List.head?_map]
  rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p) w.bits.length]
  rfl

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Passes.Fan.TrunkArmSeam
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TrunkArmSeam

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion NativeFrame cbpData cbpStationOrigin OutExit)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Intake.DeliveryMoves (pieceMoves trunkMoves delivery)

open Tile.Construction.Passes.Fup.Links (Seam)

/-- The real FAN gate is the last element of the exact FAN and trunk lists. -/
theorem trunk_last_gate (root : Root) (bay : Fin 3) :
    (trunkMoves root bay).getLast? =
      some (root.fanFrame.place (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)),
        Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity bay) := by
  have hg :
      (pieceMoves (.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done root)
          bay)).getLast? =
        some (root.fanFrame.place
          (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)),
          Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity
              bay) := by
    rfl
  unfold trunkMoves Tile.Construction.Intake.DeliveryMoves.fanMoves
  simp only [List.getLast?_append, hg, Option.some_or]

theorem delivery_last_gate
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3) :
    (delivery sel bay).getLast? =
      some (sel.root.fanFrame.place
        (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)),
        Tile.Construction.Passes.Fan.OutGateString.installedGate sel.root.side sel.root.fanParity
            bay) := by
  unfold delivery
  rw [List.getLast?_append, trunk_last_gate]
  rfl

/-- A first nonempty block determines the head of an exact flatMap. -/
theorem flat_head {α β : Type} (L : List α) (F : α → List β)
    {x : α} {y : β}
    (hx : L.head? = some x) (hy : (F x).head? = some y) :
    (L.flatMap F).head? = some y := by
  cases L with
  | nil => simp at hx
  | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst a
      simp only [List.flatMap_cons]
      rw [List.head?_append,hy]
      rfl

theorem bay_bits_pos (root : Root) (bay : Fin 3)
    (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    0 < (root.bayWord bay fork).bits.length := by
  rw [Tile.Construction.Transport.BayWord.bayWord_bits]
  simp

/-- An empty original input path leaves its source state unchanged. -/
theorem nil_path_state {D : Tile.Construction.Select.Select.Data} {s t : Nat}
    {out : List Bool} (hp : Tile.Construction.Select.PrefixEffect.OutputPath D s [] out t) :
    t=s := by
  cases hp
  rfl

/-- Empty OUT prefix: the real source's current state is exactly H.out=1. -/
theorem first_out_row_s
    (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (hL : 0 < w.bits.length) :
    (Tile.Construction.Arm.Passes.outTrace ex (⟨0,hL⟩ : Fin w.bits.length)).row.s = 1 := by
  let c : Fin w.bits.length := ⟨0,hL⟩
  let tr := Tile.Construction.Arm.Passes.outTrace ex c
  have hp : Tile.Construction.Select.PrefixEffect.OutputPath (cbpData side odd) 1 []
      tr.writtenPrefix tr.state := by
    simpa [c, tr] using tr.path
  have hs : tr.state = 1 := nil_path_state hp
  exact tr.source_eq.trans hs

/-- The source full LU tile at row-source 1 equals the installed BF LU.
    Even and odd cases use original WF.tile_lu, never a new stock census. -/
theorem native_lu_eq (side : Fin 4) (odd : Bool)
    (r : Tile.Construction.Select.Select.Row) (hs : r.s = 1) :
    (cbpData side odd).tile (cbpData side odd).luKind r =
      Tile.Construction.Passes.Fan.OutGateString.nativeOutLU side odd := by
  cases odd with
  | false =>
      change (Tile.Construction.Family.Select.evenData side).tile
        (Tile.Construction.Family.Select.evenData side).luKind r =
        (Tile.Construction.Family.Select.evenData side).luTile 1
      rw [(Tile.Construction.Passes.Cbp.StationLinks.even_wf side).tile_lu r, hs]
  | true =>
      change (Tile.Construction.Family.Select.oddData side).elbow.tile
        (Tile.Construction.Family.Select.oddData side).luKind r =
        (Tile.Construction.Family.Select.oddData side).elbow.luTile 1
      rw [Tile.Construction.Passes.Cbp.Elbow.tile_elbow,
          (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).tile_lu r, hs]
      rfl

/-- Complete original BF spelling on the actual first LU; the nesting of
    the source (odd, label) tagging is not discarded. -/
theorem lu_render_eq (side : Fin 4) (odd : Bool) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile
        (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        (Tile.Construction.Passes.Fan.OutGateString.nativeOutLU side odd)) =
      Tile.Construction.Passes.Fan.OutGateString.installedOutLU side odd := by
  funext e
  simp [Tile.Construction.Passes.Fan.OutGateString.installedOutLU,
    Tile.Construction.Passes.Fan.OutGateString.taggedOutLU, GlueLift.liftTile_apply,
    Option.map_map, Function.comp_def]

/-- Full actual first station move from the actual chosen OutExit trace. -/
theorem first_out_station_head
    (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (hL : 0 < w.bits.length)
    (f : NativeFrame) :
    (Tile.Construction.Intake.DeliveryMoves.placed f
      ((Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.outStation w side odd
        (⟨0,hL⟩ : Fin w.bits.length)
        (Tile.Construction.Arm.Passes.outTrace ex ⟨0,hL⟩)).moves f.turn)).head? =
      some (f.place (pos (-1) 1 1),
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU side odd) := by
  let tr := Tile.Construction.Arm.Passes.outTrace ex (⟨0,hL⟩ : Fin w.bits.length)
  have hs := first_out_row_s w side odd ex hL
  have hslot := Tile.Construction.Return.KeyedReturnLinks.slots_head side odd tr.row.b tr.row.bp
  have ht := native_lu_eq side odd tr.row hs
  simp only [Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.moves,
    Tile.Construction.Intake.DeliveryMoves.placed, List.head?_map]
  rw [hslot]
  simp only [Option.map_some]
  rw [Tile.Construction.Return.KeyedReturnLinks.origin_zero, ht, lu_render_eq]
  simp [Position.translate,Tile.Construction.Select.Select.pos,pos]

/-- The actual OUT pass's flattened head (all stations, extra, BTERM). -/
theorem out_pass_head
    (w : WordVersion) (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hex : Nonempty (OutExit w side odd)) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces
        (⟨w,.out side odd⟩ : Tile.Construction.Passes.Out.OutgoingSource.RunContext)).flatMap
       (fun P => Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn))).head? =
      some (f.place (pos (-1) 1 1),
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU side odd) := by
  classical
  let ex : OutExit w side odd := Classical.choice hex
  let c : Fin w.bits.length := ⟨0,hL⟩
  let P := Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.outStation w side odd c
    (Tile.Construction.Arm.Passes.outTrace ex c)
  have hfirst : (Tile.Construction.Arm.Passes.outPieces w side odd).head? = some P := by
    unfold Tile.Construction.Arm.Passes.outPieces
    rw [dif_pos hex]
    have hfin := Tile.Construction.Arm.Parents.finRange_head hL
    simp only [List.head?_append, List.head?_map, hfin]
    rfl
  exact flat_head (Tile.Construction.Arm.Passes.outPieces w side odd)
    (fun P => Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn))
    hfirst (first_out_station_head w side odd ex hL f)

/-- The arm fuel is positive for any bay; no future event/liveness axiom. -/
theorem arm_fuel_pos (root : Root) (bay : Fin 3) :
    0 < Tile.Construction.Arm.Passes.armFuel root.content.n bay := by
  unfold Tile.Construction.Arm.Passes.armFuel
  apply Nat.mul_pos
  · have h := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay
    omega
  · unfold Tile.Construction.Arm.Passes.passBound
    omega

/-- The first original OUT move is the first of the complete *armMoves*
    regardless of later handoffs; uses exact positive arm fuel. -/
theorem armMoves_head
    (root : Root) (bay : Fin 3)
    (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hex : Nonempty (OutExit (root.bayWord bay fork)
          root.side (!root.fanParity))) :
    (Tile.Construction.Arm.Passes.armMoves root bay fork).head? =
      some (root.bayFrame bay |>.place (pos (-1) 1 1),
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side (!root.fanParity)) := by
  let w := root.bayWord bay fork
  have hw : 0 < w.bits.length := bay_bits_pos root bay fork
  have hpass := out_pass_head w root.side (!root.fanParity)
    (root.bayFrame bay) hex hw
  obtain ⟨k,hk⟩ : ∃ k : Nat,
      Tile.Construction.Arm.Passes.armFuel root.content.n bay = k+1 :=
    ⟨Tile.Construction.Arm.Passes.armFuel root.content.n bay - 1,
      by have := arm_fuel_pos root bay; omega⟩
  unfold Tile.Construction.Arm.Passes.armMoves Tile.Construction.Arm.Passes.arm
  rw [hk, Tile.Construction.Arm.Passes.armFrom, List.flatMap_append]
  apply Tile.Construction.Passes.Fup.Links.head?_append_of
  simpa only [List.flatMap_map, Function.comp_def,
    Tile.Construction.Arm.Passes.outCtx] using hpass

/-- The original source shift establishes the exact one-step cell
    adjacency. Quarter-turns around z fix the zm direction. -/
theorem gate_lu_neighbor (root : Root) (bay : Fin 3) :
    Position.translate zm.step
      ((root.bayFrame bay).place (pos (-1) 1 1)) =
      root.fanFrame.place (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)) := by
  let Z := Tile.Construction.Passes.Fan.Core.bayZ bay
  let v : Position 3 := pos 0 17 Z
  let a : Position 3 := v + pos (-1) 1 1
  have he : Position.translate zm.step a = pos (-1) 18 Z := by
    funext d
    fin_cases d <;>
      simp [a,v,Position.translate, pos, zm,
        Direction.step, AxisSign.coefficient, Pi.single_apply]
  have hz : Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn zm = zm := by
    generalize root.fanFrame.turn = t
    fin_cases t <;> decide
  have hs := Tile.Construction.Intake.DeliveryLinks.place_step root.fanFrame a zm
  rw [hz] at hs
  change Position.translate zm.step
    ((root.fanFrame.shift v).place (pos (-1) 1 1)) = _
  rw [Tile.Construction.Return.KeyedReturnLinks.shift_place]
  exact hs.symm.trans (congrArg root.fanFrame.place he)

/-- Positive one-face contact between the two exact six-face tiles,
    with the FAN → OUT original rotated/translated positions. -/
theorem native_gate_to_outLU (root : Root) (bay : Fin 3) :
    SLink
      (root.fanFrame.place
        (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay)),
        Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity bay)
      ((root.bayFrame bay).place (pos (-1) 1 1),
        Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side (!root.fanParity)) := by
  let odd := !root.fanParity
  let lab := Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      root.side)
    (Tile.Construction.Family.SelectSpelling.spell root.side (odd, (5,[1])))
  have hr : Tile.Construction.Passes.Fan.OutGateString.installedOutLU root.side odd zm =
      some lab := Tile.Construction.Passes.Fan.OutGateString.installedOutLU_zm_code root.side odd
  have hg : Tile.Construction.Passes.Fan.OutGateString.installedGate root.side root.fanParity bay
      zp =
      some lab := (Tile.Construction.Passes.Fan.OutGateString.gate_out_string_bond
        root.side root.fanParity bay).trans hr
  exact Tile.Construction.Intake.DeliveryLinks.sLink_of_port zm
    (gate_lu_neighbor root bay) lab hr
      (by simpa only [show zm.opposite=zp from by decide] using hg)

/-- Requested PUBLIC CONSUMER on the complete original
    SELECT continuation + dispatch trunk, and complete armMoves. -/
theorem delivery_arm_seam
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hex : Nonempty (OutExit
      (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity))) :
    Seam (delivery sel bay)
      (Tile.Construction.Arm.Passes.armMoves sel.root bay fork) := by
  intro a b ha hb
  rw [delivery_last_gate sel bay] at ha
  rw [armMoves_head sel.root bay fork hex] at hb
  cases ha
  cases hb
  exact native_gate_to_outLU sel.root bay

/-- The productive OUT exit follows from the original requested positive
    target bond, via checked outExit_of_bond: no separate future gate or
    history occurrence is supplied. -/
theorem delivery_arm_seam_of_bond
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha}
    (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
      (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
      (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (t : TileType 2 (GluePort code.Label))
    (ht : t ∈ (code.system hcode).tileSet)
    (hbond : 0 < bondStrength
      (code.system hcode).glue.interactionLaw t u e) :
    Seam (delivery sel bay)
      (Tile.Construction.Arm.Passes.armMoves sel.root bay fork) := by
  exact delivery_arm_seam sel bay fork
    (Tile.Construction.Intake.ProductiveOut.outExit_of_bond y e sel bay hface fork t ht hbond)

end

end Tile.Construction.Passes.Fan.TrunkArmSeam



end

-- source: Tile.Construction.Intake.WholePrefixParents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.WholePrefixParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

open Tile.Construction.Intake.SourceSelection (SourceSelection)

open Tile.Construction.Intake.DeliveryMoves (delivery)

open Tile.Construction.Intake.DeliveryPrefixStock (pre)

open Tile.Construction.Intake.DeliveryLinks (Move Serial Linked)

open Tile.Construction.Passes.Fup.Links (Seam)

noncomputable section

/-- A serial extension receives its first parent from the actual last
entry of the preceding nonempty linked list. -/
theorem linked_append_serial {ctx : Move → Prop} {l m : List Move}
    (hl : Linked ctx l) (hm : Serial m) (hne : l ≠ [])
    (hs : Seam l m) : Linked ctx (l ++ m) := by
  apply hl.append
  apply Tile.Construction.Intake.DeliveryLinks.linked_of_serial hm
  intro hpos
  cases he : l.getLast? with
  | none => exact False.elim (hne (List.getLast?_eq_none_iff.mp he))
  | some a =>
    refine ⟨a,Or.inr (List.mem_of_getLast? he),?_⟩
    apply hs a _ he
    cases m with
    | nil => simp at hpos
    | cons b rest => rfl

theorem flatMap_ne_nil_of_mem {α β : Type} {xs : List α}
    (F : α → List β) {a : α} (ha : a ∈ xs) (hF : F a ≠ []) :
    xs.flatMap F ≠ [] := by
  intro he
  cases hfa : F a with
  | nil => exact hF hfa
  | cons b rest =>
    have hb : b ∈ xs.flatMap F :=
      List.mem_flatMap.mpr ⟨a,ha,by rw [hfa]; exact List.mem_cons_self⟩
    rw [he] at hb
    cases hb

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha}

/-- The original FAN gate singleton survives at the end of delivery. -/
theorem delivery_ne_nil {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert x u) (bay : Fin 3) : delivery sel bay ≠ [] := by
  intro he
  have hg : (Tile.Construction.Intake.DeliveryMoves.pieceMoves
      (.fanGate sel.root (Tile.Construction.Transport.BayWord.fanFinalState_done sel.root)
          bay)).length=1 := by
    simp only [Tile.Construction.Intake.DeliveryMoves.pieceMoves,
        Tile.Construction.Intake.DeliveryMoves.placed,
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.moves, List.length_map,
          List.length_singleton]
  have hlen := congrArg List.length he
  simp only [delivery,Tile.Construction.Intake.DeliveryMoves.trunkMoves,
      Tile.Construction.Intake.DeliveryMoves.fanMoves,
    List.length_append,List.length_nil] at hlen
  rw [hg] at hlen
  omega

/-- Actual productivity gives a real last TDN route, whose first emitted
move witnesses nonemptiness of the exact retained arm. -/
theorem productive_arm_ne_nil {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert x u) (bay : Fin 3) (fork : EntryRef)
    (hex : Nonempty (Tile.Construction.Passes.Out.OutgoingSource.OutExit
      (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity))) :
    Tile.Construction.Arm.Passes.armMoves sel.root bay fork ≠ [] := by
  obtain ⟨s,hs,w,p,f,hlast,idx,i,hA⟩ :=
    Tile.Construction.Arm.Passes.arm_last sel.anchored sel.canonical bay fork hex
  change (Tile.Construction.Arm.Passes.arm sel.root bay fork).flatMap
    (fun x => Tile.Construction.Intake.DeliveryMoves.placed x.2 (x.1.moves x.2.turn)) ≠ []
  apply flatMap_ne_nil_of_mem _ (List.mem_of_getLast? hlast)
  exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
    (Tile.Construction.Arm.Parents.tdnRoute_head w ⟨11,by omega⟩ p f)

/-- Every move of the retained prefix has an earlier positive parent or
an actual parent in the original certificate state. -/
theorem pre_linked_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e) :
    Linked (fun a => G.1 a.1=some a.2) (pre sel bay fork) := by
  exact linked_append_serial
    (Tile.Construction.Intake.DeliveryPrefixParents.delivery_linked sel bay)
    (Tile.Construction.Arm.Serial.armMoves_serial sel.anchored sel.canonical bay fork)
    (delivery_ne_nil sel bay)
    (Tile.Construction.Passes.Fan.TrunkArmSeam.delivery_arm_seam_of_bond y e sel bay hface fork t ht
        hbond)

/-- The same exact prefix followed by the prospective HEAD has positive
parents in the original finite or omega state. No future birth is assumed. -/
theorem pre_head_linked_of_bond_proof (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e) :
    Linked (fun a => G.1 a.1=some a.2)
      (pre sel bay fork ++ [Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y
        (Tile.Construction.Model.ServiceInstallLayout.receivingSide
            (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay))]) := by
  have hex := Tile.Construction.Intake.ProductiveOut.outExit_of_bond y e sel bay hface fork t ht
      hbond
  have harm := productive_arm_ne_nil sel bay fork hex
  have hedge : Tile.Construction.Intake.ProspectiveReceiver.edge sel bay =
      Tile.Construction.Model.ServiceInstallLayout.incoming y
          (Tile.Construction.Model.ServiceInstallLayout.receivingSide
          (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)) := by
    exact (Tile.Construction.Model.ServiceInstallLayout.incoming_destination
      (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)).symm.trans
        (congrArg (fun z => Tile.Construction.Model.ServiceInstallLayout.incoming z
          (Tile.Construction.Model.ServiceInstallLayout.receivingSide
              (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay))) hface)
  have hseam := Tile.Construction.Arm.HeadSeam.productive_arm_head_seam sel bay fork hex y
    (Tile.Construction.Model.ServiceInstallLayout.receivingSide
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)) hedge
  apply linked_append_serial (pre_linked_of_bond y e sel bay hface fork t ht hbond)
    (Tile.Construction.Intake.DeliveryLinks.serial_singleton _) ?_ ?_
  · intro he
    exact delivery_ne_nil sel bay ((List.append_eq_nil_iff.mp he).1)
  · exact Tile.Construction.Passes.Fup.Links.seam_congr hseam
      (Tile.Construction.Intake.DeliveryPrefixParents.last_append_nonempty (delivery sel bay)
        (Tile.Construction.Arm.Passes.armMoves sel.root bay fork) harm) rfl

end

end Tile.Construction.Intake.WholePrefixParents



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.WholePrefixParents in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef) in
open Tile.Construction.Intake.SourceSelection (SourceSelection) in
open Tile.Construction.Intake.DeliveryMoves (delivery) in
open Tile.Construction.Intake.DeliveryPrefixStock (pre) in
open Tile.Construction.Intake.DeliveryLinks (Move Serial Linked) in
open Tile.Construction.Passes.Fup.Links (Seam) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} {cert : LineageCertificate code hcode hseed G alpha} (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e),
    Linked (fun a => G.1 a.1=some a.2)
      (pre sel bay fork ++ [Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y
        (Tile.Construction.Model.ServiceInstallLayout.receivingSide
            (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay))]) :=
  @Tile.Construction.Intake.WholePrefixParents.pre_head_linked_of_bond_proof
end
