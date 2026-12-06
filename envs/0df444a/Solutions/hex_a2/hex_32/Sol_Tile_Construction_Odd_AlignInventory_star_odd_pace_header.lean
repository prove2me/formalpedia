-- Prove2me | solution 1 for Tile.Construction.Odd.AlignInventory.star_odd_pace_header
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:38:43.14189+00:00
-- url     : https://prove2.me/submissions/e5fbe5df-9bc2-4dcc-919e-49a227cb9682

import Definitions.hex_36.hex_e1.Def_Tile_Construction_Odd_AlignHeaderAndEntry
import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Definitions.hex_b0.hex_76.Def_Tile_Construction_Native_SelectClassifierInverse
import Theorems.hex_ee.hex_90.Thm_Tile_Construction_Family_CodebookPremisesProved_q6eCodebookBF
import Theorems.hex_57.hex_40.Thm_Tile_Construction_Labels_BFNamespaceCensus_bf_census
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_36.hex_0f.Thm_Tile_Construction_Odd_AlignSourceInverse_odd_pace_rendered_inv
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



end

-- source: Tile.Checker.Q6LabelDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.Q6LabelDescriptor

/-- Prefix separation survives arbitrary text after the fixed head. -/
theorem separated_append {q h : List Char}
    (hq : ¬ q <+: h ∧ ¬ h <+: q) (tail : List Char) :
    ¬ q <+: h ++ tail ∧ ¬ h ++ tail <+: q := by
  constructor
  · intro hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append h tail) with h1 | h2
    · exact hq.1 h1
    · exact hq.2 h2
  · intro hp
    exact hq.2 ((List.prefix_append h tail).trans hp)

end Tile.Checker.Q6LabelDescriptor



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

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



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

/-- Source faces obey the grammar by endpoint provenance, without a stock scan. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | tailRest i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | lower ph i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | west i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace, Direction.opposite, AxisSign.opposite]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | head i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | tailFork | middleFork =>
    simp only [sourceFaces] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]

/-- All source-family faces satisfy the direct grammar. -/
theorem stringFamily_faceLabelsIn (side : Fin 4) :
    (stringFamily side).FaceLabelsIn (baseAllows side) := by
  intro i d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.parity, i.key, p, sourceFaces_portFace i.role d p hp, hs⟩

end Tile.Construction.Family.SelectKeyedRoute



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

-- source: Tile.Construction.Return.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Return.DescriptorFacts

open Tile.Construction.Return.Source

/-- A separating fixed prefix remains separating after arbitrary payload. -/
theorem sep_append {s : String} (h : Sep s) (body : String) : Sep (s ++ body) := by
  have hs := Tile.Checker.Q6LabelDescriptor.separated_append
    (q := ("c43-r1-BF" : String).toList) (h := s.toList) ⟨h.2, h.1⟩ body.toList
  exact ⟨by simpa only [String.toList_append] using hs.2,
    by simpa only [String.toList_append] using hs.1⟩

/-- Native RET spellings are disjoint from BF by their fixed constructor head. -/
theorem spell_sep (label : SourceLabel) : Sep label.spell := by
  cases label with
  | prbClimb => decide
  | seedLink => decide
  | centre => decide
  | retWire body =>
      exact sep_append (s := "c43-r1-RET:") (by decide) ("ret[" ++ (body ++ "]"))

/-- Removing the RET driver prefix keeps a separating `c43-r1-ret[` head,
even when the unknown wire body contains more replacement matches. -/
theorem stripped_wire_sep (body : String) :
    Sep (Tile.Construction.Return.SourceDecomposition.stripDriver
        (SourceLabel.retWire body).spell) := by
  have hne : (SourceLabel.retWire body).spell ≠ "c43-r1-PRB:win-climb[in]" := by
    intro he
    have hp : ("c43-r1-RET:" : String).toList <+:
        (SourceLabel.retWire body).spell.toList := by
      change ("c43-r1-RET:" : String).toList <+:
        ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).toList
      rw [String.toList_append]
      exact List.prefix_append _ _
    rw [he] at hp
    exact (by decide : ¬ ("c43-r1-RET:" : String).toList <+:
      ("c43-r1-PRB:win-climb[in]" : String).toList) hp
  obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
    "" "c43-r1-RET:" "ret[" (body ++ "]") "c43-r1-"
    (by decide) (by decide) (by decide)
  simp only [String.empty_append] at ht
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg hne]
  change Sep (("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).replace
    "c43-r1-RET:" "c43-r1-")
  rw [ht]
  simpa only [String.append_assoc] using
    sep_append (s := "c43-r1-" ++ "ret[") (by decide) tail

/-- The original repaired-spelling predicate holds for every descriptor. -/
theorem stripped_sep (label : SourceLabel) :
    Sep (Tile.Construction.Return.SourceDecomposition.stripDriver label.spell) := by
  cases label with
  | prbClimb => decide
  | seedLink =>
      obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
        "" "c43-r1-RET:" "seed-link" "" "c43-r1-"
        (by decide) (by decide) (by decide)
      simp only [String.empty_append] at ht
      change Sep (("c43-r1-RET:" ++ ("seed-link" ++ "")).replace "c43-r1-RET:" "c43-r1-")
      rw [ht]
      simpa only [String.append_assoc] using
        sep_append (s := "c43-r1-" ++ "seed-link") (by decide) tail
  | centre =>
      obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
        "" "c43-r1-RET:" "R5-centre-port[]" "" "c43-r1-"
        (by decide) (by decide) (by decide)
      simp only [String.empty_append] at ht
      change Sep (("c43-r1-RET:" ++ ("R5-centre-port[]" ++ "")).replace "c43-r1-RET:" "c43-r1-")
      rw [ht]
      simpa only [String.append_assoc] using
        sep_append (s := "c43-r1-" ++ "R5-centre-port[]") (by decide) tail
  | retWire body => exact stripped_wire_sep body

/-- The complete old RET dictionary premise, with no finite dictionary scan. -/
theorem retCodebookBF :
    ∀ k : Fin 290, Sep (Tile.Construction.Return.RoleData.labelName k) ∧
      Sep (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) := by
  intro k
  exact ⟨spell_sep (Tile.Construction.Return.RoleData.decode k),
      stripped_sep (Tile.Construction.Return.RoleData.decode k)⟩

end Tile.Construction.Return.DescriptorFacts



end

-- source: Tile.Construction.Select.StoreSpellingGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

/-- The heads carry no `{`, `B` or `F` byte. -/
theorem qHeads_noByte : ∀ qc ∈ qHeads, NoByte 123 (String.ofList qc) ∧
    NoByte 66 (String.ofList qc) ∧ NoByte 70 (String.ofList qc) := by
  decide +kernel

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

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

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

theorem noB_store : NoB (String.ofList storeChars) := by decide +kernel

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

-- source: Tile.Construction.Native.SelectClassifierInverse
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace

/-- Inverting physical family membership yields the actual source station
leaf or the actual symbolic keyed-return constructor, with no stock census. -/
theorem physical_source_inv (d : Fin 4) (τ : PhysicalTile 3 String)
    (ht : τ ∈ (Tile.Construction.Family.Select.physicalFamily d).stock) :
    (∃ (odd : Bool) (t : PTile), t ∈ (installedData d odd).stock ∧
      τ = renderSelect d odd t) ∨
    (∃ i : Tile.Construction.Family.SelectKeyedRoute.Index,
      τ = Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
        (Tile.Construction.Family.SelectKeyedRoute.sourceTile d i)) := by
  rw [Tile.Construction.Family.Select.stock_physicalFamily] at ht
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ht
  change σ ∈ ((Tile.Construction.Family.Select.stationStringFamily d).union
    (Tile.Construction.Family.SelectKeyedRoute.stringFamily d)).stock at hσ
  rw [Tile.Construction.Family.Family.stock_union] at hσ
  rcases Finset.mem_union.mp hσ with hs | hr
  · rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    rw [Tile.Construction.Family.Select.cbp_data,
        Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily] at hu
    rcases Finset.mem_union.mp hu with he | ho
    · obtain ⟨t, hsource, rfl⟩ := Finset.mem_image.mp he
      left
      refine ⟨false, t, hsource, ?_⟩
      congr 1
      funext q
      simp only [GlueLift.liftTile_apply, Option.map_map]
      rfl
    · obtain ⟨t, hsource, rfl⟩ := Finset.mem_image.mp ho
      left
      refine ⟨true, t, hsource, ?_⟩
      congr 1
      funext q
      simp only [GlueLift.liftTile_apply, Option.map_map]
      rfl
  · obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact Or.inr ⟨i, congrArg (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)) hi.symm⟩

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamBFFree
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_faces_take9 : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    (seamFork j p d).all (fun l => l.toList.take 9 != bfChars) = true := by
  decide +kernel

/-- **No face of an inserted seam key is in the CBP namespace.** -/
theorem seamFork_face_not_BF (j : Fin 4) (p : Bool) (d : Direction 3) (l : String)
    (h : seamFork j p d = some l) : ¬ bfChars <+: l.toList := by
  have hall := seamFork_faces_take9 j p d
  rw [h] at hall
  exact not_prefix_of_take9 l hall

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Labels.LabelOwnershipCBP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipCBP

open Tile.ATAM Tile.Geometry

theorem station_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stationStringFamily side).FaceLabelsIn
        (stationAllows side) := by
  intro i e s h
  change ((Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e).map
    (Tile.Construction.Family.SelectSpelling.spell side) = some s at h
  obtain ⟨l, hl, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, l, hl, hs⟩

theorem native_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stringFamily side).FaceLabelsIn (nativeAllows side) := by
  intro i e s h
  cases i with
  | inl i => exact Or.inl (station_sound side i e s h)
  | inr i =>
    exact Or.inr
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily_faceLabelsIn side i e s h)

theorem frame_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side) := by
  intro i e l h
  change ((Tile.Construction.Family.Select.stringFamily side).gen i
    ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side).val)).symm e)).map
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, native_sound side i _ s hs, hl⟩

theorem installed_sound (side : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).FaceLabelsIn
      (allows side) := by
  change (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side)
  exact frame_sound side

end Tile.Construction.Labels.LabelOwnershipCBP



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

/-- Under the codebook certificate, every side-zero spelling the station
parser returns is in a CBP-native class. -/
theorem cbp_native_class (hcb : CBPCodebookNamespaced) (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (x : String)
    (h : nativeSpell? odd l = some x) : CBPNative x := by
  cases htpl : (if odd then oddTemplates else evenTemplates)[l.1]? with
  | none =>
    simp only [nativeSpell?, htpl] at h
    split at h
    · exact hcb.2 odd _ x h
    · contradiction
  | some t =>
    obtain ⟨arity, keyMode, template⟩ := t
    have ht := hcb.1 odd l.1 (arity, keyMode, template) htpl
    simp only [nativeSpell?, htpl] at h
    generalize (if keyMode then keyNames else stationNames) = names at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst x
      exact Or.inl ht
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst x
      exact Or.inl (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
      simp only [Option.pure_def, Option.some.injEq] at hy
      subst x
      exact Or.inl (cbp_fill_pre _ arg' "{1}" (Or.inr rfl)
        (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht))
    · contradiction

end CBP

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

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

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

open Tile.Construction.Select.SkipRows (NoByte)

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft cbp_native_class replace_keep replace_hit NoStartIn)

theorem BStem.lit {ℓ : String} (h : BSep ℓ) : BStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem BStem.append {ℓ : String} (h : BStem ℓ) (x : String) : BStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem BStem.not_BFNs {ℓ : String} (h : BStem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  rcases List.prefix_or_prefix_of_prefix hb (prefix_append_str p rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

theorem DigitBF.inj {k k' : Fin 4} {ℓ : String} (h : DigitBF k ℓ) (h' : DigitBF k' ℓ) :
    k = k' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  have h1 : (bfStem ++ toString k.val).toList <+: ℓ.toList := by
    rw [hr]; exact prefix_append_str _ _
  have h2 : (bfStem ++ toString k'.val).toList <+: ℓ.toList := by
    rw [hr']; exact prefix_append_str _ _
  have hlen : (bfStem ++ toString k.val).toList.length ≤
      (bfStem ++ toString k'.val).toList.length := by
    fin_cases k <;> fin_cases k' <;> decide
  have := List.prefix_of_prefix_length_le h1 h2 hlen
  revert this
  fin_cases k <;> fin_cases k' <;> decide

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

theorem noStart_BFk_FUP0 (k : Fin 4) : NoStartIn (bfStem ++ toString k.val) "FUP0" := by
  fin_cases k <;> decide

theorem lit_two_replace_b (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : BSep L) :
    BStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem sideSpell_class (k : Fin 4) (x : String) (hx : CBPNative x) :
    DigitBF k (sideSpell k x) ∨ BStem (sideSpell k x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · left
    have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString k.val ++ t1) =
        (bfStem ++ toString k.val) ++ t1 := by
      simp only [bfStem, ← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep (bfStem ++ toString k.val) t1 "FUP0"
      ("FUP" ++ toString k.val) (by decide) (noStart_BFk_FUP0 k)
    rw [h2]
    exact ⟨t2, rfl⟩
  · right
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString k.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString k.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString k.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    right
    exact lit_two_replace_b _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem invalid_class (k : Fin 4) (n : Nat) :
    BStem (sideSpell k ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString k.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString k.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- **Station spellings of side `k`** are in the side-`k` namespace or separated from it
(given the codebook certificate `CBPCodebookNamespaced`). -/
theorem spell_class (hcb : CBPCodebookNamespaced) (k : Fin 4) (l : Bool × Label) :
    DigitBF k (spell k l) ∨ BStem (spell k l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact Or.inr (invalid_class k l.2.1)
  | some x => exact sideSpell_class k x (cbp_native_class hcb l.1 l.2 x h)

/-- **Keyed-route spellings of side `k`** are in the side-`k` namespace or separated. -/
theorem route_class (k : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    DigitBF k (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) ∨
      BStem (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) := by
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key
    case align =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case pace =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case fup =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "FUP"),
        show ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" by decide]
      exact BStem.append (BStem.lit (by decide)) _
    case bterm =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc,
          String.empty_append]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "north[north17[base,lo["),
        show ("c43-r1-" : String) ++ "north[north17[base,lo[" = "c43-r1-north[north17[base,lo["
          by decide]
      exact BStem.append (BStem.lit (by decide)) _
  all_goals
    left
    exact ⟨_, by simp only [Tile.Construction.Family.SelectKeyedRoute.spell, bfStem,
      Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]; rfl⟩

end CBPGrammar

/-- **Every face label of the installed CBP family of side `k`** is in the side-`k`
namespace or separated from `c43-r1-BF` (frames only append). -/
theorem cbp_face_class (hcb : CBPCodebookNamespaced) (k : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).FaceLabelsIn
      (fun _ ℓ => DigitBF k ℓ ∨ BStem ℓ) := by
  intro i e l h
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound k i e l h
  have hcls : DigitBF k s ∨ BStem s := by
    rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
    · exact spell_class hcb k g
    · exact route_class k parity key p
  unfold Tile.Construction.Frames.Frozen.label
  rcases hcls with h1 | h1
  · exact Or.inl (h1.append _)
  · exact Or.inr (h1.append _)

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Tower.StarTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Tower.StarTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

/-- **Lemma ST, inclusion form.** -/
theorem star_fibre_subset_seam (e : Direction 3) (g : String)
    (hN : ∀ u ∈ N, u e ≠ some g) :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) := by
  intro t ht
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre] at ht
  rcases Finset.mem_union.mp ht with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · obtain ⟨hmem, hface⟩ := (mem_newFibre e (some g) t).mp h
    exact absurd hface (hN t hmem)

/-- Rendering keeps every character of the untagged string. -/
theorem render_char (s : String) (t : Fin 4) (n : Nat) (c : Char)
    (h : s.toList[n]? = some c) : (Tile.Construction.Family.F0DelayTagged.render
        (s, t)).toList[n]? = some c := by
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact char_append _ _ n c (char_append _ _ n c h)

theorem resetStart_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [String.append_assoc]
  exact char_append _ _ 7 'r' (by decide)

theorem gateBase_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  unfold Tile.Construction.Family.F0DelayTagged.gateBase
  simp only [String.append_assoc]
  exact char_append _ _ 7 'n' (by decide)

theorem tailFork_char (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [String.append_assoc]
  exact char_append _ _ 7 'r' (by decide)

/-- The final boundary label of a repaired deposit path. -/
theorem final_boundary_char (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d, l)) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j).toList[7]? =
        some 'r' ∨
      (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j).toList[7]? =
          some 'n' := by
  obtain ⟨ph, b, f, z, hk⟩ := key_deposit a
  rw [hk] at hf
  cases z
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    left
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
          Tile.Construction.Family.FrameAction.tagAdd,
          Tile.Construction.Passes.Delay.Spelling.spell]
    exact render_char _ _ 7 'r' (tailFork_char _ _ _)
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    right
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    exact render_char _ _ 7 'n' (gateBase_char _ _)

/-- **Every face label of a fresh deposit tile** is a fresh label (`'!'` first) or a
boundary label spelled `c43-r1-r…` or `c43-r1-n…`. -/
theorem N_label_head (u : PhysicalTile 3 String) (hu : u ∈ N) (e : Direction 3) (g : String)
    (h : u e = some g) :
    g.toList[0]? = some '!' ∨ g.toList[7]? = some 'r' ∨ g.toList[7]? = some 'n' := by
  obtain ⟨a, j, i, rfl⟩ := (mem_N_iff u).mp hu
  rcases newTile_boundary_or_fresh a j i e g h with ⟨-, -, rfl⟩ | ⟨n, rfl⟩ | ⟨d, l, hf, -, rfl⟩
  · right; left
    rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
    exact render_char _ _ 7 'r' (resetStart_char _ _ _)
  · left
    exact freshRendered_first _ _
  · right
    exact final_boundary_char a j d l hf

/-- **No fresh deposit tile carries a `c43-r1-B…` label**, on any face. -/
theorem N_no_bf (g : String) (h0 : g.toList[0]? = some 'c') (h7 : g.toList[7]? = some 'B') :
    ∀ u ∈ N, ∀ e, u e ≠ some g := by
  intro u hu e he
  rcases N_label_head u hu e g he with h | h | h
  · rw [h0] at h; exact absurd (Option.some.inj h) (by decide)
  · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)
  · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)

/-- **CBP-namespace labels**: their U* fibre lies inside the U5 fibre, on every face. -/
theorem bf_star_fibre_subset_seam (e : Direction 3) (g : String)
    (h0 : g.toList[0]? = some 'c') (h7 : g.toList[7]? = some 'B') :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) :=
  star_fibre_subset_seam e g fun u hu => N_no_bf g h0 h7 u hu e

/-- Prefix characters of a `c43-r1-BF` label. -/
theorem bfns_chars (g : String) (h : Tile.Construction.Labels.BFNamespaceCensus.BFNs g) :
    g.toList[0]? = some 'c' ∧ g.toList[7]? = some 'B' := by
  obtain ⟨rest, hr⟩ := h
  rw [← hr]
  have hs : ("c43-r1-BF" : String).toList = ['c','4','3','-','r','1','-','B','F'] := by decide
  rw [hs]
  exact ⟨rfl, rfl⟩

/-- **Every `c43-r1-BF` label** (in particular the checked SELECT label `(4,[1])` whenever it
spells the FAN reader-start port `c43-r1-BF<d>:north[north17[base,ln[e,e:kH.out,0]]]`,
`Tile.Construction.Orientation.CertSelNativeProved.checked_tail`) has its U* fibre inside its U5
fibre on every face: no fresh deposit tile receives it. With
`Tile.Construction.Orientation.CertSelNativeProved.H4` (no non-CBP installed family carries a
checked label) and `E ⊆ U0` its U* receivers are CBP-family tiles. -/
theorem bfns_star_fibre_subset_seam (e : Direction 3) (g : String)
    (h : Tile.Construction.Labels.BFNamespaceCensus.BFNs g) :
    starInventory.fibre e (some g) ⊆
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some g) :=
  bf_star_fibre_subset_seam e g (bfns_chars g h).1 (bfns_chars g h).2

end Tile.Construction.Tower.StarTransfer



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

theorem retCodebookBF : Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF :=
  Tile.Construction.Return.DescriptorFacts.retCodebookBF

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Odd.AlignHeaderAndEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

/-- Lookup transports an invariant of source constructors. This generic
induction does not inspect an array, a stock, or any station-state values. -/
theorem allGood_lookup {lo n : Nat}
    (tree : LocatedTree (Template false) lo n) :
    AllGood tree → ∀ {j : Nat} {value : Nat × Bool × String},
    (tree.render Template.render).get? j = some value →
    ∃ (i : Nat) (descriptor : Template false i),
      DescriptorGood descriptor ∧ value = Template.render i descriptor := by
  induction tree with
  | leaf =>
      intro _ j value h
      simp [LocatedTree.render, IndexTree.T.get?] at h
  | node left descriptor right ihl ihr =>
      intro hall j value h
      obtain ⟨hleft, hdescriptor, hright⟩ := hall
      simp only [LocatedTree.render, IndexTree.T.get?, LocatedTree.render_size] at h
      split_ifs at h with hlt heq
      · exact ihl hleft h
      · exact ⟨_, descriptor, hdescriptor, (Option.some.inj h).symm⟩
      · exact ihr hright h

/-- The original even descriptor constructors expose the required `n` or
`o[e` prefix. The eight constants are the existing source tree's subtrees,
not new certificate shards or a newly generated table. Only the `northl`
branches leave nontrivial goals, each discharged by its literal prefix. -/
theorem even_descriptors_good : AllGood evenTemplatesDescTree := by
  simp only [evenTemplatesDescTree,
    evenTemplatesDescBlock0, evenTemplatesDescBlock1,
    evenTemplatesDescBlock2, evenTemplatesDescBlock3,
    evenTemplatesDescBlock4, evenTemplatesDescBlock5,
    evenTemplatesDescBlock6, evenTemplatesDescBlock7,
    AllGood, DescriptorGood, true_and, and_true]
  repeat' apply And.intro
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem body_of_head_n (body : String)
    (h : body.toList.head? = some 'n') : ∃ rest, body = "n" ++ rest := by
  cases hbody : body.toList with
  | nil => simp [hbody] at h
  | cons c cs =>
      have hc : c = 'n' := Option.some.inj (by simpa [hbody] using h)
      subst c
      refine ⟨String.ofList cs, ?_⟩
      apply String.toList_injective
      simpa [String.toList_append] using hbody

theorem body_of_take_oe (body : String)
    (h : body.toList.take 3 = ['o', '[', 'e']) :
    ∃ rest, body = "o[e" ++ rest := by
  refine ⟨String.ofList (body.toList.drop 3), ?_⟩
  apply String.toList_injective
  simp only [String.toList_append, String.toList_ofList]
  change body.toList = ['o', '[', 'e'] ++ body.toList.drop 3
  rw [← h, List.take_append_drop]

/-- The finite alternatives here are the original semantic head constructors,
not class ordinals, template entries, source states, or physical tiles. -/
theorem nonNorthl_safe (head : Head) (hne : head ≠ .northl) :
    NoB head.text ∧
      ¬ head.text.toList <+: oddLaunchHead.toList ∧
      ¬ oddLaunchHead.toList <+: head.text.toList := by
  cases head <;> first | exact False.elim (hne rfl) | decide

/-- Reassociate symbolic strings before comparing their fixed literal heads.
The arbitrary payload is never reduced by definitional equality. -/
theorem append_head_merge (front head lead rest : String) :
    front ++ head ++ (lead ++ rest) = front ++ (head ++ lead) ++ rest := by
  simp only [String.append_assoc]

/-- Reuse the original grammar's byte theorem at its northl head. -/
theorem northl_noB : NoB (Head.text .northl) := by
  exact qHeads_noByte (Head.text .northl).toList (by decide)

/-- Factor the original store renderer uniformly in parity and all four
fields. Generalizing the field tuple keeps the role's indexed match out of
the string calculation; only append associativity remains. -/
theorem store_text_head {odd : Bool} (role : StoreRole odd) :
    ∃ rest, role.text = "c43-r1-BF0" ++ ":north[north17[base,store[" ++ rest := by
  unfold StoreRole.text StoreRole.body
  generalize role.fields = fields
  rcases fields with ⟨parity, readBit, writeBit, tail⟩
  dsimp only
  let rest : String :=
    parity ++ "," ++ parity ++ ":k{0}," ++
      (if readBit then "1" else "0") ++ "," ++
      (if writeBit then "1" else "0") ++ "," ++
      parity ++ ":k{1}," ++ tail ++ "]]]"
  refine ⟨rest, ?_⟩
  have hprefix : "c43-r1-BF0:" ++ "north[north17[base,store[" =
      "c43-r1-BF0" ++ ":north[north17[base,store[" := by rfl
  simpa only [rest, String.append_assoc] using
    congrArg (fun Q : String => Q ++ rest) hprefix

/-- Every good original descriptor has a literal separating head before
any placeholder, even when its arbitrary remainder is unrestricted. -/
theorem descriptor_separating_head {i : Nat}
    (descriptor : Template false i) (hgood : DescriptorGood descriptor) :
    ∃ Q R, NoB Q ∧
      (¬ Q.toList <+: oddLaunchHead.toList ∧
        ¬ oddLaunchHead.toList <+: Q.toList) ∧
      (Template.render i descriptor).2.2 = "c43-r1-BF0" ++ Q ++ R := by
  cases descriptor with
  | nonStore ar km head body =>
      by_cases hhead : head = .northl
      · subst head
        rcases hgood with hn | he
        · obtain ⟨rest, rfl⟩ := body_of_head_n body hn
          refine ⟨":north[north17[base,ln", rest,
            NoB.append (y := "n") northl_noB (by decide), by decide, ?_⟩
          exact (append_head_merge "c43-r1-BF0" (Head.text .northl) "n" rest).trans
            (congrArg (fun Q : String => "c43-r1-BF0" ++ Q ++ rest)
              (show Head.text .northl ++ "n" = ":north[north17[base,ln" from rfl))
        · obtain ⟨rest, rfl⟩ := body_of_take_oe body he
          refine ⟨":north[north17[base,lo[e", rest,
            NoB.append (y := "o[e") northl_noB (by decide), by decide, ?_⟩
          exact (append_head_merge "c43-r1-BF0" (Head.text .northl) "o[e" rest).trans
            (congrArg (fun Q : String => "c43-r1-BF0" ++ Q ++ rest)
              (show Head.text .northl ++ "o[e" = ":north[north17[base,lo[e" from rfl))
      · obtain ⟨hNoB, hsep⟩ := nonNorthl_safe head hhead
        exact ⟨head.text, body, hNoB, hsep, rfl⟩
  | store role =>
      obtain ⟨rest, htext⟩ := store_text_head role
      exact ⟨":north[north17[base,store[", rest, noB_store, by decide, htext⟩

/-- The actual array lookup is the erasure of the original good tree.
No private-label lookup is admitted here. -/
theorem even_template_separating_head (c ar : Nat) (km : Bool) (template : String)
    (h : evenTemplates[c]? = some (ar, km, template)) :
    ∃ Q R, NoB Q ∧
      (¬ Q.toList <+: oddLaunchHead.toList ∧
        ¬ oddLaunchHead.toList <+: Q.toList) ∧
      template = "c43-r1-BF0" ++ Q ++ R := by
  change (evenTemplatesDescTree.render Template.render).toList.toArray[c]? = _ at h
  rw [LocatedTree.array_lookup_eq] at h
  obtain ⟨i, descriptor, hgood, hvalue⟩ :=
    allGood_lookup evenTemplatesDescTree even_descriptors_good h
  obtain ⟨Q, R, hQ, hsep, htext⟩ := descriptor_separating_head descriptor hgood
  rw [← hvalue] at htext
  exact ⟨Q, R, hQ, hsep, htext⟩

/-- Reuse the installed stock-validity contract; no new stock check. -/
theorem even_stock_valid (side : Fin 4) :
    stockCheck (Tile.Construction.Family.Select.evenData side) = true := by
  fin_cases side
  · exact stockCheck_BF
  · exact stockCheck_BF1e
  · exact stockCheck_BF2e
  · exact stockCheck_BF3e

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Odd.AlignSourceInverse

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The query face is unchanged by the actual fixed CBP frame. -/
theorem frame_zm (side : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side).val)).symm zm = zm := by
  fin_cases side <;> rfl

theorem char_append (s t : String) (i : Nat) (c : Char)
    (h : s.toList[i]? = some c) : (s ++ t).toList[i]? = some c := by
  have hi : i < s.toList.length := (List.getElem?_eq_some_iff.mp h).1
  rw [String.toList_append, List.getElem?_append_left hi]
  exact h

theorem nonlaunch_prefix (side : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (h : p ≠ .launch) :
    (∃ rest, spell side parity key p = ("c43-r1-BF" ++ toString side.val ++ ":e") ++ rest) ∨
    (∃ rest, spell side parity key p = ("c43-r1-BF" ++ toString side.val ++ ":r") ++ rest) := by
  cases p with
  | launch => exact (h rfl).elim
  | tailEdge i =>
    left
    refine ⟨(((((((toString "dge[tail,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[tail,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[tail,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[tail," = ":edge[tail," by decide,
      show (":e" : String) ++ "dge[tail," = ":edge[tail," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | lowerEdge phase i =>
    left
    refine ⟨(((((((((toString "dge[lower,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (phaseName phase))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[lower,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[lower,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[lower," = ":edge[lower," by decide,
      show (":e" : String) ++ "dge[lower," = ":edge[lower," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | westEdge i =>
    left
    refine ⟨(((((((toString "dge[west,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[west,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[west,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[west," = ":edge[west," by decide,
      show (":e" : String) ++ "dge[west," = ":edge[west," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | headEdge i =>
    left
    refine ⟨(((((((toString "dge[head,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[head,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[head,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[head," = ":edge[head," by decide,
      show (":e" : String) ++ "dge[head," = ":edge[head," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | tailFork =>
    right
    refine ⟨(((((toString "eset-tail-fork[") ++ (toString (parityName parity))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-tail-fork["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-tail-fork["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-tail-fork[" = ":reset-tail-fork[" by decide,
      show (":r" : String) ++ "eset-tail-fork[" = ":reset-tail-fork[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetLower phase =>
    right
    refine ⟨(((((((toString "eset-lower[") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (phaseName phase))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-lower["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-lower["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-lower[" = ":reset-lower[" by decide,
      show (":r" : String) ++ "eset-lower[" = ":reset-lower[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetWestIn =>
    right
    refine ⟨(((((toString "eset-west-in[") ++ (toString (parityName parity))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-west-in["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-west-in["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-west-in[" = ":reset-west-in[" by decide,
      show (":r" : String) ++ "eset-west-in[" = ":reset-west-in[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetArrive =>
    right
    refine ⟨(((((toString "eset-arrive[") ++ (toString (parityName parity))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-arrive["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-arrive["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-arrive[" = ":reset-arrive[" by decide,
      show (":r" : String) ++ "eset-arrive[" = ":reset-arrive[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetUpper =>
    right
    refine ⟨(((((toString "eset-upper[") ++ (toString (parityName parity))) ++ (toString "]#")) ++ (toString (keyName key))) : String), ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-upper["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-upper["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-upper[" = ":reset-upper[" by decide,
      show (":r" : String) ++ "eset-upper[" = ":reset-upper[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl

end Tile.Construction.Odd.AlignInventory

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory

set_option autoImplicit false

namespace Tile.Construction.Odd.InitialDispatchReification

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef cbpData cbpStationOrigin CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece Occurrence)

open Tile.Construction.Transport.TrunkTraces (phaseWord_pos phaseTrace scanColumn)

open Tile.Construction.Select.SeamReification (cbpHeader)

end Tile.Construction.Odd.InitialDispatchReification

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

/-- The original PACE launch retains the same odd separating head. The four
side cases unfold only its literal namespace, with the actual `H.pa` state. -/
theorem odd_pace_launch_exact (side : Fin 4) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace =
      "c43-r1-" ++ ("BF" ++ toString side.val) ++ oddLaunchHead ++
        ",o:kH.pa,3]]]" := by
  fin_cases side <;> rfl

/-- The accepted even descriptor separation applies before the PACE suffix.
Successful native spelling preserves the descriptor's separating head. -/
theorem valid_even_spell_ne_odd_pace (side : Fin 4) (l : Label)
    (ht : ∃ value, evenTemplates[l.1]? = some value)
    (hv : ∃ value, nativeSpell? false l = some value) :
    spell side (false, l) ≠
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace := by
  intro heq
  obtain ⟨⟨ar, km, template⟩, htemplate⟩ := ht
  obtain ⟨value, hvalue⟩ := hv
  obtain ⟨Q, R, hQ, hsep, htext⟩ :=
    even_template_separating_head l.1 ar km template htemplate
  subst template
  obtain ⟨R', hspell⟩ := spell_head_some false side l Q R ar km
    (by simpa only [Bool.false_eq_true, if_false] using htemplate) hQ value hvalue
  have hchars := congrArg String.toList
    (hspell.symm.trans (heq.trans (odd_pace_launch_exact side)))
  simp only [String.toList_append, List.append_assoc] at hchars
  have htail : Q.toList ++ R'.toList =
      oddLaunchHead.toList ++ (",o:kH.pa,3]]]" : String).toList :=
    List.append_cancel_left
      (List.append_cancel_left (List.append_cancel_left hchars))
  exact prefix_contra htail hsep.1 hsep.2

/-- Every original even station/extras face is excluded by the already
accepted stock-validity theorem, without another stock check. -/
theorem even_stock_face_ne_odd_pace (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock)
    (e : Direction 3) (l : Label) (hface : t e = some l) :
    spell side (false, l) ≠
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace := by
  obtain ⟨htemplate, hspell⟩ := stock_valid (Tile.Construction.Family.Select.evenData side)
    (even_stock_valid side) l ⟨t, ht, e, hface⟩
  exact valid_even_spell_ne_odd_pace side l htemplate hspell

/-- The requested native `-z` exclusion on its original spelled face. -/
theorem even_stock_zm_ne_odd_pace (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock) :
    (t Tile.Construction.Family.SelectKeyedRoute.zm).map (fun l => spell side (false, l)) ≠
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace) := by
  intro h
  obtain ⟨l, hface, hspell⟩ := Option.map_eq_some_iff.mp h
  exact even_stock_face_ne_odd_pace side t ht _ l hface hspell

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Odd.AlignSourceInverse

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem pace_digit (side : Fin 4) : Tile.Construction.Labels.SelExhaustion.DigitBF side
    (paceLabel side) := by
  refine ⟨":north[north17[base,lo[o,o:kH.pa,3]]]" ++
    Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side),
        ?_⟩
  fin_cases side <;> rfl

theorem pace_not_foreign (side : Fin 4) (e : Direction 3) :
    ¬ Tile.Construction.Labels.BFNamespaceCensus.ForeignBF e (paceLabel side) := by
  rintro ⟨d, frame, tail, htail, heq, -⟩
  have ha : (paceLabel side).toList[40]? = some 'p' := by
    fin_cases side <;> rfl
  have hother : (("c43-r1-BF" ++ toString d.val ++ tail) ++
      Tile.Construction.Frames.Frozen.suffix frame).toList[40]? = some 's' ∨
      (("c43-r1-BF" ++ toString d.val ++ tail) ++
      Tile.Construction.Frames.Frozen.suffix frame).toList[40]? = some 'o' := by
    simp only [Tile.Construction.Labels.BFNamespaceCensus.bfTails, List.mem_cons,
      List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl | rfl | rfl | rfl | rfl
    · left; apply char_append; fin_cases d <;> rfl
    · left; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
  simp only [String.append_assoc] at heq hother
  rw [← heq] at hother
  rcases hother with h | h <;> rw [ha] at h <;> cases h

/-- Any U* tile carrying the original odd PACE label belongs to its owning
CBP family. Existing structural namespace theorems are consumed unchanged. -/
theorem star_pace_owning (side : Fin 4) (t : TileType 3 (GluePort String))
    (stock : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : t zm = some (paceLabel side)) :
    t ∈ (Tile.Construction.Family.Select.physicalFamily side).stock := by
  have hbf : Tile.Construction.Labels.BFNamespaceCensus.BFNs (paceLabel side) :=
      (pace_digit side).BFNs
  have member := Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock, face⟩
  have old := Tile.Construction.Tower.StarTransfer.bfns_star_fibre_subset_seam zm (paceLabel side)
      hbf member
  have fibre := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq zm
      (some (paceLabel side))
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j p zm
        (paceLabel side) h hbf)
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF j p zm
        (paceLabel side) h hbf)
  rw [fibre] at old
  obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp old
  obtain ⟨f, hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hstock
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hf
  by_cases hcbp : ∃ k : Fin 4, f = .cbp k
  · obtain ⟨k, rfl⟩ := hcbp
    have hclass := Tile.Construction.Labels.SelExhaustion.cbp_face_class
      Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced k i zm (paceLabel side)
      (by simpa only [hi] using hface)
    rcases hclass with hd | hs
    · have hk : k = side := Tile.Construction.Labels.SelExhaustion.DigitBF.inj hd (pace_digit side)
      subst k
      simpa only [Tile.Construction.Labels.Inventory.r5Inventory,
          Tile.Construction.Labels.Inventory.PartialCatalog.finalInventory,
        Tile.Construction.Labels.Inventory.PartialCatalog.family,
            Tile.Construction.Labels.Inventory.partialCatalog, Option.get] using hf
    · exact (hs.not_BFNs (pace_digit side).BFNs).elim
  · have hn : ∀ k : Fin 4, f ≠ .cbp k := fun k hk => hcbp ⟨k, hk⟩
    have foreign := Tile.Construction.Labels.BFNamespaceCensus.bf_census
      Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
          Tile.Construction.Family.CodebookPremisesProved.retCodebookBF
      f hn i zm (paceLabel side) (by simpa only [hi] using hface) hbf
    exact (pace_not_foreign side zm foreign).elim

/-- A nonlaunch source port has an edge/reset stem, not the launch stem. -/
theorem spell_eq_pace_port (side : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (h : spell side parity key p = launchSpell side false .pace) : p = .launch := by
  by_contra hn
  have ha : (launchSpell side false .pace).toList[11]? = some 'n' := by
    fin_cases side <;> rfl
  rcases nonlaunch_prefix side parity key p hn with ⟨rest, hp⟩ | ⟨rest, hp⟩
  · have he : (spell side parity key p).toList[11]? = some 'e' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at he
    cases he
  · have hr : (spell side parity key p).toList[11]? = some 'r' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at hr
    cases hr

/-- The original keyed source's launch occurs only on +z, so no keyed tile
can receive this launch on -z. This uses PortFace, not a path or stock scan. -/
theorem keyed_pace_impossible (side : Fin 4) (i : Index) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (sourceTile side i) zm ≠
      some (paceLabel side) := by
  intro h
  rw [Tile.Construction.Frames.Frozen.tile_apply, frame_zm] at h
  change ((sourceTile side i) zm).map (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) =
    (some (launchSpell side false .pace)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)) at h
  have hsource := Option.map_injective
    (Tile.Construction.Frames.Frozen.label_injective
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hsource
  have hport := spell_eq_pace_port side i.parity i.key p he
  subst p
  have hdir := sourceFaces_portFace i.role zm .launch hp
  exact (show zm ≠ zp from by decide) hdir

/-- The original arbitrary U* receiver is exactly the complete odd PACE
LU. Source family, parity, whole kind and state are all derived internally. -/
theorem star_odd_pace_header_proof (side : Fin 4) (t : TileType 3 (GluePort String))
    (stock : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : t zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (launchSpell side false .pace))) :
    t = Tile.Construction.Select.SeamReification.cbpHeader side true 2 := by
  have own := star_pace_owning side t stock face
  rcases Tile.Construction.Native.SelectClassifier.physical_source_inv side t own with
    ⟨odd, source, hsource, rfl⟩ | ⟨i, rfl⟩
  · cases odd with
    | false =>
      exfalso
      change source ∈ (Tile.Construction.Family.Select.evenData side).stock at hsource
      unfold Tile.Construction.Native.SelectClassifier.renderSelect at face
      rw [Tile.Construction.Frames.Frozen.tile_apply, frame_zm, GlueLift.liftTile_apply] at face
      change ((source zm).map (fun l => Tile.Construction.Family.SelectSpelling.spell side
          (false, l))).map
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)) =
        (some (launchSpell side false .pace)).map
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)) at face
      have h := Option.map_injective
        (Tile.Construction.Frames.Frozen.label_injective
            (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) face
      exact Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_zm_ne_odd_pace side source
          hsource h
    | true =>
      exact Tile.Construction.Odd.AlignSourceInverse.odd_pace_rendered_inv side source hsource face
  · exact (keyed_pace_impossible side i face).elim

end Tile.Construction.Odd.AlignInventory



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Odd in
open Tile.Construction.Odd.AlignInventory in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker in
open Tile.Checker.CBPDescriptor in
open Tile.Construction.Select.Select in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.StoreSpelling in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.Select in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Family.SelectKeyedRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Family.SelectKeyedRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef cbpData cbpStationOrigin CbpColumn) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece Occurrence) in
open Tile.Construction.Transport.TrunkTraces (phaseWord_pos phaseTrace scanColumn) in
open Tile.Construction.Select.SeamReification (cbpHeader) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker in
open Tile.Construction.Select.Select in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.StoreSpelling in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.Select in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Family.SelectKeyedRoute in
theorem solution :
    ∀ (side : Fin 4) (t : TileType 3 (GluePort String))
    (stock : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : t Tile.Construction.Family.SelectKeyedRoute.zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (launchSpell side false .pace))),
    t = Tile.Construction.Select.SeamReification.cbpHeader side true 2 :=
  @Tile.Construction.Odd.AlignInventory.star_odd_pace_header_proof
end
