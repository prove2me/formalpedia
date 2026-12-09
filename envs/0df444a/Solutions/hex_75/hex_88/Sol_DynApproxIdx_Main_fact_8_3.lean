-- Prove2me | solution 1 for DynApproxIdx.Main.fact_8_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:05:03.860453+00:00
-- url     : https://prove2.me/submissions/6dca4e72-2729-4826-a132-e88c9c8185da
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e9.hex_0d.Thm_DynApproxIdx_Main_RangeTree_build_catalogs
import Theorems.hex_3c.hex_97.Thm_DynApproxIdx_Main_RangeTree_erase_catalog_path
import Theorems.hex_3e.hex_fc.Thm_DynApproxIdx_Main_RangeTree_report_catalog_slices
import Theorems.hex_c8.hex_f5.Thm_DynApproxIdx_Main_RangeTree_canonical_rank_cover

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree

private theorem weaken {x : ℕ∞} {a b : ℝ} (h : LeReal x a) (hab : a ≤ b) : LeReal x b := by
  obtain ⟨m, hm, ha⟩ := h
  exact ⟨m, hm, ha.trans hab⟩

private theorem log_one_le (pts : Points) : 1 ≤ L pts := by
  have h := Real.logb_le_logb_of_le (b := 2) (x := 2) (y := (pts.length : ℝ) + 2)
    (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) pts.length])
  rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h

private theorem height_bound (pts : Points) : (height pts.length : ℝ) ≤ L pts + 1 := by
  have hm := Nat.clog_mono_right 2 (show max 1 pts.length ≤ pts.length + 2 by omega)
  have hc : (height pts.length : ℝ) ≤ (Nat.clog 2 (pts.length + 2) : ℝ) := by exact_mod_cast hm
  rw [← Real.natCeil_logb_natCast] at hc
  push_cast at hc
  exact hc.trans (Nat.ceil_lt_add_one (a := L pts) (by linarith [log_one_le pts])).le

private theorem rankReport (pts : Points) (S : Set ℕ) (a b c d lo hi : ℕ) (out : List ℕ)
    (hhi : hi ≤ pts.length)
    (hx : ∀ i < pts.length, (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
      (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b))
    (hcounts : ∀ i, out.count i =
      catalogHits pts S (cover (height pts.length + 1) 0 lo hi) c d i) :
    (((cover (height pts.length + 1) 0 lo hi).length : ℝ) + 1 ≤ 7 * L pts) ∧
    out.Nodup ∧ (∀ i, i ∈ out ↔ i ∈ inRect pts S a b c d) ∧
    out.length = (inRect pts S a b c d).ncard := by
  classical
  have hb : hi < 2 ^ (height pts.length + 1) := by
    have := Nat.le_pow_clog (b := 2) (by decide) (max 1 pts.length)
    rw [pow_succ]
    change hi < 2 ^ Nat.clog 2 (max 1 pts.length) * 2
    have hp := Nat.two_pow_pos (Nat.clog 2 (max 1 pts.length))
    omega
  obtain ⟨hlen, hcov⟩ := canonical_rank_cover _ 0 lo hi hb
  have count_eq (i : ℕ) : out.count i = if i ∈ inRect pts S a b c d then 1 else 0 := by
    rw [hcounts, catalogHits]
    by_cases h : i < pts.length
    · have hrect : i ∈ inRect pts S a b c d ↔
          i ∈ S ∧ a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b ∧
            c ≤ (point pts i).2.1 ∧ (point pts i).2.1 ≤ d := by
        simp only [inRect, Set.mem_ofPred_eq, List.getElem?_eq_getElem h, Option.some.injEq,
          exists_eq_left', point, Option.getD_some]
      simp only [h, true_and, hcov, pow_zero, Nat.div_one, hx i h, hrect]
      by_cases hs : i ∈ S <;> by_cases hy : c ≤ (point pts i).2.1 ∧ (point pts i).2.1 ≤ d <;>
        by_cases xx : a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b <;>
        simp_all only [and_true, and_false, if_true, if_false]
    · have hn : i ∉ inRect pts S a b c d := by simp [inRect, List.getElem?_eq_none (by omega : pts.length ≤ i)]
      simp [h, hn]
  have hnd : out.Nodup := List.nodup_iff_count.mpr (fun i => by rw [count_eq]; split <;> decide)
  have hmem (i : ℕ) : i ∈ out ↔ i ∈ inRect pts S a b c d := by
    rw [← List.count_pos_iff, count_eq]
    by_cases hm : i ∈ inRect pts S a b c d <;> simp [hm]
  have hs : (↑out.toFinset : Set ℕ) = inRect pts S a b c d := by ext i; simpa using hmem i
  refine ⟨?_, hnd, hmem, ?_⟩
  · have hl : ((cover (height pts.length + 1) 0 lo hi).length : ℝ) ≤
          2 * ((height pts.length : ℝ) + 1) := by exact_mod_cast hlen
    linarith [height_bound pts, log_one_le pts]
  · rw [← hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

private theorem bounded_max (xs : List ℕ) : BoundedWords xs (xs.foldl max 0) := by
  intro x hx
  rw [List.foldl_max_eq_max (List.ne_nil_of_mem hx)]
  exact (List.le_max_of_mem hx).trans (le_max_right ..)

private theorem state_append (P : Program) {w : ℕ} (ω : ℕ → BitVec w)
    (s : Option (Config w)) (xs ys : List (List ℕ)) :
    stateFrom P ω s (xs ++ ys) = stateFrom P ω (stateFrom P ω s xs) ys := by
  induction xs generalizing s with
  | nil => cases s <;> simp [stateFrom]
  | cons x xs ih => cases s <;> simp [stateFrom, ih]

private noncomputable def OpSpec (C : ℝ) (pts : Points) (S : Set ℕ)
    (t : ℕ∞) (out : List ℕ) : RROp → Prop
  | .del _ => LeReal t (C * L pts ^ 2)
  | .report a b c d => LeReal t (C * (L pts ^ 2 + (inRect pts S a b c d).ncard)) ∧
    out.Nodup ∧ ∀ i, i ∈ out ↔ i ∈ inRect pts S a b c d
theorem solution :
    ∃ (P : DynBrooks.Program) (C : ℝ) (cw : ℕ),
      ∀ (pts : List (ℕ × ℕ × ℕ)) (ops : List RROp), RRValidFrom {i | i < pts.length} ops →
        ∀ w : ℕ, cw * rrWidth pts ops ≤ w → ∀ ω : ℕ → BitVec w,
          LeReal (opTime P ω (pointWords pts) (ops.map RROp.words) 0)
              (C * ((pts.length : ℝ) + 1) * Real.logb 2 ((pts.length : ℝ) + 2)) ∧
          ∀ j : ℕ, j < ops.length →
            (∀ i : ℕ, ops[j]? = some (.del i) →
              LeReal (opTime P ω (pointWords pts) (ops.map RROp.words) (j + 1))
                (C * Real.logb 2 ((pts.length : ℝ) + 2) ^ 2)) ∧
            (∀ a b c d : ℕ, ops[j]? = some (.report a b c d) →
              LeReal (opTime P ω (pointWords pts) (ops.map RROp.words) (j + 1))
                (C * (Real.logb 2 ((pts.length : ℝ) + 2) ^ 2 +
                  ((inRect pts (presentAt pts.length ops j) a b c d).ncard : ℝ))) ∧
              ∃ out : List ℕ, opOutput P ω (pointWords pts) (ops.map RROp.words) (j + 1) = some out ∧
                out.Nodup ∧ ∀ i : ℕ, i ∈ out ↔ i ∈ inRect pts (presentAt pts.length ops j) a b c d) := by
  classical
  obtain ⟨build, B, ub, hB, hbuild⟩ := build_catalogs
  obtain ⟨erase, D, ud, hD, herase⟩ := erase_catalog_path
  obtain ⟨query, Q, uq, hQ, hquery⟩ := report_catalog_slices
  let P := link build erase query
  let C := B + D + 7 * Q
  let cw := max ub (max ud uq)
  refine ⟨P, C, cw, ?_⟩
  intro pts ops valid w width ω
  let input := pointWords pts
  let words := ops.map RROp.words
  let σ := (input ++ ops.flatMap RROp.words).foldl max 0
  have fits (u : ℕ) (hu : u ≤ cw) : u * Nat.clog 2 (σ + 3) ≤ w :=
    (Nat.mul_le_mul_right _ hu).trans width
  have hinput : BoundedWords input σ := fun x hx =>
    bounded_max _ x (List.mem_append_left _ hx)
  have hop (o : RROp) (ho : o ∈ ops) : BoundedWords o.words σ := fun x hx =>
    bounded_max _ x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨o, ho, hx⟩))
  obtain ⟨tb, s₀, hc₀, hr₀⟩ := hbuild erase query pts σ w hinput
    (fits ub (le_max_left ..)) ω
  have localStep (o : RROp) (ho : o ∈ ops) (S : Set ℕ) (hS : S ⊆ {i | i < pts.length})
      (hv : o.Valid S) (st : Config w) (hr : Ready build.length st pts S) :
      ∃ next, complete P ω (feed st o.words) = some next ∧
        Ready build.length next pts (o.apply S) ∧
        OpSpec C pts S (time P ω (feed st o.words)) (next.output.drop st.output.length) o := by
    cases o with
    | del i =>
      obtain ⟨ht, next, hc, hr'⟩ := herase build query pts S i σ w hS hv hinput (hop _ ho)
        (fits ud ((le_max_left ..).trans (le_max_right ..))) ω st hr
      exact ⟨next, hc, hr', weaken ht (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _))⟩
    | report a b c d =>
      obtain ⟨lo, hi, next, hhi, hx, hc, hr', hcount, ht⟩ :=
        hquery build erase pts S a b c d σ w hS hinput (hop _ ho)
          (fits uq ((le_max_right ..).trans (le_max_right ..))) ω st hr
      obtain ⟨hnodes, hnd, hmem, hlen⟩ := rankReport pts S a b c d lo hi _ hhi hx hcount
      refine ⟨next, hc, hr', weaken ht ?_, hnd, hmem⟩
      rw [hlen]
      have hL : 0 ≤ L pts := by linarith [log_one_le pts]
      have hscale := mul_le_mul_of_nonneg_right hnodes hL
      have hk : (0 : ℝ) ≤ (inRect pts S a b c d).ncard := by positivity
      have hfactor : 7 * Q ≤ C := by dsimp [C]; linarith
      calc
        _ ≤ Q * (7 * (L pts)^2 + (inRect pts S a b c d).ncard) := by
          apply mul_le_mul_of_nonneg_left _ hQ
          linarith
        _ ≤ (7 * Q) * (L pts ^ 2 + (inRect pts S a b c d).ncard) := by nlinarith [mul_nonneg hQ hk]
        _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (add_nonneg (sq_nonneg _) hk)
  have prefixes (j : ℕ) (hj : j ≤ ops.length) :
      ∃ st, stateAt P ω input words j = some st ∧
        Ready build.length st pts (presentAt pts.length ops j) ∧
        presentAt pts.length ops j ⊆ {i | i < pts.length} ∧
        RRValidFrom (presentAt pts.length ops j) (ops.drop j) := by
    induction j with
    | zero =>
      refine ⟨s₀, ?_, ?_, ?_, ?_⟩
      · simp [stateAt, hc₀, P, input, stateFrom]
      · simpa [presentAt] using hr₀
      · simp [presentAt]
      · simpa [presentAt] using valid
    | succ j ih =>
      have hj' : j < ops.length := by omega
      obtain ⟨st, hs, hr, hS, hrem⟩ := ih (by omega)
      rw [List.drop_eq_getElem_cons hj'] at hrem
      obtain ⟨hv, hv'⟩ := hrem
      obtain ⟨next, hc, hr', _⟩ := localStep ops[j] (List.getElem_mem hj') _ hS hv st hr
      have live : presentAt pts.length ops (j+1) = ops[j].apply (presentAt pts.length ops j) := by
        unfold presentAt
        rw [List.take_succ_eq_append_getElem hj', List.foldl_append]
        rfl
      refine ⟨next, ?_, live ▸ hr', live ▸ ?_, live ▸ hv'⟩
      · have jw : j < words.length := by simpa [words] using hj'
        unfold stateAt at hs ⊢
        rw [List.take_succ_eq_append_getElem jw, state_append, hs]
        simp [words, stateFrom, hc]
      · cases he : ops[j] with
        | del i => exact fun _ hx => hS hx.1
        | report _ _ _ _ => exact hS
  constructor
  · exact weaken tb
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show B ≤ C by dsimp [C]; linarith) (by positivity))
        (by linarith [log_one_le pts] : 0 ≤ L pts))
  · intro j hj
    obtain ⟨st, hs, hr, hS, hrem⟩ := prefixes j (by omega)
    rw [List.drop_eq_getElem_cons hj] at hrem
    obtain ⟨next, hc, _, spec⟩ := localStep ops[j] (List.getElem_mem hj) _ hS hrem.1 st hr
    have start : opStart P ω input words (j+1) = some (feed st ops[j].words) := by
      simp [opStart, hs, words, List.getElem?_eq_getElem hj]
    have ht : opTime P ω input words (j+1) = time P ω (feed st ops[j].words) := by
      simp [opTime, start]
    have hout : opOutput P ω input words (j+1) = some (next.output.drop st.output.length) := by
      simp only [opOutput, start, hc, Option.map_some]
      rfl
    constructor
    · intro i he
      have eo : ops[j] = .del i := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans he)
      rw [eo] at spec ht
      exact ht ▸ spec
    · intro a b c d he
      have eo : ops[j] = .report a b c d := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans he)
      rw [eo] at spec ht
      exact ⟨ht ▸ spec.1, _, hout, spec.2⟩
