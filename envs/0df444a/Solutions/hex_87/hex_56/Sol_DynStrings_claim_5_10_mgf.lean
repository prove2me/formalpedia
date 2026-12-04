-- Prove2me | solution 1 for DynStrings.claim_5_10_mgf
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T19:13:07.61315+00:00
-- url     : https://prove2.me/submissions/280d1b2b-082f-4891-9b24-58f528fa5368

import Theorems.hex_ca.hex_7b.Thm_DynStrings_lemma_4_7_creation_rounds_intrinsic
import Theorems.hex_9d.hex_9f.Thm_DynStrings_corollary_4_8_unimodal_blocks
import Theorems.hex_29.hex_c9.Thm_DynStrings_lemma_5_3_witness_fragments
import Theorems.hex_5f.hex_d1.Thm_DynStrings_claim_5_9_level_sums

open DynStrings MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal

private def arityScale (p : ℕ) : ℝ := 2 ^ (p + 1)

private theorem arityScale_pos (p : ℕ) : 0 < arityScale p := by
  unfold arityScale
  positivity

private theorem arityScale_sum (p : ℕ) :
    (∑ j ∈ Finset.range p, arityScale j) ≤ arityScale p := by
  induction p with
  | zero => simpa using (arityScale_pos 0).le
  | succ p ih =>
    rw [Finset.sum_range_succ]
    unfold arityScale at *
    rw [pow_succ (2 : ℝ) (p + 1)]
    linarith

-- Expand the large classes one at a time, keeping a deterministic bound on the
-- weight accumulated so far. The estimate uses no independence within a round.
private theorem exp_arity_sum (N r : ℕ) {ν A γ : ℝ} (hν : 0 ≤ ν)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (Δ x : ℕ → ℝ) (hx : ∀ p, 0 ≤ x p)
    (hcap : ∀ p < N, x p ≤ A * (arityScale p * Δ p))
    (hΔ : ∀ p < N, Δ p ≤ γ) :
    Real.exp (ν * ∑ p ∈ Finset.range N, x p) ≤
      Real.exp (ν * ∑ p ∈ Finset.range (min N r), A * (arityScale p * Δ p)) *
        (1 + ∑ p ∈ Finset.range N, if r ≤ p then
          ν * x p * Real.exp (2 * A * ν * γ * arityScale p) else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases lt_or_ge N r with hsmall | hlarge
    · rw [min_eq_left (by omega : N + 1 ≤ r)]
      have hs : (∑ p ∈ Finset.range (N + 1), if r ≤ p then
          ν * x p * Real.exp (2 * A * ν * γ * arityScale p) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        rw [if_neg (by have := Finset.mem_range.mp hp; omega)]
      rw [hs, add_zero, mul_one]
      exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p hp => hcap p (Finset.mem_range.mp hp)) hν
    · have hcap' (p : ℕ) (hp : p < N) := hcap p (by omega)
      have hΔ' (p : ℕ) (hp : p < N) := hΔ p (by omega)
      have hprev := ih hcap' hΔ'
      rw [min_eq_right hlarge] at hprev
      rw [min_eq_right (by omega : r ≤ N + 1),
        Finset.sum_range_succ (f := fun p => if r ≤ p then
          ν * x p * Real.exp (2 * A * ν * γ * arityScale p) else 0), if_pos hlarge,
        ← add_assoc, mul_add]
      have hlast : x N ≤ A * (arityScale N * γ) :=
        (hcap N (by omega)).trans <|
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΔ N (by omega))
            (arityScale_pos N).le) hA
      have hsum : (∑ p ∈ Finset.range (N + 1), x p) ≤ 2 * A * γ * arityScale N := by
        calc
          _ ≤ ∑ p ∈ Finset.range (N + 1), A * (arityScale p * γ) :=
            Finset.sum_le_sum fun p hp =>
              (hcap p (Finset.mem_range.mp hp)).trans <|
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (hΔ p (Finset.mem_range.mp hp)) (arityScale_pos p).le) hA
          _ = (A * γ) * ∑ p ∈ Finset.range (N + 1), arityScale p := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
          _ ≤ _ := by
            rw [Finset.sum_range_succ]
            have h := mul_le_mul_of_nonneg_left (arityScale_sum N) (mul_nonneg hA hγ)
            linarith only [h]
      have hsplit :
          Real.exp (ν * ∑ p ∈ Finset.range (N + 1), x p) =
            Real.exp (ν * ∑ p ∈ Finset.range N, x p) +
              (Real.exp (ν * x N) - 1) * Real.exp (ν * ∑ p ∈ Finset.range N, x p) := by
        rw [Finset.sum_range_succ, mul_add, Real.exp_add]
        ring
      have hexp : Real.exp (ν * x N) - 1 ≤ ν * x N * Real.exp (ν * x N) := by
        have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(ν * x N)))
          (Real.exp_pos (ν * x N)).le
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at h
        linarith only [h]
      have hb : 0 ≤ ∑ p ∈ Finset.range r, A * (arityScale p * Δ p) := by
        apply Finset.sum_nonneg
        intro p hp
        have hp' : p < N + 1 := by have := Finset.mem_range.mp hp; omega
        have h := (hx p).trans (hcap p hp')
        exact h
      have hbase : 1 ≤ Real.exp (ν * ∑ p ∈ Finset.range r, A * (arityScale p * Δ p)) :=
        Real.one_le_exp (mul_nonneg hν hb)
      have hinc :
          (Real.exp (ν * x N) - 1) * Real.exp (ν * ∑ p ∈ Finset.range N, x p) ≤
            Real.exp (ν * ∑ p ∈ Finset.range r, A * (arityScale p * Δ p)) *
              (ν * x N * Real.exp (2 * A * ν * γ * arityScale N)) := by
        calc
          _ ≤ (ν * x N * Real.exp (ν * x N)) *
                Real.exp (ν * ∑ p ∈ Finset.range N, x p) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
          _ = ν * x N * Real.exp (ν * ∑ p ∈ Finset.range (N + 1), x p) := by
            rw [Finset.sum_range_succ, mul_add, Real.exp_add]
            ring
          _ ≤ ν * x N * Real.exp (2 * A * ν * γ * arityScale N) := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (mul_nonneg hν (hx N))
            calc
              _ ≤ ν * (2 * A * γ * arityScale N) := mul_le_mul_of_nonneg_left hsum hν
              _ = _ := by ring
          _ ≤ _ := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hν (hx N)) (Real.exp_pos _).le) hbase
      rw [hsplit]
      exact add_le_add hprev hinc

section Exposure

variable {α Ω : Type} [DecidableEq α]

private abbrev Order (α : Type) := StrSym α → StrSym α → Prop
private abbrev EvenRound := {j : ℕ // Even j ∧ 2 ≤ j}

private abbrev history (ord : ℕ → Ω → Order α) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ (j : EvenRound) (_ : j.1 ≤ k), MeasurableSpace.comap (ord j.1) inferInstance

private theorem history_mono (ord : ℕ → Ω → Order α) : Monotone (history ord) :=
  fun _ _ h => iSup_le fun j => iSup_le fun hj => le_iSup_of_le j (le_iSup_of_le (hj.trans h) le_rfl)

private theorem history_le {m : MeasurableSpace Ω} {μ : @Measure Ω m}
    {ord : ℕ → Ω → Order α} (ho : IsRandomOrders (Ω := Ω) μ ord) (k : ℕ) :
    history ord k ≤ m := by
  apply iSup_le
  intro j
  exact iSup_le fun _ => (ho.measurable j.1 j.2.1 j.2.2).comap_le

private theorem measurable_order_history (ord : ℕ → Ω → Order α) (j : EvenRound) {k : ℕ}
    (hj : j.1 ≤ k) : @Measurable Ω (Order α) (history ord k) _ (ord j.1) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le j (le_iSup_of_le hj le_rfl))

private def weakenSimple {β : Type} {m m' : MeasurableSpace Ω}
    (f : @SimpleFunc Ω m β) (h : m ≤ m') : @SimpleFunc Ω m' β :=
  ⟨@SimpleFunc.toFun Ω m β f, fun v => h _ (@SimpleFunc.measurableSet_fiber' Ω m β f v),
    @SimpleFunc.finite_range' Ω m β f⟩

@[simp] private theorem weakenSimple_apply {β : Type} {m m' : MeasurableSpace Ω}
    (f : @SimpleFunc Ω m β) (h : m ≤ m') (ω : Ω) : weakenSimple f h ω = f ω := rfl

private noncomputable def filterSimple {β : Type} [MeasurableSpace Ω] (P : β → Ω → Prop)
    (hP : ∀ b, MeasurableSet {ω | P b ω}) : List β → SimpleFunc Ω (List β)
  | [] => SimpleFunc.const Ω []
  | b :: l =>
    let tail := filterSimple P hP l
    SimpleFunc.piecewise {ω | P b ω} (hP b) (tail.map (List.cons b)) tail

private abbrev simpleValue {β : Type} {m : MeasurableSpace Ω} (f : @SimpleFunc Ω m β) :
    Ω → β := @SimpleFunc.toFun Ω m β f

private noncomputable abbrev simpleRange {β : Type} {m : MeasurableSpace Ω} (f : @SimpleFunc Ω m β) :
    Finset β := @SimpleFunc.range Ω β m f

private theorem mem_simpleRange {β : Type} {m : MeasurableSpace Ω}
    (f : @SimpleFunc Ω m β) (ω : Ω) :
    simpleValue f ω ∈ simpleRange f := @SimpleFunc.mem_range_self Ω β m f ω

open Classical in
private theorem filterSimple_apply {β : Type} [MeasurableSpace Ω] (P : β → Ω → Prop)
    (hP : ∀ b, MeasurableSet {ω | P b ω}) (l : List β) (ω : Ω) :
    filterSimple P hP l ω = l.filter (fun b => decide (P b ω)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [filterSimple, SimpleFunc.piecewise_apply, Set.mem_ofPred_eq, SimpleFunc.map_apply,
      List.filter_cons, ih, decide_eq_true_eq]

private theorem measurable_comparison [MeasurableSpace Ω] {r : Ω → Order α}
    (hr : Measurable r) (A B : StrSym α) : MeasurableSet {ω | r ω A B} := by
  have h : Measurable (fun ω => r ω A B) :=
    (measurable_pi_apply B).comp ((measurable_pi_apply A).comp hr)
  exact (h (MeasurableSet.singleton True)).congr (by ext ω; simp)

private theorem measurable_cut [MeasurableSpace Ω] {ord : ℕ → Ω → Order α} {j : ℕ}
    (hr : Measurable (ord j)) (w : List (StrSym α)) (c : ℕ) :
    MeasurableSet {ω | IsCut (fun j => ord j ω) j w c} := by
  simp only [IsCut]
  apply (MeasurableSet.const _).union
  apply (MeasurableSet.const _).union
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  apply (MeasurableSet.const _).union
  apply (MeasurableSet.const _).union
  refine (MeasurableSet.const _).inter ?_
  cases ha : w[c - 2]? <;> cases hb : w[c - 1]? <;> cases hc : w[c]? <;>
    simp [ha, hb, hc, and_assoc]
  all_goals first | exact MeasurableSet.const _ |
    exact (measurable_comparison hr _ _).inter (measurable_comparison hr _ _)

private noncomputable def blockSimple [MeasurableSpace Ω] (ord : ℕ → Ω → Order α)
    (j : ℕ) (hr : Measurable (ord j)) (w : List (StrSym α)) :
    SimpleFunc Ω (List (StrSym α)) :=
  (filterSimple (fun c ω => IsCut (fun j => ord j ω) j w c)
    (measurable_cut hr w) (List.range (w.length + 1))).map fun L =>
      (L.zip L.tail).flatMap fun p =>
        if 2 ≤ p.2 - p.1 then [.tuple (frag w p.1 p.2)] else frag w p.1 p.2

private theorem blockSimple_apply [MeasurableSpace Ω] (ord : ℕ → Ω → Order α)
    (j : ℕ) (hr : Measurable (ord j)) (w : List (StrSym α)) (ω : Ω) :
    blockSimple ord j hr w ω = blockRound (fun j => ord j ω) j w := by
  simp [blockSimple, filterSimple_apply, blockRound, blockIntervals, cuts]

private noncomputable def levelsSimple (ord : ℕ → Ω → Order α) (X : List α) :
    (k : ℕ) → @SimpleFunc Ω (history ord k) (List (StrSym α))
  | 0 => @SimpleFunc.const Ω _ (history ord 0) (X.map StrSym.term)
  | k + 1 =>
    letI := history ord (k + 1)
    let prev : SimpleFunc Ω (List (StrSym α)) :=
      weakenSimple (levelsSimple ord X k) (history_mono ord (Nat.le_succ k))
    if h : (k + 1) % 2 = 1 then prev.map (runRound (k + 1))
    else
      let j : EvenRound := ⟨k + 1, Nat.even_iff.mpr (by omega), by omega⟩
      prev.bind (blockSimple ord (k + 1) (measurable_order_history ord j le_rfl))

private theorem levelsSimple_apply (ord : ℕ → Ω → Order α) (X : List α) (k : ℕ) (ω : Ω) :
    levelsSimple ord X k ω = level (fun j => ord j ω) X k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [levelsSimple, level, DynStrings.round]
    split
    · simp [ih]
    · simp [blockSimple_apply, ih]

end Exposure

section Parse

variable {α : Type}

private theorem mem_unfolding [DecidableEq α] {w : List (StrSym α)} {A : StrSym α} :
    A ∈ StrSym.symsL w ↔ ∃ B ∈ w, A ∈ B.syms := by
  induction w with
  | nil => simp [StrSym.symsL]
  | cons B w ih => simp [StrSym.symsL, ih]

private theorem mem_own_unfolding [DecidableEq α] (A : StrSym α) : A ∈ A.syms := by
  cases A <;> simp [StrSym.syms]

private theorem crMax_le {w : List (StrSym α)} {k : ℕ}
    (h : ∀ A ∈ w, A.cr ≤ k) : StrSym.crMax w ≤ k := by
  induction w with
  | nil => simp [StrSym.crMax]
  | cons A w ih =>
    exact max_le (h A (by simp)) (ih fun B hB => h B (by simp [hB]))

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

-- The property is inherited by older symbols in a new symbol's unfolding.
private def CreatedBy (k : ℕ) (A : StrSym α) : Prop :=
    A.cr ≤ k ∧ (A.IsTuple → Even A.cr ∧ 0 < A.cr)

variable [DecidableEq α]

private theorem round_preserves_createdBy (lt : ℕ → StrSym α → StrSym α → Prop)
    (w : List (StrSym α)) (k : ℕ) (hw : ∀ A ∈ StrSym.symsL w, CreatedBy k A) :
    ∀ A ∈ StrSym.symsL (DynStrings.round lt (k + 1) w), CreatedBy (k + 1) A := by
  classical
  have hold (B : StrSym α) (hB : B ∈ w) (A : StrSym α) (hA : A ∈ B.syms) :
      CreatedBy (k + 1) A :=
    let h := hw A (mem_unfolding.mpr ⟨B, hB, hA⟩)
    ⟨h.1.trans (Nat.le_succ k), h.2⟩
  have hcr (A : StrSym α) (hA : A ∈ w) : A.cr < k + 1 :=
    Nat.lt_succ_of_le (hw A (mem_unfolding.mpr ⟨A, hA, mem_own_unfolding A⟩)).1
  intro A hA
  obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
  unfold DynStrings.round at hB
  split at hB
  next hk =>
    obtain ⟨g, hg, hBg⟩ := List.mem_flatMap.mp hB
    have hsub (C : StrSym α) (hC : C ∈ g) : C ∈ w := by
      rw [← List.flatten_splitBy (fun a b : StrSym α => decide (a = b)) w]
      exact List.mem_flatten.mpr ⟨g, hg, hC⟩
    cases g with
    | nil => simp at hBg
    | cons C g =>
      dsimp only at hBg
      split at hBg
      next hc =>
        have hC : C ∈ w := hsub C (by simp)
        simp only [List.mem_singleton] at hBg
        subst B
        rw [StrSym.syms, Finset.mem_insert] at hAB
        rcases hAB with rfl | hAold
        · refine ⟨?_, by simp [StrSym.IsTuple]⟩
          rw [StrSym.cr]
          exact Nat.sInf_le ⟨Nat.odd_iff.mpr hk, hcr C hC, hc.2⟩
        · exact hold C hC A hAold
      next _ => exact hold B (hsub B hBg) A hAB
  next hk =>
    obtain ⟨⟨a, b⟩, hab, hBb⟩ := List.mem_flatMap.mp hB
    dsimp only at hBb
    split at hBb
    next hlen =>
      simp only [List.mem_singleton] at hBb
      subst B
      rw [StrSym.syms, Finset.mem_insert] at hAB
      rcases hAB with rfl | hAold
      · have hev : Even (k + 1) := Nat.even_iff.mpr (by omega)
        have hmax : StrSym.crMax (frag w a b) < k + 1 :=
          Nat.lt_succ_of_le (crMax_le fun C hC =>
            Nat.le_of_lt_succ (hcr C (mem_of_mem_frag hC)))
        have hvalid : k + 1 ∈ {j : ℕ | Even j ∧ StrSym.crMax (frag w a b) < j ∧
            ∀ C ∈ frag w a b, Active j C} :=
          ⟨hev, hmax, fun _ hC => active_in_block hab hlen hC⟩
        have hmin := Nat.sInf_mem ⟨k + 1, hvalid⟩
        exact ⟨Nat.sInf_le hvalid, fun _ => ⟨hmin.1, Nat.zero_lt_of_lt hmin.2.1⟩⟩
      · obtain ⟨C, hC, hAC⟩ := mem_unfolding.mp hAold
        exact hold C (mem_of_mem_frag hC) A hAC
    next _ => exact hold B (mem_of_mem_frag hBb) A hAB

private theorem level_createdBy (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : ∀ A ∈ StrSym.symsL (level lt X k), CreatedBy k A := by
  induction k with
  | zero =>
    intro A hA
    obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
    rw [level] at hB
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB
    simp only [StrSym.syms, Finset.mem_singleton] at hAB
    subst A
    simp [CreatedBy, StrSym.cr, StrSym.IsTuple]
  | succ k ih => exact round_preserves_createdBy lt (level lt X k) k ih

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
private theorem flatten_blocks (r : ℕ → Order α) (k : ℕ) (w : List (StrSym α)) :
    ((blockIntervals r k w).map (fun p => frag w p.1 p.2)).flatten = w := by
  let L := cuts r k w
  obtain ⟨tail, hL, hend⟩ := cuts_endpoints r k w
  have hnonempty : L ≠ [] := by simp [L, hL]
  have hpos := List.length_pos_of_ne_nil hnonempty
  have hj : L.length - 1 < L.length := by omega
  have hj' : (L.zip L.tail).length = L.length - 1 := by
    simp [List.length_zip, min_eq_right (Nat.sub_le _ _)]
  have he := fragments_prefix w (cuts_increasing r k w) hj
  change (((L.zip L.tail).take (L.length - 1)).map _).flatten = frag w (L.headD 0) _ at he
  have hh : L.headD 0 = 0 := by simp [L, hL]
  have ht : L[L.length - 1] = w.length := by
    rw [← List.getLast_eq_getElem hnonempty]
    simpa [L, hL] using hend
  have htake : (L.zip L.tail).take (L.length - 1) = L.zip L.tail := by
    rw [← hj', List.take_length]
  rw [htake, hh, ht] at he
  simpa [frag, blockIntervals, L] using he

private theorem round_symbol_history (r : Order α) (k : ℕ) (w : List (StrSym α)) (A : StrSym α) :
    A ∈ StrSym.symsL (DynStrings.round (fun _ => r) k w) ↔
      A ∈ DynStrings.round (fun _ => r) k w ∨ A ∈ StrSym.symsL w := by
  classical
  unfold DynStrings.round
  split
  · unfold runRound
    let G := w.splitBy (fun A B : StrSym α => decide (A = B))
    have hG : G.flatten = w := List.flatten_splitBy _ _
    let f (g : List (StrSym α)) : List (StrSym α) :=
      match g with
      | [] => []
      | B :: _ => if 2 ≤ g.length ∧ Active k B then [.run B g.length] else g
    change A ∈ StrSym.symsL (G.flatMap f) ↔ A ∈ G.flatMap f ∨ A ∈ StrSym.symsL w
    have hsub (g : List (StrSym α)) (hg : g ∈ G) : g.Sublist w :=
      hG ▸ List.sublist_flatten_of_mem hg
    have heq (B C : StrSym α) {g : List (StrSym α)} (hg : B :: g ∈ G) (hC : C ∈ B :: g) :
        C = B := by
      have hc : (B :: g).IsChain Eq := (List.isChain_of_mem_splitBy hg).imp (by simp)
      rcases List.mem_cons.mp hC with h | h
      · exact h
      · exact ((List.pairwise_cons.mp hc.pairwise).1 C h).symm
    constructor
    · intro hA
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
      obtain ⟨g, hg, hBg⟩ := List.mem_flatMap.mp hB
      cases g with
      | nil => simp [f] at hBg
      | cons C g =>
        simp only [f] at hBg
        split at hBg
        next _ =>
          simp only [List.mem_singleton] at hBg
          subst B
          rw [StrSym.syms, Finset.mem_insert] at hAB
          rcases hAB with h | h
          · exact Or.inl (h ▸ hB)
          · exact Or.inr (mem_unfolding.mpr ⟨C, (hsub _ hg).subset (by simp), h⟩)
        next _ => exact Or.inr (mem_unfolding.mpr ⟨B, (hsub _ hg).subset hBg, hAB⟩)
    · rintro (h | h)
      · exact mem_unfolding.mpr ⟨A, h, mem_own_unfolding A⟩
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp h
      obtain ⟨g, hg, hBg⟩ := List.mem_flatten.mp (hG ▸ hB)
      cases g with
      | nil => simp at hBg
      | cons C g =>
        have he := heq C B hg hBg
        subst B
        by_cases ha : 2 ≤ g.length + 1 ∧ Active k C
        · exact mem_unfolding.mpr ⟨.run C (C :: g).length,
            List.mem_flatMap.mpr ⟨C :: g, hg, by dsimp [f]; rw [if_pos ha]; simp⟩,
            by simp [StrSym.syms, hAB]⟩
        · exact mem_unfolding.mpr ⟨C, List.mem_flatMap.mpr ⟨C :: g, hg, by dsimp [f]; rw [if_neg ha]; simp⟩, hAB⟩
  · unfold blockRound
    let L := blockIntervals (fun _ => r) k w
    let f (p : ℕ × ℕ) := if 2 ≤ p.2 - p.1 then [StrSym.tuple (frag w p.1 p.2)] else frag w p.1 p.2
    change A ∈ StrSym.symsL (L.flatMap f) ↔ A ∈ L.flatMap f ∨ A ∈ StrSym.symsL w
    constructor
    · intro hA
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
      obtain ⟨p, hp, hBp⟩ := List.mem_flatMap.mp hB
      simp only [f] at hBp
      split at hBp
      next _ =>
        simp only [List.mem_singleton] at hBp
        subst B
        rw [StrSym.syms, Finset.mem_insert] at hAB
        rcases hAB with h | h
        · exact Or.inl (h ▸ hB)
        obtain ⟨C, hC, hAC⟩ := mem_unfolding.mp h
        exact Or.inr (mem_unfolding.mpr ⟨C, mem_of_mem_frag hC, hAC⟩)
      next _ => exact Or.inr (mem_unfolding.mpr ⟨B, mem_of_mem_frag hBp, hAB⟩)
    · rintro (h | h)
      · exact mem_unfolding.mpr ⟨A, h, mem_own_unfolding A⟩
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp h
      rw [← flatten_blocks (fun _ => r) k w] at hB
      obtain ⟨g, hg, hBg⟩ := List.mem_flatten.mp hB
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      by_cases ha : 2 ≤ p.2 - p.1
      · exact mem_unfolding.mpr ⟨.tuple (frag w p.1 p.2),
          List.mem_flatMap.mpr ⟨p, hp, by simp [f, ha]⟩,
          Finset.mem_insert_of_mem (mem_unfolding.mpr ⟨B, hBg, hAB⟩)⟩
      · exact mem_unfolding.mpr ⟨B, List.mem_flatMap.mpr ⟨p, hp, by simpa [f, ha]⟩, hAB⟩

private theorem level_symbol_history (lt : ℕ → Order α) (X : List α) (k : ℕ) (A : StrSym α) :
    A ∈ StrSym.symsL (level lt X k) ↔ ∃ j ≤ k, A ∈ level lt X j := by
  induction k with
  | zero =>
    constructor
    · intro h
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp h
      obtain ⟨c, _, hc⟩ := List.mem_map.mp hB
      subst B
      simp only [StrSym.syms, Finset.mem_singleton] at hAB
      exact ⟨0, le_rfl, hAB ▸ hB⟩
    · rintro ⟨j, hj, hm⟩
      obtain rfl : j = 0 := by omega
      exact mem_unfolding.mpr ⟨A, hm, mem_own_unfolding A⟩
  | succ k ih =>
    have h := round_symbol_history (lt (k + 1)) (k + 1) (level lt X k) A
    change A ∈ StrSym.symsL (level lt X (k + 1)) ↔
      A ∈ level lt X (k + 1) ∨ A ∈ StrSym.symsL (level lt X k) at h
    rw [h, ih]
    constructor
    · rintro (hm | ⟨j, hj, hm⟩)
      · exact ⟨k + 1, le_rfl, hm⟩
      · exact ⟨j, by omega, hm⟩
    · rintro ⟨j, hj, hm⟩
      rcases lt_or_ge k j with hh | hh
      · obtain rfl : j = k + 1 := by omega
        exact Or.inl hm
      · exact Or.inr ⟨j, hh, hm⟩

private theorem tuple_grammar_iff (lt : ℕ → Order α) (hlt : IsOrderFamily lt)
    (X : List α) {A : StrSym α} (hA : A.IsTuple) :
    A ∈ grammar lt X ↔ A.cr ≤ kappa X.length ∧ A ∈ level lt X A.cr := by
  unfold grammar
  rw [level_symbol_history]
  constructor
  · rintro ⟨j, hj, hm⟩
    have hbefore := (level_createdBy lt X j A
      (mem_unfolding.mpr ⟨A, hm, mem_own_unfolding A⟩)).1
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    have hph : IsPhrase lt X j (bnd lt X j i) (bnd lt X j (i + 1)) A :=
      ⟨i, List.getElem?_eq_some_iff.mpr ⟨hi, he⟩, rfl, rfl⟩
    have ha : A.IsNonterminal := by cases A <;> simp_all [StrSym.IsTuple, StrSym.IsNonterminal]
    obtain ⟨i', hi', _, _⟩ := (lemma_4_7_creation_rounds_intrinsic X lt hlt _ _ _ A ha hph).1
    exact ⟨hbefore.trans hj, List.mem_of_getElem? hi'⟩
  · rintro ⟨hc, hm⟩
    exact ⟨A.cr, hc, hm⟩

end Parse

section Classes

variable {α Ω : Type} [DecidableEq α]

open Classical in
private noncomputable def tupleSet (k : ℕ) (w : List (StrSym α))
    (ys : Finset (StrSym α)) : Finset (StrSym α) :=
  w.toFinset.filter fun A => A.IsTuple ∧ A.cr = k + 1 ∧ A ∉ ys

private theorem tupleSet_eq (lt : ℕ → Order α) (hlt : IsOrderFamily lt)
    (X : List α) (𝒞 : Multiset (List α)) (k : ℕ) (hk : k + 1 ≤ kappa X.length) :
    tupleSet k (level lt X (k + 1))
      ((𝒞.toFinset.filter fun Y => k + 1 ≤ kappa Y.length).biUnion
        (fun Y => (level lt Y (k + 1)).toFinset)) = Uset lt X 𝒞 k := by
  classical
  ext A
  simp only [tupleSet, Uset, excl, Finset.mem_filter, List.mem_toFinset, Finset.mem_biUnion,
    Multiset.mem_toFinset, not_exists, not_and]
  constructor
  · rintro ⟨hX, hA, hcr, hy⟩
    refine ⟨⟨(tuple_grammar_iff lt hlt X hA).mpr ⟨hcr ▸ hk, hcr.symm ▸ hX⟩, ?_⟩, hA, hcr⟩
    intro Y hY hYg
    obtain ⟨hl, hm⟩ := (tuple_grammar_iff lt hlt Y hA).mp hYg
    exact hy Y ⟨hY, hcr ▸ hl⟩ (hcr ▸ hm)
  · rintro ⟨⟨hX, hy⟩, hA, hcr⟩
    refine ⟨hcr ▸ (tuple_grammar_iff lt hlt X hA).mp hX |>.2, hA, hcr, ?_⟩
    rintro Y ⟨hY, hYk⟩ hYmem
    exact hy Y hY ((tuple_grammar_iff lt hlt Y hA).mpr ⟨hcr ▸ hYk, hcr.symm ▸ hYmem⟩)

private noncomputable def simpleUnion {β : Type} [DecidableEq β] [MeasurableSpace Ω]
    {ι : Type} (f : ι → SimpleFunc Ω (Finset β)) (s : Finset ι) :
    SimpleFunc Ω (Finset β) :=
  s.toList.foldr (fun i z => ((f i).pair z).map (fun p => p.1 ∪ p.2))
    (SimpleFunc.const Ω ∅)

private theorem simpleUnion_apply {β : Type} [DecidableEq β] [MeasurableSpace Ω]
    {ι : Type} (f : ι → SimpleFunc Ω (Finset β)) (s : Finset ι) (ω : Ω) :
    simpleUnion f s ω = s.biUnion (fun i => f i ω) := by
  classical
  ext B
  have h (L : List ι) : B ∈
      (L.foldr (fun i z => ((f i).pair z).map (fun p => p.1 ∪ p.2)) (SimpleFunc.const Ω ∅)) ω ↔
      ∃ i ∈ L, B ∈ f i ω := by
    induction L with
    | nil => simp
    | cons i L ih => simp only [List.foldr_cons, SimpleFunc.map_apply, SimpleFunc.pair_apply,
        Finset.mem_union, ih, List.mem_cons]; aesop
  simp [simpleUnion, h]

private noncomputable def tupleSimple (ord : ℕ → Ω → Order α) (X : List α)
    (𝒞 : Multiset (List α)) (k : ℕ) :
    @SimpleFunc Ω (history ord (k + 1)) (Finset (StrSym α)) :=
  letI := history ord (k + 1)
  let ys := simpleUnion (fun Y => (levelsSimple ord Y (k + 1)).map List.toFinset)
    (𝒞.toFinset.filter fun Y => k + 1 ≤ kappa Y.length)
  ((levelsSimple ord X (k + 1)).pair ys).map fun p => tupleSet k p.1 p.2

private theorem tupleSimple_apply (ord : ℕ → Ω → Order α) (X : List α)
    (𝒞 : Multiset (List α)) (k : ℕ) (hk : k + 1 ≤ kappa X.length) (ω : Ω)
    (ho : IsOrderFamily (fun j => ord j ω)) :
    tupleSimple ord X 𝒞 k ω = Uset (fun j => ord j ω) X 𝒞 k := by
  simp only [tupleSimple, SimpleFunc.map_apply, SimpleFunc.pair_apply, simpleUnion_apply,
    levelsSimple_apply]
  exact tupleSet_eq _ ho X 𝒞 k hk

private theorem Uset_fresh {lt : ℕ → Order α} {X : List α} {𝒞 : Multiset (List α)}
    {k : ℕ} (hk : Odd k) (hlt : IsOrderFamily lt) {A : StrSym α} (hA : A ∈ Uset lt X 𝒞 k) :
    ∃ a b, (a, b) ∈ blockIntervals lt (k + 1) (level lt X k) ∧ 2 ≤ b - a ∧
      A = .tuple (frag (level lt X k) a b) := by
  classical
  have ha := Finset.mem_filter.mp hA
  have hg := (Finset.mem_filter.mp ha.1).1
  have hm := (tuple_grammar_iff lt hlt X ha.2.1).mp hg |>.2
  have hnot : A ∉ level lt X k := by
    intro hh
    have h := (level_createdBy lt X k A
      (mem_unfolding.mpr ⟨A, hh, mem_own_unfolding A⟩)).1
    omega
  have hm' : A ∈ blockRound lt (k + 1) (level lt X k) := by
    rw [ha.2.2, level, DynStrings.round, if_neg (by have := Nat.odd_iff.mp hk; omega)] at hm
    exact hm
  obtain ⟨⟨a, b⟩, hab, hv⟩ := List.mem_flatMap.mp hm'
  dsimp only at hv
  split at hv
  next hh => exact ⟨a, b, hab, hh, by simpa using hv⟩
  next _ => exact (hnot (mem_of_mem_frag hv)).elim

private theorem Uset_witness {lt : ℕ → Order α} {X : List α} {𝒞 : Multiset (List α)}
    {k m : ℕ} (hk : Odd k) (hlt : IsOrderFamily lt) {A : StrSym α} (hA : A ∈ Uset lt X 𝒞 k)
    (hm : A.deg ≤ m) :
    ∃ a b, IsTupleWitness lt X 𝒞 k m a b ∧ A = .tuple (frag (level lt X k) a b) := by
  classical
  let w := level lt X k
  let P (a : ℕ) := ∃ b, (a, b) ∈ blockIntervals lt (k + 1) w ∧ 2 ≤ b - a ∧
    A = .tuple (frag w a b)
  have hP : ∃ a, P a := Uset_fresh hk hlt hA
  let a := Nat.find hP
  have ha : P a := Nat.find_spec hP
  have hmin (i : ℕ) (hi : P i) : a ≤ i := Nat.find_min' hP hi
  obtain ⟨b, hb, hab, he⟩ := ha
  have hb' := (block_valid hb).2
  have hlen : (frag w a b).length = b - a := frag_length w hb'
  have hdeg : A.deg = b - a := by rw [he, StrSym.deg, hlen]
  have hE := Finset.mem_filter.mp (Finset.mem_filter.mp hA).1
  refine ⟨a, b, ⟨hk, hb, hab, hdeg ▸ hm, ?_, ?_⟩, he⟩
  · exact he ▸ ⟨hE.1, hE.2⟩
  · intro p hp hpa hf
    have hpb := (block_valid hp).2
    have hlen' : (frag w p.1 p.2).length = p.2 - p.1 := frag_length w hpb
    rw [hf, hlen] at hlen'
    exact (not_le_of_gt hpa) (hmin p.1 ⟨p.2, hp, by omega, he.trans (congrArg StrSym.tuple hf).symm⟩)

private def arityNat (p : ℕ) : ℕ := 2 ^ (p + 1)
private def pieceLen (p : ℕ) : ℕ := 2 ^ (p - 3)

private theorem cast_arityNat (p : ℕ) : (arityNat p : ℝ) = arityScale p := by
  simp [arityNat, arityScale]

private theorem pieceLen_pos (p : ℕ) : 0 < pieceLen p := by unfold pieceLen; positivity

private theorem arityNat_le (p : ℕ) : arityNat p ≤ 16 * pieceLen p := by
  unfold arityNat pieceLen
  rw [← show 2 ^ 4 = 16 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private noncomputable def countClass (U : Finset (StrSym α)) (p : ℕ) : Finset (StrSym α) :=
  U.filter fun A => Nat.clog 2 A.deg = p + 1

private theorem mem_countClass {U : Finset (StrSym α)} {p : ℕ} {A : StrSym α}
    (h : A ∈ countClass U p) : A ∈ U ∧ 2 ^ p < A.deg ∧ A.deg ≤ arityNat p := by
  have hh := (Finset.mem_filter.mp h).2
  refine ⟨(Finset.mem_filter.mp h).1, ?_, ?_⟩
  · by_contra! he
    have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr he
    omega
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hh.le

private theorem weighted_class_bound (U : Finset (StrSym α)) {N : ℕ}
    (hdeg : ∀ A ∈ U, 2 ≤ A.deg ∧ Nat.clog 2 A.deg ≤ N) :
    (∑ A ∈ U, (A.deg : ℝ)) ≤ ∑ p ∈ Finset.range N, arityScale p * (countClass U p).card := by
  classical
  let idx (A : StrSym α) := Nat.clog 2 A.deg - 1
  have hpos (A : StrSym α) (hA : A ∈ U) : 0 < Nat.clog 2 A.deg := by
    by_contra! h
    have ht := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
    simp at ht
    have hh := (hdeg A hA).1
    omega
  have hmap (A : StrSym α) (hA : A ∈ U) : idx A ∈ Finset.range N := by
    have h := (hdeg A hA).2
    have hp := hpos A hA
    simp only [idx, Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) hmap (fun A => (A.deg : ℝ))]
  apply Finset.sum_le_sum
  intro p _
  have he : (U.filter fun A => idx A = p) = countClass U p := by
    ext A
    simp only [countClass, Finset.mem_filter]
    exact and_congr_right (fun hA => by have := hpos A hA; simp [idx]; omega)
  rw [he, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro A hA
  rw [← cast_arityNat]
  exact_mod_cast (mem_countClass hA).2.2

end Classes

section Pieces

variable {α : Type} [DecidableEq α]

private theorem wf_list (w : List (StrSym α)) : StrSym.WFList w ↔ ∀ A ∈ w, StrSym.WF A := by
  induction w with
  | nil => simp [StrSym.WFList]
  | cons A w ih => simp [StrSym.WFList, ih]

private theorem level_wf (lt : ℕ → Order α) (X : List α) (k : ℕ) :
    ∀ A ∈ level lt X k, StrSym.WF A := by
  induction k with
  | zero => simp [level, StrSym.WF]
  | succ k ih =>
    intro A hA
    rw [level, DynStrings.round] at hA
    split at hA
    · obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp hA
      have hs : g.Sublist (level lt X k) := by
        have h := List.sublist_flatten_of_mem hg
        rwa [List.flatten_splitBy] at h
      cases g with
      | nil => simp at hm
      | cons B g =>
        dsimp only at hm
        split at hm
        next hh =>
          simp only [List.mem_singleton] at hm
          subst A
          exact ⟨hh.1, ih B (hs.subset (by simp))⟩
        next _ => exact ih A (hs.subset hm)
    · obtain ⟨⟨a, b⟩, hab, hA⟩ := List.mem_flatMap.mp hA
      dsimp only at hA
      split at hA
      next h =>
        simp only [List.mem_singleton] at hA
        subst A
        exact ⟨(frag_length _ (block_valid hab).2).symm ▸ h,
          (wf_list _).mpr fun B hB => ih B (mem_of_mem_frag hB)⟩
      next _ => exact ih A (mem_of_mem_frag hA)

private def pieceStarts (u : ℕ) (F : Finset (ℕ × ℕ)) : Finset ℕ :=
  F.biUnion fun p => (Finset.range ((p.2 - p.1) / u)).image fun q => p.1 + q * u

private theorem grid_inside {u a b x y : ℕ} (hu : 0 < u) (hax : a ≤ x)
    (hxy : x + 2 * u ≤ y) (hyb : y ≤ b) :
    ∃ q < (b - a) / u, x ≤ a + q * u ∧ a + q * u + u ≤ y := by
  let q := (x - a) / u + 1
  have h := Nat.div_add_mod (x - a) u
  have hr := Nat.mod_lt (x - a) hu
  have hq : q * u = u * ((x - a) / u) + u := by dsimp [q]; rw [Nat.add_mul, Nat.mul_comm _ u]; simp
  have hlast : a + q * u + u ≤ y := by omega
  have hfloor := (Nat.le_div_iff_mul_le hu).mpr (show (q + 1) * u ≤ b - a by
    rw [Nat.add_mul, Nat.one_mul]
    omega)
  exact ⟨q, by omega, by omega, hlast⟩

private theorem pieceStarts_card {C : ℝ} (p : ℕ) {F : Finset (ℕ × ℕ)}
    (hF : ∀ ij ∈ F, ((ij.2 - ij.1 : ℕ) : ℝ) ≤ C * arityNat p) :
    ((pieceStarts (pieceLen p) F).card : ℝ) ≤ (F.card : ℝ) * ⌈16 * C⌉₊ := by
  have h (ij : ℕ × ℕ) (hij : ij ∈ F) : (ij.2 - ij.1) / pieceLen p ≤ ⌈16 * C⌉₊ := by
    have hpos : (0 : ℝ) < pieceLen p := by exact_mod_cast pieceLen_pos p
    have hmul := Nat.div_mul_le_self (ij.2 - ij.1) (pieceLen p)
    have hmul' : (((ij.2 - ij.1) / pieceLen p : ℕ) : ℝ) * (pieceLen p : ℝ) ≤
        ((ij.2 - ij.1 : ℕ) : ℝ) := by exact_mod_cast hmul
    have hscale : (arityNat p : ℝ) ≤ 16 * (pieceLen p : ℝ) := by exact_mod_cast arityNat_le p
    have hC : 0 ≤ C := by
      have hz : (0 : ℝ) ≤ C * arityNat p := (Nat.cast_nonneg _).trans (hF ij hij)
      have hp : 0 < (arityNat p : ℝ) := by rw [cast_arityNat]; exact arityScale_pos p
      exact nonneg_of_mul_nonneg_left hz hp
    have hreal : (((ij.2 - ij.1) / pieceLen p : ℕ) : ℝ) ≤ 16 * C := by
      apply (le_of_mul_le_mul_right ?_ hpos)
      calc
        _ ≤ C * arityNat p := hmul'.trans (hF ij hij)
        _ ≤ C * (16 * pieceLen p) := mul_le_mul_of_nonneg_left hscale hC
        _ = _ := by ring
    exact_mod_cast (hreal.trans (Nat.le_ceil _))
  have hn := Finset.card_biUnion_le_card_mul F
    (fun ij => (Finset.range ((ij.2 - ij.1) / pieceLen p)).image fun q => ij.1 + q * pieceLen p)
    ⌈16 * C⌉₊ (fun ij hij => Finset.card_image_le.trans (by simpa using h ij hij))
  exact_mod_cast hn

omit [DecidableEq α] in
private theorem block_cuts {lt : ℕ → Order α} {k : ℕ} {w : List (StrSym α)} {p : ℕ × ℕ}
    (hp : p ∈ blockIntervals lt k w) :
    IsCut lt k w p.1 ∧ IsCut lt k w p.2 := by
  let L := cuts lt k w
  change p ∈ L.zip L.tail at hp
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hp
  rw [List.getElem_zip, List.getElem_tail] at he
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  exact ⟨(mem_cuts.mp (congrArg Prod.fst he ▸ List.getElem_mem (Nat.lt_of_succ_lt hlen))).2,
    (mem_cuts.mp (congrArg Prod.snd he ▸ List.getElem_mem hlen)).2⟩

omit [DecidableEq α] in
private theorem blocks_eq_of_overlap {lt : ℕ → Order α} {k : ℕ} {w : List (StrSym α)}
    {a b c d z : ℕ} (hab : (a, b) ∈ blockIntervals lt k w) (hcd : (c, d) ∈ blockIntervals lt k w)
    (ha : a ≤ z) (hb : z < b) (hc : c ≤ z) (hd : z < d) : (a, b) = (c, d) := by
  obtain ⟨_, hnab⟩ := block_no_interior_cut hab
  obtain ⟨_, hncd⟩ := block_no_interior_cut hcd
  have h₁ := block_cuts hab
  have h₂ := block_cuts hcd
  have he : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact (hnab c h (hc.trans_lt hb) h₂.1).elim
    · exact h
    · exact (hncd a h (ha.trans_lt hd) h₁.1).elim
  have hf : b = d := by
    rcases lt_trichotomy b d with h | h | h
    · exact (hncd b (hc.trans_lt hb) h h₁.2).elim
    · exact h
    · exact (hnab d (ha.trans_lt hd) h h₂.2).elim
  simp [he, hf]

private abbrev monotonePiece (r : Order α) (w : List (StrSym α)) (u z : ℕ) : Prop :=
  (frag w z (z + u)).IsChain r ∨ (frag w z (z + u)).reverse.IsChain r

private theorem piece_chain {r : Order α} {w : List (StrSym α)} {u z : ℕ}
    (hz : z + u ≤ w.length)
    (h : ∀ j (A B : StrSym α), z ≤ j → j + 1 < z + u → w[j]? = some A →
      w[j + 1]? = some B → r A B) : (frag w z (z + u)).IsChain r := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hiu : i + 1 < u := by
    rw [frag_length w hz, Nat.add_sub_cancel_left] at hi
    exact hi
  have ha : z + i < w.length := by omega
  have hb : z + i + 1 < w.length := by omega
  have he : z + (i + 1) = z + i + 1 := by omega
  exact h (z + i) _ _ (by omega) (by omega)
    (List.getElem?_eq_some_iff.mpr ⟨ha, by simp [frag]⟩)
    (List.getElem?_eq_some_iff.mpr ⟨hb, by simp [frag, he]⟩)

private theorem pieceLen_le_half_block {p β : ℕ} (hb : 2 ^ p < β) :
    4 * pieceLen p ≤ β + 2 := by
  by_cases h : p < 3
  · have he : pieceLen p = 1 := by unfold pieceLen; rw [Nat.sub_eq_zero_of_le h.le]; decide
    rw [he]
    have ht : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    omega
  · have hpow : 2 ^ p = 8 * pieceLen p := by
      unfold pieceLen
      rw [← show (2 : ℕ) ^ 3 = 8 by decide, ← pow_add, show 3 + (p - 3) = p by omega]
    omega

private abbrev validPiece (k : ℕ) (w : List (StrSym α)) (u z : ℕ) : Prop :=
  (frag w z (z + u)).length = u ∧ ∀ A ∈ frag w z (z + u), StrSym.WF A ∧ Active k A

private theorem valid_in_block {lt : ℕ → Order α} {X : List α} {k a b z u : ℕ}
    (hab : (a, b) ∈ blockIntervals lt (k + 1) (level lt X k))
    (hb : 2 ≤ b - a) (haz : a ≤ z) (hzb : z + u ≤ b) :
    validPiece (k + 1) (level lt X k) u z := by
  let w := level lt X k
  have hw : b ≤ w.length := (block_valid hab).2
  have he : frag (frag w a b) (z - a) (z + u - a) = frag w z (z + u) := by
    simp only [frag, List.drop_take, List.drop_drop, List.take_take]
    congr 2 <;> omega
  refine ⟨by rw [frag_length w (hzb.trans hw), Nat.add_sub_cancel_left], ?_⟩
  intro A hA
  change A ∈ frag w z (z + u) at hA
  rw [← he] at hA
  have hA' := mem_of_mem_frag hA
  exact ⟨level_wf lt X k A (mem_of_mem_frag hA'), active_in_block hab hb hA'⟩

open Classical in
private noncomputable def goodStarts (k : ℕ) (r : Order α) (w : List (StrSym α)) (u : ℕ)
    (F : Finset (ℕ × ℕ)) : Finset ℕ :=
  (pieceStarts u F).filter (fun z => validPiece k w u z ∧ monotonePiece r w u z)

private theorem arity_piece_bounds (lt : ℕ → Order α) (hlt : IsOrderFamily lt)
    (X : List α) (𝒞 : Multiset (List α)) (k p : ℕ) (hk : Odd k)
    (F : Finset (ℕ × ℕ))
    (hF : ∀ a b, IsTupleWitness lt X 𝒞 k (arityNat p) a b →
      ∃ ij ∈ F, ij.1 ≤ a ∧ b ≤ ij.2) :
    (countClass (Uset lt X 𝒞 k) p).card ≤
      (goodStarts (k + 1) (lt (k + 1)) (level lt X k) (pieceLen p) F).card := by
  classical
  let w := level lt X k
  let u := pieceLen p
  let U := countClass (Uset lt X 𝒞 k) p
  let P := pieceStarts u F
  have hchoose (A : StrSym α) (hA : A ∈ U) :
      ∃ a b z, (a, b) ∈ blockIntervals lt (k + 1) w ∧ A = .tuple (frag w a b) ∧
        z ∈ P ∧ a ≤ z ∧ z < b ∧ validPiece (k + 1) w u z ∧
          monotonePiece (lt (k + 1)) w u z := by
    obtain ⟨hm, hlo, hhi⟩ := mem_countClass hA
    obtain ⟨a, b, hab, he⟩ := Uset_witness hk hlt hm hhi
    have hblock := hab.2.1
    have hb : b ≤ w.length := (block_valid hblock).2
    have hβ : 2 ^ p < b - a := by
      rw [he, StrSym.deg, frag_length w hb] at hlo
      exact hlo
    have h2 := pieceLen_le_half_block hβ
    obtain ⟨ij, hFmem, hia, hbj⟩ := hF a b hab
    obtain ⟨_, t, ht₁, ht₂, hinc, hdec⟩ :=
      (corollary_4_8_unimodal_blocks X lt hlt k hk).2 (a, b) hblock
    rcases le_or_gt (a + 2 * u) (t + 1) with h | h
    · obtain ⟨q, hq, hqa, hqt⟩ := grid_inside (pieceLen_pos p) hia h (show t + 1 ≤ ij.2 by omega)
      let z := ij.1 + q * pieceLen p
      refine ⟨a, b, z, hblock, he, Finset.mem_biUnion.mpr
        ⟨ij, hFmem, Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, rfl⟩⟩, hqa, ?_, valid_in_block hblock hab.2.2.1 hqa (by dsimp [z] at *; omega), Or.inl ?_⟩
      · have := pieceLen_pos p
        dsimp [z] at *
        omega
      · apply piece_chain (by dsimp [z] at *; omega)
        intro j A B hj hj' hA hB
        exact hinc j A B (hqa.trans hj) (by dsimp [z] at *; omega) hA hB
    · have hlong : t + 2 * u ≤ b := by change 4 * u ≤ b - a + 2 at h2; omega
      obtain ⟨q, hq, hqt, hqb⟩ := grid_inside (pieceLen_pos p) (hia.trans ht₁) hlong hbj
      let z := ij.1 + q * pieceLen p
      refine ⟨a, b, z, hblock, he, Finset.mem_biUnion.mpr
        ⟨ij, hFmem, Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, rfl⟩⟩,
        ht₁.trans hqt, ?_, valid_in_block hblock hab.2.2.1 (ht₁.trans hqt) hqb, Or.inr ?_⟩
      · have := pieceLen_pos p
        dsimp [z] at *
        omega
      · rw [List.isChain_reverse]
        apply piece_chain (by dsimp [z] at *; omega)
        intro j A B hj hj' hA hB
        exact hdec j A B (hqt.trans hj) (by dsimp [z] at *; omega) hA hB
  choose left right start hBlock hLabel hMem hLeft hRight hValid hMono using hchoose
  let f (A : StrSym α) : ℕ := if hA : A ∈ U then start A hA else 0
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro A hA
    change A ∈ U at hA
    change f A ∈ goodStarts (k + 1) (lt (k + 1)) w u F
    simpa only [f, dif_pos hA, goodStarts, Finset.mem_filter] using
      And.intro (hMem A hA) (And.intro (hValid A hA) (hMono A hA))
  · intro A hA B hB he
    change A ∈ U at hA
    change B ∈ U at hB
    simp only [f, dif_pos hA, dif_pos hB] at he
    have hp := blocks_eq_of_overlap (hBlock A hA) (hBlock B hB)
      (hLeft A hA) (hRight A hA) (he.symm ▸ hLeft B hB) (he.symm ▸ hRight B hB)
    have hl : left A hA = left B hB := congrArg Prod.fst hp
    have hr : right A hA = right B hB := congrArg Prod.snd hp
    rw [hLabel A hA, hLabel B hB, hl, hr]

end Pieces

section Probability

variable {α Ω : Type} [DecidableEq α] [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem measurable_chain {m : MeasurableSpace Ω} {r : Ω → Order α}
    (hr : @Measurable Ω _ m _ r) (L : List (StrSym α)) :
    MeasurableSet[m] {ω | L.IsChain (r ω)} := by
  letI := m
  induction L with
  | nil => simpa using (MeasurableSet.const True : MeasurableSet[m] { _ : Ω | True })
  | cons A L ih =>
    cases L with
    | nil => simpa using (MeasurableSet.const True : MeasurableSet[m] { _ : Ω | True })
    | cons B L =>
      exact ((measurable_comparison hr A B).inter ih).congr (by ext ω; simp [List.isChain_cons_cons])

private theorem order_independent_history {ord : ℕ → Ω → Order α}
    (ho : IsRandomOrders μ ord) (j : EvenRound) {k : ℕ} (hk : k < j.1) :
    Indep (MeasurableSpace.comap (ord j.1) inferInstance) (history ord k) μ := by
  let m (i : EvenRound) := MeasurableSpace.comap (ord i.1) inferInstance
  have h : iIndep m μ := ((iIndepFun_iff_iIndep _ _ _).mp ho.indep)
  have hle (i : EvenRound) : m i ≤ mΩ := (ho.measurable i.1 i.2.1 i.2.2).comap_le
  have hd : Disjoint ({j} : Set EvenRound) {i : EvenRound | i.1 ≤ k} := by
    simp [not_le_of_gt hk]
  have hi := indep_iSup_of_disjoint hle h hd
  simpa [m, history] using hi

private theorem chain_nodup {r : Order α} (hr : IsStrictTotalOrder (StrSym α) r)
    {L : List (StrSym α)} (h : L.IsChain r) : L.Nodup := by
  letI := hr
  rw [List.nodup_iff_pairwise_ne]
  exact h.pairwise.imp (fun {A B} (hrel : r A B) (he : A = B) =>
    irrefl_of r B (he ▸ hrel))

private theorem good_piece_prob {ord : ℕ → Ω → Order α} (ho : IsRandomOrders μ ord)
    (j : EvenRound) (w : List (StrSym α)) (u z : ℕ) :
    μ {ω | validPiece j.1 w u z ∧ monotonePiece (ord j.1 ω) w u z} ≤
      (2 : ENNReal) / (u.factorial : ENNReal) := by
  let L := frag w z (z + u)
  by_cases hv : validPiece j.1 w u z
  · change L.length = u ∧ (∀ A ∈ L, StrSym.WF A ∧ Active j.1 A) at hv
    by_cases hn : L.Nodup
    · have hr : L.reverse.Nodup := by simpa using hn
      have h₁ := ho.uniform j.1 j.2.1 j.2.2 L hn hv.2
      have h₂ := ho.uniform j.1 j.2.1 j.2.2 L.reverse hr (by simpa using hv.2)
      have he : {ω | validPiece j.1 w u z ∧ monotonePiece (ord j.1 ω) w u z} =
          {ω | L.IsChain (ord j.1 ω)} ∪ {ω | L.reverse.IsChain (ord j.1 ω)} := by
        ext ω
        exact and_iff_right_of_imp (fun _ => hv)
      rw [he]
      calc
        _ ≤ μ {ω | L.IsChain (ord j.1 ω)} + μ {ω | L.reverse.IsChain (ord j.1 ω)} :=
          measure_union_le _ _
        _ = _ := by rw [h₁, h₂, List.length_reverse, hv.1, ENNReal.div_add_div_same]; norm_num
    · have he : {ω | validPiece j.1 w u z ∧ monotonePiece (ord j.1 ω) w u z} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hc | hc⟩
        · exact hn (chain_nodup ((ho.family ω).strictTotal j.1 j.2.1 j.2.2) hc)
        · exact hn (by simpa [L] using chain_nodup ((ho.family ω).strictTotal j.1 j.2.1 j.2.2) hc)
      simp [he]
  · simp [hv]

private noncomputable def eventSimple {m : MeasurableSpace Ω} (s : Set Ω)
    (hs : MeasurableSet[m] s) : @SimpleFunc Ω m ℝ :=
  @SimpleFunc.piecewise Ω ℝ m s hs (@SimpleFunc.const Ω ℝ m 1) (@SimpleFunc.const Ω ℝ m 0)

private theorem eventSimple_apply {m : MeasurableSpace Ω} (s : Set Ω)
    (hs : MeasurableSet[m] s) (ω : Ω) :
    eventSimple s hs ω = s.indicator (fun _ => (1 : ℝ)) ω := by
  classical
  rw [eventSimple, SimpleFunc.piecewise_apply, Set.indicator_apply]
  rfl

private theorem simpleSum_apply {ι : Type} {m : MeasurableSpace Ω}
    (F : ι → @SimpleFunc Ω m ℝ) (s : Finset ι) (ω : Ω) :
    letI := m
    (∑ i ∈ s, F i) ω = ∑ i ∈ s, F i ω := by
  classical
  letI := m
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, SimpleFunc.coe_add, Pi.add_apply, ih]

private noncomputable def countGoodSimple (ord : ℕ → Ω → Order α) (j : EvenRound)
    (w : List (StrSym α)) (u : ℕ) (F : Finset (ℕ × ℕ)) :
    @SimpleFunc Ω (MeasurableSpace.comap (ord j.1) inferInstance) ℝ := by
  letI m : MeasurableSpace Ω := MeasurableSpace.comap (ord j.1) inferInstance
  have hr : Measurable (ord j.1) := measurable_iff_comap_le.mpr le_rfl
  exact ∑ z ∈ pieceStarts u F, eventSimple
    {ω | validPiece j.1 w u z ∧ monotonePiece (ord j.1 ω) w u z}
      ((MeasurableSet.const _).inter ((measurable_chain hr _).union (measurable_chain hr _)))

private theorem countGoodSimple_apply (ord : ℕ → Ω → Order α) (j : EvenRound)
    (w : List (StrSym α)) (u : ℕ) (F : Finset (ℕ × ℕ)) (ω : Ω) :
    countGoodSimple ord j w u F ω = ((goodStarts j.1 (ord j.1 ω) w u F).card : ℝ) := by
  classical
  rw [countGoodSimple, simpleSum_apply]
  simp only [goodStarts, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  refine (eventSimple_apply _ _ _).trans ?_
  rw [Set.indicator_apply]
  change (if validPiece j.1 w u z ∧ monotonePiece (ord j.1 ω) w u z then (1 : ℝ) else 0) = _
  split <;> simp_all

private theorem countGood_integral {ord : ℕ → Ω → Order α} (ho : IsRandomOrders μ ord)
    (j : EvenRound) (w : List (StrSym α)) (u : ℕ) (F : Finset (ℕ × ℕ)) :
    (∫ ω, countGoodSimple ord j w u F ω ∂μ) ≤ ((pieceStarts u F).card : ℝ) * (2 / u.factorial) := by
  classical
  let P := pieceStarts u F
  let E (z : ℕ) := {ω | validPiece j.1 w u z ∧ monotonePiece (ord j.1 ω) w u z}
  have hmeas (z : ℕ) : MeasurableSet (E z) :=
    (MeasurableSet.const _).inter
      ((measurable_chain (ho.measurable j.1 j.2.1 j.2.2) _).union
        (measurable_chain (ho.measurable j.1 j.2.1 j.2.2) _))
  have he (ω : Ω) : countGoodSimple ord j w u F ω =
      ∑ z ∈ P, (E z).indicator (fun _ => (1 : ℝ)) ω := by
    rw [countGoodSimple, simpleSum_apply]
    exact Finset.sum_congr rfl fun _ _ => eventSimple_apply _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun z _ => (integrable_const (1 : ℝ)).indicator (hmeas z))]
  calc
    _ ≤ ∑ _ ∈ P, (2 / u.factorial : ℝ) := by
      apply Finset.sum_le_sum
      intro z _
      rw [integral_indicator (hmeas z), setIntegral_const, smul_eq_mul, mul_one]
      have hp := ENNReal.toReal_mono (by finiteness) (good_piece_prob ho j w u z)
      simpa [measureReal_def, ENNReal.toReal_div] using hp
    _ = _ := by simp [P]

private theorem simple_bind_condExp_le {β : Type} {past : MeasurableSpace Ω} (hpast : past ≤ mΩ)
    (S : @SimpleFunc Ω past β) (F : β → @SimpleFunc Ω mΩ ℝ) (C : ℝ)
    (hF : ∀ b ∈ simpleRange S, μ[(F b : Ω → ℝ) | past] ≤ᵐ[μ] fun _ => C) :
    μ[(fun ω => F (simpleValue S ω) ω) | past] ≤ᵐ[μ] fun _ => C := by
  classical
  letI : MeasurableSpace Ω := mΩ
  let I (b : β) : @SimpleFunc Ω past ℝ :=
    @eventSimple Ω past ((simpleValue S) ⁻¹' {b}) (@SimpleFunc.measurableSet_fiber Ω β past S b)
  have hI (b : β) (ω : Ω) : simpleValue (I b) ω = if simpleValue S ω = b then 1 else 0 := by
    exact (eventSimple_apply _ _ _).trans (by rw [Set.indicator_apply]; rfl)
  let f (b : β) : @SimpleFunc Ω mΩ ℝ :=
    ((weakenSimple (I b) hpast).pair (F b)).map fun z => z.1 * z.2
  have hf (b : β) (ω : Ω) : f b ω = simpleValue (I b) ω * F b ω := rfl
  have he : (fun ω => F (simpleValue S ω) ω) = ∑ b ∈ simpleRange S, (f b : Ω → ℝ) := by
    funext ω
    simp only [Finset.sum_apply, hf, hI, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (simpleValue S ω)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun h => (h (mem_simpleRange S ω)).elim
  have hfinite := condExp_finsetSum (μ := μ) (m := past) (s := simpleRange S)
    (f := fun b => (f b : Ω → ℝ)) (fun b _ => (f b).integrable_of_isFiniteMeasure)
  have hmul (b : β) : μ[(f b : Ω → ℝ) | past] =ᵐ[μ]
      fun ω => simpleValue (I b) ω * μ[(F b : Ω → ℝ) | past] ω := by
    exact condExp_mul_of_stronglyMeasurable_left (by letI := past; exact (I b).stronglyMeasurable)
      (f b).integrable_of_isFiniteMeasure (F b).integrable_of_isFiniteMeasure
  have hmul' : ∀ᵐ ω ∂μ, ∀ b ∈ simpleRange S,
      μ[(f b : Ω → ℝ) | past] ω = simpleValue (I b) ω * μ[(F b : Ω → ℝ) | past] ω :=
    (eventually_all_finset _).mpr (fun b _ => hmul b)
  have hF' : ∀ᵐ ω ∂μ, ∀ b ∈ simpleRange S, μ[(F b : Ω → ℝ) | past] ω ≤ C :=
    (eventually_all_finset _).mpr hF
  rw [he]
  filter_upwards [hfinite, hmul', hF'] with ω hsum hm hC
  rw [hsum, Finset.sum_apply, Finset.sum_eq_single (simpleValue S ω)]
  · simpa [hm _ (mem_simpleRange S ω), hI] using hC _ (mem_simpleRange S ω)
  · intro b hb hne
    simp [hm _ hb, hI, Ne.symm hne]
  · exact fun h => (h (mem_simpleRange S ω)).elim

end Probability

private noncomputable def pieceProbability (p : ℕ) : ℝ := 2 / (pieceLen p).factorial

private theorem ln_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

private theorem piece_probability_tail (p : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hp : 128 * a + 68 ≤ (p : ℝ)) :
    arityScale p * pieceProbability p * Real.exp (2 * a * arityScale p) ≤ 8 / arityScale p := by
  let n := 2 ^ (p - 4)
  let m := arityScale p
  have hp₄ : 4 ≤ p := by exact_mod_cast (show (4 : ℝ) ≤ (p : ℝ) by linarith)
  have hn : 0 < n := by dsimp [n]; positivity
  have hu : pieceLen p = 2 * n := by
    unfold pieceLen
    dsimp [n]
    rw [← pow_succ', show p - 4 + 1 = p - 3 by omega]
  have hmn : (32 : ℝ) * (n : ℝ) = m := by
    simp only [n, m, arityScale, Nat.cast_pow, Nat.cast_ofNat]
    rw [← show (2 : ℝ) ^ 5 = 32 by norm_num, ← pow_add, show 5 + (p - 4) = p + 1 by omega]
  have hfac : n ^ n ≤ (pieceLen p).factorial := by
    have hh := Nat.factorial_mul_pow_sub_le_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hh
    rw [hu]
    have hf := Nat.factorial_pos n
    nlinarith
  have hlog : Real.log (n : ℝ) = ((p : ℝ) - 4) * Real.log 2 := by
    simp only [n, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [Nat.cast_sub hp₄]
    norm_num
  have hm : 0 < m := arityScale_pos p
  have hcoef : 2 * a * m + m ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [hlog, ← hmn]
    have hh := mul_le_mul_of_nonneg_left ln_two_ge_half
      (show 0 ≤ (p : ℝ) - 4 by exact sub_nonneg.mpr (by exact_mod_cast hp₄))
    have hz : 64 * a + 32 ≤ ((p : ℝ) - 4) * Real.log 2 :=
      (show 64 * a + 32 ≤ ((p : ℝ) - 4) * (1 / 2) by linarith).trans hh
    nlinarith only [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg n)]
  have hexp : Real.exp (2 * a * m + m) ≤ ((pieceLen p).factorial : ℝ) := calc
    _ ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hcoef
    _ = (n : ℝ) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn : 0 < (n : ℝ))]
    _ ≤ _ := by exact_mod_cast hfac
  have htail : Real.exp (2 * a * m) / ((pieceLen p).factorial : ℝ) ≤ (Real.exp m)⁻¹ := by
    have hfp : 0 < ((pieceLen p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (pieceLen p)
    rw [div_le_iff₀ hfp, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos m), ← Real.exp_add]
    exact hexp
  have hsq : m * m ≤ 4 * Real.exp m := by
    have ht := Real.add_one_le_exp (m / 2)
    have ht' : m / 2 ≤ Real.exp (m / 2) := by linarith
    have he : Real.exp (m / 2) * Real.exp (m / 2) = Real.exp m := by
      rw [← Real.exp_add]
      congr 1 <;> ring
    nlinarith only [mul_le_mul ht' ht' (by positivity : 0 ≤ m / 2) (Real.exp_pos _).le, he]
  change m * (2 / ((pieceLen p).factorial : ℝ)) * Real.exp (2 * a * m) ≤ 8 / m
  calc
    _ = (2 * m) * (Real.exp (2 * a * m) / ((pieceLen p).factorial : ℝ)) := by ring
    _ ≤ (2 * m) * (Real.exp m)⁻¹ := mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ _ := by rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hm]; linarith only [hsq]

private theorem inverse_scale_sum (N : ℕ) :
    (∑ p ∈ Finset.range N, 1 / arityScale p) ≤ 1 := by
  have h : (∑ p ∈ Finset.range N, 1 / arityScale p) + (1 : ℝ) / 2 ^ N = 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, arityScale, pow_succ]
      have hp : (0 : ℝ) < 2 ^ N := by positivity
      have hs : (1 : ℝ) / (2 ^ N * 2) + 1 / (2 ^ N * 2) = 1 / 2 ^ N := by ring
      linarith only [ih, hs]
  linarith only [h, show (0 : ℝ) ≤ 1 / 2 ^ N by positivity]

section StatisticalBound

variable {α Ω : Type} [DecidableEq α] [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ord : ℕ → Ω → Order α}

private noncomputable def DeltaAt (X : List α) (𝒞 : Multiset (List α)) (k p : ℕ) : ℝ :=
  DeltaLoc X 𝒞 k (arityNat p)

private theorem DeltaAt_nonneg (X : List α) (𝒞 : Multiset (List α)) (k p : ℕ) :
    0 ≤ DeltaAt X 𝒞 k p := by unfold DeltaAt DeltaLoc; positivity

private noncomputable def classSimple (ho : IsRandomOrders μ ord) (X : List α)
    (𝒞 : Multiset (List α)) (k p : ℕ) : SimpleFunc Ω ℝ :=
  (weakenSimple (tupleSimple ord X 𝒞 k) (history_le ho (k + 1))).map
    fun U => (countClass U p).card

private theorem classSimple_apply (ho : IsRandomOrders μ ord) (X : List α)
    (𝒞 : Multiset (List α)) (k p : ℕ) (hk : k + 1 ≤ kappa X.length) (ω : Ω) :
    classSimple ho X 𝒞 k p ω = ((countClass (Uset (fun j => ord j ω) X 𝒞 k) p).card : ℝ) := by
  simp [classSimple, tupleSimple_apply ord X 𝒞 k hk ω (ho.family ω)]

private theorem class_estimates (ho : IsRandomOrders μ ord) (X : List α)
    (𝒞 : Multiset (List α)) (k p : ℕ) (hk : Odd k) (hkn : k + 1 ≤ kappa X.length)
    {C : ℝ} (hC : 0 < C)
    (Φ : List (StrSym α) → Finset (ℕ × ℕ))
    (hΦ : ∀ lt : ℕ → Order α, IsOrderFamily lt →
      let w := level lt X k
      ((Φ w).card : ℝ) ≤ C * DeltaAt X 𝒞 k p ∧
      (∀ ij ∈ Φ w, ((ij.2 - ij.1 : ℕ) : ℝ) ≤ C * arityNat p) ∧
      ∀ a b, IsTupleWitness lt X 𝒞 k (arityNat p) a b →
        ∃ ij ∈ Φ w, ij.1 ≤ a ∧ b ≤ ij.2) :
    let A := C * (⌈16 * C⌉₊ : ℝ)
    (∀ ω, classSimple ho X 𝒞 k p ω ≤ A * DeltaAt X 𝒞 k p) ∧
      μ[(classSimple ho X 𝒞 k p : Ω → ℝ) | history ord k] ≤ᵐ[μ]
        fun _ => A * DeltaAt X 𝒞 k p * pieceProbability p := by
  classical
  dsimp only
  let S := levelsSimple ord X k
  let A := C * (⌈16 * C⌉₊ : ℝ)
  let Δ := DeltaAt X 𝒞 k p
  let u := pieceLen p
  let j : EvenRound := ⟨k + 1, Nat.even_iff.mpr (by have := Nat.odd_iff.mp hk; omega),
    by have := Nat.odd_iff.mp hk; omega⟩
  let F (w : List (StrSym α)) : @SimpleFunc Ω mΩ ℝ := weakenSimple
    (countGoodSimple ord j w u (Φ w)) ((ho.measurable _ j.2.1 j.2.2).comap_le)
  have hcap (w : List (StrSym α)) (hw : w ∈ @SimpleFunc.range Ω _ (history ord k) S) :
      ((pieceStarts u (Φ w)).card : ℝ) ≤ A * Δ := by
    obtain ⟨ω, rfl⟩ := (@SimpleFunc.mem_range Ω _ (history ord k) S w).mp hw
    have hh := hΦ _ (ho.family ω)
    dsimp only at hh
    rw [← levelsSimple_apply ord X k ω] at hh
    have hpieces := pieceStarts_card p hh.2.1
    calc
      _ ≤ ((Φ (S ω)).card : ℝ) * ⌈16 * C⌉₊ := hpieces
      _ ≤ (C * Δ) * ⌈16 * C⌉₊ := mul_le_mul_of_nonneg_right hh.1 (Nat.cast_nonneg _)
      _ = A * Δ := by dsimp [A]; ring
  have hdom (ω : Ω) : classSimple ho X 𝒞 k p ω ≤ F (S ω) ω := by
    rw [classSimple_apply ho X 𝒞 k p hkn ω]
    change _ ≤ countGoodSimple ord j (S ω) u (Φ (S ω)) ω
    rw [countGoodSimple_apply]
    change _ ≤ ((goodStarts (k + 1) (ord (k + 1) ω) (S ω) u (Φ (S ω))).card : ℝ)
    have hh := hΦ _ (ho.family ω)
    dsimp only at hh
    change _ ≤ ((goodStarts (k + 1) (ord (k + 1) ω)
      (levelsSimple ord X k ω) u (Φ (levelsSimple ord X k ω))).card : ℝ)
    rw [levelsSimple_apply]
    exact_mod_cast arity_piece_bounds _ (ho.family ω) X 𝒞 k p hk _ hh.2.2
  refine ⟨?_, ?_⟩
  · intro ω
    apply (hdom ω).trans
    change countGoodSimple ord j (S ω) u (Φ (S ω)) ω ≤ A * Δ
    rw [countGoodSimple_apply]
    exact (by exact_mod_cast Finset.card_filter_le _ _ :
      ((goodStarts j.1 (ord j.1 ω) (S ω) u (Φ (S ω))).card : ℝ) ≤
        ((pieceStarts u (Φ (S ω))).card : ℝ)).trans (hcap _ (@SimpleFunc.mem_range_self Ω _ (history ord k) S ω))
  · let S' := weakenSimple S (history_le ho k)
    have hbind : Integrable (fun ω => F (S ω) ω) μ := (S'.bind F).integrable_of_isFiniteMeasure
    refine (condExp_mono (classSimple ho X 𝒞 k p).integrable_of_isFiniteMeasure hbind
      (Filter.Eventually.of_forall hdom)).trans ?_
    have hjpast : k < j.1 := by dsimp [j]; omega
    refine simple_bind_condExp_le (history_le ho k) S F (A * Δ * pieceProbability p) ?_
    intro w hw
    have h := condExp_indep_eq ((ho.measurable _ j.2.1 j.2.2).comap_le) (history_le ho k)
      (countGoodSimple ord j w u (Φ w)).stronglyMeasurable
      (order_independent_history ho j hjpast)
    refine h.le.trans (Filter.Eventually.of_forall fun _ => ?_)
    exact (countGood_integral ho j w u (Φ w)).trans <|
      mul_le_mul_of_nonneg_right (hcap w hw) (by positivity)

end StatisticalBound

private noncomputable def cutoff (a : ℝ) : ℕ := ⌈128 * a + 68⌉₊

private noncomputable def arityWeight (r p : ℕ) : ℝ :=
  if p < r then arityScale p else 8 / arityScale p

private theorem arityWeight_nonneg (r p : ℕ) : 0 ≤ arityWeight r p := by
  unfold arityWeight
  split <;> have := arityScale_pos p <;> positivity

private theorem scale_cutoff_bound {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (∑ p ∈ Finset.range N, arityWeight (cutoff a) p) ≤
      (Real.exp 70 + 8) * Real.exp (128 * a) := by
  let r := cutoff a
  have h₁ : (∑ p ∈ Finset.range N, if p < r then arityScale p else 0) =
      ∑ p ∈ Finset.range (min N r), arityScale p := by
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp [lt_min_iff]
  have h₂ : (∑ p ∈ Finset.range (min N r), arityScale p) ≤ arityScale r :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right _ _))
      (fun p _ _ => (arityScale_pos p).le)).trans (arityScale_sum r)
  have h₃ : (∑ p ∈ Finset.range N, if r ≤ p then 8 / arityScale p else 0) ≤ 8 := by
    calc
      _ ≤ ∑ p ∈ Finset.range N, 8 * (1 / arityScale p) := by
        apply Finset.sum_le_sum
        intro p _
        split
        · ring_nf; rfl
        · have := arityScale_pos p
          positivity
      _ ≤ 8 := by rw [← Finset.mul_sum]; linarith [inverse_scale_sum N]
  have hr : (r : ℝ) < 128 * a + 69 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 128 * a + 68 by positivity)
    change (r : ℝ) < _ at this
    linarith
  have hscale : arityScale r ≤ Real.exp 70 * Real.exp (128 * a) := by
    rw [← Real.exp_add, arityScale]
    have hbase : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    calc
      _ ≤ (Real.exp 1) ^ (r + 1) := pow_le_pow_left₀ (by norm_num) hbase _
      _ = Real.exp ((r : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hs : (∑ p ∈ Finset.range N, arityWeight r p) =
      (∑ p ∈ Finset.range N, if p < r then arityScale p else 0) +
      (∑ p ∈ Finset.range N, if r ≤ p then 8 / arityScale p else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p < r <;> simp [arityWeight, hp, Nat.not_le.mpr, Nat.le_of_not_lt]
  change (∑ p ∈ Finset.range N, arityWeight r p) ≤ _
  rw [hs, h₁, add_mul]
  gcongr
  · exact h₂.trans hscale
  · exact h₃.trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity)))

section RoundMGF

variable {Ω : Type} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem condExp_scale {past : MeasurableSpace Ω} (c : ℝ) (f : Ω → ℝ) :
    μ[(fun ω => c * f ω) | past] =ᵐ[μ] fun ω => c * μ[f | past] ω :=
  condExp_smul c f past

private theorem condExp_affine (past : MeasurableSpace Ω) (hpast : past ≤ mΩ)
    (N : ℕ) (b : ℝ) (Y : ℕ → @SimpleFunc Ω mΩ ℝ) :
    μ[(fun ω => b * (1 + ∑ p ∈ Finset.range N, Y p ω)) | past] =ᵐ[μ]
      fun ω => b * (1 + ∑ p ∈ Finset.range N, μ[(Y p : Ω → ℝ) | past] ω) := by
  letI : MeasurableSpace Ω := mΩ
  have hy : Integrable (fun ω => ∑ p ∈ Finset.range N, Y p ω) μ :=
    integrable_finsetSum _ (fun p _ => (Y p).integrable_of_isFiniteMeasure)
  have hadd := condExp_add (μ := μ) (m := past) (integrable_const (1 : ℝ)) hy
  have hsum := condExp_finsetSum (μ := μ) (m := past) (s := Finset.range N)
    (f := fun p => (Y p : Ω → ℝ)) (fun p _ => (Y p).integrable_of_isFiniteMeasure)
  have he : (fun ω => ∑ p ∈ Finset.range N, Y p ω) =
      ∑ p ∈ Finset.range N, (Y p : Ω → ℝ) := by ext ω; simp only [Finset.sum_apply]
  refine (condExp_scale b (fun ω => 1 + ∑ p ∈ Finset.range N, Y p ω)).trans ?_
  filter_upwards [hadd, hsum] with ω ha hs
  change _ * μ[(fun ω => (1 : ℝ)) + (fun ω => ∑ p ∈ Finset.range N, Y p ω) | past] ω = _
  rw [ha, Pi.add_apply, condExp_const (μ := μ) hpast, he, hs, Finset.sum_apply]

private theorem round_mgf {past : MeasurableSpace Ω} (hpast : past ≤ mΩ)
    (N : ℕ) {A γ ν : ℝ} (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (Δ : ℕ → ℝ) (hΔ₀ : ∀ p, 0 ≤ Δ p) (hΔ₁ : ∀ p < N, Δ p ≤ γ)
    (V : @SimpleFunc Ω mΩ ℝ) (C : ℕ → @SimpleFunc Ω mΩ ℝ)
    (hV : ∀ ω, V ω ≤ ∑ p ∈ Finset.range N, arityScale p * C p ω)
    (hC₀ : ∀ p ω, 0 ≤ C p ω) (hC₁ : ∀ p < N, ∀ ω, C p ω ≤ A * Δ p)
    (hmean : ∀ p < N, μ[(C p : Ω → ℝ) | past] ≤ᵐ[μ] fun _ => A * Δ p * pieceProbability p) :
    μ[(fun ω => Real.exp (ν * V ω)) | past] ≤ᵐ[μ]
      fun _ => Real.exp (A * ν * ∑ p ∈ Finset.range N, Δ p * arityWeight (cutoff (A * ν * γ)) p) := by
  letI : MeasurableSpace Ω := mΩ
  let a := A * ν * γ
  let r := cutoff a
  let b := ν * ∑ p ∈ Finset.range (min N r), A * (arityScale p * Δ p)
  let c (p : ℕ) := ν * arityScale p * Real.exp (2 * a * arityScale p)
  let Y (p : ℕ) := (C p).map fun x => if r ≤ p then c p * x else 0
  let tail (p : ℕ) := if r ≤ p then A * ν * (Δ p * (8 / arityScale p)) else 0
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hYe (p : ℕ) (ω : Ω) :
      Y p ω = if r ≤ p then c p * C p ω else 0 := rfl
  have hY (p : ℕ) (hp : p ∈ Finset.range N) :
      μ[(Y p : Ω → ℝ) | past] ≤ᵐ[μ] fun _ => tail p := by
    by_cases hr : r ≤ p
    · have he : (Y p : Ω → ℝ) = fun ω => c p * C p ω := by funext ω; rw [hYe, if_pos hr]
      rw [he]
      refine (condExp_scale (c p) (C p)).le.trans ?_
      filter_upwards [hmean p (Finset.mem_range.mp hp)] with ω hm
      have hp' : 128 * a + 68 ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr)
      have ht := piece_probability_tail p ha hp'
      have hc : 0 ≤ c p := by dsimp [c]; have := arityScale_pos p; positivity
      change c p * μ[(C p : Ω → ℝ) | past] ω ≤ tail p
      rw [show tail p = A * ν * (Δ p * (8 / arityScale p)) by simp [tail, hr]]
      calc
        _ ≤ c p * (A * Δ p * pieceProbability p) := mul_le_mul_of_nonneg_left hm hc
        _ = A * ν * Δ p *
              (arityScale p * pieceProbability p * Real.exp (2 * a * arityScale p)) := by
          dsimp [c]
          ring
        _ ≤ (A * ν * Δ p) * (8 / arityScale p) :=
          mul_le_mul_of_nonneg_left ht (by have := hΔ₀ p; positivity)
        _ = _ := by ring
    · have he : (Y p : Ω → ℝ) = fun _ => 0 := by funext ω; rw [hYe, if_neg hr]
      rw [he, condExp_const (μ := μ) hpast]
      exact Filter.Eventually.of_forall (fun ω => by simp [tail, hr])
  have hib : Integrable (fun ω => Real.exp b * (1 + ∑ p ∈ Finset.range N, Y p ω)) μ :=
    ((integrable_const (1 : ℝ)).add
      (integrable_finsetSum _ fun p _ => (Y p).integrable_of_isFiniteMeasure)).const_mul _
  have hiv : Integrable (fun ω => Real.exp (ν * V ω)) μ :=
    (V.map (fun x => Real.exp (ν * x))).integrable_of_isFiniteMeasure
  have hexp (ω : Ω) : Real.exp (ν * V ω) ≤ Real.exp b * (1 + ∑ p ∈ Finset.range N, Y p ω) := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hV ω) hν)).trans ?_
    have hcap (p : ℕ) (hp : p < N) :
        arityScale p * C p ω ≤ A * (arityScale p * Δ p) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hC₁ p hp ω) (arityScale_pos p).le
    have hh := exp_arity_sum N r hν hA hγ Δ (fun p => arityScale p * C p ω)
      (fun p => mul_nonneg (arityScale_pos p).le (hC₀ p ω)) hcap hΔ₁
    refine hh.trans_eq ?_
    congr 2
    apply Finset.sum_congr rfl
    intro p _
    rw [hYe]
    split <;> dsimp [c, a] <;> ring
  have hsum :
      b + (∑ p ∈ Finset.range N, tail p) =
        A * ν * ∑ p ∈ Finset.range N, Δ p * arityWeight r p := by
    have he : (∑ p ∈ Finset.range (min N r), A * (arityScale p * Δ p)) =
        ∑ p ∈ Finset.range N, if p < r then A * (arityScale p * Δ p) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp [lt_min_iff]
    rw [show b = ν * ∑ p ∈ Finset.range (min N r), A * (arityScale p * Δ p) from rfl,
      he, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p < r <;> simp [tail, arityWeight, hp, Nat.not_le.mpr, Nat.le_of_not_lt] <;> ring
  have hY' : ∀ᵐ ω ∂μ, ∀ p ∈ Finset.range N,
      μ[(Y p : Ω → ℝ) | past] ω ≤ tail p := (eventually_all_finset _).mpr hY
  filter_upwards [condExp_mono hiv hib (Filter.Eventually.of_forall hexp),
    condExp_affine past hpast N (Real.exp b) Y, hY'] with ω hl hr hy
  refine hl.trans ?_
  rw [hr, ← hsum, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    _ ≤ 1 + ∑ p ∈ Finset.range N, tail p := add_le_add (le_refl (1 : ℝ)) (Finset.sum_le_sum hy)
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

end RoundMGF

section Combine

variable {Ω : Type} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Eliminate the last round first. The earlier exponential is measurable
-- with respect to the history immediately before that round.
private theorem combine_mgf (past : ℕ → MeasurableSpace Ω) (hmono : Monotone past)
    (hle : ∀ k, past k ≤ mΩ) (V : (k : ℕ) → @SimpleFunc Ω (past (k + 1)) ℝ)
    (ν : ℝ) (B : ℕ → ℝ) (K : Finset ℕ)
    (hB : ∀ k ∈ K, μ[(fun ω => Real.exp (ν * V k ω)) | past k] ≤ᵐ[μ] fun _ => Real.exp (B k)) :
    Integrable (fun ω => Real.exp (ν * ∑ k ∈ K, V k ω)) μ ∧
      (∫ ω, Real.exp (ν * ∑ k ∈ K, V k ω) ∂μ) ≤ Real.exp (∑ k ∈ K, B k) := by
  classical
  have hi (s : Finset ℕ) : Integrable (fun ω => Real.exp (ν * ∑ j ∈ s, V j ω)) μ := by
    let L : @SimpleFunc Ω mΩ ℝ := ∑ j ∈ s, weakenSimple (V j) (hle (j + 1))
    have h : (fun ω => Real.exp (ν * ∑ j ∈ s, V j ω)) = L.map (fun t => Real.exp (ν * t)) := by
      funext ω
      simp only [SimpleFunc.map_apply, L, simpleSum_apply, weakenSimple_apply]
    rw [h]
    exact (L.map _).integrable_of_isFiniteMeasure
  refine ⟨hi K, ?_⟩
  induction K using Finset.induction_on_max with
  | empty => simp
  | insert k s hlt ih =>
    have hk : k ∉ s := fun h => (lt_irrefl k) (hlt k h)
    have ih' := ih (fun j hj => hB j (Finset.mem_insert_of_mem hj))
    have hlast := hB k (Finset.mem_insert_self k s)
    let earlier : @SimpleFunc Ω (past k) ℝ := by
      letI := past k
      exact ∑ j ∈ s.attach, weakenSimple (V j.1) (hmono (hlt j.1 j.2))
    let f (ω : Ω) := Real.exp (ν * ∑ j ∈ s, V j ω)
    let g (ω : Ω) := Real.exp (ν * V k ω)
    let earlierExp : @SimpleFunc Ω (past k) ℝ := by
      letI := past k
      exact earlier.map (fun t => Real.exp (ν * t))
    have hf : simpleValue earlierExp = f := by
      letI := past k
      funext ω
      change earlierExp ω = f ω
      simp only [earlierExp, earlier, f, SimpleFunc.map_apply, simpleSum_apply, weakenSimple_apply]
      exact congrArg (fun t : ℝ => Real.exp (ν * t)) (Finset.sum_attach s (fun j => V j ω))
    have hfmeas : StronglyMeasurable[past k] f := by
      letI := past k
      exact hf ▸ earlierExp.stronglyMeasurable
    have hig : Integrable g μ :=
      ((weakenSimple (V k) (hle (k + 1))).map (fun x => Real.exp (ν * x))).integrable_of_isFiniteMeasure
    have he : (fun ω => Real.exp (ν * ∑ j ∈ insert k s, V j ω)) = f * g := by
      funext ω
      simp only [Finset.sum_insert hk, mul_add, Real.exp_add, Pi.mul_apply, f, g]
      rw [mul_comm]
    have hfg : Integrable (f * g) μ := he ▸ hi (insert k s)
    have hmul := condExp_mul_of_stronglyMeasurable_left hfmeas hfg hig
    have hfi : Integrable f μ := hi s
    have hbound : (∫ ω, f ω * μ[g | past k] ω ∂μ) ≤ ∫ ω, f ω * Real.exp (B k) ∂μ := by
      have hh : Integrable (fun ω => f ω * μ[g | past k] ω) μ :=
        (integrable_congr hmul).mp integrable_condExp
      refine integral_mono_ae hh (hfi.mul_const _) ?_
      filter_upwards [hlast] with ω hω
      exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
    rw [he, Finset.sum_insert hk, Real.exp_add]
    calc
      _ = ∫ ω, μ[f * g | past k] ω ∂μ := (integral_condExp (hle k)).symm
      _ = ∫ ω, f ω * μ[g | past k] ω ∂μ := integral_congr_ae hmul
      _ ≤ _ := hbound
      _ = Real.exp (B k) * ∫ ω, f ω ∂μ := by rw [integral_mul_const, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih' (Real.exp_pos _).le

end Combine

private theorem novelty_pos {α : Type} [DecidableEq α] (X : List α)
    (𝒞 : Multiset (List α)) : 0 < Lam X 𝒞 := by
  unfold Lam
  apply Finset.sum_pos'
  · intro p _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by positivity⟩

private theorem complexity_nonneg {α : Type} [DecidableEq α] (X : List α)
    (𝒞 : Multiset (List α)) : 0 ≤ deltaRel X 𝒞 := by
  have h := Finset.le_sup' (s := Finset.Icc 1 (max 1 X.length))
    (fun m => (enov m X 𝒞 : ℝ) / m)
    (b := 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  exact (by positivity : 0 ≤ (enov 1 X 𝒞 : ℝ) / (1 : ℕ)).trans h

private theorem final_exp_bound {A C Λ γ ν : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hΛ : 0 ≤ Λ) (hγ : 0 < γ) (hν : 0 ≤ ν)
    {P : ℝ} (hP : A * C * (Real.exp 70 + 8) ≤ P) (hP' : 128 * A + 1 ≤ P) :
    A * ν * (C * Λ) * ((Real.exp 70 + 8) * Real.exp (128 * (A * ν * γ))) ≤
      P * (Λ / γ) * (Real.exp (P * ν * γ) - 1) := by
  let x := ν * γ
  have hx : 0 ≤ x := mul_nonneg hν hγ.le
  have h₁ : x * Real.exp (128 * A * x) ≤ Real.exp ((128 * A + 1) * x) - 1 := by
    have he : Real.exp ((128 * A + 1) * x) =
        Real.exp (128 * A * x) * Real.exp x := by
      rw [← Real.exp_add]; congr 1 <;> ring
    rw [he]
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (128 * A * x)).le
    have hbase : 1 ≤ Real.exp (128 * A * x) := Real.one_le_exp (by positivity)
    linarith only [hmul, hbase]
  have h₂ := h₁.trans (sub_le_sub_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hP' hx)) 1)
  have hD : 0 ≤ A * C * (Real.exp 70 + 8) * (Λ / γ) := by positivity
  calc
    _ = (A * C * (Real.exp 70 + 8) * (Λ / γ)) * (x * Real.exp (128 * A * x)) := by
      have he : 128 * (A * ν * γ) = 128 * A * x := by dsimp [x]; ring
      rw [he]
      dsimp [x]
      field_simp
      <;> ring
    _ ≤ (A * C * (Real.exp 70 + 8) * (Λ / γ)) * (Real.exp (P * ν * γ) - 1) := by
      apply mul_le_mul_of_nonneg_left _ hD
      simpa [x, mul_assoc] using h₂
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (by positivity))
      have hx' : 0 ≤ P * ν * γ := by
        have : 0 ≤ P := (by positivity : 0 ≤ A * C * (Real.exp 70 + 8)).trans hP
        positivity
      exact sub_nonneg.mpr (Real.one_le_exp hx')

theorem solution :
    ∃ C₅ : ℝ, ∀ (α : Type) [DecidableEq α] (X : List α) (𝒞 : Multiset (List α)) (Ω : Type)
      [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ord : ℕ → Ω → StrSym α → StrSym α → Prop), X ≠ [] → IsRandomOrders μ ord →
      ∀ ν : ℝ, 0 ≤ ν →
        Integrable (fun ω => Real.exp (ν * (Vtot (fun k => ord k ω) X 𝒞 : ℝ))) μ ∧
        Real.log (∫ ω, Real.exp (ν * (Vtot (fun k => ord k ω) X 𝒞 : ℝ)) ∂μ) ≤
          C₅ * ν * Lam X 𝒞 +
            C₅ * (Lam X 𝒞 / (1 + deltaRel X 𝒞)) *
              (Real.exp (C₅ * ν * (1 + deltaRel X 𝒞)) - 1) := by
  classical
  obtain ⟨Cw, hCw, hwitness⟩ := lemma_5_3_witness_fragments
  obtain ⟨Cs, hCs, hlevels⟩ := claim_5_9_level_sums
  let A := Cw * (⌈16 * Cw⌉₊ : ℝ)
  let P := max (A * Cs * (Real.exp 70 + 8)) (128 * A + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP : 0 ≤ P := (by positivity : 0 ≤ 128 * A + 1).trans (le_max_right _ _)
  refine ⟨P, ?_⟩
  intro α _ X 𝒞 Ω mΩ μ _ ord hX ho ν hν
  letI : MeasurableSpace Ω := mΩ
  let K := Kset X.length
  let Λ := Lam X 𝒞
  let γ := 1 + deltaRel X 𝒞
  have hΛ : 0 ≤ Λ := (novelty_pos X 𝒞).le
  have hγ : 0 < γ := by have := complexity_nonneg X 𝒞; dsimp [γ]; linarith
  have hscale (p : ℕ) : 2 ≤ arityNat p := by
    unfold arityNat
    rw [pow_succ]
    have := Nat.one_le_pow p 2 (by decide)
    omega
  have hk (k : ℕ) (h : k ∈ K) : Odd k ∧ k + 1 ≤ kappa X.length := by
    have hh := Finset.mem_filter.mp h
    exact ⟨hh.2, Finset.mem_range.mp hh.1⟩
  have hΔ (p : ℕ) : (∑ k ∈ K, DeltaAt X 𝒞 k p) ≤ Cs * Λ ∧
      ∀ k ∈ K, DeltaAt X 𝒞 k p ≤ γ :=
    hlevels α X 𝒞 hX (arityNat p) (p + 1) rfl (hscale p)
  let T := tupleSimple ord X 𝒞
  let V (k : ℕ) : @SimpleFunc Ω (history ord (k + 1)) ℝ := by
    letI := history ord (k + 1)
    exact (T k).map fun U => ((∑ A ∈ U, A.deg : ℕ) : ℝ)
  let D : Finset (StrSym α) := K.biUnion fun k => (simpleRange (T k)).biUnion id
  let N := D.sup fun A => Nat.clog 2 A.deg
  have hN (k : ℕ) (hk' : k ∈ K) (ω : Ω) (A : StrSym α)
      (hA : A ∈ Uset (fun j => ord j ω) X 𝒞 k) :
      2 ≤ A.deg ∧ Nat.clog 2 A.deg ≤ N := by
    have he := tupleSimple_apply ord X 𝒞 k (hk k hk').2 ω (ho.family ω)
    have hm : A ∈ id (simpleValue (T k) ω) := by
      change A ∈ tupleSimple ord X 𝒞 k ω
      rwa [he]
    have hD : A ∈ D := Finset.mem_biUnion.mpr ⟨k, hk', Finset.mem_biUnion.mpr
      ⟨simpleValue (T k) ω, mem_simpleRange _ _, hm⟩⟩
    obtain ⟨a, b, hab, hb, hlabel⟩ := Uset_fresh (hk k hk').1 (ho.family ω) hA
    refine ⟨?_, Finset.le_sup (f := fun A : StrSym α => Nat.clog 2 A.deg) hD⟩
    rw [hlabel, StrSym.deg, frag_length _ (block_valid hab).2]
    exact hb
  let r := cutoff (A * ν * γ)
  let B (k : ℕ) := A * ν * ∑ p ∈ Finset.range N, DeltaAt X 𝒞 k p * arityWeight r p
  have hV (k : ℕ) (hk' : k ∈ K) (ω : Ω) :
      V k ω = (Vlev (fun j => ord j ω) X 𝒞 k : ℝ) := by
    have he := tupleSimple_apply ord X 𝒞 k (hk k hk').2 ω (ho.family ω)
    change ((∑ A ∈ tupleSimple ord X 𝒞 k ω, A.deg : ℕ) : ℝ) = _
    rw [he, Vlev]
  have hr (k : ℕ) (hk' : k ∈ K) :
      μ[(fun ω => Real.exp (ν * V k ω)) | history ord k] ≤ᵐ[μ] fun _ => Real.exp (B k) := by
    let V' := weakenSimple (V k) (history_le ho (k + 1))
    let C := classSimple ho X 𝒞 k
    have hclass (p : ℕ) :
        (∀ ω, C p ω ≤ A * DeltaAt X 𝒞 k p) ∧
          μ[(C p : Ω → ℝ) | history ord k] ≤ᵐ[μ]
            fun _ => A * DeltaAt X 𝒞 k p * pieceProbability p := by
      obtain ⟨Φ, hΦ⟩ := hwitness α X 𝒞 k (arityNat p) ((by decide : 1 ≤ 2).trans (hscale p))
      exact class_estimates ho X 𝒞 k p (hk k hk').1 (hk k hk').2 hCw Φ fun lt hlt =>
        let h := hΦ lt hlt
        ⟨h.1, fun ij hij => (h.2.1 ij hij).2.2, h.2.2.2 (hk k hk').1⟩
    have hdecomp (ω : Ω) : V' ω ≤ ∑ p ∈ Finset.range N, arityScale p * C p ω := by
      change V k ω ≤ _
      rw [hV k hk' ω]
      simp only [Vlev, Nat.cast_sum, C, classSimple_apply ho X 𝒞 k _ (hk k hk').2 ω]
      exact weighted_class_bound _ (hN k hk' ω)
    exact round_mgf (history_le ho k) N hA hγ.le hν (DeltaAt X 𝒞 k)
      (DeltaAt_nonneg X 𝒞 k) (fun p _ => (hΔ p).2 k hk') V' C hdecomp
      (fun p ω => by dsimp [C, classSimple]; positivity)
      (fun p _ => (hclass p).1) (fun p _ => (hclass p).2)
  obtain ⟨hi, havg⟩ := combine_mgf (μ := μ) (history ord) (history_mono ord)
    (history_le ho) V ν B K hr
  have he : (fun ω => Real.exp (ν * (Vtot (fun k => ord k ω) X 𝒞 : ℝ))) =
      fun ω => Real.exp (ν * ∑ k ∈ K, V k ω) := by
    funext ω
    congr 2
    unfold Vtot
    push_cast
    exact Finset.sum_congr rfl (fun k hk' => (hV k hk' ω).symm)
  rw [he]
  refine ⟨hi, ?_⟩
  have hlhs : 0 < ∫ ω, Real.exp (ν * ∑ k ∈ K, V k ω) ∂μ := by
    have h₁ : (1 : ℝ) ≤ ∫ ω, Real.exp (ν * ∑ k ∈ K, V k ω) ∂μ := by
      simpa using integral_mono (integrable_const (1 : ℝ)) hi (fun ω =>
        Real.one_le_exp (mul_nonneg hν (Finset.sum_nonneg fun k hk' =>
          hV k hk' ω ▸ Nat.cast_nonneg _)))
    linarith
  have hlog := Real.log_le_log hlhs havg
  rw [Real.log_exp] at hlog
  have hsum : (∑ k ∈ K, B k) ≤
      A * ν * (Cs * Λ) * ((Real.exp 70 + 8) * Real.exp (128 * (A * ν * γ))) := by
    calc
      _ = A * ν * ∑ p ∈ Finset.range N, (∑ k ∈ K, DeltaAt X 𝒞 k p) * arityWeight r p := by
        simp only [B, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ ≤ A * ν * ∑ p ∈ Finset.range N, (Cs * Λ) * arityWeight r p := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hΔ p).1
            (arityWeight_nonneg r p)) (mul_nonneg hA hν)
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (scale_cutoff_bound (by positivity) N) (by positivity)
  have hfinal := final_exp_bound hA hCs.le hΛ hγ hν
    (le_max_left (A * Cs * (Real.exp 70 + 8)) (128 * A + 1)) (le_max_right _ _)
  exact (hlog.trans (hsum.trans hfinal)).trans (le_add_of_nonneg_left (by positivity))
