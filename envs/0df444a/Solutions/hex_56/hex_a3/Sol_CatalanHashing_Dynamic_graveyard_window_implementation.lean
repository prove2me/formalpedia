-- Prove2me | solution 1 for CatalanHashing.Dynamic.graveyard_window_implementation
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T10:49:50.627046+00:00
-- url     : https://prove2.me/submissions/31f2b79d-fbfa-4824-8bac-1d0e56b98f31

import Theorems.hex_a5.hex_e2.Thm_CatalanHashing_Dynamic_graveyard_buffered_windows

open CatalanHashing.Dynamic MeasureTheory
open scoped NNReal ENNReal

namespace PackedWindow

variable {N w b : ℕ}

private def tagged (b : ℕ) (t : ℕ) (x : Word w) : Cell w (b+2) :=
  (x, BitVec.ofNat (b+2) t)

private def record (b : ℕ) (p : Key w × Value w) : List (Cell w (b+2)) :=
  match p.1.val with
  | [] => []
  | x :: xs => tagged b 1 x :: (xs.map (tagged b 2) ++ p.2.map (tagged b 3))

private def packed (b : ℕ) (S : LiveSet w) := S.flatMap (record b)

private theorem packed_length (b : ℕ) (S : LiveSet w) :
    (packed b S).length = S.volume := by
  induction S with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨⟨xs,hxs⟩,v⟩ := p
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp [packed, record, LiveSet.volume, itemLength] at ih ⊢
      omega

private abbrev Partial (w : ℕ) := List (Word w) × Value w × LiveSet w

/-- Decode right to left. A starting word finishes the current record. -/
private def unpackCell (c : Cell w (b+2)) (s : Partial w) : Partial w :=
  match c.2.toNat with
  | 1 => ([], [], (⟨c.1 :: s.1, by simp⟩, s.2.1) :: s.2.2)
  | 2 => (c.1 :: s.1, s.2)
  | 3 => (s.1, c.1 :: s.2.1, s.2.2)
  | _ => s

private theorem tag_number (b t : ℕ) (ht : t < 4) :
    (BitVec.ofNat (b+2) t).toNat = t := by
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le ht (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ b+2))

private theorem fold_record (b : ℕ) (p : Key w × Value w) (S : LiveSet w) :
    (record b p).foldr unpackCell ([], [], S) = ([], [], p :: S) := by
  have vals (v : Value w) : (v.map (tagged b 3)).foldr unpackCell ([], [], S) = ([], v, S) := by
    induction v with
    | nil => rfl
    | cons x v ih => simp [ih, unpackCell, tagged, tag_number b 3 (by decide)]
  have keys (xs : List (Word w)) (v : Value w) :
      (xs.map (tagged b 2)).foldr unpackCell ([], v, S) = (xs, v, S) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih, unpackCell, tagged, tag_number b 2 (by decide)]
  obtain ⟨⟨xs,hxs⟩,v⟩ := p
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [record, List.foldr_cons, List.foldr_append, vals, keys]
    simp [unpackCell, tagged, tag_number b 1 (by decide)]

private theorem fold_packed (b : ℕ) (S : LiveSet w) :
    (packed b S).foldr unpackCell ([], [], []) = ([], [], S) := by
  induction S with
  | nil => rfl
  | cons p rest ih =>
    change (record b p ++ packed b rest).foldr _ _ = _
    rw [List.foldr_append, ih, fold_record]

private def memory (N b : ℕ) (S : LiveSet w) : Memory N w (b+2) :=
  fun i => ((packed b S)[i.val]?).getD (0,0)

private theorem memory_rows (S : LiveSet w) (fits : S.volume ≤ N) :
    List.ofFn (memory N b S) = packed b S ++ List.replicate (N - S.volume) (0,0) := by
  apply List.ext_getElem
  · simp [packed_length, fits]
  · intro i hi hj
    by_cases h : i < (packed b S).length
    · simp [List.getElem_append_left h, memory, List.getElem?_eq_getElem h]
    · simp [List.getElem_append_right (Nat.le_of_not_gt h), memory,
        List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem decode_memory (S : LiveSet w) (fits : S.volume ≤ N) :
    ((List.ofFn (memory N b S)).foldr unpackCell ([], [], [])).2.2 = S := by
  rw [memory_rows S fits, List.foldr_append]
  have pads (n : ℕ) : (List.replicate n ((0,0) : Cell w (b+2))).foldr unpackCell
      (([], [], []) : Partial w) = ([], [], []) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih]; rfl
  rw [pads, fold_packed]

private def load : List (Fin N) → (List (Cell w b) → Prog N w b) → Prog N w b
  | [], k => k []
  | i :: is, k => .read i fun c => load is (fun cs => k (c :: cs))

private def storeRows (dest : Memory N w b) (ans : Answer w) : List (Fin N) → Prog N w b
  | [] => .halt ans []
  | i :: is => .write i (dest i) (storeRows dest ans is)

private theorem load_exec (ω : Omega w) (M : Memory N w b) (is : List (Fin N))
    (k : List (Cell w b) → Prog N w b) :
    (load is k).exec ω M =
      let o := (k (is.map M)).exec ω M
      { o with touched := is.toFinset ∪ o.touched } := by
  induction is generalizing k with
  | nil => simp [load]
  | cons i is ih => simp [load, Prog.exec, ih]

private theorem store_exec (ω : Omega w) (M dest : Memory N w b) (ans : Answer w)
    (is : List (Fin N)) :
    (storeRows dest ans is).exec ω M =
      ⟨ans, fun i => if i ∈ is then dest i else M i, [], is.toFinset⟩ := by
  induction is generalizing M with
  | nil => simp [storeRows, Prog.exec]
  | cons i is ih =>
    simp only [storeRows, Prog.exec, ih, List.toFinset_cons]
    congr 1
    funext j
    by_cases he : j = i <;> by_cases hm : j ∈ is <;> simp [he, hm, Function.update]

private def answer (S : LiveSet w) : Op w → Answer w
  | .query k => S.lookup k
  | _ => none

private def dictionary (N w b : ℕ) : Dictionary N w (b+2) where
  prog op _ := load (List.finRange N) fun rows =>
    let S := (rows.foldr unpackCell ([], [], [])).2.2
    storeRows (memory N b (S.step op)) (answer S op) (List.finRange N)

private theorem bounded (B : ℕ) : (dictionary N w b).GlobalBounded B := by
  have store_bound (dest : Memory N w (b+2)) (ans : Answer w) (is : List (Fin N)) :
      (storeRows dest ans is).GlobalBounded B := by
    induction is with
    | nil => exact Nat.zero_le _
    | cons _ _ ih => exact ih
  have load_bound (is : List (Fin N)) (k : List (Cell w (b+2)) → Prog N w (b+2))
      (hk : ∀ cs, (k cs).GlobalBounded B) : (load is k).GlobalBounded B := by
    induction is generalizing k with
    | nil => exact hk []
    | cons i is ih => exact fun c => ih _ (fun cs => hk (c::cs))
  exact fun op _ _ => load_bound _ _ (fun _ => store_bound _ _ _)

private theorem step_exec (ω : Omega w) (S : LiveSet w) (h : S.volume ≤ N) (op : Op w) :
    ((dictionary N w b).prog op []).exec ω (memory N b S) =
      ⟨answer S op, memory N b (S.step op), [], Finset.univ⟩ := by
  have allRows : ((List.finRange N).map (memory N b S)) = List.ofFn (memory N b S) := by
    apply List.ext_getElem <;> simp
  have allIdx : (List.finRange N).toFinset = Finset.univ := by ext i; simp
  simp only [dictionary, load_exec, allRows, decode_memory S h, store_exec, allIdx]
  simp

private theorem trace_at (ω : Omega w) (ops : List (Op w)) (S : LiveSet w)
    (fits : ∀ n ≤ ops.length, ((ops.take n).foldl LiveSet.step S).volume ≤ N)
    (i : ℕ) (hi : i < ops.length) :
    ((dictionary N w b).runFrom ω (memory N b S) [] ops)[i]? =
      some (answer ((ops.take i).foldl LiveSet.step S) ops[i], cyclicSpan N Finset.univ) := by
  induction ops generalizing S i with
  | nil => simp at hi
  | cons op ops ih =>
    have hS : S.volume ≤ N := by simpa using fits 0 (Nat.zero_le _)
    simp only [Dictionary.runFrom, step_exec ω S hS op]
    cases i with
    | zero => rfl
    | succ i =>
      apply ih (S.step op) (fun n hn => ?_) i (by simpa using hi)
      simpa using fits (n+1) (by simpa using hn)

private theorem valid_trace {ε : ℝ} (hε : 0 < ε) (σ : List (Op w)) (hv : Valid N ε σ)
    (ω : Omega w) (i : Fin σ.length) :
    ((dictionary N w b).run ω σ)[i.val]? =
      some (answer (liveBefore σ i) σ[i], cyclicSpan N Finset.univ) := by
  have fits (n : ℕ) (hn : n ≤ σ.length) : (liveBefore σ n).volume ≤ N := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have hh := (hv n (by omega)).2
      have bound : (1-ε) * (N : ℝ) ≤ N := by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      exact_mod_cast hh.trans bound
  have init : initialMemory N w (b+2) = memory N b ([] : LiveSet w) := by rfl
  rw [Dictionary.run, init]
  exact trace_at (b := b) ω σ [] fits i i.isLt

private theorem budget_floor {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (S : LiveSet w)
    (op : Op w) (ok : OpAdmissible S op) : 1 / ε ≤ budget ε δ S op := by
  have one (k : Key w) (v : Value w) : (1 : ℝ) ≤ itemLength k v := by
    have hk := List.length_pos_iff.mpr k.property
    exact_mod_cast (show 1 ≤ k.val.length + v.length by omega)
  have upd (k : Key w) (v : Value w) :
      (1 : ℝ) ≤ itemLength k v * logC (itemLength k v) ^ (1+δ) :=
    one_le_mul_of_one_le_of_one_le (one k v)
      (Real.one_le_rpow (le_max_left _ _) (by linarith))
  cases op with
  | query k =>
    cases h : S.lookup k with
    | none => simp [budget,h]
    | some v => exact (by simpa [budget,h] using div_le_div_of_nonneg_right (one k v) hε.le)
  | insert k v => exact div_le_div_of_nonneg_right (upd k v) hε.le
  | delete k =>
    cases h : S.lookup k with
    | none => simp [OpAdmissible,h] at ok
    | some v => simpa [budget,h] using div_le_div_of_nonneg_right (upd k v) hε.le

private theorem span_bound (hN : 1 ≤ N) : cyclicSpan N Finset.univ ≤ N := by
  unfold cyclicSpan
  split
  · exact Nat.zero_le _
  · exact Nat.sInf_le ⟨⟨0,hN⟩, fun _ _ => Nat.mod_lt _ hN⟩

private theorem small_slack {ε δ : ℝ} {L : ℕ} (hN : 1 ≤ N) (hε : 0 < ε) (hδ : 0 < δ)
    (small : ε * N ≤ L) (σ : List (Op w)) (hv : Valid N ε σ) :
    let D := dictionary N w b
    (∀ i : Fin σ.length, Measurable (fun ω => (D.scanAt σ ω i : ℝ≥0∞))) ∧
    (∀ᵐ ω ∂(omegaMeasure w), D.Correct σ ω) ∧
    ∀ I : Finset (Fin σ.length),
      (∫⁻ ω, ∑ i ∈ I, (D.scanAt σ ω i : ℝ≥0∞) ∂(omegaMeasure w)) ≤
        (L : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
  let _ : IsProbabilityMeasure (omegaMeasure w) := by unfold omegaMeasure; infer_instance
  let span := cyclicSpan N Finset.univ
  have scan (i : Fin σ.length) (ω : Omega w) : (dictionary N w b).scanAt σ ω i = span := by
    simp [Dictionary.scanAt, valid_trace (b := b) hε σ hv ω i, span]
  dsimp only
  constructor
  · intro i
    simp_rw [scan]
    exact measurable_const
  constructor
  · apply Filter.Eventually.of_forall
    intro ω i hi k hquery
    have trace := valid_trace (b := b) hε σ hv ω ⟨i, hi⟩
    change ((dictionary N w b).run ω σ)[i]? =
      some (answer (liveBefore σ i) σ[i], span) at trace
    simp [trace, hquery, answer]
  · intro I
    have per (i : Fin σ.length) :
        (span : ℝ≥0∞) ≤ (L : ℝ≥0∞) * ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
      have hn : (N : ℝ) ≤ L / ε := (le_div_iff₀ hε).mpr (by rwa [mul_comm])
      have hr : (span : ℝ) ≤ L * budget ε δ (liveBefore σ i) σ[i] := calc
        (span : ℝ) ≤ N := by exact_mod_cast span_bound hN
        _ ≤ L / ε := hn
        _ = L * (1 / ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (budget_floor hε hδ _ _ (hv i i.isLt).1) (by positivity)
      simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg L)]
        using ENNReal.ofReal_le_ofReal hr
    simp_rw [scan]
    rw [lintegral_const, measure_univ, mul_one, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => per i

/-- Clamp the prefix counter to the interior of one bucket. Its increments
on ordinary operations equal their charged words, and its range has width T-1. -/
private theorem window_volume (σ : List (Op w)) {T : ℕ} (hT : 0 < T) (e : ℕ) :
    (∑ i ∈ windowIndices T σ e, σ[i].rebuildWords) < T := by
  let p := rebuildPrefix σ
  let f (n : ℕ) := min (T-1) (p n - e*T)
  have pm : Monotone p := monotone_nat_of_le_succ fun i => by
    simp [p, rebuildPrefix, Finset.sum_range_succ]
  have fm : Monotone f := fun _ _ h => min_le_min_left _ (Nat.sub_le_sub_right (pm h) _)
  have inside (n : ℕ) (hn : rebuildEpoch T σ n = e) :
      e*T ≤ p n ∧ p n - e*T < T := by
    change p n / T = e at hn
    have hh := Nat.mod_add_div (p n) T
    rw [hn, Nat.mul_comm T e] at hh
    have hr := Nat.mod_lt (p n) hT
    omega
  have increment (i : Fin σ.length) (hi : i ∈ windowIndices T σ e) :
      σ[i].rebuildWords = f (i.val+1) - f i.val := by
    obtain ⟨h,h₀⟩ := Finset.mem_filter.mp hi
    have heq := (Finset.mem_filter.mp h).2
    obtain ⟨hl,hr⟩ := inside _ h₀
    obtain ⟨hl',hr'⟩ := inside _ (heq.symm.trans h₀)
    have step : p (i.val+1) = p i.val + σ[i].rebuildWords := by
      simp [p, rebuildPrefix, Finset.sum_range_succ]
    have before : f i.val = p i.val - e*T := min_eq_right (by omega)
    have after : f (i.val+1) = p (i.val+1) - e*T := min_eq_right (by omega)
    rw [before, after]
    omega
  calc
    _ = ∑ i ∈ windowIndices T σ e, (f (i.val+1) - f i.val) := Finset.sum_congr rfl increment
    _ ≤ ∑ i : Fin σ.length, (f (i.val+1) - f i.val) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = f σ.length - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i), Finset.sum_range_tsub fm]
    _ ≤ T-1 := (Nat.sub_le _ _).trans (min_le_left _ _)
    _ < T := by omega

end PackedWindow

theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 0 < L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
        ∃ D : Dictionary N w b, D.GlobalBounded (globalAllowance N cg) ∧
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ i : Fin σ.length, Measurable (fun ω => (D.scanAt σ ω i : ℝ≥0∞))) ∧
            (∀ᵐ ω ∂(omegaMeasure w), D.Correct σ ω) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε * N / L⌉₊ σ e
              (∫⁻ ω, ∑ i ∈ I, (D.scanAt σ ω i : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
  intro δ hδ
  obtain ⟨A,L,cw,b,cg,hL,build⟩ := graveyard_buffered_windows δ hδ
  let C := max A (L : ℝ≥0)
  refine ⟨C,L,cw,b+2,cg,hL,?_⟩
  intro N hN ε hε hhalf w hw
  by_cases small : ε * N ≤ (L : ℝ)
  · refine ⟨PackedWindow.dictionary N w b, PackedWindow.bounded _, ?_⟩
    intro σ hv
    obtain ⟨hm,hc,hs⟩ := PackedWindow.small_slack (b := b) hN hε hδ small σ hv
    refine ⟨hm,hc,fun e => (hs _).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ bot_le
    exact_mod_cast (le_max_right A (L : ℝ≥0))
  · obtain ⟨D,hspace,hrun⟩ := build N hN ε hε hhalf (lt_of_not_ge small) w hw
    refine ⟨D,hspace,?_⟩
    intro σ hv
    obtain ⟨hm,hc,hs⟩ := hrun σ hv
    refine ⟨hm,hc,?_⟩
    intro e
    have hT : 0 < ⌈ε * N / L⌉₊ := Nat.ceil_pos.mpr (by positivity)
    refine (hs e (PackedWindow.window_volume σ hT e)).trans ?_
    apply mul_le_mul_of_nonneg_right _ bot_le
    exact_mod_cast (le_max_left A (L : ℝ≥0))
