-- Prove2me | solution 1 for OnlineListLabeling.lemma5_densityWalk
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:12:30.018721+00:00
-- url     : https://prove2.me/submissions/a93d8cb8-3f6e-4fb4-9092-8ab859b9637d

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

open OnlineListLabeling

private theorem foldPreservesCandidate (score : ℕ → ℕ) (P : ℕ → Prop) :
    ∀ (xs : List ℕ) (best : ℕ), P best → (∀ x ∈ xs, P x) →
      P (xs.foldl (fun best x => if score x < score best then x else best) best) := by
  intro xs
  induction xs with
  | nil => intro best hbest _; exact hbest
  | cons x xs ih =>
      intro best hbest hxs
      rw [List.foldl_cons]
      apply ih
      · split
        · exact hxs x (by simp)
        · exact hbest
      · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)

private theorem pivotMem (s : Subproblem) (n : ℕ) (ε : ℝ) (priority : Priority)
    (h : ¬ (s.candidates n ε).length ≤ 4) :
    let cs := s.candidates n ε
    let score := fun j => priority s.level (s.firstRank + j)
    cs.foldl (fun best j => if score j < score best then j else best) (cs.headD 0) ∈ cs := by
  dsimp only
  apply foldPreservesCandidate
  · cases hcs : s.candidates n ε with
    | nil => simp [hcs] at h
    | cons x xs => simp
  · exact fun _ hx => hx

private theorem buildRoot (n : ℕ) (ε : ℝ) (priority : Priority) (fuel : ℕ)
    (s : Subproblem) : (buildZenoTree n ε priority fuel s).root = s := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      rw [buildZenoTree]
      split <;> rfl

private def DensityStep (t : ZenoTree) (n : ℕ) (ε : ℝ)
    (i : ℕ) (path : Fin i → Bool) (q : ℝ) : Prop :=
  ∀ b : Bool,
    let s := t.nodeAt i path
    (t.nodeAt (i + 1) (extendPath path b)).density n =
      if b then s.density n + s.slack n ε * q else s.density n - s.slack n ε * q

private theorem leafStep (s : Subproblem) (n i : ℕ) (ε : ℝ) (path : Fin i → Bool) :
    DensityStep (.leaf s) n ε i path 0 := by
  intro b
  cases i <;> cases b <;> simp [ZenoTree.nodeAt, ZenoTree.root]

private theorem branchRootStep (n : ℕ) (ε : ℝ) (hn : 0 < n)
    (hlog : 0 < Real.sqrt (logCost n)) (s : Subproblem) (l r : ZenoTree) (j : ℕ)
    (hj : j ∈ s.candidates n ε)
    (hlLevel : l.root.level = s.level + 1) (hrLevel : r.root.level = s.level + 1)
    (hlCount : l.root.count = j + 1) (hrCount : r.root.count = s.count - (j + 1))
    (path : Fin 0 → Bool) :
    ∃ q, 0 ≤ q ∧ q ≤ 2 / Real.sqrt (logCost n) ∧
      DensityStep (.branch s (j + 1) l r) n ε 0 path q := by
  let base : ℝ := (n : ℝ) / 2 ^ s.level
  let slack := s.slack n ε
  let k : ℕ := j + 1
  let changeInDensity : ℝ := (2 * (k : ℝ) - (s.count : ℝ)) / base
  have hbase : 0 < base := by dsimp [base]; positivity
  have hδ : 0 < 2 / Real.sqrt (logCost n) := by positivity
  unfold Subproblem.candidates at hj
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  have hk : k ≤ s.count := by dsimp [k]; omega
  have hoff :
      |(k : ℝ) - (s.count : ℝ) / 2| ≤ base * slack / Real.sqrt (logCost n) := by
    apply abs_le.mpr
    push_cast [k]
    constructor <;> linarith only [hj.2.1, hj.2.2]
  have hchange : |changeInDensity| ≤ slack * (2 / Real.sqrt (logCost n)) := by
    dsimp only [changeInDensity]
    rw [abs_div, abs_of_pos hbase,
      show 2 * (k : ℝ) - (s.count : ℝ) = 2 * ((k : ℝ) - (s.count : ℝ) / 2) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ hbase).2
    calc
      2 * |(k : ℝ) - (s.count : ℝ) / 2| ≤
          2 * (base * slack / Real.sqrt (logCost n)) := by linarith
      _ = slack * (2 / Real.sqrt (logCost n)) * base := by ring
  have hs : 0 ≤ slack := by
    by_contra! hneg
    exact (not_lt_of_ge ((abs_nonneg _).trans hchange)) (mul_neg_of_neg_of_pos hneg hδ)
  let q := |changeInDensity| / slack
  have hq : 0 ≤ q := div_nonneg (abs_nonneg _) hs
  have hqjump : slack * q = |changeInDensity| := by
    by_cases hz : slack = 0
    · have hzero : |changeInDensity| = 0 := by
        exact le_antisymm (by simpa only [hz, zero_mul] using hchange) (abs_nonneg _)
      rw [hz, zero_mul, hzero]
    · dsimp only [q]
      field_simp [hz]
  have hqle : q ≤ 2 / Real.sqrt (logCost n) := by
    rcases hs.eq_or_lt with hz | hp
    · simp only [q, ← hz, div_zero]
      exact hδ.le
    · exact (div_le_iff₀ hp).2 (by simpa only [mul_comm] using hchange)
  have hden : (n : ℝ) / 2 ^ (s.level + 1) = base / 2 := by
    rw [pow_succ, div_div]
  have hleft : l.root.density n = s.density n + changeInDensity := by
    unfold Subproblem.density
    rw [hlLevel, hlCount, hden, div_div_eq_mul_div]
    change (k : ℝ) * 2 / base = (s.count : ℝ) / base + changeInDensity
    dsimp only [changeInDensity]
    ring
  have hright : r.root.density n = s.density n - changeInDensity := by
    unfold Subproblem.density
    rw [hrLevel, hrCount, Nat.cast_sub hk, hden, div_div_eq_mul_div]
    change ((s.count : ℝ) - k) * 2 / base = (s.count : ℝ) / base - changeInDensity
    dsimp only [changeInDensity]
    ring
  refine ⟨q, hq, hqle, ?_⟩
  intro b
  have hhead : extendPath path b 0 = b := rfl
  simp only [ZenoTree.nodeAt, ZenoTree.root, hhead]
  change ((if b = decide (r.root.count ≤ l.root.count) then l else r).root).density n =
    if b then s.density n + slack * q else s.density n - slack * q
  rw [hqjump]
  by_cases horder : r.root.count ≤ l.root.count
  · have hcast : ((s.count - k : ℕ) : ℝ) ≤ (k : ℝ) := by
      have hcounts : s.count - k ≤ k := by simpa only [hlCount, hrCount] using horder
      exact_mod_cast hcounts
    rw [Nat.cast_sub hk] at hcast
    have hsign : 0 ≤ changeInDensity := div_nonneg (by linarith) hbase.le
    cases b <;> simp [horder, hleft, hright, abs_of_nonneg hsign]
  · have hcast : (k : ℝ) ≤ ((s.count - k : ℕ) : ℝ) := by
      have hcounts : k ≤ s.count - k := by
        simpa only [hlCount, hrCount] using (lt_of_not_ge horder).le
      exact_mod_cast hcounts
    rw [Nat.cast_sub hk] at hcast
    have hsign : changeInDensity ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hbase.le
    cases b <;> simp [horder, hleft, hright, abs_of_nonpos hsign, sub_eq_add_neg]

private theorem branchLaterStep (s : Subproblem) (k n : ℕ) (l r : ZenoTree) (ε : ℝ)
    (i : ℕ) (path : Fin (i + 1) → Bool) (q : ℝ) :
    DensityStep (.branch s k l r) n ε (i + 1) path q ↔
      DensityStep (if path 0 = decide (r.root.count ≤ l.root.count) then l else r) n ε i
        (fun j => path j.succ) q := by
  have hhead (b : Bool) : extendPath path b 0 = path 0 :=
    Fin.snoc_apply_zero (α := fun _ => Bool) b path
  have htail (b : Bool) : (fun j : Fin (i + 1) => extendPath path b j.succ) =
      extendPath (fun j : Fin i => path j.succ) b := by
    funext j
    induction j using Fin.lastCases with
    | last => simp only [extendPath, Fin.succ_last, Fin.snoc_last]
    | cast j => simp only [extendPath, Fin.succ_castSucc, Fin.snoc_castSucc]
  let child := if path 0 = decide (r.root.count ≤ l.root.count) then l else r
  have hprev : (.branch s k l r : ZenoTree).nodeAt (i + 1) path =
      child.nodeAt i (fun j => path j.succ) := rfl
  have hnext (b : Bool) : (.branch s k l r : ZenoTree).nodeAt (i + 1 + 1) (extendPath path b) =
      child.nodeAt (i + 1) (extendPath (fun j => path j.succ) b) := by
    change (if extendPath path b 0 = decide (r.root.count ≤ l.root.count) then l else r).nodeAt
      (i + 1) (fun j => extendPath path b j.succ) = _
    rw [hhead, htail]
  simp only [DensityStep, hprev, hnext, child]

private theorem buildTreeStep (n : ℕ) (ε : ℝ) (priority : Priority) (hn : 0 < n)
    (hlog : 0 < Real.sqrt (logCost n)) :
    ∀ (fuel : ℕ) (s : Subproblem) (i : ℕ) (path : Fin i → Bool),
      ∃ q, 0 ≤ q ∧ q ≤ 2 / Real.sqrt (logCost n) ∧
        DensityStep (buildZenoTree n ε priority fuel s) n ε i path q := by
  have hδ : 0 ≤ 2 / Real.sqrt (logCost n) := by positivity
  intro fuel
  induction fuel with
  | zero =>
      intro s i path
      exact ⟨0, le_rfl, hδ, leafStep s n i ε path⟩
  | succ fuel ih =>
      intro s i path
      let cs := s.candidates n ε
      let score := fun j => priority s.level (s.firstRank + j)
      let pivot := cs.foldl (fun best j => if score j < score best then j else best) (cs.headD 0)
      let k := pivot + 1
      let width := s.width / 2
      let left : Subproblem := ⟨s.level + 1, s.firstRank, k, s.firstSlot, width⟩
      let right : Subproblem := ⟨s.level + 1, s.firstRank + k, s.count - k,
        s.firstSlot + width, s.width - width⟩
      let l := buildZenoTree n ε priority fuel left
      let r := buildZenoTree n ε priority fuel right
      change ∃ q, 0 ≤ q ∧ q ≤ 2 / Real.sqrt (logCost n) ∧
        DensityStep (if cs.length ≤ 4 then .leaf s else .branch s k l r) n ε i path q
      by_cases hstop : cs.length ≤ 4
      · rw [if_pos hstop]
        exact ⟨0, le_rfl, hδ, leafStep s n i ε path⟩
      · rw [if_neg hstop]
        have hl : l.root = left := buildRoot n ε priority fuel left
        have hr : r.root = right := buildRoot n ε priority fuel right
        cases i with
        | zero =>
            exact branchRootStep n ε hn hlog s l r pivot (pivotMem s n ε priority hstop)
              (by rw [hl]) (by rw [hr]) (by rw [hl]) (by rw [hr]) path
        | succ i =>
            simp only [branchLaterStep]
            by_cases hside : path 0 = decide (r.root.count ≤ l.root.count)
            · rw [if_pos hside]
              exact ih left i _
            · rw [if_neg hside]
              exact ih right i _

private theorem walkOnExtension (radius : ℝ) (choose : Choices) (i : ℕ)
    (path : Fin i → Bool) (b : Bool) :
    let z := zenoWalk 1 radius choose i path
    let jump := margin 1 radius z * choose i path
    zenoWalk 1 radius choose (i + 1) (extendPath path b) =
      if b then z + jump else z - jump := by
  simp [zenoWalk, extendPath]

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ) (p : Priority), n₀ ≤ n →
        0 < ε → ε < 1 → (1 + ε) * (n : ℝ) ≤ m →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ C / Real.sqrt (logCost n) ∧
            ∃ choose : Choices, BoundedChoices δ choose ∧
              ∀ i (path : Fin i → Bool),
                ((zenoTree m n ε p).nodeAt i path).density n = zenoWalk 1 (ε / 2) choose i path := by
  refine ⟨2, by norm_num, 2 ^ 16, by norm_num, ?_⟩
  intro m n ε p hn₀ hε hε' hm
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hn₀
  have hlog : 16 ≤ logCost n := by
    have hnreal : (2 : ℝ) ^ (16 : ℕ) ≤ n := by exact_mod_cast hn₀
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hnreal
    simpa only [logCost, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one, Nat.cast_ofNat] using h
  have hsqrt : 4 ≤ Real.sqrt (logCost n) := Real.le_sqrt_of_sq_le (by linarith)
  have hsqrtpos : 0 < Real.sqrt (logCost n) := by linarith
  let δ := 2 / Real.sqrt (logCost n)
  refine ⟨δ, by dsimp [δ]; positivity, (div_le_iff₀ hsqrtpos).2 (by linarith), le_rfl, ?_⟩
  let t := zenoTree m n ε p
  have hstep (i : ℕ) (path : Fin i → Bool) :
      ∃ q, 0 ≤ q ∧ q ≤ δ ∧ DensityStep t n ε i path q :=
    buildTreeStep n ε p hn hsqrtpos _ _ i path
  let choose : Choices := fun i path => (hstep i path).choose
  have hc (i : ℕ) (path : Fin i → Bool) :
      0 ≤ choose i path ∧ choose i path ≤ δ ∧ DensityStep t n ε i path (choose i path) :=
    (hstep i path).choose_spec
  refine ⟨choose, fun i path => ⟨(hc i path).1, (hc i path).2.1⟩, ?_⟩
  intro i
  induction i with
  | zero =>
      intro path
      change t.root.density n = 1
      have hroot : t.root = ⟨0, 0, n, 0, m⟩ := buildRoot n ε p _ _
      rw [hroot]
      simp [Subproblem.density, Nat.ne_of_gt hn]
  | succ i ih =>
      intro path
      let past : Fin i → Bool := fun j => path j.castSucc
      let b := path (Fin.last i)
      have hpath : extendPath past b = path := Fin.snoc_init_self _
      change (t.nodeAt (i + 1) path).density n = _
      rw [← hpath, (hc i past).2.2 b, walkOnExtension]
      dsimp only [Subproblem.slack]
      rw [ih past]
