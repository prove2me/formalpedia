-- Prove2me | solution 1 for OnlineListLabeling.lemma6_levelInverseMargin
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:17:11.83617+00:00
-- url     : https://prove2.me/submissions/1d5a1e84-2ff6-49b8-8774-bc7291c0a795

import Theorems.hex_54.hex_c9.Thm_OnlineListLabeling_lemma5_densityWalk
import Theorems.hex_c6.hex_ec.Thm_OnlineListLabeling_proposition4_intervalInverseMargin

open OnlineListLabeling

private theorem walkInterior (center radius δ : ℝ) (choose : Choices)
    (hr : 0 < radius) (hδ : δ ≤ 1 / 2) (hc : BoundedChoices δ choose) :
    ∀ i (path : Fin i → Bool), |zenoWalk center radius choose i path - center| < radius := by
  intro i
  induction i with
  | zero =>
      intro path
      simpa [zenoWalk] using hr
  | succ i ih =>
      intro path
      let past : Fin i → Bool := fun j => path j.castSucc
      let z := zenoWalk center radius choose i past
      let room := radius - |z - center|
      let jump := room * choose i past
      have hz : |z - center| < radius := ih past
      have hroom : 0 < room := sub_pos.mpr hz
      have hq := hc i past
      have hj : 0 ≤ jump := mul_nonneg hroom.le hq.1
      have hjlt : jump < room := by
        calc
          jump < room * 1 := mul_lt_mul_of_pos_left (by linarith [hq.2]) hroom
          _ = room := mul_one _
      have hsum : |z - center| + |jump| < radius := by
        rw [abs_of_nonneg hj]
        dsimp only [room] at hjlt
        linarith
      rw [zenoWalk]
      change |(if path (Fin.last i) then z + jump else z - jump) - center| < radius
      split_ifs
      · rw [show z + jump - center = (z - center) + jump by ring]
        exact (abs_add_le _ _).trans_lt hsum
      · rw [show z - jump - center = (z - center) + -jump by ring]
        exact (abs_add_le _ _).trans_lt (by simpa only [abs_neg] using hsum)

private theorem nodeAtCons (s : Subproblem) (k : ℕ) (l r : ZenoTree)
    (i : ℕ) (path : Fin i → Bool) (b : Bool) :
    (.branch s k l r : ZenoTree).nodeAt (i + 1) (Fin.cons b path) =
      (if b = decide (r.root.count ≤ l.root.count) then l else r).nodeAt i path := by
  simp only [ZenoTree.nodeAt, Fin.cons_zero, Fin.cons_succ]

private theorem levelNodeHasPath (t : ZenoTree) (i : ℕ) (s : Subproblem)
    (hs : s ∈ t.levelNodes i) : ∃ path, t.nodeAt i path = s := by
  induction i generalizing t with
  | zero =>
      exact ⟨fun j => Fin.elim0 j, by simpa [ZenoTree.levelNodes, ZenoTree.nodeAt, eq_comm] using hs⟩
  | succ i ih =>
      cases t with
      | leaf root => simp [ZenoTree.levelNodes] at hs
      | branch root k l r =>
          simp only [ZenoTree.levelNodes, List.mem_append] at hs
          let b := decide (r.root.count ≤ l.root.count)
          rcases hs with hl | hr
          · obtain ⟨path, hp⟩ := ih l hl
            exact ⟨Fin.cons b path, by rw [nodeAtCons, if_pos (show b = _ from rfl), hp]⟩
          · obtain ⟨path, hp⟩ := ih r hr
            have hb : (!b) ≠ b := by cases b <;> decide
            exact ⟨Fin.cons (!b) path, by rw [nodeAtCons, if_neg hb, hp]⟩

private theorem buildRoot (n : ℕ) (ε : ℝ) (priority : Priority) (fuel : ℕ)
    (s : Subproblem) : (buildZenoTree n ε priority fuel s).root = s := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      rw [buildZenoTree]
      split <;> rfl

private theorem buildNodesLevel (n : ℕ) (ε : ℝ) (priority : Priority) :
    ∀ (fuel : ℕ) (s : Subproblem) (i : ℕ) (x : Subproblem),
      x ∈ (buildZenoTree n ε priority fuel s).levelNodes i → x.level = s.level + i := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i x hx
      cases i <;> simp_all [buildZenoTree, ZenoTree.levelNodes, ZenoTree.root]
  | succ fuel ih =>
      intro s i x hx
      cases i with
      | zero =>
          simp only [ZenoTree.levelNodes, buildRoot, List.mem_singleton] at hx
          simp [hx]
      | succ i =>
          rw [buildZenoTree] at hx
          split at hx
          · simp [ZenoTree.levelNodes] at hx
          · simp only [ZenoTree.levelNodes, List.mem_append] at hx
            rcases hx with hl | hr
            · have level := ih _ i x hl
              change x.level = s.level + 1 + i at level
              omega
            · have level := ih _ i x hr
              change x.level = s.level + 1 + i at level
              omega

private theorem branchPathSum (f : Subproblem → ℝ) (s : Subproblem) (k i : ℕ)
    (l r : ZenoTree) :
    (∑ path : Fin (i + 1) → Bool, f ((.branch s k l r : ZenoTree).nodeAt (i + 1) path)) =
      (∑ path : Fin i → Bool, f (l.nodeAt i path)) +
        ∑ path : Fin i → Bool, f (r.nodeAt i path) := by
  let e : Bool × (Fin i → Bool) ≃ (Fin (i + 1) → Bool) :=
    Fin.consEquiv (fun _ => Bool)
  let g := fun path : Fin (i + 1) → Bool => f ((.branch s k l r : ZenoTree).nodeAt (i + 1) path)
  change (∑ path, g path) = _
  have he : (∑ path, g path) = ∑ bp : Bool × (Fin i → Bool), g (e bp) :=
    (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [he, Fintype.sum_prod_type, show (Finset.univ : Finset Bool) = {true, false} by decide,
    Finset.sum_pair (by decide)]
  change (∑ path, f ((.branch s k l r : ZenoTree).nodeAt (i + 1) (Fin.cons true path))) +
    (∑ path, f ((.branch s k l r : ZenoTree).nodeAt (i + 1) (Fin.cons false path))) = _
  simp only [nodeAtCons]
  by_cases h : r.root.count ≤ l.root.count
  · simp [h]
  · simp [h, add_comm]

private theorem levelSumLePathSum (f : Subproblem → ℝ) (t : ZenoTree) (i : ℕ)
    (hnonneg : ∀ path, 0 ≤ f (t.nodeAt i path)) :
    ((t.levelNodes i).map f).sum ≤ ∑ path : Fin i → Bool, f (t.nodeAt i path) := by
  induction i generalizing t with
  | zero => simp [ZenoTree.levelNodes, ZenoTree.nodeAt]
  | succ i ih =>
      cases t with
      | leaf s =>
          simp only [ZenoTree.levelNodes, List.map_nil, List.sum_nil]
          exact Finset.sum_nonneg fun path _ => hnonneg path
      | branch s k l r =>
          let b := decide (r.root.count ≤ l.root.count)
          have hl (path : Fin i → Bool) : 0 ≤ f (l.nodeAt i path) := by
            have h := hnonneg (Fin.cons b path)
            rwa [nodeAtCons, if_pos (show b = _ from rfl)] at h
          have hr (path : Fin i → Bool) : 0 ≤ f (r.nodeAt i path) := by
            have hb : (!b) ≠ b := by cases b <;> decide
            have h := hnonneg (Fin.cons (!b) path)
            rwa [nodeAtCons, if_neg hb] at h
          rw [branchPathSum]
          simpa only [ZenoTree.levelNodes, List.map_append, List.sum_append] using
            add_le_add (ih l hl) (ih r hr)

private theorem depthLeLog (n i : ℕ) (hn : 0 < n) (s : Subproblem)
    (hlevel : s.level = i) (hpos : 0 < s.density n) (hupper : s.density n ≤ 2) :
    (i : ℝ) ≤ 1 + logCost n := by
  have hcount : 0 < s.count := by
    by_contra! h
    have hzero : s.count = 0 := by omega
    simp [Subproblem.density, hzero] at hpos
  have hone : 1 ≤ (s.count : ℝ) := by exact_mod_cast hcount
  have hden : 0 < (n : ℝ) / 2 ^ i := by positivity
  have hpow : 0 < (2 : ℝ) ^ i := by positivity
  rw [Subproblem.density, hlevel] at hupper
  have hc := hone.trans ((div_le_iff₀ hden).1 hupper)
  rw [← mul_div_assoc] at hc
  have hp : (2 : ℝ) ^ i ≤ 2 * (n : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ hpow).1 hc
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.logb_le_logb_of_le hbase hpow hp
  rw [Real.logb_pow, Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hnreal.ne',
    Real.logb_self_eq_one hbase, mul_one] at h
  exact h

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ) (p : Priority), n₀ ≤ n →
        0 < ε → ε < 1 → (1 + ε) * (n : ℝ) ≤ m → ∀ i : ℕ,
          (((zenoTree m n ε p).levelNodes i).map fun s => (s.slack n ε)⁻¹).sum /
            (2 : ℝ) ^ i ≤ C / ε := by
  obtain ⟨A, hA, n₀, hn₀, hwalk⟩ := lemma5_densityWalk
  obtain ⟨B, hB, hmean⟩ := proposition4_intervalInverseMargin (2 * A ^ 2) (by positivity)
  refine ⟨2 * B, by positivity, n₀, hn₀, ?_⟩
  intro m n ε p hn hε hε' hcapacity i
  let t := zenoTree m n ε p
  obtain ⟨δ, hδ, hhalf, hδmax, choose, hc, hdensity⟩ := hwalk m n ε p hn hε hε' hcapacity
  have hn2 : 2 ≤ n := hn₀.trans hn
  have hnpos : 0 < n := by omega
  have hlog : 1 ≤ logCost n := by
    have hn2real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hbase : (1 : ℝ) < 2 := by norm_num
    have h := Real.logb_le_logb_of_le hbase (by norm_num : (0 : ℝ) < 2) hn2real
    rwa [Real.logb_self_eq_one hbase] at h
  have hlogpos : 0 < logCost n := by linarith
  have hεhalf : 0 < ε / 2 := by positivity
  have hinterior (path : Fin i → Bool) : |(t.nodeAt i path).density n - 1| < ε / 2 := by
    change |((zenoTree m n ε p).nodeAt i path).density n - 1| < ε / 2
    rw [hdensity i path]
    exact walkInterior 1 (ε / 2) δ choose hεhalf hhalf hc i path
  change (((t.levelNodes i).map fun s => (s.slack n ε)⁻¹).sum / (2 : ℝ) ^ i) ≤ 2 * B / ε
  by_cases hempty : t.levelNodes i = []
  · simp [hempty, div_nonneg (by positivity : 0 ≤ 2 * B) hε.le]
  obtain ⟨s, hs⟩ : ∃ s, s ∈ t.levelNodes i := by
    cases hlist : t.levelNodes i with
    | nil => exact (hempty hlist).elim
    | cons s ss => exact ⟨s, by simp⟩
  obtain ⟨path, hpath⟩ := levelNodeHasPath t i s hs
  have hslevel : s.level = i := by
    have h := buildNodesLevel n ε p (Nat.log2 m + 1) (⟨0, 0, n, 0, m⟩ : Subproblem) i s hs
    simpa using h
  have hd := hinterior path
  rw [hpath] at hd
  have hidepth : (i : ℝ) ≤ 2 * logCost n := by
    have hpos : 0 < s.density n := by linarith [(abs_lt.mp hd).1]
    have hupper : s.density n ≤ 2 := by linarith [(abs_lt.mp hd).2]
    linarith [depthLeLog n i hnpos s hslevel hpos hupper]
  have hbudget : (i : ℝ) * δ ^ 2 ≤ 2 * A ^ 2 := by
    calc
      (i : ℝ) * δ ^ 2 ≤ (2 * logCost n) * (A / Real.sqrt (logCost n)) ^ 2 :=
        mul_le_mul hidepth (pow_le_pow_left₀ hδ.le hδmax 2) (sq_nonneg _) (by positivity)
      _ = 2 * A ^ 2 := by
        rw [div_pow, Real.sq_sqrt hlogpos.le]
        field_simp
  let f := fun s : Subproblem => (s.slack n ε)⁻¹
  have hf (path : Fin i → Bool) : 0 ≤ f (t.nodeAt i path) :=
    inv_nonneg.mpr (sub_nonneg.mpr (hinterior path).le)
  have hscaled :
      (∑ path : Fin i → Bool, f (t.nodeAt i path)) / (2 : ℝ) ^ i =
        inverseMarginMean 1 (ε / 2) choose i := by
    unfold inverseMarginMean mean
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    apply Finset.sum_congr rfl
    intro path _
    change (margin 1 (ε / 2) (((zenoTree m n ε p).nodeAt i path).density n))⁻¹ = _
    rw [hdensity]
  calc
    _ ≤ (∑ path : Fin i → Bool, f (t.nodeAt i path)) / (2 : ℝ) ^ i :=
      div_le_div_of_nonneg_right (levelSumLePathSum f t i hf) (by positivity)
    _ = inverseMarginMean 1 (ε / 2) choose i := hscaled
    _ ≤ B / (ε / 2) := hmean 1 (ε / 2) δ i hεhalf hδ hhalf hbudget choose hc
    _ = 2 * B / ε := by rw [div_div_eq_mul_div, mul_comm B]
