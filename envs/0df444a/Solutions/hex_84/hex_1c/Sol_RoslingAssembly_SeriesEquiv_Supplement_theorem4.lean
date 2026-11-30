-- Prove2me | solution 1 for RoslingAssembly.SeriesEquiv.Supplement.theorem4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T08:07:32.252676+00:00
-- url     : https://prove2.me/submissions/c641350e-217c-4792-bd4d-82442d3a436e

import Definitions.hex_d9.hex_31.Def_RoslingAssembly_SeriesEquiv_Supplement_Criterion

open RoslingAssembly
open RoslingAssembly.SeriesEquiv
open RoslingAssembly.SeriesEquiv.Supplement

open MeasureTheory
set_option maxHeartbeats 0

theorem solution :
    (∀ (S : Model) [IsProbabilityMeasure S.ν] (x0 : InitialPositions),
      Standing S x0 →
      (∃ i ∈ Finset.Icc 1 S.N,
        weightedHolding S i + ∑ k ∈ allPredecessors S i, weightedHolding S k < 0) →
      ∀ C : ℝ, ∃ σ : Policy, S.Feasible x0 σ ∧
        ∃ d : EReal, HasCriterion S σ d ∧ d < (C : EReal)) ∧
    ¬ (∀ (S : Model) [IsProbabilityMeasure S.ν] (x0 : InitialPositions),
      Standing S x0 →
      (∀ j ∈ Finset.Icc 1 S.N,
        0 ≤ weightedHolding S j + ∑ k ∈ allPredecessors S j, weightedHolding S k) →
      ∀ i ∈ Finset.Icc 1 S.N,
        weightedHolding S i + ∑ k ∈ allPredecessors S i, weightedHolding S k = 0 →
        ∃ π : Policy, CriterionOptimal S x0 π ∧
          ∀ t ≥ S.M S.N - S.M (S.succ i) + 1, ∀ B : ℝ,
            0 < (Measure.infinitePi fun _ : ℕ => S.ν)
              {ω | B < S.pos x0 π ω i t (S.lead i)}) ∧
    (∀ (S : Model) [IsProbabilityMeasure S.ν] (x0 : InitialPositions),
      Standing S x0 →
      (∀ j ∈ Finset.Icc 1 S.N,
        0 < weightedHolding S j + ∑ k ∈ allPredecessors S j, weightedHolding S k) →
      ¬ (∑ j ∈ Finset.Icc 1 S.N, weightedHolding S j) < S.p + S.H1 →
      ∃ π : Policy, CriterionOptimal S x0 π ∧
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => S.ν),
          ∀ i ∈ Finset.Icc 1 S.N, ∀ t ≥ 1, ∃ k ∈ Finset.Icc 1 S.N,
            ∑ s ∈ Finset.Icc 1 t, (decision π ω i s - S.pos x0 π ω i s 1) ≤
              x0 k 1 - x0 i 1) := by
                have TREE : ∀ S : Model, S.ValidTree →
                    (S.M 0 = 0 ∧ S.succ 1 = 0 ∧ 1 ∈ Finset.Icc 1 S.N) ∧
                    (∀ i ∈ Finset.Icc 1 S.N, S.M i = S.lead i + S.M (S.succ i)) ∧
                    (∀ w u : ℕ → ℝ,
                      (∀ i ∈ Finset.Icc 1 S.N, 0 ≤ w i + ∑ k ∈ allPredecessors S i, w k) →
                      (∀ i ∈ Finset.Icc 1 S.N, ∀ k ∈ S.predecessors i, u i ≤ u k) →
                      ∀ r ∈ Finset.Icc 1 S.N,
                        (w r + ∑ k ∈ allPredecessors S r, w k) * u r ≤
                          w r * u r + ∑ k ∈ allPredecessors S r, w k * u k) ∧
                    (∀ f : ℕ → ℝ, f 1 + ∑ k ∈ allPredecessors S 1, f k = ∑ k ∈ Finset.Icc 1 S.N, f k) ∧
                    (∀ r ∈ Finset.Icc 1 S.N, r ∉ allPredecessors S r ∧
                      ∀ i, (i = r ∨ i ∈ allPredecessors S r) →
                        ∀ k ∈ S.predecessors i, k ∈ allPredecessors S r) := by
                  intro S hV
                  obtain ⟨hN, hs1, hs, -⟩ := hV
                  have hit0 : ∀ n, S.succStop^[n] 0 = 0 := by
                    intro n
                    induction n with
                    | zero => rfl
                    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [Model.succStop]
                  have hst : ∀ i, 1 ≤ i → S.succStop i = S.succ i := by
                    intro i hi; simp [Model.succStop, show i ≠ 0 by omega]
                  have hlt : ∀ i, i ≤ S.N → S.succStop i ≤ i - 1 := by
                    intro i hi
                    rcases Nat.eq_zero_or_pos i with h0 | h0
                    · subst h0; simp [Model.succStop]
                    · rw [hst i h0]
                      by_cases h1 : i = 1
                      · subst h1; rw [hs1]
                      · have := (hs i (Finset.mem_Icc.2 ⟨by omega, hi⟩)).2
                        omega
                  have hit : ∀ n i, i ≤ S.N → S.succStop^[n] i ≤ i - n := by
                    intro n i hi
                    induction n with
                    | zero => simp
                    | succ n ih =>
                      rw [Function.iterate_succ_apply']
                      have := hlt _ (le_trans ih (by omega))
                      omega
                  have hmem : ∀ i, i ≤ S.N → ∀ j, j ∈ S.successors i ↔
                      1 ≤ j ∧ j ≤ S.N ∧ ∃ n, S.succStop^[n+1] i = j := by
                    intro i hi j
                    simp only [Model.successors, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_singleton,
                      Finset.mem_Icc]
                    constructor
                    · rintro ⟨⟨n, hn, rfl⟩, h1, h2⟩
                      refine ⟨h1, h2, n - 1, ?_⟩
                      congr 1
                      rw [show n - 1 + 1 = n by omega]
                    · rintro ⟨h1, h2, n, rfl⟩
                      refine ⟨⟨n+1, ⟨by omega, ?_⟩, rfl⟩, h1, h2⟩
                      have := hit (n+1) i hi
                      omega
                  have hall : ∀ r j, j ∈ allPredecessors S r ↔
                      1 ≤ j ∧ j ≤ S.N ∧ 1 ≤ r ∧ r ≤ S.N ∧ ∃ n, S.succStop^[n+1] j = r := by
                    intro r j
                    simp only [allPredecessors, Finset.mem_filter, Finset.mem_Icc]
                    constructor
                    · rintro ⟨⟨a, b⟩, c⟩
                      obtain ⟨d, e, f⟩ := (hmem j b r).1 c
                      exact ⟨a, b, d, e, f⟩
                    · rintro ⟨a, b, c⟩
                      exact ⟨⟨a, b⟩, (hmem j b r).2 c⟩
                  have hpred : ∀ r j, j ∈ S.predecessors r ↔ 1 ≤ j ∧ j ≤ S.N ∧ S.succ j = r := by
                    intro r j
                    simp only [Model.predecessors, Finset.mem_filter, Finset.mem_Icc, and_assoc]
                  have hnot : ∀ r, r ∉ allPredecessors S r := by
                    intro r h
                    obtain ⟨h1, h2, -, -, n, hn⟩ := (hall r r).1 h
                    have := hit (n+1) r h2
                    omega
                  have hins : ∀ r, 1 ≤ r → r ≤ S.N → ∀ j, j ∈ insert r (allPredecessors S r) ↔
                      1 ≤ j ∧ j ≤ S.N ∧ ∃ n, S.succStop^[n] j = r := by
                    intro r h1 h2 j
                    rw [Finset.mem_insert, hall]
                    constructor
                    · rintro (rfl | ⟨a, b, -, -, n, hn⟩)
                      · exact ⟨h1, h2, 0, rfl⟩
                      · exact ⟨a, b, n+1, hn⟩
                    · rintro ⟨a, b, n, hn⟩
                      rcases n with _ | n
                      · left; exact hn
                      · right; exact ⟨a, b, h1, h2, n, hn⟩
                  have hdec : ∀ r, 1 ≤ r → r ≤ S.N → allPredecessors S r =
                      (S.predecessors r).biUnion (fun k => insert k (allPredecessors S k)) := by
                    intro r h1 h2
                    ext j
                    rw [Finset.mem_biUnion, hall]
                    constructor
                    · rintro ⟨a, b, -, -, n, hn⟩
                      refine ⟨S.succStop^[n] j, ?_, ?_⟩
                      · rw [Function.iterate_succ_apply'] at hn
                        have hk1 : 1 ≤ S.succStop^[n] j := by
                          by_contra hc
                          rw [show S.succStop^[n] j = 0 by omega] at hn
                          simp [Model.succStop] at hn
                          omega
                        have := hit n j b
                        rw [hpred]
                        refine ⟨hk1, by omega, ?_⟩
                        rw [← hst _ hk1, hn]
                      · have hk1 : 1 ≤ S.succStop^[n] j := by
                          by_contra hc
                          rw [Function.iterate_succ_apply', show S.succStop^[n] j = 0 by omega] at hn
                          simp [Model.succStop] at hn
                          omega
                        have := hit n j b
                        rw [hins _ hk1 (by omega)]
                        exact ⟨a, b, n, rfl⟩
                    · rintro ⟨k, hk, hj⟩
                      obtain ⟨k1, k2, k3⟩ := (hpred r k).1 hk
                      obtain ⟨a, b, n, hn⟩ := (hins k k1 k2 j).1 hj
                      refine ⟨a, b, h1, h2, n, ?_⟩
                      rw [Function.iterate_succ_apply', hn, hst k k1, k3]
                  have hkey : ∀ r, 1 ≤ r → ∀ k ∈ S.predecessors r, ∀ k' ∈ S.predecessors r, ∀ j a d,
                      S.succStop^[a] j = k → S.succStop^[a + (d+1)] j = k' → False := by
                    intro r hr k hk k' hk' j a d ha hb
                    obtain ⟨k1, k2, k3⟩ := (hpred r k).1 hk
                    obtain ⟨k1', k2', k3'⟩ := (hpred r k').1 hk'
                    rw [show a + (d+1) = (d + 1) + a by omega, Function.iterate_add_apply, ha,
                      Function.iterate_succ_apply, hst k k1, k3] at hb
                    have h1 := hlt k' k2'
                    rw [hst k' k1', k3'] at h1
                    have h2 := hit d r (by omega)
                    omega
                  have hsum : ∀ (f : ℕ → ℝ) r, 1 ≤ r → r ≤ S.N → ∑ j ∈ allPredecessors S r, f j =
                      ∑ k ∈ S.predecessors r, (f k + ∑ j ∈ allPredecessors S k, f j) := by
                    intro f r h1 h2
                    rw [hdec r h1 h2, Finset.sum_biUnion]
                    · refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Finset.sum_insert (hnot k)]
                    · intro k hk k' hk' hne
                      rw [Function.onFun, Finset.disjoint_left]
                      intro j hj hj'
                      obtain ⟨k1, k2, k3⟩ := (hpred r k).1 hk
                      obtain ⟨k1', k2', k3'⟩ := (hpred r k').1 hk'
                      obtain ⟨-, -, n, hn⟩ := (hins k k1 k2 j).1 hj
                      obtain ⟨-, -, n', hn'⟩ := (hins k' k1' k2' j).1 hj'
                      rcases lt_trichotomy n n' with h | h | h
                      · obtain ⟨d, rfl⟩ : ∃ d, n' = n + (d+1) := ⟨n' - n - 1, by omega⟩
                        exact hkey r h1 k hk k' hk' j n d hn hn'
                      · subst h; exact hne (hn.symm.trans hn')
                      · obtain ⟨d, rfl⟩ : ∃ d, n = n' + (d+1) := ⟨n - n' - 1, by omega⟩
                        exact hkey r h1 k' hk' k hk j n' d hn' hn
                  have hM0 : S.M 0 = 0 := by simp [Model.M]
                  refine ⟨⟨hM0, hs1, Finset.mem_Icc.2 ⟨le_rfl, hN⟩⟩, ?_, ?_, ?_, ?_⟩
                  · intro i hi
                    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
                    have hl := hlt i h2
                    rw [hst i h1] at hl
                    by_cases h0 : S.succ i = 0
                    · have : S.successors i = ∅ := by
                        ext j
                        rw [hmem i h2]
                        simp only [Finset.notMem_empty, iff_false]
                        rintro ⟨a, b, n, hn⟩
                        rw [Function.iterate_succ_apply, hst i h1, h0, hit0] at hn
                        omega
                      rw [h0, hM0]
                      simp [Model.M, this, show i ≠ 0 by omega]
                    · have hni : S.succ i ∉ S.successors (S.succ i) := by
                        rw [hmem _ (by omega)]
                        rintro ⟨a, b, n, hn⟩
                        have := hit (n+1) (S.succ i) (by omega)
                        omega
                      have : S.successors i = insert (S.succ i) (S.successors (S.succ i)) := by
                        ext j
                        rw [Finset.mem_insert, hmem i h2, hmem _ (by omega)]
                        constructor
                        · rintro ⟨a, b, n, hn⟩
                          rw [Function.iterate_succ_apply, hst i h1] at hn
                          rcases n with _ | n
                          · left; exact hn.symm
                          · right; exact ⟨a, b, n, hn⟩
                        · rintro (rfl | ⟨a, b, n, hn⟩)
                          · exact ⟨by omega, by omega, 0, hst i h1⟩
                          · refine ⟨a, b, n+1, ?_⟩
                            rw [Function.iterate_succ_apply, hst i h1]; exact hn
                      simp only [Model.M, show i ≠ 0 by omega, h0, if_false, this, Finset.sum_insert hni]
                  · intro w u hw hu
                    have main : ∀ m r, 1 ≤ r → r ≤ S.N → S.N - r = m →
                        (w r + ∑ k ∈ allPredecessors S r, w k) * u r ≤
                          w r * u r + ∑ k ∈ allPredecessors S r, w k * u k := by
                      intro m
                      induction m using Nat.strong_induction_on with
                      | _ m ih =>
                        intro r h1 h2 hm
                        rw [hsum w r h1 h2, hsum (fun k => w k * u k) r h1 h2, add_mul, Finset.sum_mul]
                        have : ∑ k ∈ S.predecessors r, (w k + ∑ j ∈ allPredecessors S k, w j) * u r ≤
                            ∑ k ∈ S.predecessors r, (w k * u k + ∑ j ∈ allPredecessors S k, w j * u j) := by
                          refine Finset.sum_le_sum fun k hk => ?_
                          obtain ⟨k1, k2, k3⟩ := (hpred r k).1 hk
                          have hl := hlt k k2
                          rw [hst k k1, k3] at hl
                          have e1 := ih (S.N - k) (by omega) k k1 k2 rfl
                          have e2 := mul_le_mul_of_nonneg_left (hu r (Finset.mem_Icc.2 ⟨h1, h2⟩) k hk)
                            (hw k (Finset.mem_Icc.2 ⟨k1, k2⟩))
                          exact e2.trans e1
                        linarith
                    intro r hr
                    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hr
                    exact main _ r h1 h2 rfl
                  · intro f
                    have hreach : ∀ j, 1 ≤ j → j ≤ S.N → ∃ n, S.succStop^[n] j = 1 := by
                      intro j
                      induction j using Nat.strong_induction_on with
                      | _ j ih =>
                        intro h1 h2
                        by_cases hj : j = 1
                        · exact ⟨0, hj⟩
                        · obtain ⟨a, b⟩ := hs j (Finset.mem_Icc.2 ⟨by omega, h2⟩)
                          obtain ⟨n, hn⟩ := ih (S.succ j) b a (by omega)
                          exact ⟨n+1, by rw [Function.iterate_succ_apply, hst j h1]; exact hn⟩
                    have : insert 1 (allPredecessors S 1) = Finset.Icc 1 S.N := by
                      ext j
                      rw [hins 1 le_rfl hN, Finset.mem_Icc]
                      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hreach j h.1 h.2⟩⟩
                    rw [← this, Finset.sum_insert (hnot 1)]
                  · intro r hr
                    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hr
                    refine ⟨hnot r, ?_⟩
                    intro i hi k hk
                    obtain ⟨k1, k2, k3⟩ := (hpred i k).1 hk
                    obtain ⟨a, b, n, hn⟩ := (hins r h1 h2 i).1 (Finset.mem_insert.2 hi)
                    rw [hall]
                    refine ⟨k1, k2, h1, h2, n, ?_⟩
                    rw [Function.iterate_succ_apply, hst k k1, k3]; exact hn
                have SEQ : ∀ (cs cc x : ℕ → ℝ) (c : ℝ), 0 ≤ c → Summable (fun n => |cc n|) →
                    (∀ n, x n ≤ cs n - cc n) →
                    (∀ T, 0 ≤ ∑ n ∈ Finset.range (T + 1), x n + c * x T) →
                    (∑' n, ENNReal.ofReal (-(cs n))) + (∑' n, ENNReal.ofReal (cc n)) ≤
                      (∑' n, ENNReal.ofReal (cs n)) + (∑' n, ENNReal.ofReal (-(cc n))) := by
                  intro cs cc x c hc hcc hx hT
                  by_cases htop : (∑' n, ENNReal.ofReal (cs n)) = ⊤
                  · rw [htop]; simp
                  have hmax : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by
                    intro r
                    rcases le_total r 0 with h | h
                    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
                    · rw [max_eq_left h]
                  have hcs : Summable (fun n => max (cs n) 0) := by
                    have h1 := ENNReal.summable_toReal htop
                    refine h1.congr ?_
                    intro n
                    rw [hmax, ENNReal.toReal_ofReal (le_max_right _ _)]
                  have hccp : Summable (fun n => max (cc n) 0) := by
                    refine Summable.of_nonneg_of_le (fun n => le_max_right _ _) (fun n => ?_) hcc
                    exact max_le (le_abs_self _) (abs_nonneg _)
                  have hccm : Summable (fun n => max (-(cc n)) 0) := by
                    refine Summable.of_nonneg_of_le (fun n => le_max_right _ _) (fun n => ?_) hcc
                    exact max_le (neg_le_abs _) (abs_nonneg _)
                  have hid : ∀ r : ℝ, max r 0 - max (-r) 0 = r := by
                    intro r
                    rcases le_total r 0 with h | h
                    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
                    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
                  have hP : Summable (fun n => max (cs n) 0 + |cc n|) := hcs.add hcc
                  have key : ∀ T, ∑ n ∈ Finset.range (T + 1), max (-(cs n)) 0 +
                      ∑ n ∈ Finset.range (T + 1), max (cc n) 0 ≤
                      ∑ n ∈ Finset.range (T + 1), max (cs n) 0 +
                      ∑ n ∈ Finset.range (T + 1), max (-(cc n)) 0 + c * (max (cs T) 0 + |cc T|) := by
                    intro T
                    have h1 : ∑ n ∈ Finset.range (T + 1), x n ≤ ∑ n ∈ Finset.range (T + 1), (cs n - cc n) :=
                      Finset.sum_le_sum (fun n _ => hx n)
                    have h2 : ∑ n ∈ Finset.range (T + 1), (cs n - cc n) =
                        (∑ n ∈ Finset.range (T + 1), max (cs n) 0 - ∑ n ∈ Finset.range (T + 1), max (-(cs n)) 0) -
                        (∑ n ∈ Finset.range (T + 1), max (cc n) 0 - ∑ n ∈ Finset.range (T + 1), max (-(cc n)) 0) := by
                      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl (fun n _ => ?_)
                      rw [hid, hid]
                    have h3 : x T ≤ max (cs T) 0 + |cc T| := by
                      have := hx T
                      have := le_max_left (cs T) 0
                      have := neg_le_abs (cc T)
                      linarith
                    have h4 := mul_le_mul_of_nonneg_left h3 hc
                    have h5 := hT T
                    linarith
                  have hcsm : Summable (fun n => max (-(cs n)) 0) := by
                    refine summable_of_sum_range_le (c := ∑' n, max (cs n) 0 + ∑' n, max (-(cc n)) 0 +
                      c * ∑' n, (max (cs n) 0 + |cc n|)) (fun n => le_max_right _ _) (fun n => ?_)
                    have h0 : ∑ i ∈ Finset.range n, max (-(cs i)) 0 ≤ ∑ i ∈ Finset.range (n+1), max (-(cs i)) 0 := by
                      rw [Finset.sum_range_succ]; linarith [le_max_right (-(cs n)) 0]
                    have h1 : (0:ℝ) ≤ ∑ i ∈ Finset.range (n+1), max (cc i) 0 :=
                      Finset.sum_nonneg (fun i _ => le_max_right _ _)
                    have h2 : ∑ i ∈ Finset.range (n+1), max (cs i) 0 ≤ ∑' i, max (cs i) 0 :=
                      hcs.sum_le_tsum _ (fun i _ => le_max_right _ _)
                    have h3 : ∑ i ∈ Finset.range (n+1), max (-(cc i)) 0 ≤ ∑' i, max (-(cc i)) 0 :=
                      hccm.sum_le_tsum _ (fun i _ => le_max_right _ _)
                    have h4 : max (cs n) 0 + |cc n| ≤ ∑' n, (max (cs n) 0 + |cc n|) :=
                      hP.le_tsum n (fun i _ => add_nonneg (le_max_right _ _) (abs_nonneg _))
                    have h5 := mul_le_mul_of_nonneg_left h4 hc
                    have := key n
                    linarith
                  have hlim : (∑' n, max (-(cs n)) 0) + (∑' n, max (cc n) 0) ≤
                      (∑' n, max (cs n) 0) + (∑' n, max (-(cc n)) 0) + c * 0 := by
                    have t : ∀ f : ℕ → ℝ, Summable f → Filter.Tendsto
                        (fun T => ∑ n ∈ Finset.range (T + 1), f n) Filter.atTop (nhds (∑' n, f n)) := by
                      intro f hf
                      exact (Filter.tendsto_add_atTop_iff_nat 1).2 hf.hasSum.tendsto_sum_nat
                    exact le_of_tendsto_of_tendsto' ((t _ hcsm).add (t _ hccp))
                      (((t _ hcs).add (t _ hccm)).add (hP.tendsto_atTop_zero.const_mul c)) key
                  have e : ∀ f : ℕ → ℝ, Summable (fun n => max (f n) 0) →
                      ∑' n, ENNReal.ofReal (f n) = ENNReal.ofReal (∑' n, max (f n) 0) := by
                    intro f hf
                    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => le_max_right _ _) hf]
                    exact tsum_congr (fun n => hmax _)
                  rw [e _ hcs, e _ hccp, e (fun n => -(cs n)) hcsm, e (fun n => -(cc n)) hccm,
                    ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
                  · exact ENNReal.ofReal_le_ofReal (by linarith)
                  all_goals exact tsum_nonneg (fun n => le_max_right _ _)
                have FIN : ∀ S : Model, S.ValidTree → 0 < S.α → S.α < 1 →
                    (∀ j ∈ Finset.Icc 1 S.N,
                      0 ≤ weightedHolding S j + ∑ k ∈ allPredecessors S j, weightedHolding S k) →
                    ∀ q : ℝ, q ≤ ∑ j ∈ Finset.Icc 1 S.N, weightedHolding S j →
                    ∀ a : ℕ → ℕ → ℝ,
                    (∀ i ∈ Finset.Icc 1 S.N, ∀ n, 0 ≤ a i n ∧ a i n ≤ a i (n + 1)) →
                    (∀ i ∈ Finset.Icc 1 S.N, ∀ k ∈ S.predecessors i, ∀ n,
                      a i n ≤ if S.lead k ≤ n then a k (n - S.lead k) else 0) →
                    ∀ T : ℕ,
                      0 ≤ ∑ n ∈ Finset.range (T + 1), S.α ^ n *
                            ((∑ i ∈ Finset.Icc 1 S.N, S.α ^ S.lead i * S.h i * a i n) -
                              S.α ^ S.lead 1 * q * a 1 n) +
                          S.α / (1 - S.α) * (S.α ^ T *
                            ((∑ i ∈ Finset.Icc 1 S.N, S.α ^ S.lead i * S.h i * a i T) -
                              S.α ^ S.lead 1 * q * a 1 T)) := by
                  intro S hTree h0 h1 hsub q hq a ha hcon T
                  obtain ⟨⟨hM0, hs1, h1mem⟩, hM, hB, hC, -⟩ := TREE S hTree
                  have hne : S.α ≠ 0 := h0.ne'
                  have hcongr : ∀ (f g : ℕ → ℝ) (s : ℝ), (∀ n, f n = g n) → HasSum g s → HasSum f s := by
                    intro f g s h hg
                    rw [funext h]
                    exact hg
                  have mono : ∀ i ∈ Finset.Icc 1 S.N, ∀ m n, m ≤ n → a i m ≤ a i n := by
                    intro i hi m n hmn
                    exact monotone_nat_of_le_succ (fun n => (ha i hi n).2) hmn
                  have shift : ∀ (f : ℕ → ℝ) (s : ℝ) (m : ℕ), HasSum f s →
                      HasSum (fun t => if m ≤ t then f (t - m) else 0) s := by
                    intro f s m hf
                    have hinj : Function.Injective (fun n : ℕ => n + m) := add_left_injective m
                    refine (hinj.hasSum_iff ?_).1 ?_
                    · intro t ht
                      have : ¬ m ≤ t := by
                        intro h
                        exact ht ⟨t - m, Nat.sub_add_cancel h⟩
                      simp [this]
                    · convert hf using 1
                      funext n
                      simp
                  have hgeo : Summable (fun n : ℕ => S.α ^ n) := summable_geometric_of_lt_one h0.le h1
                  have hsb : ∀ i ∈ Finset.Icc 1 S.N, ∀ C : ℝ,
                      Summable (fun n : ℕ => S.α ^ n * (C * a i (min n T))) := by
                    intro i hi C
                    refine Summable.of_norm_bounded (hgeo.mul_right (|C| * a i T)) (fun n => ?_)
                    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0.le n),
                      abs_of_nonneg (ha i hi (min n T)).1]
                    have := mono i hi _ _ (min_le_right n T)
                    gcongr
                  have hu : ∃ u : ℕ → ℕ → ℝ, ∀ i t, u i t = if S.M i ≤ t then a i (min (t - S.M i) T) else 0 :=
                    ⟨_, fun _ _ => rfl⟩
                  obtain ⟨u, hu⟩ := hu
                  have hu0 : ∀ i ∈ Finset.Icc 1 S.N, ∀ t, 0 ≤ u i t := by
                    intro i hi t
                    rw [hu]
                    split_ifs
                    · exact (ha i hi _).1
                    · exact le_rfl
                  have humono : ∀ t, ∀ i ∈ Finset.Icc 1 S.N, ∀ k ∈ S.predecessors i, u i t ≤ u k t := by
                    intro t i hi k hk
                    have hk' := hk
                    rw [Model.predecessors, Finset.mem_filter] at hk'
                    obtain ⟨hkI, hsk⟩ := hk'
                    have hMk := hM k hkI
                    rw [hsk] at hMk
                    by_cases hit : S.M i ≤ t
                    · rw [hu i, if_pos hit]
                      refine (hcon i hi k hk (min (t - S.M i) T)).trans ?_
                      split_ifs with hl
                      · have hle := le_min_iff.1 hl
                        have hMt : S.M k ≤ t := by omega
                        rw [hu k, if_pos hMt]
                        apply mono k hkI
                        omega
                      · exact hu0 k hkI t
                    · rw [hu i, if_neg hit]
                      exact hu0 k hkI t
                  -- shifted sums
                  have hsh : ∀ i ∈ Finset.Icc 1 S.N, ∀ C : ℝ,
                      HasSum (fun t => S.α ^ t * (C * (S.α ^ S.M i)⁻¹) * u i t)
                        (∑' n, S.α ^ n * (C * a i (min n T))) := by
                    intro i hi C
                    have := shift _ _ (S.M i) (hsb i hi C).hasSum
                    convert this using 1
                    funext t
                    rw [hu]
                    split_ifs with h
                    · have : S.α ^ t = S.α ^ (t - S.M i) * S.α ^ S.M i := by
                        rw [← pow_add, Nat.sub_add_cancel h]
                      rw [this]
                      field_simp
                    · simp
                  have hwh : ∀ i ∈ Finset.Icc 1 S.N,
                      (S.α ^ S.lead i * S.h i) * (S.α ^ S.M i)⁻¹ = weightedHolding S i := by
                    intro i hi
                    rw [weightedHolding, hM i hi, pow_add]
                    field_simp
                  have hM1 : S.M 1 = S.lead 1 := by
                    rw [hM 1 h1mem, hs1, hM0, add_zero]
                  have hsumF : HasSum (fun t => S.α ^ t * ((∑ i ∈ Finset.Icc 1 S.N, weightedHolding S i * u i t) -
                      q * u 1 t))
                      ((∑ i ∈ Finset.Icc 1 S.N, ∑' n, S.α ^ n * ((S.α ^ S.lead i * S.h i) * a i (min n T))) -
                        ∑' n, S.α ^ n * ((S.α ^ S.lead 1 * q) * a 1 (min n T))) := by
                    have A := hasSum_sum (fun i hi => hsh i hi (S.α ^ S.lead i * S.h i))
                    have B := hsh 1 h1mem (S.α ^ S.lead 1 * q)
                    refine hcongr _ _ _ ?_ (A.sub B)
                    intro t
                    rw [mul_sub, Finset.mul_sum]
                    congr 1
                    · refine Finset.sum_congr rfl (fun i hi => ?_)
                      rw [hwh i hi]; ring
                    · rw [hM1]; field_simp
                  have hFnn : 0 ≤ (∑ i ∈ Finset.Icc 1 S.N, ∑' n, S.α ^ n * ((S.α ^ S.lead i * S.h i) * a i (min n T))) -
                        ∑' n, S.α ^ n * ((S.α ^ S.lead 1 * q) * a 1 (min n T)) := by
                    refine hsumF.nonneg (fun t => mul_nonneg (pow_nonneg h0.le t) ?_)
                    have hb := hB (weightedHolding S) (fun i => u i t) hsub (humono t) 1 h1mem
                    rw [hC (weightedHolding S)] at hb
                    have hc2 := hC (fun k => weightedHolding S k * u k t)
                    beta_reduce at hb hc2
                    rw [hc2] at hb
                    have := mul_le_mul_of_nonneg_right hq (hu0 1 h1mem t)
                    linarith
                  -- unshifted sum
                  have hW : ∃ W : ℕ → ℝ, ∀ n, W n = (∑ i ∈ Finset.Icc 1 S.N, S.α ^ S.lead i * S.h i * a i n) -
                              S.α ^ S.lead 1 * q * a 1 n := ⟨_, fun _ => rfl⟩
                  obtain ⟨W, hW⟩ := hW
                  have hsumG : HasSum (fun n => S.α ^ n * W (min n T))
                      ((∑ i ∈ Finset.Icc 1 S.N, ∑' n, S.α ^ n * ((S.α ^ S.lead i * S.h i) * a i (min n T))) -
                        ∑' n, S.α ^ n * ((S.α ^ S.lead 1 * q) * a 1 (min n T))) := by
                    have A := hasSum_sum (fun i hi => (hsb i hi (S.α ^ S.lead i * S.h i)).hasSum)
                    have B := (hsb 1 h1mem (S.α ^ S.lead 1 * q)).hasSum
                    refine hcongr _ _ _ ?_ (A.sub B)
                    intro n
                    rw [hW, mul_sub, Finset.mul_sum]
                  have htail : HasSum (fun n => S.α ^ (n + (T + 1)) * W (min (n + (T + 1)) T))
                      (S.α / (1 - S.α) * (S.α ^ T * W T)) := by
                    have := (hasSum_geometric_of_lt_one h0.le h1).mul_right (S.α * (S.α ^ T * W T))
                    have e : S.α / (1 - S.α) * (S.α ^ T * W T) = (1 - S.α)⁻¹ * (S.α * (S.α ^ T * W T)) := by
                      rw [div_eq_mul_inv]; ring
                    rw [e]
                    refine hcongr _ _ _ ?_ this
                    intro n
                    rw [min_eq_right (by omega : T ≤ n + (T + 1))]
                    ring
                  have hfull := (hasSum_nat_add_iff (f := fun n => S.α ^ n * W (min n T)) (T + 1)).1 htail
                  have heq := hfull.unique hsumG
                  have hhead : ∑ n ∈ Finset.range (T + 1), S.α ^ n * W (min n T) =
                      ∑ n ∈ Finset.range (T + 1), S.α ^ n * W n := by
                    refine Finset.sum_congr rfl (fun n hn => ?_)
                    rw [min_eq_left (by simp at hn; omega)]
                  simp only [← hW]
                  rw [← hhead]
                  linarith
                have GFACT : ∀ (S : Model) [IsProbabilityMeasure S.ν], S.ValidDemand →
                    (∀ y y' : ℝ, y ≤ y' →
                      0 ≤ (∫ x, max (x - y) 0 ∂S.leadDemandLaw) - (∫ x, max (x - y') 0 ∂S.leadDemandLaw) ∧
                      (∫ x, max (x - y) 0 ∂S.leadDemandLaw) - (∫ x, max (x - y') 0 ∂S.leadDemandLaw) ≤ y' - y) ∧
                    (∀ y : ℝ, 0 ≤ (∫ x, max (x - y) 0 ∂S.leadDemandLaw) ∧
                      (∫ x, x ∂S.ν) * (S.lead 1 + 1) - y ≤ ∫ x, max (x - y) 0 ∂S.leadDemandLaw) ∧
                    (∀ y : ℝ, y ≤ 0 →
                      (∫ x, max (x - y) 0 ∂S.leadDemandLaw) = (∫ x, x ∂S.ν) * (S.lead 1 + 1) - y) := by
                  intro S _ hd
                  obtain ⟨h0, -, hint, -⟩ := hd
                  have hmp : ∀ j : Fin (S.lead 1 + 1), MeasurePreserving
                      (Function.eval j : (Fin (S.lead 1 + 1) → ℝ) → ℝ)
                      (Measure.pi fun _ : Fin (S.lead 1 + 1) => S.ν) S.ν := fun j =>
                    measurePreserving_eval (fun _ : Fin (S.lead 1 + 1) => S.ν) j
                  have hi : ∀ j : Fin (S.lead 1 + 1), Integrable (fun ω : Fin (S.lead 1 + 1) → ℝ => ω j)
                      (Measure.pi fun _ : Fin (S.lead 1 + 1) => S.ν) := fun j =>
                    ((hmp j).integrable_comp hint.aestronglyMeasurable).2 hint
                  have hI : ∀ j : Fin (S.lead 1 + 1), ∫ ω : Fin (S.lead 1 + 1) → ℝ, ω j
                      ∂(Measure.pi fun _ : Fin (S.lead 1 + 1) => S.ν) = ∫ x, x ∂S.ν := by
                    intro j
                    have h := integral_map (μ := Measure.pi fun _ : Fin (S.lead 1 + 1) => S.ν) (hmp j).measurable.aemeasurable (f := fun x : ℝ => x)
                      (by exact measurable_id.aestronglyMeasurable)
                    rw [(hmp j).map_eq] at h
                    exact h.symm
                  have hm : Measurable (fun z : Fin (S.lead 1 + 1) → ℝ => ∑ j, z j) := by fun_prop
                  have hprob : IsProbabilityMeasure S.leadDemandLaw := by
                    unfold Model.leadDemandLaw
                    exact Measure.isProbabilityMeasure_map hm.aemeasurable
                  have hLint : Integrable (fun x : ℝ => x) S.leadDemandLaw := by
                    unfold Model.leadDemandLaw
                    rw [integrable_map_measure (by exact measurable_id.aestronglyMeasurable) hm.aemeasurable]
                    exact integrable_finsetSum _ fun j _ => hi j
                  have hLI : ∫ x, x ∂S.leadDemandLaw = (∫ x, x ∂S.ν) * (S.lead 1 + 1) := by
                    unfold Model.leadDemandLaw
                    rw [integral_map hm.aemeasurable (by exact measurable_id.aestronglyMeasurable),
                      integral_finsetSum _ fun j _ => hi j]
                    simp [hI]
                    ring
                  have hL0 : ∀ᵐ x ∂S.leadDemandLaw, 0 ≤ x := by
                    unfold Model.leadDemandLaw
                    rw [ae_map_iff hm.aemeasurable measurableSet_Ici]
                    have h1 : ∀ᵐ x ∂S.ν, 0 ≤ x := by
                      rw [ae_iff]
                      have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
                      rw [this]; exact h0
                    have h2 : ∀ᵐ z ∂(Measure.pi fun _ : Fin (S.lead 1 + 1) => S.ν), ∀ j, 0 ≤ z j := by
                      rw [ae_all_iff]
                      intro j
                      exact (hmp j).quasiMeasurePreserving.ae h1
                    filter_upwards [h2] with z hz
                    exact Finset.sum_nonneg fun j _ => hz j
                  have hG : ∀ y : ℝ, Integrable (fun x : ℝ => max (x - y) 0) S.leadDemandLaw := fun y =>
                    (hLint.sub (integrable_const y)).pos_part
                  have hsub : ∀ y : ℝ, ∫ x, (x - y) ∂S.leadDemandLaw = (∫ x, x ∂S.ν) * (S.lead 1 + 1) - y := by
                    intro y
                    rw [integral_sub hLint (integrable_const y), hLI]
                    simp
                  refine ⟨fun y y' hy => ?_, fun y => ⟨?_, ?_⟩, fun y hy => ?_⟩
                  · rw [← integral_sub (hG y) (hG y')]
                    constructor
                    · apply integral_nonneg
                      intro x
                      have : max (x - y') 0 ≤ max (x - y) 0 := max_le_max (by linarith) le_rfl
                      simpa using this
                    · have : ∫ x, (max (x - y) 0 - max (x - y') 0) ∂S.leadDemandLaw ≤
                          ∫ _x, (y' - y) ∂S.leadDemandLaw := by
                        apply integral_mono ((hG y).sub (hG y')) (integrable_const _)
                        intro x
                        have : max (x - y) 0 ≤ max (x - y') 0 + (y' - y) := by
                          apply max_le
                          · have := le_max_left (x - y') 0; linarith
                          · have := le_max_right (x - y') 0; linarith
                        show max (x - y) 0 - max (x - y') 0 ≤ y' - y
                        linarith
                      simpa using this
                  · exact integral_nonneg fun x => le_max_right _ _
                  · rw [← hsub y]
                    exact integral_mono (hLint.sub (integrable_const y)) (hG y) fun x => le_max_left _ _
                  · rw [← hsub y]
                    apply integral_congr_ae
                    filter_upwards [hL0] with x hx
                    exact max_eq_left (by linarith)
                have DSUM : ∀ (S : Model) [IsProbabilityMeasure S.ν], S.ValidDemand →
                    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => S.ν), ∀ j, 0 ≤ ω j) ∧
                    (∀ k : ℕ, Integrable (fun ω : ℕ → ℝ => ∑ j ∈ Finset.range k, ω j)
                        (Measure.infinitePi fun _ : ℕ => S.ν) ∧
                      ∫ ω, ∑ j ∈ Finset.range k, ω j ∂(Measure.infinitePi fun _ : ℕ => S.ν) =
                        k * ∫ x, x ∂S.ν) := by
                  intro S _ hd
                  obtain ⟨h0, -, hint, -⟩ := hd
                  have hmp : ∀ j : ℕ, MeasurePreserving (Function.eval j : (ℕ → ℝ) → ℝ)
                      (Measure.infinitePi fun _ : ℕ => S.ν) S.ν := fun j =>
                    measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) j
                  have hi : ∀ j : ℕ, Integrable (fun ω : ℕ → ℝ => ω j)
                      (Measure.infinitePi fun _ : ℕ => S.ν) := fun j =>
                    ((hmp j).integrable_comp hint.aestronglyMeasurable).2 hint
                  have hI : ∀ j : ℕ, ∫ ω : ℕ → ℝ, ω j ∂(Measure.infinitePi fun _ : ℕ => S.ν) =
                      ∫ x, x ∂S.ν := by
                    intro j
                    have h := integral_map (μ := Measure.infinitePi fun _ : ℕ => S.ν) (hmp j).measurable.aemeasurable (f := fun x : ℝ => x)
                      (by exact measurable_id.aestronglyMeasurable)
                    rw [(hmp j).map_eq] at h
                    exact h.symm
                  refine ⟨?_, fun k => ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩⟩
                  · rw [ae_all_iff]
                    intro j
                    have h1 : ∀ᵐ x ∂S.ν, 0 ≤ x := by
                      rw [ae_iff]
                      have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
                      rw [this]; exact h0
                    exact (hmp j).quasiMeasurePreserving.ae h1
                  · rw [integral_finsetSum _ fun j _ => hi j]
                    simp [hI]
                have COST : ∀ (S : Model) [IsProbabilityMeasure S.ν], 1 ≤ S.N → S.ValidDemand →
                    0 < S.α → S.α < 1 → ∀ π : Policy, MeasurablePolicy π →
                    (∃ A : ℝ, ∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                      |π k h i + ∑ j, h j| ≤ A * (k + 1)) →
                    positiveTotal S π ≠ ⊤ ∧ negativeTotal S π ≠ ⊤ ∧
                    (∀ k, Measurable (fun ω : ℕ → ℝ => S.periodCost π ω (k + 1))) ∧
                    (∀ k, Integrable (fun ω : ℕ → ℝ => S.periodCost π ω (k + 1))
                      (Measure.infinitePi fun _ : ℕ => S.ν)) ∧
                    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => S.ν),
                      Summable (fun k => |S.α ^ k * S.periodCost π ω (k + 1)|)) ∧
                    Summable (fun k => S.α ^ k *
                      ∫ ω, |S.periodCost π ω (k + 1)| ∂(Measure.infinitePi fun _ : ℕ => S.ν)) ∧
                    Summable (fun k => S.α ^ k *
                      ∫ ω, S.periodCost π ω (k + 1) ∂(Measure.infinitePi fun _ : ℕ => S.ν)) ∧
                    S.cost π = ((∑' k, S.α ^ k *
                      ∫ ω, S.periodCost π ω (k + 1) ∂(Measure.infinitePi fun _ : ℕ => S.ν) : ℝ) : EReal) := by
                  intro S _ hN hdem hα0 hα1 π hπ hA
                  obtain ⟨A, hA⟩ := hA
                  obtain ⟨hG1, hG2, -⟩ := GFACT S hdem
                  obtain ⟨hnn, hD⟩ := DSUM S hdem
                  set P := Measure.infinitePi fun _ : ℕ => S.ν with hP
                  set G : ℝ → ℝ := fun y => ∫ x, max (x - y) 0 ∂S.leadDemandLaw with hG
                  set lam : ℝ := ∫ x, x ∂S.ν with hlam
                  have hlam0 : 0 ≤ lam := hdem.2.2.2.le
                  have h1mem : 1 ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨le_rfl, hN⟩
                  have hGlip : ∀ x y : ℝ, |G x - G y| ≤ |x - y| := by
                    intro x y
                    rcases le_total x y with h | h
                    · have h1 := hG1 x y h
                      rw [abs_of_nonneg h1.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
                      exact h1.2
                    · have h1 := hG1 y x h
                      rw [abs_sub_comm, abs_of_nonneg h1.1, abs_of_nonneg (sub_nonneg.2 h)]
                      exact h1.2
                  have hGcont : Continuous G := by
                    refine Metric.continuous_iff.2 (fun b ε hε => ⟨ε, hε, fun a ha => ?_⟩)
                    rw [Real.dist_eq] at ha ⊢
                    exact lt_of_le_of_lt (hGlip a b) ha
                  have hdecm : ∀ k i, Measurable (fun ω : ℕ → ℝ => decision π ω i (k + 1)) := by
                    intro k i
                    exact (hπ k i).comp (measurable_pi_lambda _ (fun j => measurable_pi_apply _))
                  have hmeas : ∀ k, Measurable (fun ω : ℕ → ℝ => S.periodCost π ω (k + 1)) := by
                    intro k
                    unfold Model.periodCost
                    refine Measurable.add (Finset.measurable_sum _ (fun i _ => (hdecm k i).const_mul _)) ?_
                    exact (hGcont.measurable.comp (hdecm k 1)).const_mul _
                  let D : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ∑ j ∈ Finset.range k, ω j
                  have hdecb : ∀ k ω, ∀ i ∈ Finset.Icc 1 S.N, |decision π ω i (k + 1)| ≤ A * (k + 1) + |D k ω| := by
                    intro k ω i hi
                    have h1 := hA k (fun j : Fin k => ω j.val) i hi
                    have h2 : (∑ j : Fin k, ω j.val) = D k ω := Fin.sum_univ_eq_sum_range (fun j => ω j) k
                    rw [h2] at h1
                    have h3 : decision π ω i (k + 1) = (π k (fun j : Fin k => ω j.val) i + D k ω) - D k ω := by
                      have : decision π ω i (k + 1) = π k (fun j : Fin k => ω j.val) i := rfl
                      rw [this]; ring
                    rw [h3]
                    exact (abs_sub _ _).trans (by gcongr)
                  let C1 : ℝ := (∑ i ∈ Finset.Icc 1 S.N, |S.α ^ S.lead i * S.h i|) + |S.α ^ S.lead 1 * (S.p + S.H1)|
                  let C2 : ℝ := |S.α ^ S.lead 1 * (S.p + S.H1)| * |G 0|
                  have hC1 : 0 ≤ C1 := add_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _)
                  have hC2 : 0 ≤ C2 := mul_nonneg (abs_nonneg _) (abs_nonneg _)
                  have hbd : ∀ k ω, |S.periodCost π ω (k + 1)| ≤ C1 * (A * (k + 1) + |D k ω|) + C2 := by
                    intro k ω
                    have hg : |G (decision π ω 1 (k + 1))| ≤ |G 0| + (A * (k + 1) + |D k ω|) := by
                      have h1 := hGlip (decision π ω 1 (k + 1)) 0
                      have h2 := hdecb k ω 1 h1mem
                      rw [sub_zero] at h1
                      have h3 := abs_sub_abs_le_abs_sub (G (decision π ω 1 (k + 1))) (G 0)
                      linarith
                    have e : S.periodCost π ω (k + 1) = (∑ i ∈ Finset.Icc 1 S.N,
                      S.α ^ S.lead i * S.h i * decision π ω i (k + 1)) +
                      S.α ^ S.lead 1 * (S.p + S.H1) * G (decision π ω 1 (k + 1)) := rfl
                    rw [e]
                    refine (abs_add_le _ _).trans ?_
                    have hs : |∑ i ∈ Finset.Icc 1 S.N, S.α ^ S.lead i * S.h i * decision π ω i (k + 1)| ≤
                        (∑ i ∈ Finset.Icc 1 S.N, |S.α ^ S.lead i * S.h i|) * (A * (k + 1) + |D k ω|) := by
                      rw [Finset.sum_mul]
                      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
                      rw [abs_mul]
                      exact mul_le_mul_of_nonneg_left (hdecb k ω i hi) (abs_nonneg _)
                    have ht : |S.α ^ S.lead 1 * (S.p + S.H1) * G (decision π ω 1 (k + 1))| ≤
                        |S.α ^ S.lead 1 * (S.p + S.H1)| * (|G 0| + (A * (k + 1) + |D k ω|)) := by
                      rw [abs_mul]
                      exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
                    simp only [C1, C2]
                    linarith
                  have hDint : ∀ k, Integrable (D k) P := fun k => (hD k).1
                  have hDabs : ∀ k, ∫ ω, |D k ω| ∂P = k * lam := by
                    intro k
                    rw [← (hD k).2]
                    refine integral_congr_ae ?_
                    filter_upwards [hnn] with ω hω
                    exact abs_of_nonneg (Finset.sum_nonneg (fun j _ => hω j))
                  have hdomint : ∀ k : ℕ, Integrable (fun ω => C1 * (A * (k + 1) + |D k ω|) + C2) P := by
                    intro k
                    exact (((integrable_const _).add (hDint k).abs).const_mul _).add (integrable_const _)
                  have hint : ∀ k, Integrable (fun ω : ℕ → ℝ => S.periodCost π ω (k + 1)) P := by
                    intro k
                    refine (hdomint k).mono' (hmeas k).aestronglyMeasurable (Filter.Eventually.of_forall (fun ω => ?_))
                    rw [Real.norm_eq_abs]
                    exact hbd k ω
                  let C3 : ℝ := C1 * (|A| + lam) + C2
                  have hEabs : ∀ k : ℕ, ∫ ω, |S.periodCost π ω (k + 1)| ∂P ≤ C3 * (k + 1) := by
                    intro k
                    have h1 : ∫ ω, |S.periodCost π ω (k + 1)| ∂P ≤ ∫ ω, (C1 * (A * (k + 1) + |D k ω|) + C2) ∂P :=
                      integral_mono (hint k).abs (hdomint k) (fun ω => hbd k ω)
                    have h2 : ∫ ω, (C1 * (A * (k + 1) + |D k ω|) + C2) ∂P = C1 * (A * (k + 1) + k * lam) + C2 := by
                      have e1 : Integrable (fun ω => A * ((k:ℝ) + 1) + |D k ω|) P :=
                        (integrable_const _).add (hDint k).abs
                      have e2 : ∫ ω, (A * ((k:ℝ) + 1) + |D k ω|) ∂P = A * (k + 1) + k * lam := by
                        rw [integral_add (integrable_const _) (hDint k).abs, hDabs]
                        simp
                      have e3 : Integrable (fun ω => C1 * (A * ((k:ℝ) + 1) + |D k ω|)) P := e1.const_mul _
                      rw [integral_add e3 (integrable_const _), integral_const_mul, e2]
                      simp
                    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
                    have h3 : A * (k + 1) + k * lam ≤ (|A| + lam) * (k + 1) := by
                      have := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith : (0:ℝ) ≤ k + 1)
                      nlinarith
                    have h4 := mul_le_mul_of_nonneg_left h3 hC1
                    have h5 : C2 ≤ C2 * (k + 1) := by nlinarith
                    simp only [C3]
                    nlinarith
                  have hgeo : Summable (fun k : ℕ => S.α ^ k * (C3 * (k + 1))) := by
                    have h1 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * S.α ^ k) :=
                      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_pos hα0]; exact hα1)
                    have h2 : Summable (fun k : ℕ => S.α ^ k) := summable_geometric_of_lt_one hα0.le hα1
                    have h3 := (h1.add h2).mul_left C3
                    refine h3.congr (fun k => ?_)
                    ring
                  have hpk : ∀ k : ℕ, 0 ≤ S.α ^ k := fun k => pow_nonneg hα0.le k
                  have hsumabs : Summable (fun k => S.α ^ k * ∫ ω, |S.periodCost π ω (k + 1)| ∂P) := by
                    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hpk k)
                      (integral_nonneg (fun ω => abs_nonneg _))) (fun k => ?_) hgeo
                    exact mul_le_mul_of_nonneg_left (hEabs k) (hpk k)
                  have hsum : Summable (fun k => S.α ^ k * ∫ ω, S.periodCost π ω (k + 1) ∂P) := by
                    refine Summable.of_norm_bounded hsumabs (fun k => ?_)
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpk k)]
                    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (hpk k)
                  let f : ℕ → (ℕ → ℝ) → ℝ := fun k ω => S.α ^ k * S.periodCost π ω (k + 1)
                  have hfm : ∀ k, Measurable (f k) := fun k => (hmeas k).const_mul _
                  have hfi : ∀ k, Integrable (f k) P := fun k => (hint k).const_mul _
                  have hfabs : ∀ k, ∫ ω, |f k ω| ∂P = S.α ^ k * ∫ ω, |S.periodCost π ω (k + 1)| ∂P := by
                    intro k
                    rw [← integral_const_mul]
                    refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
                    simp only [f]
                    rw [abs_mul, abs_of_nonneg (hpk k)]
                  have hfint : ∀ k, ∫ ω, f k ω ∂P = S.α ^ k * ∫ ω, S.periodCost π ω (k + 1) ∂P := by
                    intro k
                    exact integral_const_mul _ _
                  have hsumabs' : Summable (fun k => ∫ ω, |f k ω| ∂P) := by
                    simpa only [hfabs] using hsumabs
                  have key : ∀ g : ℕ → (ℕ → ℝ) → ℝ, (∀ k, Measurable (g k)) → (∀ k, Integrable (g k) P) →
                      (∀ k ω, 0 ≤ g k ω) → Summable (fun k => ∫ ω, g k ω ∂P) →
                      ∫⁻ ω, ∑' k, ENNReal.ofReal (g k ω) ∂P = ENNReal.ofReal (∑' k, ∫ ω, g k ω ∂P) := by
                    intro g hgm hgi hg0 hgs
                    rw [lintegral_tsum (fun k => ((hgm k).ennreal_ofReal).aemeasurable),
                      ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (hg0 k)) hgs]
                    refine tsum_congr (fun k => ?_)
                    rw [ofReal_integral_eq_lintegral_ofReal (hgi k) (Filter.Eventually.of_forall (hg0 k))]
                  have hposi : ∀ k, Integrable (fun ω => max (f k ω) 0) P := fun k => (hfi k).pos_part
                  have hnegi : ∀ k, Integrable (fun ω => max (-(f k ω)) 0) P := fun k => (hfi k).neg_part
                  have hposs : Summable (fun k => ∫ ω, max (f k ω) 0 ∂P) := by
                    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun ω => le_max_right _ _))
                      (fun k => ?_) hsumabs'
                    exact integral_mono (hposi k) (hfi k).abs (fun ω => max_le (le_abs_self _) (abs_nonneg _))
                  have hnegs : Summable (fun k => ∫ ω, max (-(f k ω)) 0 ∂P) := by
                    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun ω => le_max_right _ _))
                      (fun k => ?_) hsumabs'
                    exact integral_mono (hnegi k) (hfi k).abs (fun ω => max_le (neg_le_abs _) (abs_nonneg _))
                  have ofmax : ∀ x : ℝ, ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
                    intro x
                    rcases le_total 0 x with h | h
                    · rw [max_eq_left h]
                    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
                  have hPos : positiveTotal S π = ENNReal.ofReal (∑' k, ∫ ω, max (f k ω) 0 ∂P) := by
                    rw [← key _ (fun k => (hfm k).max measurable_const) hposi (fun k ω => le_max_right _ _) hposs]
                    simp only [ofmax]
                    rfl
                  have hNeg : negativeTotal S π = ENNReal.ofReal (∑' k, ∫ ω, max (-(f k ω)) 0 ∂P) := by
                    rw [← key (fun k ω => max (-(f k ω)) 0) (fun k => (hfm k).neg.max measurable_const) hnegi (fun k ω => le_max_right _ _) hnegs]
                    simp only [ofmax]
                    rfl
                  refine ⟨?_, ?_, hmeas, hint, ?_, hsumabs, hsum, ?_⟩
                  · rw [hPos]; exact ENNReal.ofReal_ne_top
                  · rw [hNeg]; exact ENNReal.ofReal_ne_top
                  · have h1 : ∫⁻ ω, ∑' k, ENNReal.ofReal (|f k ω|) ∂P ≠ ⊤ := by
                      rw [key (fun k ω => |f k ω|) (fun k => (hfm k).abs) (fun k => (hfi k).abs)
                        (fun k ω => abs_nonneg _) hsumabs']
                      exact ENNReal.ofReal_ne_top
                    have h2 := ae_lt_top' (AEMeasurable.tsum
                      (fun k => ((hfm k).abs.ennreal_ofReal).aemeasurable)) h1
                    filter_upwards [h2] with ω hω
                    have h3 := ENNReal.summable_toReal hω.ne
                    refine h3.congr (fun k => ?_)
                    exact ENNReal.toReal_ofReal (abs_nonneg _)
                  · have hc : S.cost π = ((positiveTotal S π : ENNReal) : EReal) -
                        ((negativeTotal S π : ENNReal) : EReal) := rfl
                    rw [hc, hPos, hNeg, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
                      max_eq_left (tsum_nonneg (fun k => integral_nonneg (fun ω => le_max_right _ _))),
                      max_eq_left (tsum_nonneg (fun k => integral_nonneg (fun ω => le_max_right _ _))),
                      ← EReal.coe_sub, ← hposs.tsum_sub hnegs]
                    congr 1
                    refine tsum_congr (fun k => ?_)
                    rw [← integral_sub (hposi k) (hnegi k), ← hfint k]
                    refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
                    simp only
                    rcases le_total 0 (f k ω) with h | h
                    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
                    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
                have PF : ∀ (S : Model) (x0 : InitialPositions) (π : Policy) (ω : ℕ → ℝ) (Z : ℕ → ℕ → ℝ),
                    (∀ i n, Z i n = π n (fun j : Fin n => ω j.val) i + ∑ j ∈ Finset.range n, ω j) →
                    (∀ i n, decision π ω i (n + 1) = Z i n - ∑ j ∈ Finset.range n, ω j) ∧
                    (∀ i n s, S.pos x0 π ω i (n + 1) s =
                      (if s ≤ n then Z i (n - s) else x0 i (s - n)) - ∑ j ∈ Finset.range n, ω j) ∧
                    (S.PathFeasible x0 π ω ↔ ∀ n, ∀ i ∈ Finset.Icc 1 S.N,
                      (if 1 ≤ n then Z i (n - 1) else x0 i 1) ≤ Z i n ∧
                      ∀ k ∈ S.predecessors i,
                        Z i n ≤ if S.lead k ≤ n then Z k (n - S.lead k) else x0 k (S.lead k - n)) := by
                  intro S x0 π ω Z hZ
                  have h1 : ∀ i n, decision π ω i (n + 1) = Z i n - ∑ j ∈ Finset.range n, ω j := by
                    intro i n
                    rw [hZ i n]
                    simp [decision]
                  have hico : ∀ a b : ℕ, ∑ r ∈ Finset.Ico (a + 1) (b + 1), ω (r - 1) = ∑ j ∈ Finset.Ico a b, ω j := by
                    intro a b
                    rw [← Finset.sum_Ico_add' (fun r => ω (r - 1)) a b 1]
                    simp
                  have h2 : ∀ i n s, S.pos x0 π ω i (n + 1) s =
                      (if s ≤ n then Z i (n - s) else x0 i (s - n)) - ∑ j ∈ Finset.range n, ω j := by
                    intro i n s
                    unfold Model.pos
                    by_cases hs : s ≤ n
                    · have hs' : s < n + 1 := by omega
                      rw [if_pos hs, if_pos hs']
                      have e : n + 1 - s = (n - s) + 1 := by omega
                      rw [e, h1, hico, ← Finset.sum_range_add_sum_Ico ω (Nat.sub_le n s)]
                      ring
                    · have hs' : ¬ s < n + 1 := by omega
                      rw [if_neg hs, if_neg hs']
                      have e : s - (n + 1) + 1 = s - n := by omega
                      rw [e]
                      have := hico 0 n
                      rw [zero_add] at this
                      rw [this, Finset.range_eq_Ico]
                  refine ⟨h1, h2, ?_⟩
                  unfold Model.PathFeasible Model.PathFeasibleAt
                  constructor
                  · intro H n i hi
                    obtain ⟨ha, hb⟩ := H (n + 1) (by omega) i hi
                    rw [h1, h2] at ha
                    refine ⟨?_, ?_⟩
                    · by_cases hn : 1 ≤ n
                      · rw [if_pos hn] at ha ⊢; linarith
                      · rw [if_neg hn] at ha ⊢
                        have : n = 0 := by omega
                        subst this
                        simpa using ha
                    · intro k hk
                      have := hb k hk
                      rw [h1, h2] at this
                      linarith
                  · intro H t ht i hi
                    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
                    obtain ⟨ha, hb⟩ := H n i hi
                    rw [h1, h2]
                    refine ⟨?_, ?_⟩
                    · by_cases hn : 1 ≤ n
                      · rw [if_pos hn] at ha ⊢; linarith
                      · rw [if_neg hn] at ha ⊢
                        have : n = 0 := by omega
                        subst this
                        simpa using ha
                    · intro k hk
                      have := hb k hk
                      rw [h2]
                      linarith
                have CAPLE : ∀ (S : Model) [IsProbabilityMeasure S.ν], S.ValidTree → S.ValidDemand →
                    0 < S.α → S.α < 1 →
                    (∀ j ∈ Finset.Icc 1 S.N,
                      0 ≤ weightedHolding S j + ∑ k ∈ allPredecessors S j, weightedHolding S k) →
                    S.p + S.H1 ≤ ∑ j ∈ Finset.Icc 1 S.N, weightedHolding S j →
                    ∀ (x0 : InitialPositions) (K : ℝ), S.WellFormedInitial x0 →
                    (∀ i ∈ Finset.Icc 1 S.N, x0 i 1 ≤ K) →
                    ∀ σ : Policy, S.Feasible x0 σ →
                    ∃ σ' : Policy, S.Feasible x0 σ' ∧
                      (∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                        x0 i 1 ≤ σ' k h i + ∑ j, h j ∧ σ' k h i + ∑ j, h j ≤ K) ∧
                      (DefinedDiscounted S σ → S.cost σ' ≤ S.cost σ) := by
                  intro S _ hT hD hα0 hα1 hsub htot x0 K hWF hK σ hσ
                  obtain ⟨⟨_, hs1, h1mem⟩, _, _, hsum1, _⟩ := TREE S hT
                  have hanti : ∀ i ∈ Finset.Icc 1 S.N, ∀ s, x0 i (s + 1) ≤ x0 i 1 := by
                    intro i hi s
                    induction s with
                    | zero => exact le_rfl
                    | succ s ih => exact (hWF.1 i hi (s + 1) (by omega)).trans ih
                  have hpredmem : ∀ i, ∀ k ∈ S.predecessors i, k ∈ Finset.Icc 1 S.N := by
                    intro i k hk
                    exact (Finset.mem_filter.mp hk).1
                  let σ' : Policy := fun k h i => min K (max (x0 i 1) (σ k h i + ∑ j, h j)) - ∑ j, h j
                  have hmeas' : MeasurablePolicy σ' := by
                    intro k i
                    have hs : Measurable (fun h : Fin k → ℝ => ∑ j, h j) :=
                      Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
                    exact (measurable_const.min (measurable_const.max ((hσ.1 k i).add hs))).sub hs
                  have hbd : ∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                        x0 i 1 ≤ σ' k h i + ∑ j, h j ∧ σ' k h i + ∑ j, h j ≤ K := by
                    intro k h i hi
                    have e : σ' k h i + ∑ j, h j = min K (max (x0 i 1) (σ k h i + ∑ j, h j)) := by
                      simp only [σ']; ring
                    rw [e]
                    exact ⟨le_min (hK i hi) (le_max_left _ _), min_le_left _ _⟩
                  -- pathwise facts
                  have hpath : ∀ ω : ℕ → ℝ, S.PathFeasible x0 σ ω →
                      ∃ Z Z' : ℕ → ℕ → ℝ,
                        (∀ i n, decision σ ω i (n + 1) = Z i n - ∑ j ∈ Finset.range n, ω j) ∧
                        (∀ i n, decision σ' ω i (n + 1) = Z' i n - ∑ j ∈ Finset.range n, ω j) ∧
                        (∀ i ∈ Finset.Icc 1 S.N, ∀ n, Z' i n = min K (Z i n)) ∧
                        (∀ i ∈ Finset.Icc 1 S.N, ∀ n, Z i n ≤ Z i (n + 1)) ∧
                        (∀ i ∈ Finset.Icc 1 S.N, ∀ k ∈ S.predecessors i, ∀ n,
                          Z i n ≤ if S.lead k ≤ n then Z k (n - S.lead k) else x0 k (S.lead k - n)) ∧
                        S.PathFeasible x0 σ' ω := by
                    intro ω hω
                    let Z : ℕ → ℕ → ℝ := fun i n => σ n (fun j : Fin n => ω j.val) i + ∑ j ∈ Finset.range n, ω j
                    let Z' : ℕ → ℕ → ℝ := fun i n => σ' n (fun j : Fin n => ω j.val) i + ∑ j ∈ Finset.range n, ω j
                    obtain ⟨hd, _, hpf⟩ := PF S x0 σ ω Z (fun _ _ => rfl)
                    obtain ⟨hd', _, hpf'⟩ := PF S x0 σ' ω Z' (fun _ _ => rfl)
                    have hZ := hpf.mp hω
                    have hmono : ∀ i ∈ Finset.Icc 1 S.N, ∀ n, Z i n ≤ Z i (n + 1) := by
                      intro i hi n
                      have := (hZ (n + 1) i hi).1
                      simpa using this
                    have hge : ∀ i ∈ Finset.Icc 1 S.N, ∀ n, x0 i 1 ≤ Z i n := by
                      intro i hi n
                      induction n with
                      | zero => have := (hZ 0 i hi).1; simpa using this
                      | succ n ih => exact ih.trans (hmono i hi n)
                    have hZ' : ∀ i ∈ Finset.Icc 1 S.N, ∀ n, Z' i n = min K (Z i n) := by
                      intro i hi n
                      have e : Z' i n = min K (max (x0 i 1) (Z i n)) := by
                        simp only [Z', Z, σ']
                        rw [Fin.sum_univ_eq_sum_range (fun j => ω j) n]; ring
                      rw [e, max_eq_right (hge i hi n)]
                    refine ⟨Z, Z', hd, hd', hZ', hmono, fun i hi k hk n => (hZ n i hi).2 k hk, ?_⟩
                    rw [hpf']
                    intro n i hi
                    refine ⟨?_, ?_⟩
                    · split_ifs with hn
                      · rw [hZ' i hi, hZ' i hi]
                        have h0 := (hZ n i hi).1
                        rw [if_pos hn] at h0
                        exact min_le_min_left K h0
                      · rw [hZ' i hi]
                        exact le_min (hK i hi) (hge i hi n)
                    · intro k hk
                      have h0 := (hZ n i hi).2 k hk
                      have hk' := hpredmem i k hk
                      split_ifs at h0 ⊢ with hn
                      · rw [hZ' i hi, hZ' k hk']
                        exact min_le_min_left K h0
                      · rw [hZ' i hi]
                        exact (min_le_right _ _).trans h0
                  have hfeas' : S.Feasible x0 σ' := by
                    refine ⟨hmeas', ?_⟩
                    filter_upwards [hσ.2] with ω hω
                    obtain ⟨_, _, _, _, _, _, _, h⟩ := hpath ω hω
                    exact h
                  refine ⟨σ', hfeas', hbd, ?_⟩
                  intro hdef
                  obtain ⟨hp', hn', hmc, _, hsm, _, _, _⟩ := COST S hT.1 hD hα0 hα1 σ' hmeas' (by
                    refine ⟨|K| + ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1|, ?_⟩
                    intro k h i hi
                    obtain ⟨h1, h2⟩ := hbd k h i hi
                    have h3 : |x0 i 1| ≤ ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| :=
                      Finset.single_le_sum (f := fun i => |x0 i 1|) (fun _ _ => abs_nonneg _) hi
                    have h4 : |σ' k h i + ∑ j, h j| ≤ |K| + ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| := by
                      rw [abs_le]
                      constructor
                      · have := neg_abs_le (x0 i 1)
                        have := abs_nonneg K
                        linarith
                      · have := le_abs_self K
                        have := abs_nonneg (x0 i 1)
                        linarith
                    have h5 : 0 ≤ |K| + ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| := (abs_nonneg _).trans h4
                    have h6 : (0:ℝ) ≤ k := Nat.cast_nonneg k
                    nlinarith)
                  obtain ⟨hG, _, _⟩ := GFACT S hD
                  have htot0 : 0 ≤ ∑ j ∈ Finset.Icc 1 S.N, weightedHolding S j := by
                    rw [← hsum1]; exact hsub 1 h1mem
                  have hkey : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => S.ν),
                      (∑' n, ENNReal.ofReal (-(S.α ^ n * S.periodCost σ ω (n + 1)))) +
                        (∑' n, ENNReal.ofReal (S.α ^ n * S.periodCost σ' ω (n + 1))) ≤
                      (∑' n, ENNReal.ofReal (S.α ^ n * S.periodCost σ ω (n + 1))) +
                        (∑' n, ENNReal.ofReal (-(S.α ^ n * S.periodCost σ' ω (n + 1)))) := by
                    filter_upwards [hσ.2, hsm] with ω hω hsω
                    obtain ⟨Z, Z', hd, hd', hZ', hmono, hpr, _⟩ := hpath ω hω
                    let a : ℕ → ℕ → ℝ := fun i n => max (Z i n - K) 0
                    have ha : ∀ i ∈ Finset.Icc 1 S.N, ∀ n, a i n = Z i n - Z' i n := by
                      intro i hi n
                      rw [hZ' i hi]
                      simp only [a]
                      rcases le_total K (Z i n) with h | h
                      · rw [min_eq_left h, max_eq_left (by linarith)]
                      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
                    have hfin := FIN S hT hα0 hα1 hsub (max (S.p + S.H1) 0) (max_le htot htot0) a
                      (fun i hi n => ⟨le_max_right _ _, max_le_max_right 0 (by linarith [hmono i hi n])⟩)
                      (by
                        intro i hi k hk n
                        have h0 := hpr i hi k hk n
                        have hk' := hpredmem i k hk
                        split_ifs at h0 ⊢ with hn
                        · exact max_le_max_right 0 (by linarith)
                        · have h1 : x0 k (S.lead k - n) ≤ x0 k 1 := by
                            have := hanti k hk' (S.lead k - n - 1)
                            rwa [show S.lead k - n - 1 + 1 = S.lead k - n by omega] at this
                          have h2 := hK k hk'
                          exact (max_eq_right (by linarith)).le)
                    refine SEQ (fun n => S.α ^ n * S.periodCost σ ω (n + 1))
                      (fun n => S.α ^ n * S.periodCost σ' ω (n + 1))
                      (fun n => S.α ^ n * ((∑ i ∈ Finset.Icc 1 S.N, S.α ^ S.lead i * S.h i * a i n) -
                              S.α ^ S.lead 1 * (max (S.p + S.H1) 0) * a 1 n))
                      (S.α / (1 - S.α)) (div_nonneg hα0.le (by linarith)) hsω ?_ hfin
                    intro n
                    rw [← mul_sub]
                    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0.le n)
                    unfold Model.periodCost
                    have e1 : ∑ i ∈ Finset.Icc 1 S.N, S.α ^ S.lead i * S.h i * a i n =
                        (∑ i ∈ Finset.Icc 1 S.N, S.α ^ S.lead i * S.h i * decision σ ω i (n + 1)) -
                        ∑ i ∈ Finset.Icc 1 S.N, S.α ^ S.lead i * S.h i * decision σ' ω i (n + 1) := by
                      rw [← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl (fun i hi => ?_)
                      rw [ha i hi, hd, hd']; ring
                    rw [e1]
                    have e2 : decision σ ω 1 (n + 1) - decision σ' ω 1 (n + 1) = a 1 n := by
                      rw [ha 1 h1mem, hd, hd']; ring
                    have ha0 : 0 ≤ a 1 n := le_max_right _ _
                    obtain ⟨g1, g2⟩ := hG (decision σ' ω 1 (n + 1)) (decision σ ω 1 (n + 1)) (by linarith)
                    rw [e2] at g2
                    set G' := ∫ x, max (x - decision σ' ω 1 (n + 1)) 0 ∂S.leadDemandLaw
                    set G := ∫ x, max (x - decision σ ω 1 (n + 1)) 0 ∂S.leadDemandLaw
                    have hq0 : 0 ≤ max (S.p + S.H1) 0 := le_max_right _ _
                    have hq1 : S.p + S.H1 ≤ max (S.p + S.H1) 0 := le_max_left _ _
                    have hm1 : (S.p + S.H1) * (G' - G) ≤ max (S.p + S.H1) 0 * a 1 n :=
                      (mul_le_mul_of_nonneg_right hq1 g1).trans (mul_le_mul_of_nonneg_left g2 hq0)
                    have hm2 := mul_le_mul_of_nonneg_left hm1 (pow_nonneg hα0.le (S.lead 1))
                    have e3 : S.α ^ S.lead 1 * ((S.p + S.H1) * (G' - G)) =
                      S.α ^ S.lead 1 * (S.p + S.H1) * G' - S.α ^ S.lead 1 * (S.p + S.H1) * G := by ring
                    have e4 : S.α ^ S.lead 1 * (max (S.p + S.H1) 0 * a 1 n) =
                      S.α ^ S.lead 1 * max (S.p + S.H1) 0 * a 1 n := by ring
                    rw [e3, e4] at hm2
                    linarith
                  have hint : negativeTotal S σ + positiveTotal S σ' ≤ positiveTotal S σ + negativeTotal S σ' := by
                    unfold negativeTotal positiveTotal
                    rw [← lintegral_add_right, ← lintegral_add_right]
                    · exact lintegral_mono_ae hkey
                    · exact Measurable.ennreal_tsum (fun n => ((hmc n).const_mul _).neg.ennreal_ofReal)
                    · exact Measurable.ennreal_tsum (fun n => ((hmc n).const_mul _).ennreal_ofReal)
                  have hcσ : S.cost σ = (positiveTotal S σ : EReal) - (negativeTotal S σ : EReal) := rfl
                  have hcσ' : S.cost σ' = (positiveTotal S σ' : EReal) - (negativeTotal S σ' : EReal) := rfl
                  rw [hcσ, hcσ']
                  unfold DefinedDiscounted at hdef
                  generalize positiveTotal S σ = A at *
                  generalize negativeTotal S σ = B at *
                  generalize positiveTotal S σ' = A' at *
                  generalize negativeTotal S σ' = B' at *
                  clear hkey hcσ hcσ'
                  lift A' to NNReal using hp'
                  lift B' to NNReal using hn'
                  induction A using ENNReal.recTopCoe with
                  | top =>
                    have hB : B ≠ ⊤ := by simpa using hdef
                    lift B to NNReal using hB
                    have : ((⊤ : ENNReal) : EReal) - ((B : ENNReal) : EReal) = ⊤ := by
                      rw [EReal.coe_ennreal_top]
                      exact EReal.top_sub_coe (B : ℝ)
                    rw [this]; exact le_top
                  | coe A =>
                    have hB : B ≠ ⊤ := by
                      rintro rfl
                      rw [top_add, ← ENNReal.coe_add] at hint
                      exact absurd (top_le_iff.mp hint) ENNReal.coe_ne_top
                    lift B to NNReal using hB
                    have hr : (B : ℝ) + A' ≤ A + B' := by exact_mod_cast hint
                    have c1 : ((A' : ENNReal) : EReal) - ((B' : ENNReal) : EReal) = (((A' : ℝ) - B' : ℝ) : EReal) := rfl
                    have c2 : ((A : ENNReal) : EReal) - ((B : ENNReal) : EReal) = (((A : ℝ) - B : ℝ) : EReal) := rfl
                    rw [c1, c2, EReal.coe_le_coe_iff]
                    linarith
                have EXIST : ∀ (S : Model) [IsProbabilityMeasure S.ν], S.ValidTree → S.ValidDemand →
                    0 < S.α → S.α < 1 →
                    ∀ (x0 : InitialPositions) (K : ℝ), S.WellFormedInitial x0 →
                    (∀ i ∈ Finset.Icc 1 S.N, x0 i 1 ≤ K) →
                    ∃ π : Policy, S.Feasible x0 π ∧
                      (∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                        x0 i 1 ≤ π k h i + ∑ j, h j ∧ π k h i + ∑ j, h j ≤ K) ∧
                      ∀ σ : Policy, S.Feasible x0 σ →
                        (∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                          x0 i 1 ≤ σ k h i + ∑ j, h j ∧ σ k h i + ∑ j, h j ≤ K) →
                        S.cost π ≤ S.cost σ := by

                  intro S _ hT hD hα0 hα1 x0 K hWF hK
                  have hN : 1 ≤ S.N := hT.1
                  have h1N : (1:ℕ) ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨le_rfl, hN⟩
                  obtain ⟨hG, -, -⟩ := GFACT S hD
                  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => S.ν with hP
                  -- policies in cumulative coordinates
                  obtain ⟨pol, hpol⟩ : ∃ pol : Policy → Policy, ∀ Z k h i, pol Z k h i = Z k h i - ∑ j, h j :=
                    ⟨fun Z k h i => Z k h i - ∑ j, h j, fun _ _ _ _ => rfl⟩
                  obtain ⟨Cl, hCl⟩ : ∃ Cl : Policy → Prop, ∀ Z, Cl Z ↔ (MeasurablePolicy Z ∧
                      (∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N, x0 i 1 ≤ Z k h i ∧ Z k h i ≤ K) ∧
                      ∀ᵐ ω ∂P, ∀ n, ∀ i ∈ Finset.Icc 1 S.N,
                        (if 1 ≤ n then Z (n-1) (fun j : Fin (n-1) => ω j.val) i else x0 i 1) ≤
                            Z n (fun j : Fin n => ω j.val) i ∧
                        ∀ k ∈ S.predecessors i, Z n (fun j : Fin n => ω j.val) i ≤
                          if S.lead k ≤ n then Z (n - S.lead k) (fun j : Fin (n - S.lead k) => ω j.val) k
                            else x0 k (S.lead k - n)) := ⟨_, fun _ => Iff.rfl⟩
                  have hfeas : ∀ Z, Cl Z → S.Feasible x0 (pol Z) := by
                    intro Z hZ
                    obtain ⟨h1, h2, h3⟩ := (hCl Z).1 hZ
                    refine ⟨?_, ?_⟩
                    · intro k i
                      simp only [hpol]
                      exact (h1 k i).sub (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
                    · filter_upwards [h3] with ω hω
                      refine ((PF S x0 (pol Z) ω (fun i n => Z n (fun j : Fin n => ω j.val) i) ?_).2.2).2 hω
                      intro i n
                      rw [hpol, Fin.sum_univ_eq_sum_range (fun j => ω j) n]; ring
                  have hback : ∀ σ : Policy, S.Feasible x0 σ →
                        (∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                          x0 i 1 ≤ σ k h i + ∑ j, h j ∧ σ k h i + ∑ j, h j ≤ K) →
                        ∃ Z, Cl Z ∧ pol Z = σ := by
                    intro σ hσ hb
                    refine ⟨fun k h i => σ k h i + ∑ j, h j, (hCl _).2 ⟨?_, hb, ?_⟩, ?_⟩
                    · intro k i
                      exact (hσ.1 k i).add (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
                    · filter_upwards [hσ.2] with ω hω
                      refine ((PF S x0 σ ω (fun i n => σ n (fun j : Fin n => ω j.val) i + ∑ j : Fin n, ω j.val) ?_).2.2).1 hω
                      intro i n
                      rw [Fin.sum_univ_eq_sum_range (fun j => ω j) n]
                    · funext k h i
                      rw [hpol]; ring
                  -- cost facts
                  obtain ⟨pc, hpc⟩ : ∃ pc : Policy → ℕ → (ℕ → ℝ) → ℝ, ∀ Z k ω, pc Z k ω =
                      S.periodCost (pol Z) ω (k+1) := ⟨_, fun _ _ _ => rfl⟩
                  have hdec : ∀ Z ω i k, decision (pol Z) ω i (k+1) =
                      Z k (fun j : Fin k => ω j.val) i - ∑ j : Fin k, ω j.val := by
                    intro Z ω i k
                    exact hpol Z k (fun j : Fin k => ω j.val) i
                  obtain ⟨J, hJ⟩ : ∃ J : Policy → ℝ, ∀ Z, J Z = ∑' k, S.α ^ k * ∫ ω, pc Z k ω ∂P := ⟨_, fun _ => rfl⟩
                  have hcost : ∀ Z, Cl Z → (∀ k, Integrable (pc Z k) P) ∧
                      Summable (fun k => S.α ^ k * ∫ ω, |pc Z k ω| ∂P) ∧
                      Summable (fun k => S.α ^ k * ∫ ω, pc Z k ω ∂P) ∧ S.cost (pol Z) = (J Z : EReal) := by
                    intro Z hZ
                    have hb := ((hCl Z).1 hZ).2.1
                    have hA : ∃ A : ℝ, ∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                        |pol Z k h i + ∑ j, h j| ≤ A * (k + 1) := by
                      refine ⟨∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| + |K|, ?_⟩
                      intro k h i hi
                      rw [hpol, sub_add_cancel]
                      have h0 : 0 ≤ ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
                      have h1 : |x0 i 1| ≤ ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| :=
                        Finset.single_le_sum (f := fun i => |x0 i 1|) (fun _ _ => abs_nonneg _) hi
                      have h2 : |Z k h i| ≤ ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| + |K| := by
                        have := hb k h i hi
                        rw [abs_le]
                        constructor
                        · linarith [neg_abs_le (x0 i 1), abs_nonneg K]
                        · linarith [le_abs_self K]
                      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
                      nlinarith [abs_nonneg K]
                    obtain ⟨-, -, -, c4, -, c6, c7, c8⟩ := COST S hN hD hα0 hα1 (pol Z) (hfeas Z hZ).1 hA
                    have e : ∀ k, pc Z k = fun ω => S.periodCost (pol Z) ω (k+1) := fun k => funext fun ω => hpc Z k ω
                    refine ⟨fun k => by rw [e]; exact c4 k, ?_, ?_, ?_⟩
                    · simpa only [e] using c6
                    · simpa only [e] using c7
                    · rw [c8, hJ]; simp only [e]; rfl
                  have hLIP : ∀ Z Z' : Policy, ∀ k ω, |pc Z k ω - pc Z' k ω| ≤
                      (∑ i ∈ Finset.Icc 1 S.N, |S.α ^ S.lead i * S.h i| *
                        |Z k (fun j : Fin k => ω j.val) i - Z' k (fun j : Fin k => ω j.val) i|) +
                      |S.α ^ S.lead 1 * (S.p + S.H1)| *
                        |Z k (fun j : Fin k => ω j.val) 1 - Z' k (fun j : Fin k => ω j.val) 1| := by
                    intro Z Z' k ω
                    have hGabs : ∀ y y' : ℝ, |(∫ x, max (x - y) 0 ∂S.leadDemandLaw) -
                        (∫ x, max (x - y') 0 ∂S.leadDemandLaw)| ≤ |y - y'| := by
                      intro y y'
                      rcases le_total y y' with h | h
                      · have := hG y y' h
                        rw [abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact this.2
                      · have := hG y' y h
                        rw [abs_sub_comm, abs_of_nonneg this.1, abs_of_nonneg (by linarith)]; exact this.2
                    rw [hpc, hpc]
                    simp only [Model.periodCost, hdec]
                    have key := hGabs (Z k (fun j : Fin k => ω j.val) 1 - ∑ j : Fin k, ω j.val)
                      (Z' k (fun j : Fin k => ω j.val) 1 - ∑ j : Fin k, ω j.val)
                    rw [sub_sub_sub_cancel_right] at key
                    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub]
                    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                      rw [← mul_sub, abs_mul, sub_sub_sub_cancel_right]
                    · rw [abs_mul]
                      exact mul_le_mul_of_nonneg_left key (abs_nonneg _)
                  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ Z Z', Cl Z → Cl Z' → ∀ k ω, |pc Z k ω - pc Z' k ω| ≤ B := by
                    refine ⟨(∑ i ∈ Finset.Icc 1 S.N, |S.α ^ S.lead i * S.h i| * (K - x0 i 1)) +
                      |S.α ^ S.lead 1 * (S.p + S.H1)| * (K - x0 1 1), ?_, ?_⟩
                    · refine add_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) ?_)
                        (mul_nonneg (abs_nonneg _) ?_)
                      · linarith [hK i hi]
                      · linarith [hK 1 h1N]
                    · intro Z Z' hZ hZ' k ω
                      have b1 := ((hCl Z).1 hZ).2.1 k (fun j : Fin k => ω j.val)
                      have b2 := ((hCl Z').1 hZ').2.1 k (fun j : Fin k => ω j.val)
                      refine (hLIP Z Z' k ω).trans (add_le_add (Finset.sum_le_sum fun i hi => ?_) ?_)
                      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                        rw [abs_le]; constructor <;> linarith [b1 i hi, b2 i hi, (b1 i hi).1, (b1 i hi).2, (b2 i hi).1, (b2 i hi).2]
                      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                        rw [abs_le]; constructor <;> linarith [(b1 1 h1N).1, (b1 1 h1N).2, (b2 1 h1N).1, (b2 1 h1N).2]
                  -- limits
                  have hlim : ∀ (Zs : ℕ → Policy) (Z : Policy), (∀ n, Cl (Zs n)) → MeasurablePolicy Z →
                      (∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                        Filter.Tendsto (fun n => Zs n k h i) Filter.atTop (nhds (Z k h i))) →
                      Cl Z ∧ Filter.Tendsto (fun n => J (Zs n)) Filter.atTop (nhds (J Z)) := by
                    intro Zs Z hZs hmeas hconv
                    have hZ : Cl Z := by
                      refine (hCl Z).2 ⟨hmeas, ?_, ?_⟩
                      · intro k h i hi
                        exact ⟨ge_of_tendsto' (hconv k h i hi) fun n => (((hCl _).1 (hZs n)).2.1 k h i hi).1,
                          le_of_tendsto' (hconv k h i hi) fun n => (((hCl _).1 (hZs n)).2.1 k h i hi).2⟩
                      · filter_upwards [ae_all_iff.2 fun n => ((hCl _).1 (hZs n)).2.2] with ω hω
                        intro n i hi
                        refine ⟨?_, ?_⟩
                        · refine le_of_tendsto_of_tendsto' ?_ (hconv n (fun j : Fin n => ω j.val) i hi)
                            (fun m => (hω m n i hi).1)
                          split_ifs
                          · exact hconv _ _ i hi
                          · exact tendsto_const_nhds
                        · intro k hk
                          have hkI : k ∈ Finset.Icc 1 S.N := (Finset.mem_filter.1 hk).1
                          refine le_of_tendsto_of_tendsto' (hconv n (fun j : Fin n => ω j.val) i hi) ?_
                            (fun m => (hω m n i hi).2 k hk)
                          split_ifs
                          · exact hconv _ _ k hkI
                          · exact tendsto_const_nhds
                    refine ⟨hZ, ?_⟩
                    obtain ⟨ci, cs, -, -⟩ := hcost Z hZ
                    have hpt : ∀ k ω, Filter.Tendsto (fun n => pc (Zs n) k ω) Filter.atTop (nhds (pc Z k ω)) := by
                      intro k ω
                      rw [tendsto_iff_norm_sub_tendsto_zero]
                      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hLIP (Zs n) Z k ω) ?_
                      have hz : ∀ i ∈ Finset.Icc 1 S.N, Filter.Tendsto (fun n => |Zs n k (fun j : Fin k => ω j.val) i -
                          Z k (fun j : Fin k => ω j.val) i|) Filter.atTop (nhds 0) := by
                        intro i hi
                        have := (hconv k (fun j : Fin k => ω j.val) i hi)
                        rw [tendsto_iff_norm_sub_tendsto_zero] at this
                        exact this
                      have e0 : (0:ℝ) = (∑ i ∈ Finset.Icc 1 S.N, |S.α ^ S.lead i * S.h i| * 0) +
                        |S.α ^ S.lead 1 * (S.p + S.H1)| * 0 := by simp
                      rw [e0]
                      exact (tendsto_finsetSum _ fun i hi => (hz i hi).const_mul _).add ((hz 1 h1N).const_mul _)
                    have hbd : ∀ n k ω, |pc (Zs n) k ω| ≤ |pc Z k ω| + B := by
                      intro n k ω
                      have := hB (Zs n) Z (hZs n) hZ k ω
                      have h2 := abs_sub_abs_le_abs_sub (pc (Zs n) k ω) (pc Z k ω)
                      linarith
                    have hbi : ∀ k, Integrable (fun ω => |pc Z k ω| + B) P := fun k =>
                      (ci k).abs.add (integrable_const B)
                    have hint : ∀ k, Filter.Tendsto (fun n => ∫ ω, pc (Zs n) k ω ∂P) Filter.atTop
                        (nhds (∫ ω, pc Z k ω ∂P)) := by
                      intro k
                      refine tendsto_integral_of_dominated_convergence (fun ω => |pc Z k ω| + B) ?_ (hbi k) ?_ ?_
                      · intro n; exact ((hcost (Zs n) (hZs n)).1 k).aestronglyMeasurable
                      · intro n; exact Filter.Eventually.of_forall fun ω => hbd n k ω
                      · exact Filter.Eventually.of_forall fun ω => hpt k ω
                    simp only [hJ]
                    refine tendsto_tsum_of_dominated_convergence
                      (bound := fun k => S.α ^ k * ∫ ω, |pc Z k ω| ∂P + S.α ^ k * B) ?_ ?_ ?_
                    · exact cs.add ((summable_geometric_of_lt_one hα0.le hα1).mul_right B)
                    · intro k; exact (hint k).const_mul _
                    · refine Filter.Eventually.of_forall fun n k => ?_
                      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα0.le k), ← mul_add]
                      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0.le k)
                      have : ∫ ω, (|pc Z k ω| + B) ∂P = ∫ ω, |pc Z k ω| ∂P + B := by
                        rw [integral_add (ci k).abs (integrable_const B)]; simp
                      rw [← this]
                      exact norm_integral_le_of_norm_le (hbi k) (Filter.Eventually.of_forall fun ω => hbd n k ω)
                  -- lattice
                  have hmod : ∀ Z Z' : Policy, Cl Z → Cl Z' →
                      Cl (fun k h i => min (Z k h i) (Z' k h i)) ∧ Cl (fun k h i => max (Z k h i) (Z' k h i)) ∧
                      J (fun k h i => min (Z k h i) (Z' k h i)) + J (fun k h i => max (Z k h i) (Z' k h i)) =
                        J Z + J Z' := by
                    intro Z Z' hZ hZ'
                    obtain ⟨m1, b1, f1⟩ := (hCl Z).1 hZ
                    obtain ⟨m2, b2, f2⟩ := (hCl Z').1 hZ'
                    have cmin : Cl (fun k h i => min (Z k h i) (Z' k h i)) := by
                      refine (hCl _).2 ⟨fun k i => (m1 k i).min (m2 k i), ?_, ?_⟩
                      · intro k h i hi
                        exact ⟨le_min (b1 k h i hi).1 (b2 k h i hi).1, (min_le_left _ _).trans (b1 k h i hi).2⟩
                      · filter_upwards [f1, f2] with ω h1 h2
                        intro n i hi
                        have g1 := h1 n i hi
                        have g2 := h2 n i hi
                        refine ⟨?_, ?_⟩
                        · have a1 := g1.1
                          have a2 := g2.1
                          split_ifs at a1 a2 ⊢ with hc
                          · exact min_le_min a1 a2
                          · exact le_min a1 a2
                        · intro k hk
                          have a1 := g1.2 k hk
                          have a2 := g2.2 k hk
                          split_ifs at a1 a2 ⊢ with hc
                          · exact min_le_min a1 a2
                          · exact (min_le_left _ _).trans a1
                    have cmax : Cl (fun k h i => max (Z k h i) (Z' k h i)) := by
                      refine (hCl _).2 ⟨fun k i => (m1 k i).max (m2 k i), ?_, ?_⟩
                      · intro k h i hi
                        exact ⟨(b1 k h i hi).1.trans (le_max_left _ _), max_le (b1 k h i hi).2 (b2 k h i hi).2⟩
                      · filter_upwards [f1, f2] with ω h1 h2
                        intro n i hi
                        have g1 := h1 n i hi
                        have g2 := h2 n i hi
                        refine ⟨?_, ?_⟩
                        · have a1 := g1.1
                          have a2 := g2.1
                          split_ifs at a1 a2 ⊢ with hc
                          · exact max_le_max a1 a2
                          · exact a1.trans (le_max_left _ _)
                        · intro k hk
                          have a1 := g1.2 k hk
                          have a2 := g2.2 k hk
                          split_ifs at a1 a2 ⊢ with hc
                          · exact max_le_max a1 a2
                          · exact max_le a1 a2
                    refine ⟨cmin, cmax, ?_⟩
                    obtain ⟨i1, -, s1, -⟩ := hcost _ hZ
                    obtain ⟨i2, -, s2, -⟩ := hcost _ hZ'
                    obtain ⟨i3, -, s3, -⟩ := hcost _ cmin
                    obtain ⟨i4, -, s4, -⟩ := hcost _ cmax
                    simp only [hJ]
                    rw [← s1.tsum_add s2, ← s3.tsum_add s4]
                    refine tsum_congr fun k => ?_
                    rw [← mul_add, ← mul_add, ← integral_add (i1 k) (i2 k), ← integral_add (i3 k) (i4 k)]
                    congr 1
                    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
                    simp only [hpc, Model.periodCost, hdec]
                    have hs : ∀ a b c d : ℝ, ∀ D : ℝ, a * (min c d - D) + a * (max c d - D) = a * (c - D) + a * (d - D) := by
                      intro a b c d D
                      rcases le_total c d with h | h
                      · rw [min_eq_left h, max_eq_right h]
                      · rw [min_eq_right h, max_eq_left h]; ring
                    refine (add_add_add_comm _ _ _ _).trans (Eq.trans ?_ (add_add_add_comm _ _ _ _))
                    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    congr 1
                    · exact Finset.sum_congr rfl fun i _ => hs _ 0 _ _ _
                    · rcases le_total (Z k (fun j : Fin k => ω j.val) 1) (Z' k (fun j : Fin k => ω j.val) 1) with h | h
                      · rw [min_eq_left h, max_eq_right h]
                      · rw [min_eq_right h, max_eq_left h]; ring
                  -- nonempty
                  have hanti : ∀ i ∈ Finset.Icc 1 S.N, ∀ s ≥ 1, x0 i (s) ≤ x0 i 1 := by
                    intro i hi s hs
                    induction s, hs using Nat.le_induction with
                    | base => exact le_rfl
                    | succ n hn ih => exact (hWF.1 i hi n hn).trans ih
                  have hanti2 : ∀ i ∈ Finset.Icc 1 S.N, ∀ s ≥ 1, ∀ t ≥ s, x0 i t ≤ x0 i s := by
                    intro i hi s hs t ht
                    induction t, ht using Nat.le_induction with
                    | base => exact le_rfl
                    | succ n hn ih => exact (hWF.1 i hi n (le_trans hs hn)).trans ih
                  have h0 : Cl (fun _ _ i => x0 i 1) := by
                    refine (hCl _).2 ⟨fun k i => measurable_const, fun k h i hi => ⟨le_rfl, hK i hi⟩, ?_⟩
                    refine Filter.Eventually.of_forall fun ω n i hi => ⟨by simp, fun k hk => ?_⟩
                    have hkI : k ∈ Finset.Icc 1 S.N := (Finset.mem_filter.1 hk).1
                    have h := hWF.2 i hi k hk 1 le_rfl
                    split_ifs with hc
                    · exact h.trans (hanti2 k hkI 1 le_rfl _ (by omega))
                    · exact h.trans (hanti2 k hkI _ (by omega) _ (by omega))
                  have hbelow : BddBelow {r | ∃ Z, Cl Z ∧ J Z = r} := by
                    refine ⟨J (fun _ _ i => x0 i 1) - B * (1 - S.α)⁻¹, ?_⟩
                    rintro _ ⟨Z, hZ, rfl⟩
                    obtain ⟨i1, -, s1, -⟩ := hcost _ hZ
                    obtain ⟨i2, -, s2, -⟩ := hcost _ h0
                    have hgeo := (summable_geometric_of_lt_one hα0.le hα1)
                    rw [← tsum_geometric_of_lt_one hα0.le hα1, ← tsum_mul_left, hJ, hJ, ← s2.tsum_sub (hgeo.mul_left B)]
                    refine Summable.tsum_le_tsum (fun k => ?_) (s2.sub (hgeo.mul_left B)) s1
                    have : ∫ ω, pc (fun _ _ i => x0 i 1) k ω ∂P - B ≤ ∫ ω, pc Z k ω ∂P := by
                      have e : ∫ ω, (pc (fun _ _ i => x0 i 1) k ω - B) ∂P = ∫ ω, pc (fun _ _ i => x0 i 1) k ω ∂P - B := by
                        rw [integral_sub (i2 k) (integrable_const B)]; simp
                      rw [← e]
                      refine integral_mono ((i2 k).sub (integrable_const B)) (i1 k) fun ω => ?_
                      have := (abs_le.1 (hB Z _ hZ h0 k ω)).1
                      show pc (fun _ _ i => x0 i 1) k ω - B ≤ pc Z k ω
                      linarith
                    have hp := pow_nonneg hα0.le k
                    nlinarith
                  set Js : ℝ := sInf {r | ∃ Z, Cl Z ∧ J Z = r} with hJs
                  have hJle : ∀ Z, Cl Z → Js ≤ J Z := fun Z hZ => csInf_le hbelow ⟨Z, hZ, rfl⟩
                  have hseq : ∀ n : ℕ, ∃ Z, Cl Z ∧ J Z ≤ Js + (1/2) ^ n := by
                    intro n
                    have hlt : Js < Js + (1/2) ^ n := by
                      have : (0:ℝ) < (1/2)^n := by positivity
                      linarith
                    obtain ⟨r, ⟨Z, hZ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
                      (⟨_, _, h0, rfl⟩ : Set.Nonempty {r | ∃ Z, Cl Z ∧ J Z = r}) hlt
                    exact ⟨Z, hZ, hr.le⟩
                  choose Zs hZsC hZsJ using hseq
                  obtain ⟨U, hU0, hU1⟩ : ∃ U : ℕ → ℕ → Policy, (∀ m, U m 0 = Zs m) ∧
                      ∀ m n, U m (n+1) = fun k h i => max (U m n k h i) (Zs (m+n+1) k h i) :=
                    ⟨fun m n => Nat.rec (Zs m) (fun n z k h i => max (z k h i) (Zs (m+n+1) k h i)) n,
                      fun m => rfl, fun m n => rfl⟩
                  have hUC : ∀ m n, Cl (U m n) ∧ J (U m n) ≤ Js + 2 * (1/2)^m - (1/2)^(m+n) := by
                    intro m n
                    induction n with
                    | zero =>
                      rw [hU0]; refine ⟨hZsC m, ?_⟩
                      have := hZsJ m
                      simp only [add_zero]; linarith
                    | succ n ih =>
                      obtain ⟨c1, c2, c3⟩ := hmod _ _ ih.1 (hZsC (m+n+1))
                      rw [hU1]
                      refine ⟨c2, ?_⟩
                      have e1 := hJle _ c1
                      have e2 := hZsJ (m+n+1)
                      have e3 := ih.2
                      have e4 : ((1:ℝ)/2)^(m+n+1) = (1/2)^(m+n) / 2 := by rw [pow_succ]; ring
                      rw [show m + (n+1) = m+n+1 by ring]
                      linarith
                  have hUmono : ∀ m k h i, Monotone (fun n => U m n k h i) := by
                    intro m k h i
                    refine monotone_nat_of_le_succ fun n => ?_
                    simp only [hU1]
                    exact le_max_left _ _
                  have hUbd : ∀ m k h, ∀ i ∈ Finset.Icc 1 S.N, BddAbove (Set.range fun n => U m n k h i) := by
                    intro m k h i hi
                    refine ⟨K, ?_⟩
                    rintro _ ⟨n, rfl⟩
                    exact (((hCl _).1 (hUC m n).1).2.1 k h i hi).2
                  obtain ⟨V, hV⟩ : ∃ V : ℕ → Policy, ∀ m k h i, V m k h i = ⨆ n, U m n k h i := 
                    ⟨fun m k h i => ⨆ n, U m n k h i, fun _ _ _ _ => rfl⟩
                  have hVm : ∀ m, MeasurablePolicy (V m) := by
                    intro m k i
                    simp only [hV]
                    exact Measurable.iSup fun n => ((hCl _).1 (hUC m n).1).1 k i
                  have hVC : ∀ m, Cl (V m) ∧ J (V m) ≤ Js + 2 * (1/2)^m := by
                    intro m
                    obtain ⟨c1, c2⟩ := hlim (U m) (V m) (fun n => (hUC m n).1) (hVm m) (by
                      intro k h i hi
                      rw [hV]
                      exact tendsto_atTop_ciSup (hUmono m k h i) (hUbd m k h i hi))
                    refine ⟨c1, le_of_tendsto' c2 fun n => ?_⟩
                    have := (hUC m n).2
                    have h2 : (0:ℝ) < (1/2)^(m+n) := by positivity
                    linarith
                  have hUU : ∀ m n k h i, U (m+1) n k h i ≤ U m (n+1) k h i := by
                    intro m n k h i
                    induction n with
                    | zero => rw [hU0, hU1]; exact le_max_right _ _
                    | succ n ih =>
                      rw [hU1, hU1 m (n+1), show m+1+n+1 = m+(n+1)+1 by ring]
                      exact max_le_max ih le_rfl
                  have hVanti : ∀ k h, ∀ i ∈ Finset.Icc 1 S.N, Antitone (fun m => V m k h i) := by
                    intro k h i hi
                    refine antitone_nat_of_succ_le fun m => ?_
                    simp only [hV]
                    exact ciSup_le fun n => (hUU m n k h i).trans (le_ciSup (hUbd m k h i hi) (n+1))
                  obtain ⟨X, hX⟩ : ∃ X : Policy, ∀ k h i, X k h i = ⨅ m, V m k h i := 
                    ⟨fun k h i => ⨅ m, V m k h i, fun _ _ _ => rfl⟩
                  have hXm : MeasurablePolicy X := by
                    intro k i
                    simp only [hX]
                    exact Measurable.iInf fun m => hVm m k i
                  obtain ⟨hXC, hXl⟩ := hlim V X (fun m => (hVC m).1) hXm (by
                    intro k h i hi
                    rw [hX]
                    refine tendsto_atTop_ciInf (hVanti k h i hi) ⟨x0 i 1, ?_⟩
                    rintro _ ⟨n, rfl⟩
                    exact (((hCl _).1 (hVC n).1).2.1 k h i hi).1)
                  have hXJ : J X ≤ Js := by
                    refine le_of_tendsto_of_tendsto' hXl ?_ (fun m => (hVC m).2)
                    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul 2
                    simpa using this.const_add Js
                  refine ⟨pol X, hfeas X hXC, ?_, ?_⟩
                  · intro k h i hi
                    rw [hpol, sub_add_cancel]
                    exact ((hCl X).1 hXC).2.1 k h i hi
                  · intro σ hσ hb
                    obtain ⟨Z, hZ, rfl⟩ := hback σ hσ hb
                    rw [(hcost X hXC).2.2.2, (hcost Z hZ).2.2.2]
                    exact EReal.coe_le_coe_iff.2 (hXJ.trans (hJle Z hZ))
                have DEM : ∀ (S : Model) [IsProbabilityMeasure S.ν], S.ValidDemand → ∀ K : ℝ,
                    ∃ B : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n,
                      (Measure.infinitePi fun _ : ℕ => S.ν).real
                        {ω : ℕ → ℝ | ∑ j ∈ Finset.range k, ω j < K} ≤ B := by
                  intro S _ hD K
                  obtain ⟨hneg, -, hint, hmean⟩ := hD
                  have hnn : ∀ᵐ x ∂S.ν, 0 ≤ x := by
                    rw [ae_iff]
                    convert hneg using 2
                    ext x
                    simp
                  have hexpint : Integrable (fun x : ℝ => Real.exp (-x)) S.ν := by
                    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
                    filter_upwards [hnn] with x hx
                    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                    exact Real.exp_le_one_iff.2 (by linarith)
                  set ρ : ℝ := ∫ x, Real.exp (-x) ∂S.ν with hρ
                  have hρ0 : 0 ≤ ρ := integral_nonneg fun x => (Real.exp_pos _).le
                  have hρ1 : ρ < 1 := by
                    have hle : (fun x : ℝ => Real.exp (-x)) ≤ᵐ[S.ν] fun _ => (1 : ℝ) := by
                      filter_upwards [hnn] with x hx
                      exact Real.exp_le_one_iff.2 (by linarith)
                    have h1 : ρ ≤ 1 := by
                      have := integral_mono_ae hexpint (integrable_const (1 : ℝ)) hle
                      simpa using this
                    refine lt_of_le_of_ne h1 fun heq => ?_
                    have h2 : ∫ x, Real.exp (-x) ∂S.ν = ∫ _x, (1 : ℝ) ∂S.ν := by
                      rw [← hρ, heq]; simp
                    have h3 := (integral_eq_iff_of_ae_le hexpint (integrable_const (1 : ℝ)) hle).1 h2
                    have h4 : (fun x : ℝ => x) =ᵐ[S.ν] fun _ => (0 : ℝ) := by
                      filter_upwards [h3] with x hx
                      have : -x = 0 := Real.exp_eq_one_iff _ |>.1 hx
                      linarith
                    have h5 := integral_congr_ae h4
                    simp only [integral_zero] at h5
                    linarith
                  set P := (Measure.infinitePi fun _ : ℕ => S.ν) with hP
                  have hind : ProbabilityTheory.iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) => ω j) P :=
                    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => S.ν) (X := fun _ x => x)
                      (fun _ => measurable_id)
                  have hmp : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → ℝ => ω j) P S.ν := fun j =>
                    measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) j
                  have hmgf : ∀ j : ℕ, ProbabilityTheory.mgf (fun ω : ℕ → ℝ => ω j) P (-1) = ρ := by
                    intro j
                    have : ∫ ω, Real.exp (-(ω j)) ∂P = ∫ x, Real.exp (-x) ∂(P.map (fun ω : ℕ → ℝ => ω j)) :=
                      (integral_map (f := fun x : ℝ => Real.exp (-x)) (hmp j).measurable.aemeasurable
                        (by fun_prop : Measurable fun x : ℝ => Real.exp (-x)).aestronglyMeasurable).symm
                    rw [(hmp j).map_eq] at this
                    simp only [ProbabilityTheory.mgf, neg_mul, one_mul]
                    rw [this]
                  have hmgfs : ∀ k : ℕ, ProbabilityTheory.mgf
                      (fun ω : ℕ → ℝ => ∑ j ∈ Finset.range k, ω j) P (-1) = ρ ^ k := by
                    intro k
                    have h := hind.mgf_sum (fun j => measurable_pi_apply j) (Finset.range k) (t := -1)
                    have hfun : (∑ j ∈ Finset.range k, fun ω : ℕ → ℝ => ω j) =
                        fun ω : ℕ → ℝ => ∑ j ∈ Finset.range k, ω j := by
                      ext ω; simp
                    rw [hfun] at h
                    rw [h, Finset.prod_congr rfl (fun j _ => hmgf j)]
                    simp
                  have hnnP : ∀ᵐ ω ∂P, ∀ j, 0 ≤ ω j := by
                    rw [ae_all_iff]
                    intro j
                    exact (hmp j).quasiMeasurePreserving.ae hnn
                  have hbd : ∀ k : ℕ, P.real {ω : ℕ → ℝ | ∑ j ∈ Finset.range k, ω j < K} ≤
                      Real.exp K * ρ ^ k := by
                    intro k
                    have hi : Integrable (fun ω : ℕ → ℝ => Real.exp (-1 * ∑ j ∈ Finset.range k, ω j)) P := by
                      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
                      · exact (by fun_prop : Measurable fun ω : ℕ → ℝ =>
                          Real.exp (-1 * ∑ j ∈ Finset.range k, ω j)).aestronglyMeasurable
                      · filter_upwards [hnnP] with ω hω
                        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                        have : 0 ≤ ∑ j ∈ Finset.range k, ω j := Finset.sum_nonneg fun j _ => hω j
                        exact Real.exp_le_one_iff.2 (by linarith)
                    have h := ProbabilityTheory.measure_le_le_exp_mul_mgf K (by norm_num : (-1 : ℝ) ≤ 0) hi
                    rw [hmgfs k] at h
                    simp only [neg_neg, one_mul] at h
                    refine le_trans (measureReal_mono ?_) h
                    intro ω hω
                    have hω' : ∑ j ∈ Finset.range k, ω j < K := hω
                    exact hω'.le
                  refine ⟨Real.exp K * (1 - ρ)⁻¹, fun n => ?_⟩
                  calc _ ≤ ∑ k ∈ Finset.range n, Real.exp K * ρ ^ k := Finset.sum_le_sum fun k _ => hbd k
                    _ = Real.exp K * ∑ k ∈ Finset.range n, ρ ^ k := by rw [Finset.mul_sum]
                    _ ≤ Real.exp K * (1 - ρ)⁻¹ := by
                      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                      rw [← tsum_geometric_of_lt_one hρ0 hρ1]
                      exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ (fun i _ => pow_nonneg hρ0 i)
                have LINLIM : ∀ (S : Model), S.H1 = ∑ i ∈ Finset.Icc 1 S.N, S.h i →
                    Filter.Tendsto (fun β : ℝ => (1 - β) / β *
                      ((∫ x, x ∂S.ν) * (β ^ S.lead 1 * S.H1 - ∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i) *
                          (β / (1 - β) ^ 2) +
                        β ^ S.lead 1 * S.H1 * ((∫ x, x ∂S.ν) * (S.lead 1 + 1)) * (1 - β)⁻¹ +
                        fixedConstant S β))
                      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
                  intro S hH
                  set lam : ℝ := ∫ x, x ∂S.ν with hlam
                  let F : ℝ → ℝ := fun β => ∑ i ∈ Finset.Icc 1 S.N, S.h i * lam *
                    (((∑ j ∈ Finset.range (S.lead i), β ^ j) - ∑ j ∈ Finset.range (S.lead 1), β ^ j) +
                      (β ^ S.lead 1 * (S.lead 1 + 1) - (S.lead i + 1) * β ^ S.lead i) / β)
                  have hF1 : F 1 = 0 := by
                    apply Finset.sum_eq_zero
                    intro i _
                    simp
                  have hFc : ContinuousAt F 1 := by
                    apply tendsto_finsetSum
                    intro i _
                    apply Filter.Tendsto.mul tendsto_const_nhds
                    apply Filter.Tendsto.add
                    · have : Continuous (fun β : ℝ => (∑ j ∈ Finset.range (S.lead i), β ^ j) -
                          ∑ j ∈ Finset.range (S.lead 1), β ^ j) := by fun_prop
                      exact this.continuousAt
                    · have : ContinuousAt (fun β : ℝ =>
                          (β ^ S.lead 1 * ((S.lead 1 : ℝ) + 1) - (S.lead i + 1) * β ^ S.lead i) / β) 1 := by
                        apply ContinuousAt.div
                        · fun_prop
                        · fun_prop
                        · norm_num
                      exact this
                  have hT : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
                    have := hFc.tendsto
                    rw [hF1] at this
                    exact this.mono_left nhdsWithin_le_nhds
                  refine hT.congr' ?_
                  have hev : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), β ∈ Set.Ioo (0 : ℝ) 1 :=
                    Ioo_mem_nhdsLT (by norm_num)
                  filter_upwards [hev] with β hβ
                  have hb0 : β ≠ 0 := hβ.1.ne'
                  have hb1 : 1 - β ≠ 0 := by linarith [hβ.2]
                  have hg : ∀ n : ℕ, ∑ j ∈ Finset.range n, β ^ j = (1 - β ^ n) * (1 - β)⁻¹ := by
                    intro n
                    rw [eq_mul_inv_iff_mul_eq₀ hb1]
                    exact geom_sum_mul_neg β n
                  simp only [F, fixedConstant, ← hlam, hH]
                  simp only [hg]
                  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_neg_distrib,
                    Finset.sum_div, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro i _
                  field_simp
                  ring
                have P3LIM : ∀ (S : Model) [IsProbabilityMeasure S.ν], S.ValidTree → S.ValidDemand →
                    S.α = 1 → S.H1 = ∑ i ∈ Finset.Icc 1 S.N, S.h i → S.p = 0 →
                    ∀ (x0 : InitialPositions) (K : ℝ), S.WellFormedInitial x0 →
                    (∀ i ∈ Finset.Icc 1 S.N, x0 i 1 ≤ K) →
                    ∃ π : Policy, S.Feasible x0 π ∧
                      (∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                        x0 i 1 ≤ π k h i + ∑ j, h j ∧ π k h i + ∑ j, h j ≤ K) ∧
                      HasAverageCost S π 0 := by

                  intro S hP hT hD hα hH1 hp x0 K hWF hK
                  obtain ⟨⟨hM0, hs1, h1N⟩, hMrec, -, -, -⟩ := TREE S hT
                  have hN : 1 ≤ S.N := hT.1
                  obtain ⟨hG1, hG2, hG3⟩ := GFACT S hD
                  obtain ⟨hDpos, hDint⟩ := DSUM S hD
                  obtain ⟨B, hB⟩ := DEM S hD K
                  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => S.ν
                  have hPP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
                  let m : ℕ := (Finset.Icc 1 S.N).sup S.M
                  have hm : ∀ i ∈ Finset.Icc 1 S.N, S.M i ≤ m := fun i hi => Finset.le_sup (f := S.M) hi
                  let Z : ℕ → ℕ → ℝ := fun i n => if m ≤ n + S.M i then K else x0 i 1
                  let π : Policy := fun n h i => Z i n - ∑ j, h j
                  have hZ : ∀ i ∈ Finset.Icc 1 S.N, ∀ n, x0 i 1 ≤ Z i n ∧ Z i n ≤ K := by
                    intro i hi n
                    by_cases hc : m ≤ n + S.M i
                    · simp only [Z, if_pos hc]; exact ⟨hK i hi, le_rfl⟩
                    · simp only [Z, if_neg hc]; exact ⟨le_rfl, hK i hi⟩
                  have hx0anti : ∀ i ∈ Finset.Icc 1 S.N, ∀ s t : ℕ, 1 ≤ s → s ≤ t → x0 i t ≤ x0 i s := by
                    intro i hi s t hs hst
                    induction t, hst using Nat.le_induction with
                    | base => exact le_rfl
                    | succ t ht ih => exact (hWF.1 i hi t (le_trans hs ht)).trans ih
                  have hπmeas : MeasurablePolicy π := by
                    intro k i
                    simp only [π]
                    fun_prop
                  have hZeq : ∀ ω : ℕ → ℝ, ∀ i n, Z i n = π n (fun j : Fin n => ω j.val) i + ∑ j ∈ Finset.range n, ω j := by
                    intro ω i n
                    simp only [π]
                    rw [Finset.sum_range]; ring
                  have hbd : ∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                        x0 i 1 ≤ π k h i + ∑ j, h j ∧ π k h i + ∑ j, h j ≤ K := by
                    intro k h i hi
                    have : π k h i + ∑ j, h j = Z i k := by simp only [π]; ring
                    rw [this]; exact hZ i hi k
                  have hfeas : S.Feasible x0 π := by
                    refine ⟨hπmeas, Filter.Eventually.of_forall fun ω => ?_⟩
                    rw [(PF S x0 π ω Z (hZeq ω)).2.2]
                    intro n i hi
                    constructor
                    · split_ifs with hn
                      · by_cases hc : m ≤ n + S.M i
                        · simp only [Z, if_pos hc]
                          split_ifs
                          · exact le_rfl
                          · exact hK i hi
                        · have hc' : ¬ m ≤ n - 1 + S.M i := by omega
                          simp only [Z, if_neg hc, if_neg hc']; exact le_rfl
                      · exact (hZ i hi n).1
                    · intro k hk
                      have hk' := (Finset.mem_filter.mp hk)
                      have hMk : S.M k = S.lead k + S.M i := by rw [hMrec k hk'.1, hk'.2]
                      have hx : x0 i 1 ≤ x0 k (1 + S.lead k) := hWF.2 i hi k hk 1 le_rfl
                      split_ifs with hl
                      · by_cases hc : m ≤ n + S.M i
                        · have hc' : m ≤ n - S.lead k + S.M k := by omega
                          simp only [Z, if_pos hc, if_pos hc']; exact le_rfl
                        · simp only [Z, if_neg hc]
                          exact hx.trans ((hx0anti k hk'.1 1 _ le_rfl (by omega)).trans (hZ k hk'.1 _).1)
                      · have hc : ¬ m ≤ n + S.M i := by
                          have := hm k hk'.1
                          have : m ≥ S.M k := this
                          intro hc
                          omega
                        simp only [Z, if_neg hc]
                        exact hx.trans (hx0anti k hk'.1 _ _ (by omega) (by omega))
                  refine ⟨π, hfeas, hbd, ?_⟩
                  have h1K := hK 1 h1N
                  let lam : ℝ := ∫ x, x ∂S.ν
                  let A : ℝ → ℝ := fun β => ∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i
                  let b : ℝ → ℝ := fun β => β ^ S.lead 1 * S.H1
                  let C1 : ℝ := (∑ i ∈ Finset.Icc 1 S.N, |S.h i| * (K - x0 i 1)) + |S.H1| * (2 * |x0 1 1| + 2 * |K|)
                  have hC1 : 0 ≤ C1 := by
                    have : 0 ≤ ∑ i ∈ Finset.Icc 1 S.N, |S.h i| * (K - x0 i 1) :=
                      Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) (by linarith [hK i hi])
                    have h2 : 0 ≤ |S.H1| * (2 * |x0 1 1| + 2 * |K|) := by positivity
                    simp only [C1]; linarith
                  -- backlog error
                  have hGerr : ∀ z d : ℝ, 0 ≤ d →
                      0 ≤ (∫ x, max (x - (z - d)) 0 ∂S.leadDemandLaw) - (lam * (S.lead 1 + 1) - (z - d)) ∧
                      (∫ x, max (x - (z - d)) 0 ∂S.leadDemandLaw) - (lam * (S.lead 1 + 1) - (z - d)) ≤ |z| ∧
                      (z ≤ d → (∫ x, max (x - (z - d)) 0 ∂S.leadDemandLaw) - (lam * (S.lead 1 + 1) - (z - d)) = 0) := by
                    intro z d hd
                    refine ⟨by linarith [(hG2 (z - d)).2], ?_, ?_⟩
                    · by_cases hzd : z ≤ d
                      · rw [hG3 (z - d) (by linarith)]
                        have := abs_nonneg z
                        simp only [lam]; linarith
                      · have h0 := (hG1 0 (z - d) (by linarith)).1
                        have h00 := hG3 0 le_rfl
                        have := le_abs_self z
                        rw [h00] at h0
                        simp only [lam]; linarith
                    · intro hzd
                      rw [hG3 (z - d) (by linarith)]
                      simp only [lam]; ring
                  let dd : ℕ → (ℕ → ℝ) → ℝ := fun n ω => ∑ j ∈ Finset.range n, ω j
                  -- pathwise error bound
                  have hpath : ∀ β : ℝ, 0 < β → β < 1 → ∀ ω : ℕ → ℝ, (∀ j, 0 ≤ ω j) → ∀ n,
                      |(atDiscount S β).periodCost π ω (n + 1) -
                        (K * (A β - b β) + dd n ω * (b β - A β) + b β * (lam * (S.lead 1 + 1)))| ≤
                      (if n < m then C1 else 0) + |S.H1| * |K| * (if dd n ω < K then 1 else 0) := by
                    intro β hβ0 hβ1 ω hω n
                    have hd : 0 ≤ dd n ω := Finset.sum_nonneg fun j _ => hω j
                    have hdec : ∀ i, decision π ω i (n + 1) = Z i n - dd n ω := fun i =>
                      (PF S x0 π ω Z (hZeq ω)).1 i n
                    have hpow : ∀ l : ℕ, 0 ≤ β ^ l ∧ β ^ l ≤ 1 := fun l =>
                      ⟨pow_nonneg hβ0.le l, pow_le_one₀ hβ0.le hβ1.le⟩
                    have hpc : (atDiscount S β).periodCost π ω (n + 1) =
                        (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * (Z i n - dd n ω)) +
                          β ^ S.lead 1 * S.H1 * ∫ x, max (x - (Z 1 n - dd n ω)) 0 ∂S.leadDemandLaw := by
                      have : (atDiscount S β).periodCost π ω (n + 1) =
                        (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * decision π ω i (n + 1)) +
                          β ^ S.lead 1 * (S.p + S.H1) * ∫ x, max (x - decision π ω 1 (n + 1)) 0 ∂S.leadDemandLaw := rfl
                      rw [this, hp, zero_add]
                      simp only [hdec]
                    have hsum : (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * (Z i n - dd n ω)) =
                        (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * (Z i n - K)) + (K - dd n ω) * A β := by
                      simp only [A, Finset.mul_sum]
                      rw [← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun i _ => by ring
                    obtain ⟨g0, g1, g2⟩ := hGerr (Z 1 n) (dd n ω) hd
                    set G : ℝ := (∫ x, max (x - (Z 1 n - dd n ω)) 0 ∂S.leadDemandLaw) with hGdef
                    have hrew : (atDiscount S β).periodCost π ω (n + 1) -
                        (K * (A β - b β) + dd n ω * (b β - A β) + b β * (lam * (S.lead 1 + 1))) =
                        (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * (Z i n - K)) +
                          b β * ((G - (lam * (S.lead 1 + 1) - (Z 1 n - dd n ω))) + (K - Z 1 n)) := by
                      rw [hpc, hsum]; simp only [b]; ring
                    have hb : |b β| ≤ |S.H1| := by
                      simp only [b]
                      rw [abs_mul, abs_of_nonneg (hpow _).1]
                      exact mul_le_of_le_one_left (abs_nonneg _) (hpow _).2
                    rw [hrew]
                    by_cases hnm : n < m
                    · rw [if_pos hnm]
                      have h2 : (0:ℝ) ≤ |S.H1| * |K| * (if dd n ω < K then 1 else 0) := by
                        split_ifs <;> positivity
                      have h3 : |∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * (Z i n - K)| ≤
                          ∑ i ∈ Finset.Icc 1 S.N, |S.h i| * (K - x0 i 1) := by
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
                        rw [abs_mul, abs_mul, abs_of_nonneg (hpow _).1]
                        obtain ⟨z1, z2⟩ := hZ i hi n
                        have e : |Z i n - K| ≤ K - x0 i 1 := by rw [abs_le]; constructor <;> linarith
                        have e2 : β ^ S.lead i * |S.h i| ≤ |S.h i| :=
                          mul_le_of_le_one_left (abs_nonneg _) (hpow _).2
                        exact mul_le_mul e2 e (abs_nonneg _) (abs_nonneg _)
                      have h4 : |b β * ((G - (lam * (S.lead 1 + 1) - (Z 1 n - dd n ω))) + (K - Z 1 n))| ≤
                          |S.H1| * (2 * |x0 1 1| + 2 * |K|) := by
                        rw [abs_mul]
                        refine mul_le_mul hb ?_ (abs_nonneg _) (abs_nonneg _)
                        obtain ⟨z1, z2⟩ := hZ 1 h1N n
                        have a1 := neg_abs_le (x0 1 1)
                        have a2 := le_abs_self K
                        have a3 := neg_abs_le K
                        have a4 := abs_nonneg (x0 1 1)
                        have a5 := abs_nonneg K
                        have a6 := g1
                        have a7 := le_abs_self (x0 1 1)
                        by_cases hz : 0 ≤ Z 1 n
                        · rw [abs_of_nonneg hz] at a6
                          rw [abs_le]; constructor <;> linarith
                        · rw [abs_of_neg (not_le.mp hz)] at a6
                          rw [abs_le]; constructor <;> linarith
                      refine (abs_add_le _ _).trans ?_
                      simp only [C1]; linarith
                    · rw [if_neg hnm]
                      have hZK : ∀ i, Z i n = K := fun i => by
                        simp only [Z]; rw [if_pos (by omega)]
                      have hs0 : (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * (Z i n - K)) = 0 :=
                        Finset.sum_eq_zero fun i _ => by rw [hZK]; ring
                      rw [hs0, zero_add, zero_add, hZK 1, sub_self, add_zero]
                      rw [hZK 1] at g0 g1 g2
                      rw [abs_mul]
                      by_cases hdK : dd n ω < K
                      · rw [if_pos hdK, mul_one]
                        refine mul_le_mul hb ?_ (abs_nonneg _) (abs_nonneg _)
                        rw [abs_of_nonneg g0]; exact g1
                      · rw [if_neg hdK, g2 (not_lt.mp hdK)]; simp
                  -- cost formula
                  have hcost : ∀ β : ℝ, 0 < β → β < 1 →
                      DefinedDiscounted (atDiscount S β) π ∧ ∃ R : ℝ, |R| ≤ C1 * m + |S.H1| * |K| * B ∧
                        (atDiscount S β).cost π = ((K * (A β - b β) * (1 - β)⁻¹ +
                          (lam * (b β - A β) * (β / (1 - β) ^ 2) +
                            b β * (lam * (S.lead 1 + 1)) * (1 - β)⁻¹) + R : ℝ) : EReal) := by
                    intro β hβ0 hβ1
                    have : IsProbabilityMeasure (atDiscount S β).ν := hP
                    obtain ⟨c1, -, c3, c4, -, -, c7, c8⟩ := COST (atDiscount S β) hN hD hβ0 hβ1 π hπmeas (by
                      refine ⟨∑ i ∈ Finset.Icc 1 S.N, (|x0 i 1| + |K|), fun k h i hi => ?_⟩
                      obtain ⟨z1, z2⟩ := hbd k h i hi
                      have e1 : |x0 i 1| + |K| ≤ ∑ i ∈ Finset.Icc 1 S.N, (|x0 i 1| + |K|) :=
                        Finset.single_le_sum (f := fun i => |x0 i 1| + |K|) (fun j _ => by positivity) hi
                      have e2 : |π k h i + ∑ j, h j| ≤ |x0 i 1| + |K| := by
                        rw [abs_le]
                        have a1 := neg_abs_le (x0 i 1)
                        have a2 := le_abs_self K
                        have a4 := abs_nonneg (x0 i 1)
                        have a5 := abs_nonneg K
                        constructor <;> linarith
                      have e3 : (0:ℝ) ≤ ∑ i ∈ Finset.Icc 1 S.N, (|x0 i 1| + |K|) :=
                        Finset.sum_nonneg fun j _ => by positivity
                      have e4 : (0:ℝ) ≤ k := Nat.cast_nonneg k
                      nlinarith)
                    refine ⟨Or.inl c1, ?_⟩
                    let f : ℕ → ℝ := fun n => ∫ ω, (atDiscount S β).periodCost π ω (n + 1) ∂P
                    let μ : ℕ → ℝ := fun n => K * (A β - b β) + (n * lam) * (b β - A β) + b β * (lam * (S.lead 1 + 1))
                    let e : ℕ → ℝ := fun n => (if n < m then C1 else 0) + |S.H1| * |K| * P.real {ω | dd n ω < K}
                    have hmeasD : ∀ n, MeasurableSet {ω : ℕ → ℝ | dd n ω < K} := fun n =>
                      measurableSet_lt (by simp only [dd]; fun_prop) measurable_const
                    have he0 : ∀ n, 0 ≤ e n := by
                      intro n; simp only [e]
                      have : 0 ≤ P.real {ω | dd n ω < K} := measureReal_nonneg
                      have : 0 ≤ |S.H1| * |K| * P.real {ω | dd n ω < K} := by positivity
                      split_ifs <;> linarith
                    have hfe : ∀ n, |f n - μ n| ≤ e n := by
                      intro n
                      have hi1 : Integrable (fun ω => (atDiscount S β).periodCost π ω (n + 1)) P := c4 n
                      have hi2 : Integrable (fun ω => K * (A β - b β) + dd n ω * (b β - A β) + b β * (lam * (S.lead 1 + 1))) P :=
                        (((integrable_const _).add ((hDint n).1.mul_const _))).add (integrable_const _)
                      have hmu : μ n = ∫ ω, (K * (A β - b β) + dd n ω * (b β - A β) + b β * (lam * (S.lead 1 + 1))) ∂P := by
                        have hdi : Integrable (fun ω => dd n ω) P := (hDint n).1
                        have hdv : ∫ ω, dd n ω ∂P = n * lam := (hDint n).2
                        have q1 : ∫ ω, (K * (A β - b β) + dd n ω * (b β - A β) + b β * (lam * (S.lead 1 + 1))) ∂P =
                            (∫ ω, (K * (A β - b β) + dd n ω * (b β - A β)) ∂P) + ∫ _ω : ℕ → ℝ, b β * (lam * (S.lead 1 + 1)) ∂P :=
                          integral_add (f := fun ω => K * (A β - b β) + dd n ω * (b β - A β))
                            ((integrable_const _).add (hdi.mul_const _)) (integrable_const _)
                        have q2 : ∫ ω, (K * (A β - b β) + dd n ω * (b β - A β)) ∂P =
                            (∫ _ω : ℕ → ℝ, K * (A β - b β) ∂P) + ∫ ω, dd n ω * (b β - A β) ∂P :=
                          integral_add (integrable_const _) (hdi.mul_const _)
                        have q3 : ∫ ω, dd n ω * (b β - A β) ∂P = (n * lam) * (b β - A β) := by
                          rw [integral_mul_const, hdv]
                        rw [q1, q2, q3]
                        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, μ]
                      have hi3 : Integrable (fun ω => (if n < m then C1 else 0) + |S.H1| * |K| * (if dd n ω < K then (1:ℝ) else 0)) P := by
                        refine (integrable_const _).add (Integrable.const_mul ?_ _)
                        have : (fun ω => if dd n ω < K then (1:ℝ) else 0) = Set.indicator {ω | dd n ω < K} (fun _ => 1) := by
                          ext ω; simp [Set.indicator]
                        rw [this]
                        exact (integrable_const _).indicator (hmeasD n)
                      have hen : e n = ∫ ω, ((if n < m then C1 else 0) + |S.H1| * |K| * (if dd n ω < K then (1:ℝ) else 0)) ∂P := by
                        have : (fun ω => if dd n ω < K then (1:ℝ) else 0) = Set.indicator {ω | dd n ω < K} 1 := by
                          ext ω; simp [Set.indicator]
                        have hi4 : Integrable (fun ω => if dd n ω < K then (1:ℝ) else 0) P := by
                          rw [this]; exact (integrable_const (1:ℝ)).indicator (hmeasD n)
                        rw [integral_add (integrable_const _) (hi4.const_mul _), integral_const_mul, this,
                          integral_indicator_one (hmeasD n)]
                        simp [e]
                      rw [hmu, hen]
                      simp only [f]
                      rw [← integral_sub hi1 hi2]
                      refine (abs_integral_le_integral_abs).trans (integral_mono_ae (hi1.sub hi2).abs hi3 ?_)
                      filter_upwards [hDpos] with ω hω
                      exact hpath β hβ0 hβ1 ω hω n
                    have hpowle : ∀ n : ℕ, 0 ≤ β ^ n ∧ β ^ n ≤ 1 := fun l =>
                      ⟨pow_nonneg hβ0.le l, pow_le_one₀ hβ0.le hβ1.le⟩
                    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, |β ^ n * (f n - μ n)| ≤ C1 * m + |S.H1| * |K| * B := by
                      intro N
                      have s1 : ∑ n ∈ Finset.range N, |β ^ n * (f n - μ n)| ≤ ∑ n ∈ Finset.range N, e n := by
                        refine Finset.sum_le_sum fun n _ => ?_
                        rw [abs_mul, abs_of_nonneg (hpowle n).1]
                        exact (mul_le_of_le_one_left (abs_nonneg _) (hpowle n).2).trans (hfe n)
                      have s2 : ∑ n ∈ Finset.range N, (if n < m then C1 else 0) ≤ C1 * m := by
                        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                        refine mul_le_mul_of_nonneg_left ?_ hC1
                        have : (Finset.filter (fun n => n < m) (Finset.range N)) ⊆ Finset.range m := by
                          intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact hn.2
                        have := Finset.card_le_card this
                        rw [Finset.card_range] at this
                        exact_mod_cast this
                      have s3 := mul_le_mul_of_nonneg_left (hB N) (by positivity : 0 ≤ |S.H1| * |K|)
                      rw [Finset.mul_sum] at s3
                      refine s1.trans ?_
                      simp only [e]
                      rw [Finset.sum_add_distrib]
                      exact add_le_add s2 s3
                    have hsumR : Summable (fun n => |β ^ n * (f n - μ n)|) :=
                      summable_of_sum_range_le (fun n => abs_nonneg _) hpart
                    have hnorm : ‖β‖ < 1 := by rw [Real.norm_of_nonneg hβ0.le]; exact hβ1
                    have hg0 : HasSum (fun n : ℕ => β ^ n) (1 - β)⁻¹ := hasSum_geometric_of_norm_lt_one hnorm
                    have hg1 : HasSum (fun n : ℕ => (n : ℝ) * β ^ n) (β / (1 - β) ^ 2) :=
                      hasSum_coe_mul_geometric_of_norm_lt_one hnorm
                    have hgμ : HasSum (fun n => β ^ n * μ n) (K * (A β - b β) * (1 - β)⁻¹ +
                          (lam * (b β - A β) * (β / (1 - β) ^ 2) +
                            b β * (lam * (S.lead 1 + 1)) * (1 - β)⁻¹)) := by
                      have := (hg0.mul_left (K * (A β - b β))).add
                        ((hg1.mul_left (lam * (b β - A β))).add (hg0.mul_left (b β * (lam * (S.lead 1 + 1)))))
                      refine this.congr_fun ?_ 
                      intro n; simp only [μ]; ring
                    refine ⟨∑' n, β ^ n * (f n - μ n), ?_, ?_⟩
                    · have h1 : |∑' n, β ^ n * (f n - μ n)| ≤ ∑' n, |β ^ n * (f n - μ n)| := by
                        have := norm_tsum_le_tsum_norm (f := fun n => β ^ n * (f n - μ n)) hsumR
                        simpa [Real.norm_eq_abs] using this
                      exact h1.trans (Real.tsum_le_of_sum_range_le (fun n => abs_nonneg _) hpart)
                    · rw [c8]
                      congr 1
                      have hsR : Summable (fun n => β ^ n * (f n - μ n)) := hsumR.of_abs
                      have hall := hgμ.add hsR.hasSum
                      have : (fun n => β ^ n * μ n + β ^ n * (f n - μ n)) = fun n => (atDiscount S β).α ^ n * ∫ ω, (atDiscount S β).periodCost π ω (n + 1) ∂(Measure.infinitePi fun _ : ℕ => (atDiscount S β).ν) := by
                        funext n
                        change _ = β ^ n * f n
                        ring
                      rw [this] at hall
                      exact hall.tsum_eq
                  -- eventually in (0,1)
                  have hev : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < β ∧ β < 1 := by
                    have h1 : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < β :=
                      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
                    have h2 : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), β < 1 := self_mem_nhdsWithin
                    filter_upwards [h1, h2] with β a b using ⟨a, b⟩
                  refine ⟨hev.mono fun β hβ => (hcost β hβ.1 hβ.2).1, ?_⟩
                  choose! R hR using fun (β : ℝ) (hβ : 0 < β ∧ β < 1) => (hcost β hβ.1 hβ.2).2
                  let Lin : ℝ → ℝ := fun β : ℝ => (1 - β) / β *
                      ((∫ x, x ∂S.ν) * (β ^ S.lead 1 * S.H1 - ∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i) *
                          (β / (1 - β) ^ 2) +
                        β ^ S.lead 1 * S.H1 * ((∫ x, x ∂S.ν) * (S.lead 1 + 1)) * (1 - β)⁻¹ +
                        fixedConstant S β)
                  have hLin : Filter.Tendsto Lin (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := LINLIM S hH1
                  let CC : ℝ := C1 * m + |S.H1| * |K| * B
                  have hreal : Filter.Tendsto (fun β => Lin β + K * (A β - b β) / β + (1 - β) / β * R β)
                      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
                    have hid : Filter.Tendsto (fun β : ℝ => β) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
                      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
                    have t1 : Filter.Tendsto (fun β => K * (A β - b β) / β) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
                      have hc : ContinuousAt (fun β => K * (A β - b β) / β) 1 := by
                        refine ContinuousAt.div ?_ continuousAt_id one_ne_zero
                        simp only [A, b]
                        fun_prop
                      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
                      have h0 : K * (A 1 - b 1) / 1 = 0 := by simp [A, b, hH1]
                      rwa [h0] at this
                    have t2 : Filter.Tendsto (fun β => (1 - β) / β * R β) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
                      have t3 : Filter.Tendsto (fun β : ℝ => (1 - β) / β * CC) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
                        have hc : ContinuousAt (fun β : ℝ => (1 - β) / β * CC) 1 := by
                          refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) continuousAt_id one_ne_zero) (by fun_prop)
                        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
                        simpa using this
                      refine squeeze_zero_norm' ?_ t3
                      filter_upwards [hev] with β hβ
                      have hq : 0 ≤ (1 - β) / β := div_nonneg (by linarith [hβ.2]) hβ.1.le
                      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
                      exact mul_le_mul_of_nonneg_left (hR β hβ).1 hq
                    simpa using (hLin.add t1).add t2
                  have hcoe := (continuous_coe_real_ereal.tendsto (0:ℝ)).comp hreal
                  rw [show ((0:ℝ):EReal) = 0 from rfl] at hcoe
                  refine hcoe.congr' ?_
                  filter_upwards [hev] with β hβ
                  simp only [Function.comp, normalizedCost]
                  rw [(hR β hβ).2, ← EReal.coe_add, ← EReal.coe_mul]
                  congr 1
                  have h1b : (1 - β) ≠ 0 := by linarith [hβ.2]
                  have hb0 : β ≠ 0 := hβ.1.ne'
                  simp only [Lin, A, b, lam]
                  generalize fixedConstant S β = F
                  field_simp
                  ring
                have P3LOW : ∀ (S : Model) [IsProbabilityMeasure S.ν], S.ValidTree → S.ValidDemand →
                    S.α = 1 → S.H1 = ∑ i ∈ Finset.Icc 1 S.N, S.h i → S.p = 0 →
                    (∀ j ∈ Finset.Icc 1 S.N, 0 < S.h j + ∑ k ∈ allPredecessors S j, S.h k) →
                    ∀ (x0 : InitialPositions), S.WellFormedInitial x0 →
                    ∀ σ : Policy, S.Feasible x0 σ → ∀ d : EReal, HasAverageCost S σ d → 0 ≤ d := by
                  intro S _ hT hD hα hH hp hsub x0 hWF σ hσ d had
                  obtain ⟨⟨hM0, hs1, h1N⟩, hMs, hTB, hTC, -⟩ := TREE S hT
                  have hN : 1 ≤ S.N := hT.1
                  set I := Finset.Icc 1 S.N with hI
                  set K : ℝ := ∑ i ∈ I, |x0 i 1| with hK
                  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => abs_nonneg _
                  have hxK : ∀ i ∈ I, |x0 i 1| ≤ K := fun i hi =>
                    Finset.single_le_sum (f := fun i => |x0 i 1|) (fun j _ => abs_nonneg _) hi
                  set Mm : ℕ := ∑ i ∈ I, S.M i with hMm
                  have hMle : ∀ i ∈ I, S.M i ≤ Mm := fun i hi =>
                    Finset.single_le_sum (f := fun i => S.M i) (fun j _ => Nat.zero_le _) hi
                  have hM1 : S.M 1 = S.lead 1 := by rw [hMs 1 h1N, hs1, hM0, add_zero]
                  have hpM : ∀ i ∈ I, ∀ k ∈ S.predecessors i, k ∈ I ∧ S.M k = S.M i + S.lead k := by
                    intro i hi k hk
                    rw [Model.predecessors, Finset.mem_filter] at hk
                    refine ⟨hk.1, ?_⟩
                    rw [hMs k hk.1, hk.2, add_comm]
                  set wh : ℝ → ℕ → ℝ := fun β i => S.h i * (β ^ S.M (S.succ i))⁻¹ with hwh
                  have hsm : ∀ i ∈ I, S.M (S.succ i) ≤ S.M i := fun i hi => by rw [hMs i hi]; omega
                  have hTB' : ∀ β : ℝ, 0 < β → β < 1 → ∀ r ∈ I,
                      (S.h r + ∑ k ∈ allPredecessors S r, S.h k) * (β ^ S.M (S.succ r))⁻¹ ≤
                        wh β r + ∑ k ∈ allPredecessors S r, wh β k := by
                    intro β h0 h1 r hr
                    refine hTB S.h (fun i => (β ^ S.M (S.succ i))⁻¹) (fun i hi => (hsub i hi).le) ?_ r hr
                    intro i hi k hk
                    have hk' := hk
                    rw [Model.predecessors, Finset.mem_filter] at hk
                    show (β ^ S.M (S.succ i))⁻¹ ≤ (β ^ S.M (S.succ k))⁻¹
                    rw [hk.2]
                    exact inv_anti₀ (pow_pos h0 _) (pow_le_pow_of_le_one h0.le h1.le (hsm i hi))
                  have hsubβ : ∀ β : ℝ, 0 < β → β < 1 → ∀ r ∈ I,
                      0 ≤ wh β r + ∑ k ∈ allPredecessors S r, wh β k := by
                    intro β h0 h1 r hr
                    refine le_trans ?_ (hTB' β h0 h1 r hr)
                    exact mul_nonneg (hsub r hr).le (inv_nonneg.2 (pow_pos h0 _).le)
                  have hH1 : 0 ≤ S.H1 := by
                    rw [hH, ← hTC S.h]; exact (hsub 1 h1N).le
                  set tot : ℝ → ℝ := fun β => ∑ i ∈ I, wh β i with htot
                  have htotH : ∀ β : ℝ, 0 < β → β < 1 → S.H1 ≤ tot β := by
                    intro β h0 h1
                    have := hTB' β h0 h1 1 h1N
                    rw [hTC S.h, hTC (wh β), hs1, hM0, pow_zero, inv_one, mul_one, ← hH] at this
                    exact this
                  -- the deterministic lower bound
                  have LB : ∀ β : ℝ, 0 < β → β < 1 → ∀ z : ℕ → ℕ → ℝ,
                      (∀ i ∈ I, ∀ n, |z i n| ≤ K) →
                      (∀ i ∈ I, ∀ k ∈ S.predecessors i, ∀ n, S.lead k ≤ n → z i n ≤ z k (n - S.lead k)) →
                      -(Mm * K * (∑ i ∈ I, |S.h i| + |S.H1|)) - (tot β - S.H1) * K * (1 - β)⁻¹ ≤
                        ∑' n, β ^ n * ((∑ i ∈ I, β ^ S.lead i * S.h i * z i n) - β ^ S.lead 1 * S.H1 * z 1 n) := by
                    intro β h0 h1 z hz hzk
                    have hgeo : Summable fun n : ℕ => β ^ n := summable_geometric_of_lt_one h0.le h1
                    have hsum : ∀ i ∈ I, ∀ c : ℝ, Summable fun n => β ^ n * (c * z i n) := by
                      intro i hi c
                      refine Summable.of_norm_bounded (g := fun n => β ^ n * (|c| * K)) (hgeo.mul_right _) ?_
                      intro n
                      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0.le n)]
                      exact mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (hz i hi n) (abs_nonneg _)) (pow_nonneg h0.le n)
                    have SH : ∀ i ∈ I, ∀ c : ℝ, -(Mm * K * |c|) +
                        ∑' s, β ^ (s + (Mm - S.M i)) * (c * z i (s + (Mm - S.M i))) ≤
                        ∑' n, β ^ n * (c * z i n) := by
                      intro i hi c
                      rw [← (hsum i hi c).sum_add_tsum_nat_add (Mm - S.M i)]
                      gcongr
                      have : ∀ n ∈ Finset.range (Mm - S.M i), -(K * |c|) ≤ β ^ n * (c * z i n) := by
                        intro n _
                        have h2 : |β ^ n * (c * z i n)| ≤ K * |c| := by
                          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0.le n)]
                          have e1 : β ^ n ≤ 1 := pow_le_one₀ h0.le h1.le
                          have e2 := mul_le_mul_of_nonneg_left (hz i hi n) (abs_nonneg c)
                          have e3 : 0 ≤ |c| * |z i n| := by positivity
                          nlinarith
                        exact (abs_le.1 h2).1
                      refine le_trans ?_ (Finset.sum_le_sum this)
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                      have e1 : ((Mm - S.M i : ℕ) : ℝ) ≤ Mm := by exact_mod_cast Nat.sub_le _ _
                      have e2 : 0 ≤ K * |c| := by positivity
                      nlinarith
                    have hsplit : ∑' n, β ^ n * ((∑ i ∈ I, β ^ S.lead i * S.h i * z i n) -
                          β ^ S.lead 1 * S.H1 * z 1 n) =
                        ∑ i ∈ I, (∑' n, β ^ n * (β ^ S.lead i * S.h i * z i n)) -
                          ∑' n, β ^ n * (β ^ S.lead 1 * S.H1 * z 1 n) := by
                      rw [← Summable.tsum_finsetSum (fun i hi => hsum i hi _),
                        ← Summable.tsum_sub (summable_sum fun i hi => hsum i hi _) (hsum 1 h1N _)]
                      refine tsum_congr fun n => ?_
                      rw [mul_sub, Finset.mul_sum]
                    have hpw : ∀ n : ℕ, β ^ n ≤ 1 := fun n => pow_le_one₀ h0.le h1.le
                    have hcle : ∀ (n : ℕ) (c : ℝ), |β ^ n * c| ≤ |c| := by
                      intro n c
                      rw [abs_mul, abs_of_nonneg (pow_nonneg h0.le n)]
                      nlinarith [hpw n, abs_nonneg c]
                    set v : ℕ → ℕ → ℝ := fun i s => z i (s + (Mm - S.M i)) with hv
                    have hterm : ∀ i ∈ I, ∀ s : ℕ, β ^ (s + (Mm - S.M i)) * (β ^ S.lead i * S.h i * v i s) =
                        β ^ (s + Mm) * (wh β i * v i s) := by
                      intro i hi s
                      have e : β ^ (s + Mm) = β ^ (s + (Mm - S.M i)) * β ^ S.lead i * β ^ S.M (S.succ i) := by
                        rw [← pow_add, ← pow_add]; congr 1
                        have := hMle i hi; have := hMs i hi; omega
                      rw [e]; simp only [hwh]
                      have : β ^ S.M (S.succ i) ≠ 0 := (pow_pos h0 _).ne'
                      field_simp
                    have hterm1 : ∀ s : ℕ, β ^ (s + (Mm - S.M 1)) * (β ^ S.lead 1 * S.H1 * v 1 s) =
                        β ^ (s + Mm) * (S.H1 * v 1 s) := by
                      intro s
                      have e : β ^ (s + Mm) = β ^ (s + (Mm - S.M 1)) * β ^ S.lead 1 := by
                        rw [← pow_add]; congr 1
                        have := hMle 1 h1N; omega
                      rw [e]; ring
                    have hvs : ∀ i ∈ I, ∀ c, Summable fun s => β ^ (s + (Mm - S.M i)) * (c * v i s) := by
                      intro i hi c
                      exact (summable_nat_add_iff (f := fun n => β ^ n * (c * z i n)) (Mm - S.M i)).2 (hsum i hi c)
                    have hA : ∀ i ∈ I, -(Mm * K * |S.h i|) + ∑' s, β ^ (s + Mm) * (wh β i * v i s) ≤
                        ∑' n, β ^ n * (β ^ S.lead i * S.h i * z i n) := by
                      intro i hi
                      refine le_trans ?_ (SH i hi _)
                      rw [← tsum_congr (hterm i hi)]
                      have := mul_le_mul_of_nonneg_left (hcle (S.lead i) (S.h i))
                        (by positivity : 0 ≤ (Mm : ℝ) * K)
                      linarith
                    have hB : -(Mm * K * |S.H1|) - ∑' s, β ^ (s + Mm) * (S.H1 * v 1 s) ≤
                        -∑' n, β ^ n * (β ^ S.lead 1 * S.H1 * z 1 n) := by
                      have := SH 1 h1N (-(β ^ S.lead 1 * S.H1))
                      have e1 : ∑' n, β ^ n * (-(β ^ S.lead 1 * S.H1) * z 1 n) =
                          -∑' n, β ^ n * (β ^ S.lead 1 * S.H1 * z 1 n) := by
                        rw [← tsum_neg]; exact tsum_congr fun n => by ring
                      have e2 : ∑' s, β ^ (s + (Mm - S.M 1)) *
                          (-(β ^ S.lead 1 * S.H1) * z 1 (s + (Mm - S.M 1))) =
                          -∑' s, β ^ (s + Mm) * (S.H1 * v 1 s) := by
                        rw [← tsum_neg]; refine tsum_congr fun s => ?_
                        rw [← hterm1 s]; simp only [hv]; ring
                      rw [e1, e2, abs_neg] at this
                      have h3 := mul_le_mul_of_nonneg_left (hcle (S.lead 1) (S.H1))
                        (by positivity : 0 ≤ (Mm : ℝ) * K)
                      linarith
                    have hsA : ∀ i ∈ I, Summable fun s => β ^ (s + Mm) * (wh β i * v i s) := fun i hi =>
                      (hvs i hi _).congr (hterm i hi)
                    have hsB : Summable fun s => β ^ (s + Mm) * (S.H1 * v 1 s) :=
                      (hvs 1 h1N _).congr hterm1
                    have hmain : -((tot β - S.H1) * K * (1 - β)⁻¹) ≤
                        ∑ i ∈ I, (∑' s, β ^ (s + Mm) * (wh β i * v i s)) -
                          ∑' s, β ^ (s + Mm) * (S.H1 * v 1 s) := by
                      rw [← Summable.tsum_finsetSum hsA, ← Summable.tsum_sub (summable_sum hsA) hsB]
                      rw [← tsum_geometric_of_lt_one h0.le h1, ← tsum_mul_left, ← tsum_neg]
                      refine Summable.tsum_le_tsum ?_ (hgeo.mul_left _).neg ((summable_sum hsA).sub hsB)
                      intro s
                      rw [← Finset.mul_sum, ← mul_sub]
                      have h2 := hTB (wh β) (fun i => v i s) (hsubβ β h0 h1) ?_ 1 h1N
                      · rw [hTC (wh β), hTC (fun k => wh β k * v k s)] at h2
                        have h3 : |v 1 s| ≤ K := hz 1 h1N _
                        have h4 := htotH β h0 h1
                        have h5 : -((tot β - S.H1) * K) ≤ ∑ i ∈ I, wh β i * v i s - S.H1 * v 1 s := by
                          have := (abs_le.1 h3).1
                          have h6 : (tot β - S.H1) * (-K) ≤ (tot β - S.H1) * v 1 s :=
                            mul_le_mul_of_nonneg_left this (by linarith)
                          have h7 : tot β * v 1 s ≤ ∑ i ∈ I, wh β i * v i s := h2
                          linarith
                        have h6 : β ^ (s + Mm) ≤ β ^ s := pow_le_pow_of_le_one h0.le h1.le (by omega)
                        have h7 : 0 ≤ β ^ (s + Mm) := pow_nonneg h0.le _
                        have h8 : 0 ≤ (tot β - S.H1) * K := mul_nonneg (by linarith) hK0
                        nlinarith [mul_le_mul_of_nonneg_left h5 h7, mul_le_mul_of_nonneg_right h6 h8]
                      · intro i hi k hk
                        obtain ⟨hkI, hkM⟩ := hpM i hi k hk
                        have hkMm := hMle k hkI
                        have := hzk i hi k hk (s + (Mm - S.M i)) (by omega)
                        have e : s + (Mm - S.M i) - S.lead k = s + (Mm - S.M k) := by omega
                        rw [e] at this
                        exact this
                    rw [hsplit]
                    have hAs := Finset.sum_le_sum hA
                    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hAs
                    linarith
                  obtain ⟨hω0, hDs⟩ := DSUM S hD
                  obtain ⟨-, hG, -⟩ := GFACT S hD
                  set lam : ℝ := ∫ x, x ∂S.ν with hlam
                  set P := Measure.infinitePi fun _ : ℕ => S.ν with hP
                  -- lower bound of the real cost
                  set R : ℝ → ℝ := fun β =>
                    lam * (β ^ S.lead 1 * S.H1 - ∑ i ∈ I, β ^ S.lead i * S.h i) * (β / (1 - β) ^ 2) +
                        β ^ S.lead 1 * S.H1 * (lam * (S.lead 1 + 1)) * (1 - β)⁻¹ with hR
                  set E : ℝ → ℝ := fun β =>
                    -(Mm * K * (∑ i ∈ I, |S.h i| + |S.H1|)) - (tot β - S.H1) * K * (1 - β)⁻¹ with hE
                  have CL : ∀ β : ℝ, 0 < β → β < 1 → ∀ π : Policy, S.Feasible x0 π →
                      (∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                        x0 i 1 ≤ π k h i + ∑ j, h j ∧ π k h i + ∑ j, h j ≤ K) →
                      ((R β + E β : ℝ) : EReal) ≤ (atDiscount S β).cost π := by
                    intro β h0 h1 π hπ hb
                    have : IsProbabilityMeasure (atDiscount S β).ν := inferInstanceAs (IsProbabilityMeasure S.ν)
                    have hbK : ∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ I, |π k h i + ∑ j, h j| ≤ K := by
                      intro k h i hi
                      obtain ⟨h2, h3⟩ := hb k h i hi
                      rw [abs_le]
                      exact ⟨by linarith [(abs_le.1 (hxK i hi)).1], h3⟩
                    obtain ⟨-, -, -, hint, -, -, hsumc, hcost⟩ := COST (atDiscount S β) hN hD h0 h1 π hπ.1
                      ⟨K, fun k h i hi => (hbK k h i hi).trans (by
                        have : (0:ℝ) ≤ k := Nat.cast_nonneg k
                        nlinarith)⟩
                    rw [hcost]
                    refine EReal.coe_le_coe_iff.2 ?_
                    set Z : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun i n ω =>
                      π n (fun j : Fin n => ω j.val) i + ∑ j ∈ Finset.range n, ω j with hZ
                    have hZf : ∀ n (ω : ℕ → ℝ), ∑ j : Fin n, ω j.val = ∑ j ∈ Finset.range n, ω j := fun n ω =>
                      Fin.sum_univ_eq_sum_range (fun j => ω j) n
                    have hZb : ∀ i ∈ I, ∀ n ω, |Z i n ω| ≤ K := by
                      intro i hi n ω
                      have := hbK n (fun j : Fin n => ω j.val) i hi
                      rwa [hZf] at this
                    have hZm : ∀ i n, Measurable (Z i n) := by
                      intro i n
                      refine ((hπ.1 n i).comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)).add ?_
                      exact Finset.measurable_sum _ fun j _ => measurable_pi_apply _
                    have hZi : ∀ i ∈ I, ∀ n, Integrable (Z i n) P := by
                      intro i hi n
                      refine Integrable.of_bound (hZm i n).aestronglyMeasurable K ?_
                      exact Filter.Eventually.of_forall fun ω => hZb i hi n ω
                    set z : ℕ → ℕ → ℝ := fun i n => ∫ ω, Z i n ω ∂P with hz
                    have hzb : ∀ i ∈ I, ∀ n, |z i n| ≤ K := by
                      intro i hi n
                      have := norm_integral_le_of_norm_le_const (μ := P) (f := Z i n) (C := K)
                        (Filter.Eventually.of_forall fun ω => hZb i hi n ω)
                      simpa using this
                    have hzk : ∀ i ∈ I, ∀ k ∈ S.predecessors i, ∀ n, S.lead k ≤ n →
                        z i n ≤ z k (n - S.lead k) := by
                      intro i hi k hk n hn
                      refine integral_mono_ae (hZi i hi n) (hZi k (hpM i hi k hk).1 _) ?_
                      filter_upwards [hπ.2] with ω hω
                      obtain ⟨-, -, hiff⟩ := PF S x0 π ω (fun i n => Z i n ω) (fun i n => rfl)
                      have := ((hiff.1 hω) n i hi).2 k hk
                      rwa [if_pos hn] at this
                    have hLB := LB β h0 h1 z hzb hzk
                    -- period bound
                    have hper : ∀ n : ℕ, ((∑ i ∈ I, β ^ S.lead i * S.h i * z i n) -
                        β ^ S.lead 1 * S.H1 * z 1 n) +
                        ((β ^ S.lead 1 * S.H1 - ∑ i ∈ I, β ^ S.lead i * S.h i) * (n * lam) +
                          β ^ S.lead 1 * S.H1 * (lam * (S.lead 1 + 1))) ≤
                        ∫ ω, (atDiscount S β).periodCost π ω (n + 1) ∂P := by
                      intro n
                      have hi1 : Integrable (fun ω => (∑ i ∈ I, β ^ S.lead i * S.h i * Z i n ω) -
                          β ^ S.lead 1 * S.H1 * Z 1 n ω) P :=
                        (integrable_finsetSum _ fun i hi => (hZi i hi n).const_mul _).sub
                          ((hZi 1 h1N n).const_mul _)
                      have hi2 : Integrable (fun ω : ℕ → ℝ =>
                          (β ^ S.lead 1 * S.H1 - ∑ i ∈ I, β ^ S.lead i * S.h i) * (∑ j ∈ Finset.range n, ω j) +
                          β ^ S.lead 1 * S.H1 * (lam * (S.lead 1 + 1))) P :=
                        ((hDs n).1.const_mul _).add (integrable_const _)
                      have e1 : ∫ ω, ((∑ i ∈ I, β ^ S.lead i * S.h i * Z i n ω) -
                          β ^ S.lead 1 * S.H1 * Z 1 n ω) ∂P = (∑ i ∈ I, β ^ S.lead i * S.h i * z i n) -
                        β ^ S.lead 1 * S.H1 * z 1 n := by
                        rw [integral_sub (integrable_finsetSum _ fun i hi => (hZi i hi n).const_mul _)
                          ((hZi 1 h1N n).const_mul _),
                          integral_finsetSum _ (fun i hi => (hZi i hi n).const_mul _), integral_const_mul]
                        simp only [integral_const_mul, hz]
                      have e2 : ∫ ω : ℕ → ℝ, ((β ^ S.lead 1 * S.H1 - ∑ i ∈ I, β ^ S.lead i * S.h i) *
                          (∑ j ∈ Finset.range n, ω j) + β ^ S.lead 1 * S.H1 * (lam * (S.lead 1 + 1))) ∂P =
                          (β ^ S.lead 1 * S.H1 - ∑ i ∈ I, β ^ S.lead i * S.h i) * (n * lam) +
                          β ^ S.lead 1 * S.H1 * (lam * (S.lead 1 + 1)) := by
                        rw [integral_add ((hDs n).1.const_mul _) (integrable_const _), integral_const_mul,
                          (hDs n).2]
                        simp
                      rw [← e1, ← e2, ← integral_add hi1 hi2]
                      refine integral_mono (hi1.add hi2) (hint n) ?_
                      intro ω
                      have hdec : ∀ i, decision π ω i (n + 1) = Z i n ω - ∑ j ∈ Finset.range n, ω j := by
                        intro i
                        exact (PF S x0 π ω (fun i n => Z i n ω) (fun i n => rfl)).1 i n
                      have hper : (atDiscount S β).periodCost π ω (n + 1) =
                          (∑ i ∈ I, β ^ S.lead i * S.h i * (Z i n ω - ∑ j ∈ Finset.range n, ω j)) +
                          β ^ S.lead 1 * (S.p + S.H1) *
                            ∫ x, max (x - (Z 1 n ω - ∑ j ∈ Finset.range n, ω j)) 0 ∂S.leadDemandLaw := by
                        rw [← hdec 1]
                        simp only [← hdec]
                        rfl
                      show _ ≤ (atDiscount S β).periodCost π ω (n + 1)
                      rw [hper, hp, zero_add]
                      have hg := (hG (Z 1 n ω - ∑ j ∈ Finset.range n, ω j)).2
                      have hc : 0 ≤ β ^ S.lead 1 * S.H1 := mul_nonneg (pow_nonneg h0.le _) hH1
                      have hg2 := mul_le_mul_of_nonneg_left hg hc
                      have e3 : ∑ i ∈ I, β ^ S.lead i * S.h i * (Z i n ω - ∑ j ∈ Finset.range n, ω j) =
                          (∑ i ∈ I, β ^ S.lead i * S.h i * Z i n ω) -
                          (∑ i ∈ I, β ^ S.lead i * S.h i) * ∑ j ∈ Finset.range n, ω j := by
                        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
                      rw [e3]
                      show ((∑ i ∈ I, β ^ S.lead i * S.h i * Z i n ω) - β ^ S.lead 1 * S.H1 * Z 1 n ω) +
                        ((β ^ S.lead 1 * S.H1 - ∑ i ∈ I, β ^ S.lead i * S.h i) * (∑ j ∈ Finset.range n, ω j) +
                          β ^ S.lead 1 * S.H1 * (lam * (S.lead 1 + 1))) ≤ _
                      linarith
                    have hgeo : Summable fun n : ℕ => β ^ n := summable_geometric_of_lt_one h0.le h1
                    have hnorm : ‖β‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1
                    have hgeo2 : HasSum (fun n : ℕ => (n : ℝ) * β ^ n) (β / (1 - β) ^ 2) :=
                      hasSum_coe_mul_geometric_of_norm_lt_one hnorm
                    set X := β ^ S.lead 1 * S.H1 - ∑ i ∈ I, β ^ S.lead i * S.h i with hX
                    set Y := β ^ S.lead 1 * S.H1 * (lam * (S.lead 1 + 1)) with hY
                    have hs2 : HasSum (fun n : ℕ => β ^ n * (X * (n * lam) + Y))
                        (lam * X * (β / (1 - β) ^ 2) + Y * (1 - β)⁻¹) := by
                      have := (hgeo2.mul_left (lam * X)).add
                        ((hasSum_geometric_of_lt_one h0.le h1).mul_left Y)
                      have hfun : (fun n : ℕ => β ^ n * (X * (n * lam) + Y)) =
                          fun n : ℕ => lam * X * ((n : ℝ) * β ^ n) + Y * β ^ n := by
                        funext n; ring
                      rw [hfun]
                      exact this
                    have hsz : Summable fun n => β ^ n * ((∑ i ∈ I, β ^ S.lead i * S.h i * z i n) -
                        β ^ S.lead 1 * S.H1 * z 1 n) := by
                      refine Summable.of_norm_bounded
                        (g := fun n => β ^ n * ((∑ i ∈ I, |β ^ S.lead i * S.h i| * K) +
                          |β ^ S.lead 1 * S.H1| * K)) (hgeo.mul_right _) ?_
                      intro n
                      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0.le n)]
                      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0.le n)
                      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
                      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
                        rw [abs_mul]
                        exact mul_le_mul_of_nonneg_left (hzb i hi n) (abs_nonneg _)
                      · rw [abs_mul]
                        exact mul_le_mul_of_nonneg_left (hzb 1 h1N n) (abs_nonneg _)
                    calc R β + E β ≤ (lam * X * (β / (1 - β) ^ 2) + Y * (1 - β)⁻¹) +
                          ∑' n, β ^ n * ((∑ i ∈ I, β ^ S.lead i * S.h i * z i n) -
                            β ^ S.lead 1 * S.H1 * z 1 n) := by
                          exact add_le_add le_rfl hLB
                      _ = ∑' n, (β ^ n * (X * (n * lam) + Y) +
                            β ^ n * ((∑ i ∈ I, β ^ S.lead i * S.h i * z i n) -
                            β ^ S.lead 1 * S.H1 * z 1 n)) := by
                          rw [hs2.summable.tsum_add hsz, hs2.tsum_eq]
                      _ ≤ _ := by
                          refine Summable.tsum_le_tsum ?_ (hs2.summable.add hsz) hsumc
                          intro n
                          rw [← mul_add]
                          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0.le n)
                          rw [add_comm]
                          exact hper n
                  -- the limit
                  have hLL := LINLIM S hH
                  set e : ℝ → ℝ := fun β => (1 - β) / β * (R β + fixedConstant S β) +
                    ((1 - β) / β * (-(Mm * K * (∑ i ∈ I, |S.h i| + |S.H1|))) - (tot β - S.H1) * K / β) with he
                  have hcont : Filter.Tendsto (fun β : ℝ =>
                      (1 - β) / β * (-(Mm * K * (∑ i ∈ I, |S.h i| + |S.H1|))) - (tot β - S.H1) * K / β)
                      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
                    have hc : ContinuousAt (fun β : ℝ =>
                      (1 - β) / β * (-(Mm * K * (∑ i ∈ I, |S.h i| + |S.H1|))) - (tot β - S.H1) * K / β) 1 := by
                      have ht : ContinuousAt tot 1 := by
                        refine tendsto_finsetSum _ fun i _ => ?_
                        refine ContinuousAt.mul continuousAt_const (ContinuousAt.inv₀ (by fun_prop) (by simp))
                      have hid : ContinuousAt (fun β : ℝ => β) 1 := continuousAt_id
                      refine ContinuousAt.sub (ContinuousAt.mul (ContinuousAt.div (by fun_prop) hid one_ne_zero)
                        continuousAt_const) (ContinuousAt.div ?_ hid one_ne_zero)
                      exact (ht.sub continuousAt_const).mul continuousAt_const
                    have h1 := hc.tendsto
                    have htot1 : tot 1 = S.H1 := by simp [htot, hwh, hH]
                    rw [htot1] at h1
                    simp only [sub_self, zero_div, zero_mul] at h1
                    exact h1.mono_left nhdsWithin_le_nhds
                  have hetend : Filter.Tendsto (fun β => ((e β : ℝ) : EReal)) (nhdsWithin 1 (Set.Iio 1))
                      (nhds 0) := by
                    have := hLL.add hcont
                    rw [add_zero] at this
                    exact (continuous_coe_real_ereal.tendsto 0).comp this
                  refine le_of_tendsto_of_tendsto hetend had.2 ?_
                  have hpos : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < β :=
                    nhdsWithin_le_nhds (lt_mem_nhds one_pos)
                  have hlt : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), β < 1 := self_mem_nhdsWithin
                  filter_upwards [had.1, hpos, hlt] with β hdef h0 h1
                  have : IsProbabilityMeasure (atDiscount S β).ν := inferInstanceAs (IsProbabilityMeasure S.ν)
                  obtain ⟨σ', hf', hb', hle⟩ := CAPLE (atDiscount S β) hT hD h0 h1 (hsubβ β h0 h1)
                    (by
                      have := htotH β h0 h1
                      show S.p + S.H1 ≤ tot β
                      rw [hp, zero_add]; exact this) x0 K hWF
                    (fun i hi => (abs_le.1 (hxK i hi)).2) σ hσ
                  have h2 := (CL β h0 h1 σ' hf' hb').trans (hle hdef)
                  have hc : (0:ℝ) ≤ (1 - β) / β := div_nonneg (by linarith) h0.le
                  have h3 : ((((1 - β) / β : ℝ)) : EReal) * (((R β + E β : ℝ) : EReal) + (fixedConstant S β : EReal))
                      ≤ normalizedCost S σ β :=
                    mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (by exact_mod_cast hc)
                  refine le_trans (le_of_eq ?_) h3
                  rw [← EReal.coe_add, ← EReal.coe_mul]
                  congr 1
                  simp only [he, hE]
                  have : (1 - β) ≠ 0 := by linarith
                  field_simp
                  ring
                have P1POL : ∀ (S : Model) [IsProbabilityMeasure S.ν], S.ValidTree → S.ValidDemand →
                    ∀ x0 : InitialPositions, S.WellFormedInitial x0 → ∀ r ∈ Finset.Icc 1 S.N,
                    ∃ (m : ℕ) (C0 : ℝ), ∀ c : ℝ, 0 ≤ c → ∃ σ : Policy, S.Feasible x0 σ ∧
                      ∀ β : ℝ, 0 < β → β < 1 → positiveTotal (atDiscount S β) σ ≠ ⊤ ∧
                        ∃ J : ℝ, (atDiscount S β).cost σ = (J : EReal) ∧
                          J ≤ (c * β ^ m * (weightedHolding (atDiscount S β) r +
                            ∑ k ∈ allPredecessors S r, weightedHolding (atDiscount S β) k) + C0) / (1 - β) ^ 2 := by
                  intro S _ hT hD x0 hW r hr
                  obtain ⟨⟨hM0, hs1, h1N⟩, hMrec, -, -, hclos⟩ := TREE S hT
                  obtain ⟨hGa, hGb, hGc⟩ := GFACT S hD
                  obtain ⟨hnn, hDs⟩ := DSUM S hD
                  set P := Measure.infinitePi fun _ : ℕ => S.ν with hP
                  set lam := ∫ x, x ∂S.ν with hlam
                  have hlam0 : 0 < lam := hD.2.2.2
                  set m := ∑ i ∈ Finset.Icc 1 S.N, S.M i with hm
                  have hMm : ∀ i ∈ Finset.Icc 1 S.N, S.M i ≤ m := fun i hi =>
                    Finset.single_le_sum (f := fun i => S.M i) (fun _ _ => Nat.zero_le _) hi
                  have hanti : ∀ k ∈ Finset.Icc 1 S.N, ∀ s ≥ 1, ∀ d, x0 k (s + d) ≤ x0 k s := by
                    intro k hk s hs d
                    induction d with
                    | zero => exact le_rfl
                    | succ d ih => exact (hW.1 k hk (s + d) (by omega)).trans ih
                  have hx0 : ∀ i ∈ Finset.Icc 1 S.N, ∀ k ∈ S.predecessors i, ∀ s, 1 ≤ s → s ≤ 1 + S.lead k →
                      x0 i 1 ≤ x0 k s := by
                    intro i hi k hk s hs hs'
                    have hkI : k ∈ Finset.Icc 1 S.N := (Finset.mem_filter.1 hk).1
                    have h1 := hW.2 i hi k hk 1 le_rfl
                    have h2 := hanti k hkI s hs (1 + S.lead k - s)
                    rw [show s + (1 + S.lead k - s) = 1 + S.lead k by omega] at h2
                    exact h1.trans h2
                  set sub : ℕ → Prop := fun i => i = r ∨ i ∈ allPredecessors S r with hsub
                  classical
                  set X := ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| with hX
                  have hXi : ∀ i ∈ Finset.Icc 1 S.N, |x0 i 1| ≤ X := fun i hi =>
                    Finset.single_le_sum (f := fun i => |x0 i 1|) (fun _ _ => abs_nonneg _) hi
                  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => abs_nonneg _
                  set H := ∑ i ∈ Finset.Icc 1 S.N, |S.h i| with hH
                  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
                  set q := |S.p + S.H1| with hq
                  have hq0 : 0 ≤ q := abs_nonneg _
                  refine ⟨m, H * X + q * (lam * (S.lead 1 + 1) + X) + (H + q) * lam, fun c hc => ?_⟩
                  set C0 := H * X + q * (lam * (S.lead 1 + 1) + X) + (H + q) * lam with hC0
                  set g : ℕ → ℕ → ℝ := fun i n => if sub i then ((n + 1 + S.M i - m : ℕ) : ℝ) else 0 with hg
                  have hg0 : ∀ i n, 0 ≤ g i n := by
                    intro i n; simp only [hg]; split_ifs <;> positivity
                  set Z : ℕ → ℕ → ℝ := fun i n => x0 i 1 + c * g i n with hZ
                  set σ : Policy := fun k h i => Z i k - ∑ j, h j with hσ
                  have hZσ : ∀ (ω : ℕ → ℝ) i n,
                      Z i n = σ n (fun j : Fin n => ω j.val) i + ∑ j ∈ Finset.range n, ω j := by
                    intro ω i n
                    simp only [hσ, Finset.sum_range]; ring
                  have hmeas : MeasurablePolicy σ := by
                    intro k i
                    simp only [hσ]
                    fun_prop
                  refine ⟨σ, ⟨hmeas, Filter.Eventually.of_forall fun ω => ?_⟩, ?_⟩
                  · refine (PF S x0 σ ω Z (hZσ ω)).2.2.2 ?_
                    intro n i hi
                    refine ⟨?_, ?_⟩
                    · split_ifs with hn
                      · simp only [hZ, hg]
                        gcongr
                        split_ifs
                        · exact_mod_cast (by omega)
                        · exact le_rfl
                      · simp only [hZ]
                        have := mul_nonneg hc (hg0 i n)
                        linarith
                    · intro k hk
                      have hkI : k ∈ Finset.Icc 1 S.N := (Finset.mem_filter.1 hk).1
                      have hks : S.succ k = i := (Finset.mem_filter.1 hk).2
                      have hMk := hMrec k hkI
                      rw [hks] at hMk
                      have hkm := hMm k hkI
                      split_ifs with hl
                      · simp only [hZ]
                        have h1 := hx0 i hi k hk 1 le_rfl (by omega)
                        have h2 : g i n ≤ g k (n - S.lead k) := by
                          by_cases hsi : sub i
                          · have hsk : sub k := Or.inr ((hclos r hr).2 i hsi k hk)
                            simp only [hg, if_pos hsi, if_pos hsk]
                            exact_mod_cast (by omega)
                          · have : g i n = 0 := by simp only [hg, if_neg hsi]
                            rw [this]; exact hg0 _ _
                        have := mul_le_mul_of_nonneg_left h2 hc
                        linarith
                      · have h1 := hx0 i hi k hk (S.lead k - n) (by omega) (by omega)
                        have h2 : g i n = 0 := by
                          simp only [hg]
                          split_ifs
                          · have : n + 1 + S.M i - m = 0 := by omega
                            rw [this]; simp
                          · rfl
                        simp only [hZ, h2, mul_zero, add_zero]
                        exact h1
                  · intro β hβ0 hβ1
                    have hsum : ∀ d : ℕ, HasSum (fun n : ℕ => β ^ n * ((n + 1 - d : ℕ) : ℝ))
                        (β ^ d / (1 - β) ^ 2) := by
                      have hne : (1 - β) ≠ 0 := by linarith
                      have hnorm : ‖β‖ < 1 := by rw [Real.norm_of_nonneg hβ0.le]; exact hβ1
                      intro d
                      induction d with
                      | zero =>
                        have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
                        have h2 := hasSum_geometric_of_norm_lt_one hnorm
                        have h3 := h1.add h2
                        have e1 : (fun n : ℕ => β ^ n * ((n + 1 - 0 : ℕ) : ℝ)) =
                            fun n : ℕ => (n : ℝ) * β ^ n + β ^ n := by
                          funext n; push_cast [Nat.sub_zero]; ring
                        have e2 : β ^ 0 / (1 - β) ^ 2 = β / (1 - β) ^ 2 + (1 - β)⁻¹ := by
                          field_simp; ring
                        rw [e1, e2]; exact h3
                      | succ d ih =>
                        rw [← hasSum_nat_add_iff' 1]
                        have e1 : (fun n : ℕ => β ^ (n + 1) * ((n + 1 + 1 - (d + 1) : ℕ) : ℝ)) =
                            fun n : ℕ => β * (β ^ n * ((n + 1 - d : ℕ) : ℝ)) := by
                          funext n
                          rw [show n + 1 + 1 - (d + 1) = n + 1 - d by omega]; ring
                        have e2 : β ^ (d + 1) / (1 - β) ^ 2 -
                            ∑ i ∈ Finset.range 1, β ^ i * ((i + 1 - (d + 1) : ℕ) : ℝ) =
                            β * (β ^ d / (1 - β) ^ 2) := by
                          simp [pow_succ]; ring
                        rw [e1, e2]; exact ih.mul_left β
                    have hN1 : 1 ≤ S.N := hT.1
                    have hmle : ∀ i n, i ∈ Finset.Icc 1 S.N → g i n ≤ (n : ℝ) + 1 := by
                      intro i n hi
                      simp only [hg]
                      have := hMm i hi
                      split_ifs
                      · exact_mod_cast (by omega)
                      · positivity
                    have : IsProbabilityMeasure (atDiscount S β).ν := (inferInstance : IsProbabilityMeasure S.ν)
                    obtain ⟨hp, -, -, hint, -, -, hsm, hcost⟩ := COST (atDiscount S β) hN1 hD hβ0 hβ1 σ hmeas
                      ⟨X + c, by
                        intro k h i hi
                        have e : σ k h i + ∑ j, h j = Z i k := by simp only [hσ]; ring
                        rw [e]
                        have h1 := hXi i (hi : i ∈ Finset.Icc 1 S.N)
                        have h2 := hmle i k hi
                        have h3 := mul_le_mul_of_nonneg_left h2 hc
                        have h4 := mul_nonneg hc (hg0 i k)
                        have h5 : X * 1 ≤ X * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left (by simp) hX0
                        simp only [hZ]
                        calc |x0 i 1 + c * g i k| ≤ |x0 i 1| + |c * g i k| := abs_add_le _ _
                          _ ≤ (X + c) * (k + 1) := by rw [abs_of_nonneg h4]; linarith⟩
                    refine ⟨hp, _, hcost, ?_⟩
                    have hkey : ∀ k, (∫ ω, (atDiscount S β).periodCost σ ω (k + 1) ∂P) ≤
                        c * (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * g i k) +
                          C0 * ((k + 1 - 0 : ℕ) : ℝ) := by
                      intro k
                      have hb : ∀ᵐ ω ∂P, (atDiscount S β).periodCost σ ω (k + 1) ≤
                          (c * (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * g i k) + (H * X +
                            q * (lam * (S.lead 1 + 1) + X))) + (H + q) * ∑ j ∈ Finset.range k, ω j := by
                        filter_upwards [hnn] with ω hω
                        set D := ∑ j ∈ Finset.range k, ω j with hDd
                        have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => hω j
                        have hdec : ∀ i, decision σ ω i (k + 1) = Z i k - D := fun i =>
                          (PF S x0 σ ω Z (hZσ ω)).1 i k
                        show (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * decision σ ω i (k + 1)) +
                          β ^ S.lead 1 * (S.p + S.H1) *
                            ∫ x, max (x - decision σ ω 1 (k + 1)) 0 ∂S.leadDemandLaw ≤ _
                        simp only [hdec]
                        have hA : ∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * (Z i k - D) ≤
                            c * (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * g i k) + H * (X + D) := by
                          rw [Finset.mul_sum, hH, Finset.sum_mul, ← Finset.sum_add_distrib]
                          refine Finset.sum_le_sum fun i hi => ?_
                          have h1 : β ^ S.lead i * S.h i * (x0 i 1 - D) ≤ |S.h i| * (X + D) := by
                            calc β ^ S.lead i * S.h i * (x0 i 1 - D) ≤ |β ^ S.lead i * S.h i * (x0 i 1 - D)| :=
                                  le_abs_self _
                              _ = β ^ S.lead i * (|S.h i| * |x0 i 1 - D|) := by
                                  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hβ0.le _), mul_assoc]
                              _ ≤ 1 * (|S.h i| * (X + D)) := by
                                  refine mul_le_mul (pow_le_one₀ hβ0.le hβ1.le) ?_ (by positivity) zero_le_one
                                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                                  calc |x0 i 1 - D| ≤ |x0 i 1| + |D| := abs_sub _ _
                                    _ ≤ X + D := by rw [abs_of_nonneg hD0]; linarith [hXi i hi]
                              _ = _ := one_mul _
                          have e : β ^ S.lead i * S.h i * (Z i k - D) =
                              c * (β ^ S.lead i * S.h i * g i k) + β ^ S.lead i * S.h i * (x0 i 1 - D) := by
                            simp only [hZ]; ring
                          rw [e]; linarith
                        have hB : β ^ S.lead 1 * (S.p + S.H1) *
                            (∫ x, max (x - (Z 1 k - D)) 0 ∂S.leadDemandLaw) ≤
                            q * (lam * (S.lead 1 + 1) + X + D) := by
                          have hx1 := neg_abs_le (x0 1 1)
                          have hx2 := hXi 1 h1N
                          have h4 := mul_nonneg hc (hg0 1 k)
                          have g1 := (hGa (-(X + D)) (Z 1 k - D) (by simp only [hZ]; linarith)).1
                          have g2 := hGc (-(X + D)) (by linarith)
                          have g0 := (hGb (Z 1 k - D)).1
                          set G := ∫ x, max (x - (Z 1 k - D)) 0 ∂S.leadDemandLaw with hGdef
                          have hGle : G ≤ lam * (S.lead 1 + 1) + X + D := by linarith
                          calc β ^ S.lead 1 * (S.p + S.H1) * G ≤ |β ^ S.lead 1 * (S.p + S.H1) * G| := le_abs_self _
                            _ = β ^ S.lead 1 * (q * G) := by
                                rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hβ0.le _), abs_of_nonneg g0, mul_assoc]
                            _ ≤ 1 * (q * (lam * (S.lead 1 + 1) + X + D)) :=
                                mul_le_mul (pow_le_one₀ hβ0.le hβ1.le) (mul_le_mul_of_nonneg_left hGle hq0)
                                  (by positivity) zero_le_one
                            _ = _ := one_mul _
                        linarith
                      have hi2 : Integrable (fun ω : ℕ → ℝ =>
                          (c * (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * g i k) + (H * X +
                            q * (lam * (S.lead 1 + 1) + X))) + (H + q) * ∑ j ∈ Finset.range k, ω j) P :=
                        (integrable_const _).add ((hDs k).1.const_mul _)
                      refine (integral_mono_ae (μ := P) (hint k) hi2 hb).trans ?_
                      rw [integral_add (integrable_const _) ((hDs k).1.const_mul _), integral_const_mul,
                        (hDs k).2, integral_const]
                      simp only [probReal_univ, one_smul, Nat.sub_zero]
                      push_cast
                      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                      have t1 : 0 ≤ (H * X + q * (lam * (S.lead 1 + 1) + X)) * k := by positivity
                      have t2 : 0 ≤ (H + q) * lam := by positivity
                      rw [hC0]
                      nlinarith
                    have hR : HasSum (fun k : ℕ => β ^ k *
                        (c * (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * g i k) +
                          C0 * ((k + 1 - 0 : ℕ) : ℝ)))
                        ((c * β ^ m * (weightedHolding (atDiscount S β) r +
                            ∑ k ∈ allPredecessors S r, weightedHolding (atDiscount S β) k) + C0) / (1 - β) ^ 2) := by
                      have hterm : ∀ i ∈ Finset.Icc 1 S.N, HasSum
                          (fun k : ℕ => c * (β ^ S.lead i * S.h i * (β ^ k * g i k)))
                          (if sub i then c * β ^ m * weightedHolding (atDiscount S β) i / (1 - β) ^ 2 else 0) := by
                        intro i hi
                        by_cases hsi : sub i
                        · have h1 := ((hsum (m - S.M i)).mul_left (β ^ S.lead i * S.h i)).mul_left c
                          have e1 : (fun k : ℕ => c * (β ^ S.lead i * S.h i * (β ^ k * g i k))) =
                              fun k : ℕ => c * (β ^ S.lead i * S.h i * (β ^ k * ((k + 1 - (m - S.M i) : ℕ) : ℝ))) := by
                            funext k
                            have := hMm i hi
                            simp only [hg, if_pos hsi]
                            rw [show k + 1 + S.M i - m = k + 1 - (m - S.M i) by omega]
                          rw [e1, if_pos hsi]
                          have e2 : c * β ^ m * weightedHolding (atDiscount S β) i / (1 - β) ^ 2 =
                              c * (β ^ S.lead i * S.h i * (β ^ (m - S.M i) / (1 - β) ^ 2)) := by
                            have hw : weightedHolding (atDiscount S β) i = S.h i * (β ^ S.M (S.succ i))⁻¹ := rfl
                            have hMi := hMm i hi
                            have hme : β ^ m = β ^ (m - S.M i) * β ^ S.lead i * β ^ S.M (S.succ i) := by
                              rw [← pow_add, ← pow_add]
                              congr 1
                              have := hMrec i hi
                              omega
                            have hne : β ^ S.M (S.succ i) ≠ 0 := (pow_pos hβ0 _).ne'
                            rw [hw, hme]
                            field_simp
                          rw [e2]; exact h1
                        · have e1 : (fun k : ℕ => c * (β ^ S.lead i * S.h i * (β ^ k * g i k))) = fun _ => 0 := by
                            funext k; simp only [hg, if_neg hsi, mul_zero]
                          rw [e1, if_neg hsi]; exact hasSum_zero
                      have h1 := (hasSum_sum hterm).add ((hsum 0).mul_left C0)
                      have e1 : (fun k : ℕ => β ^ k *
                          (c * (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * g i k) +
                          C0 * ((k + 1 - 0 : ℕ) : ℝ))) = fun k : ℕ =>
                          (∑ i ∈ Finset.Icc 1 S.N, c * (β ^ S.lead i * S.h i * (β ^ k * g i k))) +
                            C0 * (β ^ k * ((k + 1 - 0 : ℕ) : ℝ)) := by
                        funext k
                        have : ∑ i ∈ Finset.Icc 1 S.N, c * (β ^ S.lead i * S.h i * (β ^ k * g i k)) =
                            β ^ k * (c * (∑ i ∈ Finset.Icc 1 S.N, β ^ S.lead i * S.h i * g i k)) := by
                          rw [Finset.mul_sum, Finset.mul_sum]
                          exact Finset.sum_congr rfl fun i _ => by ring
                        rw [this]; ring
                      have hfil : (Finset.Icc 1 S.N).filter sub = insert r (allPredecessors S r) := by
                        ext i
                        simp only [Finset.mem_filter, Finset.mem_insert, hsub]
                        constructor
                        · exact fun h => h.2
                        · rintro (h | h)
                          · exact ⟨h ▸ hr, Or.inl h⟩
                          · exact ⟨(Finset.mem_filter.1 h).1, Or.inr h⟩
                      have e2 : (c * β ^ m * (weightedHolding (atDiscount S β) r +
                            ∑ k ∈ allPredecessors S r, weightedHolding (atDiscount S β) k) + C0) / (1 - β) ^ 2 =
                          (∑ i ∈ Finset.Icc 1 S.N,
                            if sub i then c * β ^ m * weightedHolding (atDiscount S β) i / (1 - β) ^ 2 else 0) +
                            C0 * (β ^ 0 / (1 - β) ^ 2) := by
                        rw [← Finset.sum_filter, hfil, Finset.sum_insert (hclos r hr).1, ← Finset.sum_div,
                          ← Finset.mul_sum, pow_zero]
                        ring
                      rw [e1, e2]; exact h1
                    rw [← hR.tsum_eq]
                    refine hsm.tsum_le_tsum (fun k => ?_) hR.summable
                    exact mul_le_mul_of_nonneg_left (hkey k) (pow_nonneg hβ0.le k)
                have PART1 : ∀ (S : Model) [IsProbabilityMeasure S.ν] (x0 : InitialPositions),
                      Standing S x0 →
                      (∃ i ∈ Finset.Icc 1 S.N,
                        weightedHolding S i + ∑ k ∈ allPredecessors S i, weightedHolding S k < 0) →
                      ∀ C : ℝ, ∃ σ : Policy, S.Feasible x0 σ ∧
                        ∃ d : EReal, HasCriterion S σ d ∧ d < (C : EReal) := by
                  intro S _ x0 hst hneg C
                  obtain ⟨hT, hD, hPh, hα0, hα1, hWF⟩ := hst
                  obtain ⟨r, hr, hs⟩ := hneg
                  obtain ⟨m, C0, hpol⟩ := P1POL S hT hD x0 hWF r hr
                  by_cases hα : S.α = 1
                  · -- average cost
                    obtain ⟨s, hsdef⟩ : ∃ s, s = weightedHolding S r + ∑ k ∈ allPredecessors S r, weightedHolding S k := ⟨_, rfl⟩
                    rw [← hsdef] at hs
                    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c * s + C0 ≤ -2 := by
                      refine ⟨max 0 ((C0 + 2) / (-s)), le_max_left _ _, ?_⟩
                      have h1 : (C0 + 2) / (-s) ≤ max 0 ((C0 + 2) / (-s)) := le_max_right _ _
                      rw [div_le_iff₀ (by linarith)] at h1
                      linarith
                    obtain ⟨σ, hF, hσ⟩ := hpol c hc0
                    refine ⟨σ, hF, ⊥, ?_, EReal.bot_lt_coe C⟩
                    unfold HasCriterion
                    rw [if_pos hα]
                    have hev : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < β ∧ β < 1 := by
                      have h1 : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < β :=
                        (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
                      filter_upwards [h1, self_mem_nhdsWithin] with β h h'
                      exact ⟨h, h'⟩
                    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun β => c * β ^ m *
                        (weightedHolding (atDiscount S β) r +
                            ∑ k ∈ allPredecessors S r, weightedHolding (atDiscount S β) k) + C0 +
                          (1 - β) * (-(∑ i ∈ Finset.Icc 1 S.N,
                            S.h i * (∫ x : ℝ, x ∂S.ν) * (S.lead i + 1) * β ^ S.lead i)) := ⟨_, rfl⟩
                    have hwh : ∀ i, Filter.Tendsto (fun β : ℝ => weightedHolding (atDiscount S β) i)
                        (nhdsWithin 1 (Set.Iio 1)) (nhds (weightedHolding S i)) := by
                      intro i
                      have e1 : weightedHolding S i = S.h i * ((1:ℝ) ^ S.M (S.succ i))⁻¹ := by
                        simp [weightedHolding, hα]
                      have e2 : (fun β : ℝ => weightedHolding (atDiscount S β) i) =
                          fun β : ℝ => S.h i * (β ^ S.M (S.succ i))⁻¹ := rfl
                      rw [e1, e2]
                      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
                      refine Filter.Tendsto.const_mul _ (Filter.Tendsto.inv₀ ?_ (by simp))
                      exact (continuous_pow _).tendsto 1
                    have hΦlim : Filter.Tendsto Φ (nhdsWithin 1 (Set.Iio 1)) (nhds (c * s + C0)) := by
                      have h1 : Filter.Tendsto (fun β : ℝ => weightedHolding (atDiscount S β) r +
                            ∑ k ∈ allPredecessors S r, weightedHolding (atDiscount S β) k)
                          (nhdsWithin 1 (Set.Iio 1)) (nhds s) := by
                        rw [hsdef]
                        exact (hwh r).add (tendsto_finsetSum _ (fun k _ => hwh k))
                      have h2 : Filter.Tendsto (fun β : ℝ => c * β ^ m) (nhdsWithin 1 (Set.Iio 1)) (nhds c) := by
                        have : Continuous (fun β : ℝ => c * β ^ m) := by fun_prop
                        have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
                        simpa using h
                      have h3 : Filter.Tendsto (fun β : ℝ => (1 - β) * (-(∑ i ∈ Finset.Icc 1 S.N,
                            S.h i * (∫ x : ℝ, x ∂S.ν) * (S.lead i + 1) * β ^ S.lead i)))
                          (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
                        have : Continuous (fun β : ℝ => (1 - β) * (-(∑ i ∈ Finset.Icc 1 S.N,
                            S.h i * (∫ x : ℝ, x ∂S.ν) * (S.lead i + 1) * β ^ S.lead i))) := by fun_prop
                        have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
                        simpa using h
                      have h4 := ((h2.mul h1).add_const C0).add h3
                      rw [add_zero] at h4
                      rw [hΦ]
                      exact h4
                    have hΦev : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), Φ β < -1 :=
                      hΦlim.eventually_lt_const (by linarith)
                    refine ⟨?_, ?_⟩
                    · filter_upwards [hev] with β hβ
                      exact Or.inl (hσ β hβ.1 hβ.2).1
                    · rw [EReal.tendsto_nhds_bot_iff_real]
                      intro B
                      have hB : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1), (1 - β) * (|B| + 1) < 1 := by
                        have : Continuous (fun β : ℝ => (1 - β) * (|B| + 1)) := by fun_prop
                        have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
                        have h' : (1 - (1:ℝ)) * (|B| + 1) = 0 := by ring
                        simp only [h'] at h
                        exact h.eventually_lt_const (by norm_num)
                      filter_upwards [hev, hΦev, hB] with β hβ hlt hBβ
                      obtain ⟨-, J, hJ, hJle⟩ := hσ β hβ.1 hβ.2
                      have hpos : 0 < 1 - β := by linarith [hβ.2]
                      have hval : normalizedCost S σ β =
                          (((1 - β) / β * (J + fixedConstant S β) : ℝ) : EReal) := by
                        unfold normalizedCost
                        rw [hJ]
                        push_cast
                        rfl
                      rw [hval, EReal.coe_lt_coe_iff]
                      have hfix : fixedConstant S β = ((1 - β) * (-(∑ i ∈ Finset.Icc 1 S.N,
                            S.h i * (∫ x : ℝ, x ∂S.ν) * (S.lead i + 1) * β ^ S.lead i))) / (1 - β) ^ 2 := by
                        have hgen : ∀ X : ℝ, X / (1 - β) = ((1 - β) * X) / (1 - β) ^ 2 := by
                          intro X
                          rw [pow_two, mul_div_mul_left _ _ hpos.ne']
                        unfold fixedConstant
                        exact hgen _
                      have hsum : J + fixedConstant S β ≤ Φ β / (1 - β) ^ 2 := by
                        rw [hfix, hΦ]
                        have := add_le_add_left hJle (((1 - β) * (-(∑ i ∈ Finset.Icc 1 S.N,
                            S.h i * (∫ x : ℝ, x ∂S.ν) * (S.lead i + 1) * β ^ S.lead i))) / (1 - β) ^ 2)
                        rw [← add_div] at this
                        linarith
                      have hsum2 : J + fixedConstant S β ≤ -(1 / (1 - β) ^ 2) := by
                        refine hsum.trans ?_
                        rw [← neg_div]
                        exact div_le_div_of_nonneg_right hlt.le (by positivity)
                      have h5 : (1 - β) / β * (J + fixedConstant S β) ≤ (1 - β) / β * (-(1 / (1 - β) ^ 2)) :=
                        mul_le_mul_of_nonneg_left hsum2 (div_nonneg hpos.le hβ.1.le)
                      have h6 : (1 - β) / β * (-(1 / (1 - β) ^ 2)) = -(1 / (β * (1 - β))) := by
                        have := hβ.1.ne'
                        have := hpos.ne'
                        field_simp
                      have h7 : |B| + 1 < 1 / (β * (1 - β)) := by
                        rw [lt_div_iff₀ (mul_pos hβ.1 hpos)]
                        have h8 : 0 ≤ (1 - β) * (|B| + 1) := mul_nonneg hpos.le (by positivity)
                        nlinarith [hβ.1, hβ.2]
                      have h9 := neg_abs_le B
                      linarith
                  · have hα1' : S.α < 1 := lt_of_le_of_ne hα1 hα
                    obtain ⟨s, hsdef⟩ : ∃ s, s = weightedHolding S r + ∑ k ∈ allPredecessors S r, weightedHolding S k := ⟨_, rfl⟩
                    rw [← hsdef] at hs
                    have hαm : 0 < S.α ^ m := pow_pos hα0 m
                    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c * S.α ^ m * s + C0 ≤ C * (1 - S.α) ^ 2 - 1 := by
                      have hp : 0 < S.α ^ m * (-s) := mul_pos hαm (by linarith)
                      refine ⟨max 0 ((C0 + 1 - C * (1 - S.α) ^ 2) / (S.α ^ m * (-s))), le_max_left _ _, ?_⟩
                      have h1 := le_max_right 0 ((C0 + 1 - C * (1 - S.α) ^ 2) / (S.α ^ m * (-s)))
                      rw [div_le_iff₀ hp] at h1
                      linarith
                    obtain ⟨σ, hF, hσ⟩ := hpol c hc0
                    obtain ⟨hp, J, hJ, hJle⟩ := hσ S.α hα0 hα1'
                    refine ⟨σ, hF, (J : EReal), ?_, ?_⟩
                    · unfold HasCriterion
                      rw [if_neg hα]
                      exact ⟨Or.inl hp, hJ.symm⟩
                    · rw [EReal.coe_lt_coe_iff]
                      have hJle' : J ≤ (c * S.α ^ m * s + C0) / (1 - S.α) ^ 2 := by rw [hsdef]; exact hJle
                      have hq : 0 < (1 - S.α) ^ 2 := pow_pos (by linarith) 2
                      refine lt_of_le_of_lt hJle' ?_
                      rw [div_lt_iff₀ hq]
                      linarith
                have PART3 : ∀ (S : Model) [IsProbabilityMeasure S.ν] (x0 : InitialPositions),
                      Standing S x0 →
                      (∀ j ∈ Finset.Icc 1 S.N,
                        0 < weightedHolding S j + ∑ k ∈ allPredecessors S j, weightedHolding S k) →
                      ¬ (∑ j ∈ Finset.Icc 1 S.N, weightedHolding S j) < S.p + S.H1 →
                      ∃ π : Policy, CriterionOptimal S x0 π ∧
                        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => S.ν),
                          ∀ i ∈ Finset.Icc 1 S.N, ∀ t ≥ 1, ∃ k ∈ Finset.Icc 1 S.N,
                            ∑ s ∈ Finset.Icc 1 t, (decision π ω i s - S.pos x0 π ω i s 1) ≤
                              x0 k 1 - x0 i 1 := by
                  intro S _ x0 hst hpos hnot
                  obtain ⟨htree, hdem, ⟨hH1, hp⟩, hα0, hα1, hwf⟩ := hst
                  have hne : (Finset.Icc 1 S.N).Nonempty := ⟨1, (TREE S htree).1.2.2⟩
                  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 S.N) (fun i => x0 i 1) hne
                  have hnot' : S.p + S.H1 ≤ ∑ j ∈ Finset.Icc 1 S.N, weightedHolding S j := not_lt.mp hnot
                  -- reduction to an optimal capped policy
                  have hred : ∃ π : Policy, CriterionOptimal S x0 π ∧
                      (∀ (k : ℕ) (h : Fin k → ℝ), ∀ i ∈ Finset.Icc 1 S.N,
                        x0 i 1 ≤ π k h i + ∑ j, h j ∧ π k h i + ∑ j, h j ≤ x0 k0 1) := by
                    rcases eq_or_lt_of_le hα1 with h1 | h1
                    · have hw : ∀ i, weightedHolding S i = S.h i := by
                        intro i; simp [weightedHolding, h1]
                      simp only [hw] at hpos hnot'
                      have hp0 : S.p = 0 := by linarith
                      obtain ⟨π, hf, hb, hc⟩ := P3LIM S htree hdem h1 hH1 hp0 x0 (x0 k0 1) hwf hmax
                      refine ⟨π, ⟨hf, 0, ?_, ?_⟩, hb⟩
                      · unfold HasCriterion; rw [if_pos h1]; exact hc
                      · intro σ hσ d hd
                        unfold HasCriterion at hd; rw [if_pos h1] at hd
                        exact P3LOW S htree hdem h1 hH1 hp0 hpos x0 hwf σ hσ d hd
                    · obtain ⟨π, hf, hb, hopt⟩ := EXIST S htree hdem hα0 h1 x0 (x0 k0 1) hwf hmax
                      refine ⟨π, ⟨hf, S.cost π, ?_, ?_⟩, hb⟩
                      · unfold HasCriterion; rw [if_neg h1.ne]
                        refine ⟨Or.inl ?_, rfl⟩
                        refine (COST S htree.1 hdem hα0 h1 π hf.1 ?_).1
                        refine ⟨∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| + |x0 k0 1|, ?_⟩
                        intro k h i hi
                        obtain ⟨b1, b2⟩ := hb k h i hi
                        have hs : |x0 i 1| ≤ ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| :=
                          Finset.single_le_sum (f := fun i => |x0 i 1|) (fun j _ => abs_nonneg _) hi
                        have hA : |π k h i + ∑ j, h j| ≤ ∑ i ∈ Finset.Icc 1 S.N, |x0 i 1| + |x0 k0 1| := by
                          rw [abs_le]
                          constructor
                          · linarith [neg_abs_le (x0 i 1), abs_nonneg (x0 k0 1)]
                          · linarith [le_abs_self (x0 k0 1), abs_nonneg (x0 i 1)]
                        have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
                        nlinarith [abs_nonneg (π k h i + ∑ j, h j)]
                      · intro σ hσ d hd
                        unfold HasCriterion at hd; rw [if_neg h1.ne] at hd
                        obtain ⟨σ', hf', hb', hc'⟩ := CAPLE S htree hdem hα0 h1 (fun j hj => (hpos j hj).le) hnot'
                          x0 (x0 k0 1) hwf hmax σ hσ
                        rw [hd.2]
                        exact (hopt σ' hf' hb').trans (hc' hd.1)
                  obtain ⟨π, hopt, hb⟩ := hred
                  refine ⟨π, hopt, Filter.Eventually.of_forall ?_⟩
                  intro ω i hi t ht
                  refine ⟨k0, hk0, ?_⟩
                  obtain ⟨hdec, hposn, -⟩ := PF S x0 π ω
                    (fun i n => π n (fun j : Fin n => ω j.val) i + ∑ j ∈ Finset.range n, ω j) (fun _ _ => rfl)
                  have htel : ∀ n : ℕ, ∑ s ∈ Finset.Icc 1 (n + 1), (decision π ω i s - S.pos x0 π ω i s 1) =
                      π n (fun j : Fin n => ω j.val) i + ∑ j ∈ Finset.range n, ω j - x0 i 1 := by
                    intro n
                    induction n with
                    | zero =>
                      rw [Finset.sum_Icc_succ_top (by omega), hdec, hposn]
                      simp
                    | succ n ih =>
                      rw [Finset.sum_Icc_succ_top (by omega), ih, hdec, hposn, if_pos (by omega)]
                      have e : π (n + 1 - 1) (fun j : Fin (n + 1 - 1) => ω j.val) i =
                        π n (fun j : Fin n => ω j.val) i := rfl
                      rw [e, Nat.add_sub_cancel]
                      ring
                  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
                  rw [htel n]
                  have := (hb n (fun j : Fin n => ω j.val) i hi).2
                  rw [Fin.sum_univ_eq_sum_range (fun j => ω j) n] at this
                  linarith
                refine ⟨PART1, ?_, PART3⟩
                intro H
                let ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
                have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
                let S : Model := Model.mk 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0 (1/2) ν
                have : IsProbabilityMeasure S.ν := hν
                have hM : ∀ i, S.M i = 0 := by
                  intro i; simp [Model.M, S]
                have hwH : ∀ i, weightedHolding S i = 0 := by
                  intro i; simp [weightedHolding, S]
                have hdem : S.ValidDemand := by
                  change ν (Set.Iio 0) = 0 ∧ ν ≪ volume ∧
                    Integrable (fun x : ℝ => x) ν ∧ 0 < ∫ x : ℝ, x ∂ν
                  refine ⟨?_, Measure.restrict_le_self.absolutelyContinuous, ?_, ?_⟩
                  · rw [Measure.restrict_apply measurableSet_Iio]
                    have : Set.Iio (0 : ℝ) ∩ Set.Icc 0 1 = ∅ := by
                      ext x
                      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
                      exact fun h => (not_lt_of_ge h.2.1) h.1
                    rw [this, measure_empty]
                  · exact continuous_id.integrableOn_Icc
                  · change 0 < ∫ x in Set.Icc (0 : ℝ) 1, x
                    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
                    norm_num [integral_id]
                have hst : Standing S (fun _ _ => 0) := by
                  refine ⟨?_, hdem, ?_, by norm_num [S], by norm_num [S], ?_⟩
                  · refine ⟨le_rfl, rfl, ?_, ?_⟩
                    · intro i hi; simp [S] at hi
                    · intro i _; rw [hM, hM]
                  · refine ⟨?_, le_rfl⟩; simp [S]
                  · constructor <;> intros <;> simp
                have h1 : (1:ℕ) ∈ Finset.Icc 1 S.N := by simp [S]
                obtain ⟨π, -, hπ⟩ := H S (fun _ _ => 0) hst
                  (fun j _ => by simp [hwH]) 1 h1 (by simp [hwH]) 
                have ht : (1:ℕ) ≥ S.M S.N - S.M (S.succ 1) + 1 := by rw [hM, hM]
                have := hπ 1 ht (π 0 Fin.elim0 1)
                have hempty : {ω : ℕ → ℝ | π 0 Fin.elim0 1 < S.pos (fun _ _ => 0) π ω 1 1 (S.lead 1)} = ∅ := by
                  ext ω
                  have hl : S.lead 1 = 0 := rfl
                  have hf : (fun j : Fin 0 => ω j.val) = Fin.elim0 := funext (fun j => j.elim0)
                  simp only [Model.pos, hl, decision, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
                    not_lt]
                  norm_num
                  show π 0 (fun j : Fin 0 => ω j.val) 1 ≤ π 0 Fin.elim0 1
                  rw [hf]
                rw [hempty, measure_empty] at this
                exact lt_irrefl _ this
