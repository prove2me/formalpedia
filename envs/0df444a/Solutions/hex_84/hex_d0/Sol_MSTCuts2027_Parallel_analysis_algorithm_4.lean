-- Prove2me | solution 1 for MSTCuts2027.Parallel.analysis_algorithm_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:37:04.327309+00:00
-- url     : https://prove2.me/submissions/05c0bacd-8768-4072-9f43-79a2f7e7be77

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_79.hex_3a.Thm_MSTCuts2027_Parallel_Impl_subset_spec

open MSTCuts2027.Parallel Prog

private theorem initial_ready (n : ℕ) : IsReady n (initialStore ℝ n) := by
  refine ⟨by simp [initialStore], fun a => ?_⟩
  simp only [initialStore]
  split_ifs
  · simp only [Int.natAbs_natCast, wordBound]
    calc n ≤ n + 2 := by omega
      _ ≤ (n + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  · simp

/-- The first loop of `mainBody`: the vertex array is filled with the identity. -/
private theorem fill_ord {n : ℕ} (P : Oracle ℝ n) :
    Spec (machine P) algorithms
      (.parFor 0 0 N (.write (eOrd (.var 0)) (.var 0))) (initialStore ℝ n) (frame [])
      (fun o => IsReady n o.store ∧ IdOrd (n := n) o.store ∧ o.work = n + 1 ∧ o.depth ≤ 2) := by
  set σ := initialStore ℝ n
  have hσ := initial_ready n
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_rfl
  have hW' : wordBound n = (machine P).wordMax := rfl
  have h0 : σ.mem 0 = n := hσ.1
  -- one thread
  have thread : ∀ k : ℕ, ∃ o, k < n → Runs (machine P) algorithms
      (.write (eOrd (.var 0)) (.var 0)) σ (Function.update (frame []) 0 ((0 : ℤ) + (k : ℤ))) o ∧
      o.store = { σ with mem := Function.update σ.mem (ordAddr n k) (k : ℤ) } ∧
      o.reads ⊆ {Loc.word 0} ∧ o.writes = {Loc.word (ordAddr n k)} ∧ o.work = 1 ∧ o.depth = 1 := by
    intro k
    by_cases hk : k < n
    · have hv : Function.update (frame []) 0 ((0 : ℤ) + (k : ℤ)) 0 = (k : ℤ) := by simp
      have hkW : k ≤ (machine P).wordMax := by
        rw [← hW']; unfold wordBound
        calc k ≤ n + 2 := by omega
          _ ≤ (n + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
      have ev := evalTo_natVar (M := machine P) (σ := σ) (S := {Loc.word 0}) hv hkW
      have ea := evalTo_eOrd h0 (by simp) hW ev hk.le
      have hoW : ordAddr n k ≤ (machine P).wordMax := by
        rw [← hW']; unfold wordBound ordAddr
        nlinarith [pow6_bound (n := n) (t := n * n + 1 + k) (by nlinarith)]
      obtain ⟨o, ho, hq⟩ := spec_write (P := algorithms) (Q := fun o =>
          o.store = { σ with mem := Function.update σ.mem (ordAddr n k) (k : ℤ) } ∧
          o.reads ⊆ {Loc.word 0} ∧ o.writes = {Loc.word (ordAddr n k)} ∧ o.work = 1 ∧ o.depth = 1)
        ea hoW ev (fun r hr => ⟨rfl, hr, rfl, rfl, rfl⟩)
      exact ⟨o, fun _ => ⟨ho, hq⟩⟩
    · exact ⟨⟨σ, frame [], ∅, ∅, 0, 0⟩, fun h => absurd h hk⟩
  choose g hg using thread
  have hlo := evalTo_natConst (M := machine P) (σ := σ) (vars := frame []) (S := {Loc.word 0}) 0
    (Nat.zero_le _)
  have hhi := evalTo_N (vars := frame []) h0 (by simp : Loc.word 0 ∈ ({Loc.word 0} : Finset Loc)) hW
  have hm : ((n : ℤ) - ((0 : ℕ) : ℤ)).toNat = n := by simp
  refine spec_parFor (b := (n : ℤ)) (a := ((0 : ℕ) : ℤ)) hlo hhi g ?_ ?_ ?_
  · intro k hk; rw [hm] at hk; simpa using (hg k hk).1
  · rw [hm, List.pairwise_map]
    refine (List.pairwise_lt_range (n := n)).imp_of_mem ?_
    intro a b ha hb hab
    have ha' := List.mem_range.1 ha; have hb' := List.mem_range.1 hb
    obtain ⟨-, -, hra, hwa, -, -⟩ := hg a ha'
    obtain ⟨-, -, hrb, hwb, -, -⟩ := hg b hb'
    have hne : ordAddr n a ≠ ordAddr n b := by unfold ordAddr; omega
    have h0a : ordAddr n a ≠ 0 := by unfold ordAddr; omega
    have h0b : ordAddr n b ≠ 0 := by unfold ordAddr; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hwa, hwb]; simpa using hne
    · rw [hwa]; refine Finset.disjoint_singleton_left.2 fun h => ?_
      have := hrb h; simp at this; exact h0a this
    · rw [hwb]; refine Finset.disjoint_singleton_right.2 fun h => ?_
      have := hra h; simp at this; exact h0b this
  · intro r _
    rw [hm]
    set outs := (List.range n).map g with houts
    have hdisj : outs.Pairwise (fun o o' => Disjoint o.writes o'.writes) := by
      rw [houts, List.pairwise_map]
      refine (List.pairwise_lt_range (n := n)).imp_of_mem ?_
      intro a b ha hb hab
      rw [(hg a (List.mem_range.1 ha)).2.2.2.1, (hg b (List.mem_range.1 hb)).2.2.2.1]
      have hne : ordAddr n a ≠ ordAddr n b := by unfold ordAddr; omega
      simpa using hne
    have hmemw : ∀ o ∈ outs, ∃ k < n, o = g k := by
      intro o ho; rw [houts, List.mem_map] at ho
      obtain ⟨k, hk, rfl⟩ := ho; exact ⟨k, List.mem_range.1 hk, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · show (parStore σ outs).mem 0 = n
      rw [parStore_mem_not 0 outs σ ?_]; exact h0
      intro o ho h; obtain ⟨k, hk, rfl⟩ := hmemw o ho
      rw [(hg k hk).2.2.2.1] at h; simp [ordAddr] at h; omega
    · intro a
      show ((parStore σ outs).mem a).natAbs ≤ wordBound n
      rcases parStore_mem_cases a outs σ with h | ⟨o, ho, h⟩
      · rw [h]; exact hσ.2 a
      · rw [h]; obtain ⟨k, hk, rfl⟩ := hmemw o ho
        rw [(hg k hk).2.1]
        by_cases hak : a = ordAddr n k
        · subst hak; simp only [Function.update_self, Int.natAbs_natCast, wordBound]
          calc k ≤ n + 2 := by omega
            _ ≤ (n + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
        · simp only [Function.update_of_ne hak]; exact hσ.2 a
    · intro i hi
      show (parStore σ outs).mem (ordAddr n i) = i
      rw [parStore_mem_of _ outs σ hdisj (g i) (by rw [houts]; exact List.mem_map_of_mem (List.mem_range.2 hi)) (by rw [(hg i hi).2.2.2.1]; simp)]
      rw [(hg i hi).2.1]; simp
    · show (outs.map Outcome.work).sum + 1 = n + 1
      congr 1
      rw [houts, List.map_map]
      rw [List.map_congr_left (g := fun _ => 1) (fun k hk => by
        simp only [Function.comp_apply]; exact (hg k (List.mem_range.1 hk)).2.2.2.2.1)]
      simp
    · show (outs.map Outcome.depth).foldr max 0 + 1 ≤ 2
      have : (outs.map Outcome.depth).foldr max 0 ≤ 1 := by
        apply foldr_max_le
        intro d hd; rw [List.mem_map] at hd
        obtain ⟨o, ho, rfl⟩ := hd; obtain ⟨k, hk, rfl⟩ := hmemw o ho
        rw [(hg k hk).2.2.2.2.2]
      omega

theorem solution :
    ∃ cD cW : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ), IsSymmetricCutFunction F →
      ∀ P : Oracle ℝ n, IsMincutOracle F P →
      ∀ DP WP : ℕ, (∀ u v : Fin n, u ≠ v → (P u v).depth ≤ DP ∧ (P u v).work ≤ WP) →
        ∃ o : Outcome ℝ,
          Halts (machine P) algorithms Prog.pMain [] (initialStore ℝ n) o ∧
          AllPairsOutput F o.store ∧
          (2 ≤ n →
            o.depth ≤ cD * (Nat.clog 2 n * DP + (Nat.clog 2 n) ^ 2) ∧
            o.work ≤ cW * (n * Nat.clog 2 n * WP + n ^ 2)) := by
  obtain ⟨cW0, cD0, hsub⟩ := MSTCuts2027.Parallel.Impl.subset_spec
  refine ⟨2 * cD0 + 3, 2 * cW0 + 2, ?_⟩
  intro n F hF P hP DP WP hb
  obtain ⟨o1, ho1, hr1, hid1, hw1, hd1⟩ := fill_ord (n := n) P
  obtain ⟨o2, ho2, hgood, -, -, hw2, hd2⟩ :=
    hsub n F P DP WP hF hP hb o1.store 0 n hr1 hid1 (Nat.zero_le _) le_rfl
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_rfl
  have hbody : Spec (machine P) algorithms mainBody (initialStore ℝ n) (frame [])
      (fun o => o.store = o2.store ∧ o.work = o1.work + (o2.work + 1) ∧
        o.depth = o1.depth + (o2.depth + 1)) := by
    show Spec (machine P) algorithms (.seq (.parFor 0 0 N (.write (eOrd (.var 0)) (.var 0)))
      (.call pSubset [0, N])) (initialStore ℝ n) (frame []) _
    refine spec_seq ⟨o1, ho1, ?_⟩
    have ha : EvalListTo (machine P) o1.store o1.vars [0, N] [((0 : ℕ) : ℤ), (n : ℤ)]
        {Loc.word 0} :=
      evalListTo_cons (evalTo_natConst 0 (Nat.zero_le _))
        (evalListTo_cons (evalTo_N hr1.1 (by simp) hW) evalListTo_nil)
    exact spec_call_halts ha ⟨o2, ho2, rfl⟩ (fun o ho r _ => by subst ho; exact ⟨rfl, rfl, rfl⟩)
  obtain ⟨o, ho, hst, hwk, hdp⟩ := hbody
  refine ⟨o, (halts_iff_runs (body := mainBody) rfl).2 ho, ?_, ?_⟩
  · intro u v huv
    have hu : u ∈ blockSet n 0 n := by
      simp only [blockSet, List.mem_toFinset, mem_blockList]; omega
    have hv : v ∈ blockSet n 0 n := by
      simp only [blockSet, List.mem_toFinset, mem_blockList]; omega
    obtain ⟨p, hp, -, -, hm, hl⟩ := (hgood u hu v hv huv).entryOK
    rw [hst]
    exact ⟨p, hp, hm, hl⟩
  · intro hn
    have hk : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    simp only [Nat.sub_zero] at hw2 hd2
    set k := Nat.clog 2 n
    constructor
    · rw [hdp]
      have h1 : 1 ≤ k * DP + k ^ 2 := by nlinarith
      nlinarith
    · rw [hwk, hw1]
      have h1 : 1 ≤ n ^ 2 := by nlinarith
      have h2 : n + 2 ≤ 2 * n ^ 2 := by nlinarith
      set X := n * k * WP
      have h3 : cW0 * (X + n ^ 2 + 1) ≤ cW0 * (2 * (X + n ^ 2)) :=
        Nat.mul_le_mul_left _ (by omega)
      calc n + 1 + (o2.work + 1) ≤ (n + 2) + cW0 * (X + n ^ 2 + 1) := by omega
        _ ≤ 2 * (X + n ^ 2) + cW0 * (2 * (X + n ^ 2)) := by omega
        _ = (2 * cW0 + 2) * (X + n ^ 2) := by ring
