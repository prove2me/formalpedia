-- Prove2me | solution 1 for AbelianRamsey.u0u_u1u_not_oneBalanced
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:23:45.28348+00:00
-- url     : https://prove2.me/submissions/b4f1d0e1-379c-41ef-9640-de4a8724c3db

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_68.hex_cd.Thm_AbelianRamsey_listWt_append
import Theorems.hex_e3.hex_4d.Thm_AbelianRamsey_listWt_replicate_false
import Theorems.hex_fa.hex_b1.Thm_AbelianRamsey_listWt_replicate_true
import Theorems.hex_a9.hex_72.Thm_AbelianRamsey_replicate_add_list
import Theorems.hex_82.hex_01.Thm_AbelianRamsey_split_leading_false
import Theorems.hex_56.hex_b7.Thm_AbelianRamsey_split_leading_true
import Theorems.hex_1b.hex_67.Thm_AbelianRamsey_split_trailing_false
import Theorems.hex_c5.hex_97.Thm_AbelianRamsey_split_trailing_true

open AbelianRamsey

theorem solution (u : List Bool) (h0 : false ∈ u) (h1 : true ∈ u) :
    ∃ x y, IsFactor x (u ++ [false] ++ u) ∧ IsFactor y (u ++ [true] ++ u) ∧
      x.length = y.length ∧ (listWt y ≥ listWt x + 2 ∨ listWt x ≥ listWt y + 2) := by
  rcases split_leading_false u h1 with ⟨t, restL, hL⟩
  rcases split_trailing_false u h1 with ⟨preR, s, hR⟩
  by_cases hts : t ≥ 1 ∧ s ≥ 1
  · rcases hts with ⟨ht1, hs1⟩
    let x := List.replicate (s + 2) false
    let y := [true] ++ List.replicate s false ++ [true]
    refine ⟨x, y, ?_, ?_, ?_, Or.inl ?_⟩
    · refine ⟨preR ++ [true], List.replicate (t - 1) false ++ [true] ++ restL, ?_⟩
      have hjoin : List.replicate s false ++ [false] ++ List.replicate t false =
          List.replicate (s + 2) false ++ List.replicate (t - 1) false := by
        have h1a : List.replicate s false ++ [false] = List.replicate (s + 1) false := by
          rw [← List.replicate_succ']
        have h1b : List.replicate (s + 1) false ++ List.replicate t false =
            List.replicate ((s + 1) + t) false := (replicate_add_list (s + 1) t false).symm
        have h2a : List.replicate (s + 2) false ++ List.replicate (t - 1) false =
            List.replicate ((s + 2) + (t - 1)) false := (replicate_add_list (s + 2) (t - 1) false).symm
        rw [h1a, h1b, h2a]
        congr 1; omega
      have hlhs : u ++ [false] ++ u =
          (preR ++ [true] ++ List.replicate s false) ++ [false] ++ (List.replicate t false ++ [true] ++ restL) := by
        have h1' : u ++ [false] ++ u = (preR ++ [true] ++ List.replicate s false) ++ [false] ++ u :=
          congrArg (fun z => z ++ [false] ++ u) hR
        have h2' : (preR ++ [true] ++ List.replicate s false) ++ [false] ++ u =
            (preR ++ [true] ++ List.replicate s false) ++ [false] ++ (List.replicate t false ++ [true] ++ restL) :=
          congrArg (fun z => (preR ++ [true] ++ List.replicate s false) ++ [false] ++ z) hL
        exact h1'.trans h2'
      rw [hlhs]
      simp only [List.append_assoc]
      have hmid : List.replicate s false ++ ([false] ++ (List.replicate t false ++ ([true] ++ restL))) =
          (List.replicate s false ++ [false] ++ List.replicate t false) ++ ([true] ++ restL) := by
        simp [List.append_assoc]
      rw [hmid, hjoin]
      simp [x]
      rw [replicate_add_list, List.append_assoc]
    · refine ⟨preR, u, ?_⟩
      have hlhs : u ++ [true] ++ u = (preR ++ [true] ++ List.replicate s false) ++ [true] ++ u :=
        congrArg (fun z => z ++ [true] ++ u) hR
      rw [hlhs]
      simp [y, List.append_assoc]
    · simp [x, y]
    · have hwx : listWt x = 0 := listWt_replicate_false (s + 2)
      have hwy : listWt y = 2 := by
        change listWt ([true] ++ List.replicate s false ++ [true]) = 2
        rw [listWt_append, listWt_append, listWt_replicate_false]
        rfl
      omega
  · rcases split_leading_true u h0 with ⟨t', restL', hL'⟩
    rcases split_trailing_true u h0 with ⟨preR', s', hR'⟩
    by_cases hts' : t' ≥ 1 ∧ s' ≥ 1
    · rcases hts' with ⟨ht1', hs1'⟩
      let x := [false] ++ List.replicate s' true ++ [false]
      let y := List.replicate (s' + 2) true
      refine ⟨x, y, ?_, ?_, ?_, Or.inl ?_⟩
      · refine ⟨preR', u, ?_⟩
        have hlhs : u ++ [false] ++ u = (preR' ++ [false] ++ List.replicate s' true) ++ [false] ++ u :=
          congrArg (fun z => z ++ [false] ++ u) hR'
        rw [hlhs]
        simp [x, List.append_assoc]
      · refine ⟨preR' ++ [false], List.replicate (t' - 1) true ++ [false] ++ restL', ?_⟩
        have hjoin : List.replicate s' true ++ [true] ++ List.replicate t' true =
            List.replicate (s' + 2) true ++ List.replicate (t' - 1) true := by
          have h1a : List.replicate s' true ++ [true] = List.replicate (s' + 1) true := by
            rw [← List.replicate_succ']
          have h1b : List.replicate (s' + 1) true ++ List.replicate t' true =
              List.replicate ((s' + 1) + t') true := (replicate_add_list (s' + 1) t' true).symm
          have h2a : List.replicate (s' + 2) true ++ List.replicate (t' - 1) true =
              List.replicate ((s' + 2) + (t' - 1)) true := (replicate_add_list (s' + 2) (t' - 1) true).symm
          rw [h1a, h1b, h2a]
          congr 1; omega
        have hlhs : u ++ [true] ++ u =
            (preR' ++ [false] ++ List.replicate s' true) ++ [true] ++ (List.replicate t' true ++ [false] ++ restL') := by
          have h1' : u ++ [true] ++ u = (preR' ++ [false] ++ List.replicate s' true) ++ [true] ++ u :=
            congrArg (fun z => z ++ [true] ++ u) hR'
          have h2' : (preR' ++ [false] ++ List.replicate s' true) ++ [true] ++ u =
              (preR' ++ [false] ++ List.replicate s' true) ++ [true] ++ (List.replicate t' true ++ [false] ++ restL') :=
            congrArg (fun z => (preR' ++ [false] ++ List.replicate s' true) ++ [true] ++ z) hL'
          exact h1'.trans h2'
        rw [hlhs]
        simp only [List.append_assoc]
        have hmid : List.replicate s' true ++ ([true] ++ (List.replicate t' true ++ ([false] ++ restL'))) =
            (List.replicate s' true ++ [true] ++ List.replicate t' true) ++ ([false] ++ restL') := by
          simp [List.append_assoc]
        rw [hmid, hjoin]
        simp [y]
        rw [replicate_add_list, List.append_assoc]
      · simp [x, y]
      · have hwx : listWt x = s' := by
          change listWt ([false] ++ List.replicate s' true ++ [false]) = s'
          rw [listWt_append, listWt_append, listWt_replicate_true]
          change 0 + s' + 0 = s'; omega
        have hwy : listWt y = s' + 2 := listWt_replicate_true (s' + 2)
        omega
    · by_cases ht0 : t = 0
      · have hs'0 : s' = 0 := by
          have ht'1 : t' ≥ 1 := by
            subst ht0
            cases t' with
            | zero =>
              rw [hL] at hL'
              simp at hL'
            | succ k => omega
          omega
        have hs1 : s ≥ 1 := by
          subst hs'0
          cases s with
          | zero =>
            rw [hR] at hR'
            have hlast1 : (preR ++ [true]).getLast? = some true := by simp
            have hlast2 : (preR' ++ [false]).getLast? = some false := by simp
            simp only [List.replicate_zero, List.append_nil] at hR'
            rw [hR'] at hlast1
            rw [hlast1] at hlast2
            cases hlast2
          | succ k => omega
        refine ⟨[false, false], [true, true], ?_, ?_, rfl, Or.inl (by decide)⟩
        · refine ⟨preR ++ [true] ++ List.replicate (s - 1) false, u, ?_⟩
          have hrep : List.replicate s false = List.replicate (s - 1) false ++ [false] := by
            calc List.replicate s false
                = List.replicate ((s - 1) + 1) false := congrArg (List.replicate · false) (by omega)
              _ = List.replicate (s - 1) false ++ [false] := List.replicate_succ'
          have hlhs : u ++ [false] ++ u = (preR ++ [true] ++ List.replicate s false) ++ [false] ++ u :=
            congrArg (fun z => z ++ [false] ++ u) hR
          rw [hlhs, hrep]
          simp [List.append_assoc]
        · refine ⟨u, restL, ?_⟩
          subst ht0
          have hlhs : u ++ [true] ++ u = u ++ [true] ++ (List.replicate 0 false ++ [true] ++ restL) :=
            congrArg (fun z => u ++ [true] ++ z) hL
          rw [hlhs]
          simp [List.append_assoc]
      · have hs0 : s = 0 := by omega
        refine ⟨[false, false], [true, true], ?_, ?_, rfl, Or.inl (by decide)⟩
        · refine ⟨u, List.replicate (t - 1) false ++ [true] ++ restL, ?_⟩
          have hrep : List.replicate t false = [false] ++ List.replicate (t - 1) false := by
            calc List.replicate t false
                = List.replicate ((t - 1) + 1) false := congrArg (List.replicate · false) (by omega)
              _ = [false] ++ List.replicate (t - 1) false := List.replicate_succ
          have hlhs : u ++ [false] ++ u = u ++ [false] ++ (List.replicate t false ++ [true] ++ restL) :=
            congrArg (fun z => u ++ [false] ++ z) hL
          rw [hlhs, hrep]
          simp [List.append_assoc]
        · refine ⟨preR, u, ?_⟩
          subst hs0
          have hlhs : u ++ [true] ++ u = (preR ++ [true] ++ List.replicate 0 false) ++ [true] ++ u :=
            congrArg (fun z => z ++ [true] ++ u) hR
          rw [hlhs]
          simp [List.append_assoc]
