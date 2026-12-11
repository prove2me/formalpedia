-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_max_degree_scan
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:00:28.4176+00:00
-- url     : https://prove2.me/submissions/f725a19c-9f01-4e4f-a9b0-35d0e2c1133a

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation.DegreeScan
private lemma list_range_cons_succ (k : ℕ) :
    List.range (k + 1) = 0 :: (List.range k).map Nat.succ := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  cases i <;> simp

private theorem foldl_max_range_step (n u acc : ℕ) (f : ℕ → ℕ) (hu : u < n) :
    ((List.range (n - u)).map (fun j => f (u + j))).foldl max acc =
      ((List.range (n - (u + 1))).map (fun j => f (u + 1 + j))).foldl max (max acc (f u)) := by
  rw [show n - u = (n - (u + 1)) + 1 by omega, list_range_cons_succ, List.map_cons,
    List.foldl_cons, Nat.add_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Function.comp_apply, show u + Nat.succ j = u + 1 + j by omega]

private theorem maxDeg_loop3 (n scratchBase : ℕ) (G : Graph) :
    ∀ rem u (s : ArithmeticState),
      u + rem = n → s.pc = 25 → s.halted = false →
      s.nr 0 = 0 → s.nr 13 = u → s.nr 14 = 1 → s.nr 18 = scratchBase → s.nr 100 = n →
      (∀ v < n, s.nm (scratchBase + v) = (incident G v).length) →
      ∃ steps ≤ 7 * rem + 1,
        let a := (arithmeticStep maxDegKernel)^[steps] s
        a.pc = 32 ∧ a.halted = false ∧
        (∀ r, r < 13 ∨ 18 ≤ r → a.nr r = s.nr r) ∧
        a.nr 15 = ((List.range (n - u)).map (fun j => (incident G (u + j)).length)).foldl max (s.nr 15) ∧
        a.nm = s.nm ∧ a.rr = s.rr ∧ a.rm = s.rm := by
  intro rem
  induction rem with
  | zero =>
    intro u s hsum hpc hh h0 h13 h14 h18 h100 hdeg
    have hle : n ≤ u := by omega
    refine ⟨1, by omega, ?_⟩
    simp only [Function.iterate_one]
    have hrun : arithmeticStep maxDegKernel s = {s with pc := 32} := by
      simp [arithmeticStep, maxDegKernel, hpc, hh, h100, h13, hle]
    rw [hrun]
    refine ⟨rfl, hh, fun _ _ => rfl, ?_, rfl, rfl, rfl⟩
    simp [show n - u = 0 by omega]
  | succ rem ih =>
    intro u s hsum hpc hh h0 h13 h14 h18 h100 hdeg
    have hu : u < n := by omega
    have hgt : ¬ s.nr 100 ≤ u := by rw [h100]; omega
    have hdu : s.nm (scratchBase + u) = (incident G u).length := hdeg u hu
    by_cases hle : (incident G u).length ≤ s.nr 15
    · let nr1 := Function.update (Function.update s.nr 16 (incident G u).length) 13 (u + 1)
      have hrun : (arithmeticStep maxDegKernel)^[6] s =
          {s with pc := 25, nr := nr1} := by
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
        simp [arithmeticStep, maxDegKernel, hpc, hh, hgt, h18, h13, hdu, hle, h14]
        rfl
      set s1 := (arithmeticStep maxDegKernel)^[6] s
      have hs1_pc : s1.pc = 25 := by rw [hrun]
      have hs1_hh : s1.halted = false := by rw [hrun]; exact hh
      have hs1_nr : ∀ r, r < 13 ∨ 18 ≤ r → s1.nr r = s.nr r := by
        intro r hr; rw [hrun]; dsimp only; simp [nr1, Function.update_apply]; split_ifs <;> omega
      have hs1_0 : s1.nr 0 = 0 := (hs1_nr 0 (by omega)).trans h0
      have hs1_13 : s1.nr 13 = u + 1 := by rw [hrun]; simp [nr1]
      have hs1_14 : s1.nr 14 = 1 := by
        rw [hrun]; dsimp only; simp [nr1, Function.update_apply, h14]
      have hs1_15 : s1.nr 15 = s.nr 15 := by
        rw [hrun]; dsimp only; simp [nr1, Function.update_apply]
      have hs1_18 : s1.nr 18 = scratchBase := (hs1_nr 18 (by omega)).trans h18
      have hs1_100 : s1.nr 100 = n := (hs1_nr 100 (by omega)).trans h100
      have hs1_deg : ∀ v < n, s1.nm (scratchBase + v) = (incident G v).length := by
        intro v hv; rw [hrun]; exact hdeg v hv
      obtain ⟨k, hk, hpcR, hhR, hnrR, h15R, hnmR, hrrR, hrmR⟩ :=
        ih (u + 1) s1 (by omega) hs1_pc hs1_hh hs1_0 hs1_13 hs1_14 hs1_18 hs1_100 hs1_deg
      refine ⟨k + 6, by omega, ?_⟩
      rw [Function.iterate_add_apply]
      refine ⟨hpcR, hhR, fun r hr => (hnrR r hr).trans (hs1_nr r hr), ?_,
        hnmR.trans (by rw [hrun]), hrrR.trans (by rw [hrun]), hrmR.trans (by rw [hrun])⟩
      rw [h15R, hs1_15, foldl_max_range_step n u (s.nr 15) (fun v => (incident G v).length) hu,
        max_eq_left hle]
    · let nr1 := Function.update (Function.update (Function.update s.nr
        16 (incident G u).length) 15 (incident G u).length) 13 (u + 1)
      have hrun : (arithmeticStep maxDegKernel)^[7] s =
          {s with pc := 25, nr := nr1} := by
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
        simp [arithmeticStep, maxDegKernel, hpc, hh, hgt, h18, h13, hdu, hle, h0, h14]
        rfl
      set s1 := (arithmeticStep maxDegKernel)^[7] s
      have hs1_pc : s1.pc = 25 := by rw [hrun]
      have hs1_hh : s1.halted = false := by rw [hrun]; exact hh
      have hs1_nr : ∀ r, r < 13 ∨ 18 ≤ r → s1.nr r = s.nr r := by
        intro r hr; rw [hrun]; dsimp only; simp [nr1, Function.update_apply]; split_ifs <;> omega
      have hs1_0 : s1.nr 0 = 0 := (hs1_nr 0 (by omega)).trans h0
      have hs1_13 : s1.nr 13 = u + 1 := by rw [hrun]; simp [nr1]
      have hs1_14 : s1.nr 14 = 1 := by
        rw [hrun]; dsimp only; simp [nr1, Function.update_apply, h14]
      have hs1_15 : s1.nr 15 = (incident G u).length := by
        rw [hrun]; dsimp only; simp [nr1, Function.update_apply]
      have hs1_18 : s1.nr 18 = scratchBase := (hs1_nr 18 (by omega)).trans h18
      have hs1_100 : s1.nr 100 = n := (hs1_nr 100 (by omega)).trans h100
      have hs1_deg : ∀ v < n, s1.nm (scratchBase + v) = (incident G v).length := by
        intro v hv; rw [hrun]; exact hdeg v hv
      obtain ⟨k, hk, hpcR, hhR, hnrR, h15R, hnmR, hrrR, hrmR⟩ :=
        ih (u + 1) s1 (by omega) hs1_pc hs1_hh hs1_0 hs1_13 hs1_14 hs1_18 hs1_100 hs1_deg
      refine ⟨k + 7, by omega, ?_⟩
      rw [Function.iterate_add_apply]
      refine ⟨hpcR, hhR, fun r hr => (hnrR r hr).trans (hs1_nr r hr), ?_,
        hnmR.trans (by rw [hrun]), hrrR.trans (by rw [hrun]), hrmR.trans (by rw [hrun])⟩
      rw [h15R, hs1_15, foldl_max_range_step n u (s.nr 15) (fun v => (incident G v).length) hu,
        max_eq_right (by omega)]

private theorem maxDeg_loop1 (n scratchBase : ℕ) :
    ∀ rem u (s : ArithmeticState),
      u + rem = n → s.pc = 2 → s.halted = false →
      s.nr 0 = 0 → s.nr 13 = u → s.nr 14 = 1 → s.nr 18 = scratchBase → s.nr 100 = n →
      ∃ steps ≤ 5 * rem + 1,
        let a := (arithmeticStep maxDegKernel)^[steps] s
        a.pc = 7 ∧ a.halted = false ∧
        (∀ r, r < 13 ∨ 18 ≤ r → a.nr r = s.nr r) ∧
        a.nr 14 = 1 ∧
        (∀ v, u ≤ v → v < n → a.nm (scratchBase + v) = 0) ∧
        (∀ addr, addr < scratchBase + u → a.nm addr = s.nm addr) ∧
        a.rr = s.rr ∧ a.rm = s.rm := by
  intro rem
  induction rem with
  | zero =>
    intro u s hsum hpc hh h0 h13 h14 h18 h100
    have hle : n ≤ u := by omega
    refine ⟨1, by omega, ?_⟩
    simp only [Function.iterate_one]
    have hrun : arithmeticStep maxDegKernel s = {s with pc := 7} := by
      simp [arithmeticStep, maxDegKernel, hpc, hh, h100, h13, hle]
    rw [hrun]
    exact ⟨rfl, hh, fun _ _ => rfl, h14, fun v huv hvn => by omega, fun _ _ => rfl, rfl, rfl⟩
  | succ rem ih =>
    intro u s hsum hpc hh h0 h13 h14 h18 h100
    have hgt : ¬ s.nr 100 ≤ u := by rw [h100]; omega
    let nr1 := Function.update (Function.update s.nr 16 (scratchBase + u)) 13 (u + 1)
    let nm1 := Function.update s.nm (scratchBase + u) 0
    have hrun : (arithmeticStep maxDegKernel)^[5] s =
        {s with pc := 2, nr := nr1, nm := nm1} := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      simp [arithmeticStep, maxDegKernel, hpc, hh, hgt, h18, h13, h0, h14]
      exact ⟨rfl, rfl⟩
    set s1 := (arithmeticStep maxDegKernel)^[5] s
    have hs1_pc : s1.pc = 2 := by rw [hrun]
    have hs1_hh : s1.halted = false := by rw [hrun]; exact hh
    have hs1_nr : ∀ r, r < 13 ∨ 18 ≤ r → s1.nr r = s.nr r := by
      intro r hr; rw [hrun]; dsimp only; simp [nr1, Function.update_apply]; split_ifs <;> omega
    have hs1_0 : s1.nr 0 = 0 := (hs1_nr 0 (by omega)).trans h0
    have hs1_13 : s1.nr 13 = u + 1 := by rw [hrun]; simp [nr1]
    have hs1_14 : s1.nr 14 = 1 := by rw [hrun]; simp [nr1, Function.update_apply, h14]
    have hs1_18 : s1.nr 18 = scratchBase := (hs1_nr 18 (by omega)).trans h18
    have hs1_100 : s1.nr 100 = n := (hs1_nr 100 (by omega)).trans h100
    obtain ⟨k, hk, hpcR, hhR, hnrR, h14R, hzeroR, hbelowR, hrrR, hrmR⟩ :=
      ih (u + 1) s1 (by omega) hs1_pc hs1_hh hs1_0 hs1_13 hs1_14 hs1_18 hs1_100
    refine ⟨k + 5, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    refine ⟨hpcR, hhR, fun r hr => (hnrR r hr).trans (hs1_nr r hr), h14R, ?_, ?_,
      hrrR.trans (by rw [hrun]), hrmR.trans (by rw [hrun])⟩
    · intro v huv hvn
      rcases eq_or_lt_of_le huv with rfl | huv'
      · rw [hbelowR (scratchBase + u) (by omega), hrun]; simp [nm1]
      · exact hzeroR v huv' hvn
    · intro addr ha
      rw [hbelowR addr (by omega), hrun]
      simp [nm1, Function.update_of_ne (by omega : addr ≠ scratchBase + u)]

private lemma list_take_succ_append {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l[j]] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ k => rw [List.take_succ_cons, ih k (by simpa using hj)]; rfl

private lemma incident_take_succ (G : Graph) (j u : ℕ) (hj : j < G.length) :
    (incident (G.take (j + 1)) u).length =
      (incident (G.take j) u).length +
        if (G[j].u = u ∨ G[j].v = u) then 1 else 0 := by
  rw [list_take_succ_append G j hj]
  unfold incident
  rw [List.filter_append, List.length_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, Bool.or_eq_true, decide_eq_true_eq]
  split_ifs <;> simp

private theorem maxDeg_loop2 (n scratchBase edgeUBase edgeVBase : ℕ) (G : Graph)
    (hG : ValidGraph n G)
    (hU_lt : ∀ j < G.length, edgeUBase + j < scratchBase)
    (hV_lt : ∀ j < G.length, edgeVBase + j < scratchBase) :
    ∀ rem j (s : ArithmeticState),
      j + rem = G.length → s.pc = 8 → s.halted = false →
      s.nr 0 = 0 → s.nr 13 = j → s.nr 14 = 1 → s.nr 18 = scratchBase →
      s.nr 108 = edgeUBase → s.nr 109 = edgeVBase → s.nr 112 = G.length →
      (∀ i (hi : i < G.length), s.nm (edgeUBase + i) = G[i].u ∧ s.nm (edgeVBase + i) = G[i].v) →
      (∀ u < n, s.nm (scratchBase + u) = (incident (G.take j) u).length) →
      ∃ steps ≤ 15 * rem + 1,
        let a := (arithmeticStep maxDegKernel)^[steps] s
        a.pc = 23 ∧ a.halted = false ∧
        (∀ r, r < 13 ∨ 18 ≤ r → a.nr r = s.nr r) ∧
        a.nr 14 = 1 ∧
        (∀ u < n, a.nm (scratchBase + u) = (incident G u).length) ∧
        (∀ addr, addr < scratchBase → a.nm addr = s.nm addr) ∧
        a.rr = s.rr ∧ a.rm = s.rm := by
  intro rem
  induction rem with
  | zero =>
    intro j s hsum hpc hh h0 h13 h14 h18 h108 h109 h112 htab hdeg
    have hle : G.length ≤ j := by omega
    have hj_eq : j = G.length := by omega
    refine ⟨1, by omega, ?_⟩
    simp only [Function.iterate_one]
    have hrun : arithmeticStep maxDegKernel s = {s with pc := 23} := by
      simp [arithmeticStep, maxDegKernel, hpc, hh, h112, h13, hle]
    rw [hrun]
    refine ⟨rfl, hh, fun _ _ => rfl, h14, ?_, fun _ _ => rfl, rfl, rfl⟩
    intro u hu
    simpa [hj_eq, List.take_length] using hdeg u hu
  | succ rem ih =>
    intro j s hsum hpc hh h0 h13 h14 h18 h108 h109 h112 htab hdeg
    have hj : j < G.length := by omega
    have hgt : ¬ s.nr 112 ≤ j := by rw [h112]; omega
    obtain ⟨heu, hev, heuv, _⟩ := hG.2 G[j] (List.getElem_mem hj)
    obtain ⟨hnmU, hnmV⟩ := htab j hj
    let du := s.nm (scratchBase + G[j].u)
    let dv := s.nm (scratchBase + G[j].v)
    let nm1 := Function.update s.nm (scratchBase + G[j].u) (du + 1)
    let nm2 := Function.update nm1 (scratchBase + G[j].v) (dv + 1)
    let nrA := Function.update (Function.update s.nr 16 (scratchBase + G[j].u)) 17 (du + 1)
    have hrunA : (arithmeticStep maxDegKernel)^[7] s =
        {s with pc := 15, nr := nrA, nm := nm1} := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      simp [arithmeticStep, maxDegKernel, hpc, hh, hgt, h108, h13, hnmU, h18, du, h14]
      exact ⟨rfl, rfl⟩
    set sA := (arithmeticStep maxDegKernel)^[7] s
    have hnrA_eq : ∀ r, r < 16 ∨ 18 ≤ r → nrA r = s.nr r := by
      intro r hr; simp [nrA, Function.update_apply]; split_ifs <;> omega
    have hnm1V : nm1 (edgeVBase + j) = G[j].v := by
      simp [nm1, Function.update_of_ne (by have := hV_lt j hj; omega :
        edgeVBase + j ≠ scratchBase + G[j].u), hnmV]
    have hnm1_dv : nm1 (scratchBase + G[j].v) = dv := by
      simp [nm1, Function.update_of_ne (by omega :
        scratchBase + G[j].v ≠ scratchBase + G[j].u), dv]
    let nrB := Function.update (Function.update (Function.update nrA
      16 (scratchBase + G[j].v)) 17 (dv + 1)) 13 (j + 1)
    have hrunB : (arithmeticStep maxDegKernel)^[8] sA =
        {s with pc := 8, nr := nrB, nm := nm2} := by
      rw [hrunA]
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      simp [arithmeticStep, maxDegKernel, hh, hnrA_eq 109 (by omega), h109,
        hnrA_eq 13 (by omega), h13, hnrA_eq 18 (by omega), h18, hnrA_eq 14 (by omega), h14,
        hnm1V, hnm1_dv]
      exact ⟨rfl, rfl⟩
    set s1 := (arithmeticStep maxDegKernel)^[8] sA
    have hs1_pc : s1.pc = 8 := by rw [hrunB]
    have hs1_hh : s1.halted = false := by rw [hrunB]; exact hh
    have hs1_nr : ∀ r, r < 13 ∨ 18 ≤ r → s1.nr r = s.nr r := by
      intro r hr
      rw [hrunB]; dsimp only
      have hnrB : nrB r = nrA r := by
        simp [nrB, Function.update_apply]; split_ifs <;> omega
      exact hnrB.trans (hnrA_eq r (by omega))
    have hs1_0 : s1.nr 0 = 0 := (hs1_nr 0 (by omega)).trans h0
    have hs1_13 : s1.nr 13 = j + 1 := by rw [hrunB]; simp [nrB]
    have hs1_14 : s1.nr 14 = 1 := by
      rw [hrunB]; dsimp only
      have hnrB : nrB 14 = nrA 14 := by simp [nrB, Function.update_apply]
      exact hnrB.trans ((hnrA_eq 14 (by omega)).trans h14)
    have hs1_18 : s1.nr 18 = scratchBase := (hs1_nr 18 (by omega)).trans h18
    have hs1_108 : s1.nr 108 = edgeUBase := (hs1_nr 108 (by omega)).trans h108
    have hs1_109 : s1.nr 109 = edgeVBase := (hs1_nr 109 (by omega)).trans h109
    have hs1_112 : s1.nr 112 = G.length := (hs1_nr 112 (by omega)).trans h112
    have hnm2_below : ∀ addr, addr < scratchBase → nm2 addr = s.nm addr := by
      intro addr ha
      simp [nm2, nm1, Function.update_of_ne (by omega : addr ≠ scratchBase + G[j].v),
        Function.update_of_ne (by omega : addr ≠ scratchBase + G[j].u)]
    have htab1 : ∀ i (hi : i < G.length), s1.nm (edgeUBase + i) = G[i].u ∧
        s1.nm (edgeVBase + i) = G[i].v := by
      intro i hi
      rw [hrunB]; dsimp only
      rw [hnm2_below _ (hU_lt i hi), hnm2_below _ (hV_lt i hi)]
      exact htab i hi
    have hdeg1 : ∀ u < n, s1.nm (scratchBase + u) = (incident (G.take (j + 1)) u).length := by
      intro u hu
      rw [hrunB, incident_take_succ G j u hj]
      dsimp only
      by_cases h1 : G[j].u = u
      · have h2 : G[j].v ≠ u := by omega
        simp [nm2, nm1, h1, h2,
          Function.update_of_ne (by omega : scratchBase + u ≠ scratchBase + G[j].v), du]
        rw [← h1, hdeg G[j].u heu]
      · by_cases h2 : G[j].v = u
        · simp [nm2, nm1, h1, h2, dv]
          rw [← h2, hdeg G[j].v hev]
        · simp [nm2, nm1, h1, h2,
            Function.update_of_ne (by omega : scratchBase + u ≠ scratchBase + G[j].v),
            Function.update_of_ne (by omega : scratchBase + u ≠ scratchBase + G[j].u),
            hdeg u hu]
    obtain ⟨k, hk, hpcR, hhR, hnrR, h14R, hdegR, hbelowR, hrrR, hrmR⟩ :=
      ih (j + 1) s1 (by omega) hs1_pc hs1_hh hs1_0 hs1_13 hs1_14 hs1_18 hs1_108 hs1_109 hs1_112
        htab1 hdeg1
    refine ⟨k + 15, by omega, ?_⟩
    rw [show k + 15 = k + (8 + 7) by omega, Function.iterate_add_apply, Function.iterate_add_apply]
    refine ⟨hpcR, hhR, fun r hr => (hnrR r hr).trans (hs1_nr r hr), h14R, hdegR, ?_,
      hrrR.trans (by rw [hrunB]), hrmR.trans (by rw [hrunB])⟩
    intro addr ha
    rw [hbelowR addr ha, hrunB]; exact hnm2_below addr ha

theorem maxDegKernel_correct (n scratchBase edgeUBase edgeVBase : ℕ) (G : Graph)
    (hG : ValidGraph n G)
    (hU_lt : ∀ j < G.length, edgeUBase + j < scratchBase)
    (hV_lt : ∀ j < G.length, edgeVBase + j < scratchBase)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h18 : s.nr 18 = scratchBase) (h100 : s.nr 100 = n)
    (h108 : s.nr 108 = edgeUBase) (h109 : s.nr 109 = edgeVBase) (h112 : s.nr 112 = G.length)
    (htab : ∀ i (hi : i < G.length), s.nm (edgeUBase + i) = G[i].u ∧ s.nm (edgeVBase + i) = G[i].v) :
    ∃ steps ≤ 12 * n + 15 * G.length + 8,
      let a := (arithmeticStep maxDegKernel)^[steps] s
      a.pc = 32 ∧ a.halted = false ∧
      a.nr 15 = ((List.range n).map (fun u => (incident G u).length)).foldl max 0 ∧
      (∀ r, r < 13 ∨ 18 ≤ r → a.nr r = s.nr r) ∧
      (∀ addr, addr < scratchBase → a.nm addr = s.nm addr) ∧
      a.rr = s.rr ∧ a.rm = s.rm := by
  -- Pre-loop1: 2 steps (PC 0 -> 2)
  have hpre1 : (arithmeticStep maxDegKernel)^[2] s =
      {s with pc := 2, nr := Function.update (Function.update s.nr 13 0) 14 1} := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    simp [arithmeticStep, maxDegKernel, hpc, hh]
  set s1 := (arithmeticStep maxDegKernel)^[2] s
  have hs1_nr : ∀ r, r < 13 ∨ 18 ≤ r → s1.nr r = s.nr r := by
    intro r hr; rw [hpre1]; dsimp only; simp [Function.update_apply]; split_ifs <;> omega
  -- Loop 1
  obtain ⟨k1, hk1, hpc1, hh1, hnr1, h14_1, hzero1, hbelow1, hrr1, hrm1⟩ :=
    maxDeg_loop1 n scratchBase n 0 s1 (by omega) (by rw [hpre1]) (by rw [hpre1]; exact hh)
      ((hs1_nr 0 (by omega)).trans h0) (by rw [hpre1]; simp)
      (by rw [hpre1]; simp [Function.update_apply])
      ((hs1_nr 18 (by omega)).trans h18) ((hs1_nr 100 (by omega)).trans h100)
  set s2 := (arithmeticStep maxDegKernel)^[k1] s1
  -- Pre-loop2: 1 step (PC 7 -> 8)
  have hpre2 : arithmeticStep maxDegKernel s2 =
      {s2 with pc := 8, nr := Function.update s2.nr 13 0} := by
    simp [arithmeticStep, maxDegKernel, hpc1, hh1]
  set s3 := arithmeticStep maxDegKernel s2
  have hs3_nr : ∀ r, r < 13 ∨ 18 ≤ r → s3.nr r = s.nr r := by
    intro r hr; rw [hpre2]; dsimp only; simp [Function.update_apply, show r ≠ 13 by omega]
    exact (hnr1 r hr).trans (hs1_nr r hr)
  have htab3 : ∀ i (hi : i < G.length), s3.nm (edgeUBase + i) = G[i].u ∧
      s3.nm (edgeVBase + i) = G[i].v := by
    intro i hi
    have hnm_eq : s3.nm = s2.nm := by rw [hpre2]
    rw [hnm_eq, hbelow1 _ (by have := hU_lt i hi; omega), hbelow1 _ (by have := hV_lt i hi; omega)]
    have hnm1_eq : s1.nm = s.nm := by rw [hpre1]
    rw [hnm1_eq]
    exact htab i hi
  have hdeg3 : ∀ u < n, s3.nm (scratchBase + u) = (incident (G.take 0) u).length := by
    intro u hu
    have hnm_eq : s3.nm = s2.nm := by rw [hpre2]
    rw [hnm_eq, hzero1 u (by omega) hu]; rfl
  -- Loop 2
  obtain ⟨k2, hk2, hpc2, hh2, hnr2, h14_2, hdeg2, hbelow2, hrr2, hrm2⟩ :=
    maxDeg_loop2 n scratchBase edgeUBase edgeVBase G hG hU_lt hV_lt G.length 0 s3 (by omega)
      (by rw [hpre2]) (by rw [hpre2]; exact hh1)
      ((hs3_nr 0 (by omega)).trans h0) (by rw [hpre2]; simp)
      (by rw [hpre2]; simp [Function.update_apply, h14_1])
      ((hs3_nr 18 (by omega)).trans h18) ((hs3_nr 108 (by omega)).trans h108)
      ((hs3_nr 109 (by omega)).trans h109) ((hs3_nr 112 (by omega)).trans h112) htab3 hdeg3
  set s4 := (arithmeticStep maxDegKernel)^[k2] s3
  -- Pre-loop3: 2 steps (PC 23 -> 25)
  have hpre3 : (arithmeticStep maxDegKernel)^[2] s4 =
      {s4 with pc := 25, nr := Function.update (Function.update s4.nr 13 0) 15 0} := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    simp [arithmeticStep, maxDegKernel, hpc2, hh2]
  set s5 := (arithmeticStep maxDegKernel)^[2] s4
  have hs5_nr : ∀ r, r < 13 ∨ 18 ≤ r → s5.nr r = s.nr r := by
    intro r hr; rw [hpre3]; dsimp only
    rw [Function.update_of_ne (by omega : r ≠ 15), Function.update_of_ne (by omega : r ≠ 13)]
    exact (hnr2 r hr).trans (hs3_nr r hr)
  -- Loop 3
  obtain ⟨k3, hk3, hpc3, hh3, hnr3, h15_3, hnm3, hrr3, hrm3⟩ :=
    maxDeg_loop3 n scratchBase G n 0 s5 (by omega) (by rw [hpre3]) (by rw [hpre3]; exact hh2)
      ((hs5_nr 0 (by omega)).trans h0) (by rw [hpre3]; simp [Function.update_apply])
      (by rw [hpre3]; simp [Function.update_apply, h14_2])
      ((hs5_nr 18 (by omega)).trans h18) ((hs5_nr 100 (by omega)).trans h100)
      (by intro v hv; rw [hpre3]; exact hdeg2 v hv)
  have hseq : (arithmeticStep maxDegKernel)^[k3 + 2 + k2 + 1 + k1 + 2] s =
      (arithmeticStep maxDegKernel)^[k3] s5 := by
    rw [show k3 + 2 + k2 + 1 + k1 + 2 = k3 + (2 + (k2 + (1 + (k1 + 2)))) by omega]
    simp only [Function.iterate_add_apply, Function.iterate_one, s5, s4, s3, s2, s1]
  refine ⟨k3 + 2 + k2 + 1 + k1 + 2, by omega, ?_⟩
  dsimp only; rw [hseq]
  have hs5_15 : s5.nr 15 = 0 := by rw [hpre3]; simp
  refine ⟨hpc3, hh3, ?_, fun r hr => (hnr3 r hr).trans (hs5_nr r hr), ?_, ?_, ?_⟩
  · simpa [hs5_15] using h15_3
  · intro addr ha
    rw [hnm3, show s5.nm addr = s4.nm addr by rw [hpre3], hbelow2 addr ha,
      show s3.nm addr = s2.nm addr by rw [hpre2], hbelow1 addr (by omega),
      show s1.nm addr = s.nm addr by rw [hpre1]]
  · exact hrr3.trans ((by rw [hpre3] : s5.rr = s4.rr).trans (hrr2.trans
      ((by rw [hpre2] : s3.rr = s2.rr).trans (hrr1.trans (by rw [hpre1])))))
  · exact hrm3.trans ((by rw [hpre3] : s5.rm = s4.rm).trans (hrm2.trans
      ((by rw [hpre2] : s3.rm = s2.rm).trans (hrm1.trans (by rw [hpre1])))))
end AdaptiveRefresh.Main.RAMImplementation.DegreeScan
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
theorem solution (n scratchBase edgeUBase edgeVBase : ℕ) (G : Graph)
    (hG : ValidGraph n G)
    (hU_lt : ∀ j < G.length, edgeUBase + j < scratchBase)
    (hV_lt : ∀ j < G.length, edgeVBase + j < scratchBase)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h18 : s.nr 18 = scratchBase) (h100 : s.nr 100 = n)
    (h108 : s.nr 108 = edgeUBase) (h109 : s.nr 109 = edgeVBase) (h112 : s.nr 112 = G.length)
    (htab : ∀ i (hi : i < G.length), s.nm (edgeUBase + i) = G[i].u ∧ s.nm (edgeVBase + i) = G[i].v) :
    ∃ steps ≤ 12 * n + 15 * G.length + 8,
      let a := (arithmeticStep maxDegKernel)^[steps] s
      a.pc = 32 ∧ a.halted = false ∧
      a.nr 15 = ((List.range n).map (fun u => (incident G u).length)).foldl max 0 ∧
      (∀ r, r < 13 ∨ 18 ≤ r → a.nr r = s.nr r) ∧
      (∀ addr, addr < scratchBase → a.nm addr = s.nm addr) ∧
      a.rr = s.rr ∧ a.rm = s.rm := DegreeScan.maxDegKernel_correct n scratchBase edgeUBase edgeVBase G hG hU_lt hV_lt s hpc hh h0 h18 h100 h108 h109 h112 htab
