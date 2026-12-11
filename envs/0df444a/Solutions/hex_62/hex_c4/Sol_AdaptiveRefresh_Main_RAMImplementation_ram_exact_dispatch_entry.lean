-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_exact_dispatch_entry
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:04:57.080457+00:00
-- url     : https://prove2.me/submissions/687493e5-3697-4ac7-b881-ffdf52eee20d

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram
import Theorems.hex_5b.hex_ac.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_init_header
import Theorems.hex_4b.hex_10.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_max_degree_scan
import Theorems.hex_c5.hex_a2.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_dispatch
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation.ExactDispatch
def budgetRAMFront (K : ℕ) (sampled : OnlineProgram) : OnlineProgram :=
  exactEntryPrefix K ++ exactStorageOnlineProgram.map (OnlinePlacement.relocateOnline 143) ++ sampled

private theorem frontLayout (K : ℕ) (sampled : OnlineProgram) :
    initDispatchProgram K (exactOrSampleSlots ++
      exactStorageOnlineProgram.map (OnlinePlacement.relocateOnline 143) ++ sampled) =
      budgetRAMFront K sampled := by
  simp [initDispatchProgram,placedOnlineBlock,budgetRAMFront,exactEntryPrefix,List.append_assoc]

private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (le_max_right a _).trans (le_foldl_max ys _)
    · exact ih hx

private theorem exactBranch_delta_pos (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (hne : G ≠ []) :
    0 < initialMaxDegree n G := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil G hne
  obtain ⟨hu, hv, huv, _⟩ := hG.2 e he
  let eu : Fin n := ⟨e.u, hu⟩
  let ev : Fin n := ⟨e.v, hv⟩
  have h1 : (0 : ℝ) < pairWeights n G eu ev := by
    have hgen : ∀ (L : Graph), (∀ f ∈ L, f.weight = 1) → e ∈ L → 0 < pairWeights n L eu ev := by
      intro L hLw heL
      induction L with
      | nil => cases heL
      | cons x xs ih =>
        unfold pairWeights at ih ⊢
        simp only [List.map_cons, List.sum_cons]
        have hx0 : 0 ≤ if (x.u = eu.val ∧ x.v = ev.val) ∨ (x.v = eu.val ∧ x.u = ev.val)
            then x.weight else 0 := by
          split
          · rw [hLw x List.mem_cons_self]; norm_num
          · exact le_rfl
        rcases List.mem_cons.mp heL with rfl | hxs
        · have hxnonneg : 0 ≤ (xs.map fun f =>
              if (f.u = eu.val ∧ f.v = ev.val) ∨ (f.v = eu.val ∧ f.u = ev.val)
              then f.weight else 0).sum := by
            apply List.sum_nonneg
            intro y hy
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
            split
            · rw [hLw f (List.mem_cons_of_mem e hf)]; norm_num
            · exact le_rfl
          have hc : (e.u = eu.val ∧ e.v = ev.val) ∨ (e.v = eu.val ∧ e.u = ev.val) :=
            Or.inl ⟨rfl, rfl⟩
          rw [if_pos hc, hLw e List.mem_cons_self]
          linarith
        · have hxs_pos := ih (fun f hf => hLw f (List.mem_cons_of_mem x hf)) hxs
          linarith
    exact hgen G hw he
  have hpw_nonneg : ∀ v : Fin n, 0 ≤ pairWeights n G eu v := by
    intro v
    apply List.sum_nonneg
    intro y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    split
    · rw [hw f hf]; norm_num
    · exact le_rfl
  have hdeg : 0 < degree n G eu := by
    change 0 < ∑ v : Fin n, pairWeights n G eu v
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun v _ => hpw_nonneg v) (Finset.mem_univ ev))
  exact lt_of_lt_of_le hdeg (mem_le_foldl_max (List.mem_ofFn.mpr ⟨eu, rfl⟩))

private lemma foldl_max_cast (l : List ℕ) (a : ℕ) :
    (l.map (Nat.cast : ℕ → ℝ)).foldl max (a : ℝ) = ((l.foldl max a : ℕ) : ℝ) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, ← Nat.cast_max]
    exact ih (max a x)

theorem degree_eq_incident_length (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (u : Fin n) :
    degree n G u = ((incident G u.val).length : ℝ) := by
  induction G with
  | nil => simp [degree, SpectralSparsify.Sampling.wDegree, pairWeights, incident]
  | cons e es ih =>
    have hG' : ValidGraph n es :=
      ⟨(List.nodup_cons.mp hG.1).2, fun f hf => hG.2 f (List.mem_cons_of_mem e hf)⟩
    have hw' : ∀ f ∈ es, f.weight = 1 := fun f hf => hw f (List.mem_cons_of_mem e hf)
    have ihe := ih hG' hw'
    obtain ⟨heu, hev, heuv, _⟩ := hG.2 e List.mem_cons_self
    have hew : e.weight = 1 := hw e List.mem_cons_self
    have hsplit : degree n (e :: es) u = degree n es u +
        ∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
          then e.weight else 0 := by
      change (∑ v : Fin n, pairWeights n (e :: es) u v) =
        (∑ v : Fin n, pairWeights n es u v) + _
      simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      ring
    have hterm : (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
          then e.weight else 0) = if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      by_cases h1 : e.u = u.val
      · rw [if_pos (Or.inl h1), Finset.sum_eq_single ⟨e.v, hev⟩]
        · simp [h1, hew]
        · intro v _ hvne
          have hvu : v.val ≠ e.v := fun h => hvne (Fin.ext h)
          have hu_ne : e.v ≠ u.val := by omega
          simp [hvu.symm, hu_ne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · by_cases h2 : e.v = u.val
        · rw [if_pos (Or.inr h2), Finset.sum_eq_single ⟨e.u, heu⟩]
          · simp [h2, hew]
          · intro v _ hvne
            have hvu : v.val ≠ e.u := fun h => hvne (Fin.ext h)
            simp [h1, hvu.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg (by tauto), Finset.sum_eq_zero]
          intro v _; simp [h1, h2]
    rw [hsplit, hterm, ihe]
    unfold incident
    by_cases hinc : e.u = u.val ∨ e.v = u.val
    · simp [hinc, add_comm]
    · simp [hinc]

theorem initialMaxDegree_eq_natMax (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) :
    initialMaxDegree n G =
      (((List.range n).map fun u => (incident G u).length).foldl max 0 : ℕ) := by
  unfold initialMaxDegree
  have hof : List.ofFn (degree n G) =
      (List.range n).map (fun u => ((incident G u).length : ℝ)) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact degree_eq_incident_length n G hG hw ⟨i, by simpa using hi1⟩
  rw [hof, show (fun u => ((incident G u).length : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ (fun u => (incident G u).length) from rfl,
    ← List.map_map, show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, foldl_max_cast]

def arithmeticAt (offset : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := offset + s.pc}

theorem foldl_max_range_le_length (G : Graph) (n acc : ℕ)
    (hacc : acc ≤ G.length) :
    ((List.range n).map (fun u => (incident G u).length)).foldl max acc ≤ G.length := by
  induction n generalizing acc with
  | zero => simp [hacc]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hle : ((List.range n).map (fun u => (incident G u).length)).foldl max acc ≤ G.length :=
      ih acc hacc
    have hinc : (incident G n).length ≤ G.length := List.length_filter_le _ _
    omega

private theorem placed_arith_get (beforeCode code suffix : List ArithmeticInstruction)
    (i : ℕ) (hi : i < code.length) :
    (placedArithBlock beforeCode code suffix)[beforeCode.length + i]? =
      some (relocateArithmetic beforeCode.length code[i]) := by
  unfold placedArithBlock
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    show beforeCode.length + i - beforeCode.length = i by omega]
  rw [List.getElem?_append_left (show i < (code.map _).length by simpa using hi),
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

private theorem placed_arith_step (beforeCode code suffix : List ArithmeticInstruction)
    (a : ArithmeticState) (hi : a.pc < code.length) (hh : a.halted = false) :
    arithmeticStep (placedArithBlock beforeCode code suffix) (arithmeticAt beforeCode.length a) =
      arithmeticAt beforeCode.length (arithmeticStep code a) := by
  have hcode := placed_arith_get beforeCode code suffix a.pc hi
  have hc := List.getElem?_eq_getElem (l := code) hi
  cases h : code[a.pc] <;>
    simp [arithmeticStep, arithmeticAt, relocateArithmetic, hh, hcode, hc, h, Nat.add_assoc]
  all_goals split <;> rfl

theorem placed_arith_iterate (beforeCode code suffix : List ArithmeticInstruction)
    (k : ℕ) (a : ArithmeticState)
    (hrunning : ((arithmeticStep code)^[k] a).halted = false) :
    (arithmeticStep (placedArithBlock beforeCode code suffix))^[k]
        (arithmeticAt beforeCode.length a) =
      arithmeticAt beforeCode.length ((arithmeticStep code)^[k] a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := (arithmeticStep code)^[k] a
    have ht : arithmeticStep code v = (arithmeticStep code)^[k + 1] a :=
      (Function.iterate_succ_apply' _ _ _).symm
    have hz : (arithmeticStep code v).halted = false := by rw [ht]; exact hrunning
    have hv : v.halted = false := by
      cases h : v.halted with
      | false => rfl
      | true => simp [arithmeticStep, h] at hz
    have hfit : v.pc < code.length := by
      by_contra h
      have hget : code[v.pc]? = none := List.getElem?_eq_none (by omega)
      simp [arithmeticStep, hv, hget] at hz
    rw [Function.iterate_succ_apply', ih hv,
      placed_arith_step beforeCode code suffix v hfit hv]
    simp [v, Function.iterate_succ_apply']

theorem degreeRateDispatch_correct (K n m scratch uBase vBase : ℕ) (G : Graph)
    (η : ℝ) (s : ArithmeticState) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hu : ∀ i < G.length, uBase+i < scratch) (hv : ∀ i < G.length, vBase+i < scratch)
    (htab : ∀ i (hi : i < G.length), s.nm (uBase+i) = G[i].u ∧ s.nm (vBase+i) = G[i].v)
    (hw : ∀ e ∈ G, e.weight = 1) (hpos : 0 < initialMaxDegree n G) (hη : 0 < η)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h18 : s.nr 18 = scratch) (h100 : s.nr 100 = n) (h108 : s.nr 108 = uBase)
    (h109 : s.nr 109 = vBase) (h111 : s.nr 111 = m) (h112 : s.nr 112 = G.length)
    (h45 : s.rr 45 = η) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    ∃ k ≤ 12*n + 15*G.length + 8 + (6*((max 2 m).log2+1) +
      ((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32),
      let a := (arithmeticStep (degreeRateDispatch K))^[k] s
      a.pc = (if p = 1 then 87 else 86) ∧ a.halted = false ∧
        a.rr 40 = (if p = 1 then 1 else 1-p) ∧ a.rr 20 = p⁻¹ ∧
        (∀ r, r < 13 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
        (∀ i < scratch, a.nm i = s.nm i) ∧ a.rm = s.rm := by
  dsimp only
  let D := ((List.range n).map fun u => (incident G u).length).foldl max 0
  have hD : initialMaxDegree n G = (D : ℝ) := initialMaxDegree_eq_natMax n G hg hw
  have hdpos : 1 ≤ D := by
    rw [hD] at hpos
    exact_mod_cast (show (1 : ℕ) ≤ D from Nat.succ_le_of_lt (by exact_mod_cast hpos))
  have hdle : D ≤ max 2 m := (foldl_max_range_le_length G n 0 (Nat.zero_le _)).trans
    (hm.trans (le_max_right _ _))
  obtain ⟨i,hi,hpc1,hh1,hmax,hn1,hm1,hr1,hrm1⟩ :=
    ram_max_degree_scan n scratch uBase vBase G hg hu hv s hpc hh h0 h18 h100 h108 h109 h112 htab
  let a := (arithmeticStep maxDegKernel)^[i] s
  let b := {a with pc := 0}
  have hlen : maxDegKernel.length = 32 := rfl
  have hab : arithmeticAt maxDegKernel.length b = a := by
    change a.pc = 32 at hpc1
    simp [b,arithmeticAt,hlen,← hpc1]
  have hprefix : (arithmeticStep (degreeRateDispatch K))^[i] s = a := by
    have hid (xs : List ArithmeticInstruction) : xs.map (relocateArithmetic 0) = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => cases x <;> simp [relocateArithmetic,ih]
    have hx := placed_arith_iterate [] maxDegKernel
      ((budgetRateDispatch K).map (relocateArithmetic 32)) i s hh1
    simpa [degreeRateDispatch,placedArithBlock,hid,arithmeticAt,hlen,a] using hx
  obtain ⟨j,hj,hpc2,hh2,hr40,hr20,hn2,hm2,hrm2⟩ :=
    ram_rate_dispatch K m D η b rfl hh1 ((hn1 0 (by omega)).trans h0)
      hmax ((hn1 111 (by omega)).trans h111) ((congrFun hr1 45).trans h45) hdpos hdle hη
  have hsecond := placed_arith_iterate maxDegKernel (budgetRateDispatch K) [] j b hh2
  rw [hab] at hsecond
  refine ⟨j+i,by omega,?_⟩
  rw [Function.iterate_add_apply,hprefix]
  unfold degreeRateDispatch
  rw [hsecond,hD]
  refine ⟨?_,hh2,hr40,hr20,?_,?_,hrm2.trans hrm1⟩
  · change maxDegKernel.length + _ = _
    rw [hlen,hpc2]
    split <;> rfl
  · intro r hr
    exact (hn2 r hr).trans (hn1 r (by omega))
  · intro r hr
    exact (congrFun hm2 r).trans (hm1 r hr)

theorem sampledGraph_half_bound {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ} (hinv : SampledGraphInv b G H halves w nm rm)
    {u x : ℕ} (hu : u < b.n) (hx : x ∈ halves u) :
    0 < x ∧ x < 2 * b.m + 1 := by
  obtain ⟨idx, _, hi, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := (hinv.half_spec u hu x).mp hx <;>
    have := hinv.gm <;> omega

private theorem H_length_le_m {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) :
    H.length ≤ b.m := by
  classical
  have hsub : H.toFinset ⊆ Finset.range G.length := by
    intro x hx
    exact Finset.mem_range.mpr (hinv.memG x (List.mem_toFinset.mp hx))
  have hle : H.length ≤ G.length := by
    rw [← List.toFinset_card_of_nodup hinv.nodupH]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  exact hle.trans hinv.gm

private theorem sampledGraphInv_congr_below {b : SampledBases} (hdisj : DisjointSampledBases b)
    {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm nm' : ℕ → ℕ} {rm rm' : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm)
    (hnm : ∀ addr < b.halfEdgeIdxBase + (2 * b.m + 1), nm' addr = nm addr)
    (hrm : ∀ addr < b.m, rm' addr = rm addr) :
    SampledGraphInv b G H halves w nm' rm' := by
  have hd_s := hdisj.hSlotIdx
  have hd_h1 := hdisj.hhSlot1
  have hd_d := hdisj.hdegH
  have hd_hd := hdisj.hheadH
  have hd_nx := hdisj.hnextH
  have hd_pv := hdisj.hprevH
  have hd_ei := hdisj.hedgeId
  have hd_eu := hdisj.hedgeU
  have hd_ev := hdisj.hedgeV
  have hd_hi := hdisj.hhalfIdx
  have hgm := hinv.gm
  have hHm := H_length_le_m hinv
  refine ⟨hinv.validG, hinv.gm, hinv.nodupH, hinv.memG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.half_spec⟩
  · rw [hnm 0 (by omega)]; exact hinv.len_eq
  · intro k hk
    rw [hnm _ (by omega)]; exact hinv.slot_eq k hk
  · intro k hk
    have hmem := hinv.memG H[k] (List.getElem_mem hk)
    rw [hnm _ (by omega)]; exact hinv.hSlot1_in k hk
  · intro idx hidx hnot
    rw [hnm _ (by omega)]; exact hinv.hSlot1_out idx hidx hnot
  · intro k hk
    have ho := hinv.out_edge k hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnm _ (by omega)]; exact ho.1
    · rw [hnm _ (by omega)]; exact ho.2.1
    · rw [hnm _ (by omega)]; exact ho.2.2.1
    · rw [hrm _ (by omega)]; exact ho.2.2.2
  · intro idx hidx
    have het := hinv.edge_tables idx hidx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hnm _ (by omega)]; exact het.1
    · rw [hnm _ (by omega)]; exact het.2.1
    · rw [hnm _ (by omega)]; exact het.2.2.1
    · rw [hnm _ (by omega)]; exact het.2.2.2.1
    · rw [hnm _ (by omega)]; exact het.2.2.2.2
  · intro u hu
    rw [hnm _ (by omega)]; exact hinv.deg_eq u hu
  · intro u hu
    have hi := hinv.half_inv u hu
    refine ⟨hi.nodup, hi.pos, ?_, ?_, ?_⟩
    · rw [hnm _ (by omega)]; exact hi.head_eq
    · intro x hx
      have hxb := (sampledGraph_half_bound hinv hu hx).2
      rw [hnm _ (by omega)]; exact hi.next_eq x hx
    · intro x hx
      have hxb := (sampledGraph_half_bound hinv hu hx).2
      rw [hnm _ (by omega)]; exact hi.prev_eq x hx

theorem canonicalSampledBases_disjoint (n m : ℕ) :
    DisjointSampledBases (canonicalSampledBases n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [canonicalSampledBases] <;> omega

private theorem placed_get (beforeCode suffix : OnlineProgram)
    (code : List ArithmeticInstruction) (i : ℕ) (hi : i < code.length) :
    (placedOnlineBlock beforeCode code suffix)[beforeCode.length + i]? =
      some (.core (relocateArithmetic beforeCode.length code[i])) := by
  unfold placedOnlineBlock
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    show beforeCode.length + i - beforeCode.length = i by omega]
  rw [List.getElem?_append_left (show i < (code.map _).length by simpa using hi), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

private theorem placed_online_step (beforeCode suffix : OnlineProgram)
    (code : List ArithmeticInstruction) (n m b T : ℕ) (η : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (a : ArithmeticState)
    (hi : a.pc < code.length) (hh : a.halted = false) (hd : s.done = false) :
    onlineStep (placedOnlineBlock beforeCode code suffix) n m b T η G dec S ω
      {s with machine := arithmeticAt beforeCode.length a} =
      {s with machine := arithmeticAt beforeCode.length (arithmeticStep code a), work := s.work + 1} := by
  have hcode := placed_get beforeCode suffix code a.pc hi
  have hc := List.getElem?_eq_getElem (l := code) hi
  cases h : code[a.pc] <;>
    simp [onlineStep, arithmeticStep, arithmeticAt, relocateArithmetic, hd, hh, hcode, hc, h, Nat.add_assoc]
  all_goals split <;> rfl

/-- A completed arithmetic trace can execute inside any online program with
the block placed at the chosen instruction address. This charges its exact
instruction count and preserves the non-machine fields. -/
theorem placed_online_iterate (beforeCode suffix : OnlineProgram) (code : List ArithmeticInstruction)
    (n m b T k : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (a : ArithmeticState) (hd : s.done = false)
    (hrunning : ((arithmeticStep code)^[k] a).halted = false) :
    (onlineStep (placedOnlineBlock beforeCode code suffix) n m b T η G dec S ω)^[k]
      {s with machine := arithmeticAt beforeCode.length a} =
      {s with
        machine := arithmeticAt beforeCode.length ((arithmeticStep code)^[k] a)
        work := s.work + k} := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := (arithmeticStep code)^[k] a
    have ht : (arithmeticStep code) (v) = (arithmeticStep code)^[k+1] a :=
      (Function.iterate_succ_apply' _ _ _).symm
    have hz : (arithmeticStep code v).halted = false := by rw [ht]; exact hrunning
    have hv : v.halted = false := by
      cases h : v.halted with
      | false => rfl
      | true => simp [arithmeticStep, h] at hz
    have hfit : v.pc < code.length := by
      by_contra h
      have hget : code[v.pc]? = none := List.getElem?_eq_none (by omega)
      simp [arithmeticStep, hv, hget] at hz
    rw [Function.iterate_succ_apply', ih hv]
    have hstep := placed_online_step beforeCode suffix code n m b T η G dec S ω
      {s with work := s.work + k} v hfit hv hd
    simpa only [v, Nat.add_assoc, Function.iterate_succ_apply'] using hstep

theorem initDispatch_complete (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (tail : OnlineProgram) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    ∃ k ≤ 46+25*G.length + (12*n+15*G.length+8+
      (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32)),
      let s := interaction (initDispatchProgram K tail) n m 0 T η G true S ω k
      InitDispatchState n m G s ∧ s.work = k ∧
        s.machine.pc = (if G = [] ∨ p = 1 then 142 else 141) ∧
        (G ≠ [] → s.machine.rr 40 = (if p = 1 then 1 else 1-p) ∧ s.machine.rr 20 = p⁻¹) := by
  dsimp only
  obtain ⟨i,hi,h⟩ := ram_init_header K n m T η G S ω tail hg hm
  let P := initDispatchProgram K tail
  let s := interaction P n m 0 T η G true S ω i
  change InitDispatchState n m G s ∧ _ at h
  obtain ⟨hstate,hwork,hpc,hscratch,he⟩ := h
  by_cases hempty : G = []
  · refine ⟨i,by omega,hstate,hwork,?_,fun hne => (hne hempty).elim⟩
    simpa [hempty] using hpc
  let b := canonicalSampledBases n m
  let scratch := b.halfEdgeIdxBase + (2*m+1)
  let a := {s.machine with pc := 0}
  have hd := canonicalSampledBases_disjoint n m
  have hu : ∀ j < G.length, b.edgeUBase+j < scratch := by
    have hu := hd.hedgeV
    have hv := hd.hhalfIdx
    change b.edgeUBase+m ≤ b.edgeVBase at hu
    change b.edgeVBase+m ≤ b.halfEdgeIdxBase at hv
    dsimp [scratch]; omega
  have hv : ∀ j < G.length, b.edgeVBase+j < scratch := by
    have hv := hd.hhalfIdx
    change b.edgeVBase+m ≤ b.halfEdgeIdxBase at hv
    dsimp [scratch]; omega
  have htab (j) (hj : j < G.length) := hstate.graph.edge_tables j hj
  obtain ⟨j,hj,hjpc,hjh,hq,hweight,hn,hnm,hrm⟩ :=
    degreeRateDispatch_correct K n m scratch b.edgeUBase b.edgeVBase G η a hg hm hu hv
      (fun j hj => ⟨(htab j hj).2.1,(htab j hj).2.2.1⟩) hw
      (exactBranch_delta_pos n G hg hw hempty) hη rfl hstate.running hstate.zero
      hscratch hstate.nreg hstate.bases.hedgeU hstate.bases.hedgeV hstate.mreg hstate.lenreg he
  have hlen : initDispatchPrefix.length = 55 := rfl
  change s.machine.pc = (if G.length = 0 then 142 else 55) at hpc
  have hs55 : s.machine.pc = 55 := by simpa [hempty] using hpc
  have hstart : {s with machine := arithmeticAt initDispatchPrefix.length a} = s := by
    simp [a,arithmeticAt,hlen,←hs55]
  have place := placed_online_iterate initDispatchPrefix tail (degreeRateDispatch K)
    n m 0 T j η G true S ω s a hstate.active hjh
  rw [hstart] at place
  let v := (arithmeticStep (degreeRateDispatch K))^[j] a
  change v.pc = _ at hjpc
  have hb : SampledBaseRegs b v.nr := by
    obtain ⟨hs1,hs2,hs3,hs4,hs5,hs6,hs7,hs8,hs9,hs10⟩ := hstate.bases
    constructor <;> apply Eq.trans (hn _ (Or.inr (by decide))) <;> assumption
  have hinv : SampledGraphInv b G [] (fun _ => []) (fun _ => 0) v.nm v.rm :=
    sampledGraphInv_congr_below hd hstate.graph hnm (fun addr _ => congrFun hrm addr)
  have endstate : interaction (initDispatchProgram K tail) n m 0 T η G true S ω (j+i) =
      {s with machine := arithmeticAt initDispatchPrefix.length v,work := s.work+j} := by
    unfold interaction
    rw [Function.iterate_add_apply]
    exact place
  refine ⟨j+i,by omega,?_⟩
  rw [endstate]
  refine ⟨⟨hjh,hstate.active,(hn 100 (by decide)).trans hstate.nreg,
    (hn 111 (by decide)).trans hstate.mreg,(hn 112 (by decide)).trans hstate.lenreg,
    (hn 0 (by decide)).trans hstate.zero,hb,hinv,hstate.hist,hstate.live,hstate.msg,hstate.out⟩,
    ?_,?_,fun _ => ⟨hq,hweight⟩⟩
  · change s.work+j = j+i
    change s.work = i at hwork
    omega
  · change initDispatchPrefix.length+v.pc = _
    rw [hlen,hjpc]
    simp only [hempty,false_or]
    split <;> rfl

theorem budgetRAMFront_entry (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (sampled : OnlineProgram) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    ∃ k ≤ 47+25*G.length + (12*n+15*G.length+8+
      (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32)),
      let s := interaction (budgetRAMFront K sampled) n m 0 T η G true S ω k
      InitDispatchState n m G s ∧ s.work = k ∧
        s.machine.pc = (if G.length ≤ n ∨ p = 1 then 143 else 201) ∧
        (¬ (G.length ≤ n ∨ p = 1) → s.machine.rr 40 = 1-p ∧ s.machine.rr 20 = p⁻¹) := by
  dsimp only
  obtain ⟨i,hi,h⟩ := initDispatch_complete K n m T η G S ω
    (exactOrSampleSlots ++ exactStorageOnlineProgram.map (OnlinePlacement.relocateOnline 143) ++ sampled)
    hg hm hw hη
  rw [frontLayout] at h
  let P := budgetRAMFront K sampled
  let s := interaction P n m 0 T η G true S ω i
  let p := budgetSamplingRate K m η (initialMaxDegree n G)
  change InitDispatchState n m G s ∧ _ at h
  obtain ⟨hs,hswork,hpc,hrr⟩ := h
  change s.machine.pc = (if G = [] ∨ p = 1 then 142 else 141) at hpc
  let dest := if G.length ≤ n ∨ p = 1 then 143 else 201
  let jump := {s with machine := {s.machine with pc := dest}, work := s.work+1}
  have he : onlineStep P n m 0 T η G true S ω s = jump := by
    by_cases hex : G = [] ∨ p = 1
    · rw [if_pos hex] at hpc
      have hx : G.length ≤ n ∨ p = 1 := by rcases hex with rfl | hp; exact Or.inl (by simp); exact Or.inr hp
      have get : P[s.machine.pc]? = some (.core (.jump 143)) := by rw [hpc]; rfl
      simp [onlineStep,hs.active,hs.running,get,arithmeticStep,jump,dest,hx]
    · rw [if_neg hex] at hpc
      have hp : p ≠ 1 := fun h => hex (Or.inr h)
      have get : P[s.machine.pc]? = some (.core (.natBranch 112 100 143 201)) := by rw [hpc]; rfl
      simp [onlineStep,hs.active,hs.running,get,arithmeticStep,jump,dest,hs.lenreg,hs.nreg,hp]
  have last : interaction (budgetRAMFront K sampled) n m 0 T η G true S ω (i+1) =
      onlineStep P n m 0 T η G true S ω s := Function.iterate_succ_apply' _ _ _
  refine ⟨i+1,by omega,?_⟩
  rw [last,he]
  refine ⟨⟨hs.running,hs.active,hs.nreg,hs.mreg,hs.lenreg,hs.zero,hs.bases,hs.graph,
    hs.hist,hs.live,hs.msg,hs.out⟩,congrArg (·+1) hswork,rfl,?_⟩
  intro hsample
  have hne : G ≠ [] := by rintro rfl; exact hsample (Or.inl (by simp))
  have hnp : p ≠ 1 := fun hp => hsample (Or.inr hp)
  obtain ⟨hq,hinv⟩ := hrr hne
  change s.machine.rr 40 = (if p = 1 then 1 else 1-p) at hq
  exact ⟨hq.trans (if_neg hnp),hinv⟩
private def traceSuffix (K : ℕ) : OnlineProgram :=
  [.core (.natConst 132 0), .core (.natConst 133 1), .core (.realConst 131 1),
   .core (.realSub 131 131 40), .core (.jump 274)] ++
  (initialScanProgram []).map (OnlinePlacement.relocateOnline 206) ++
  sampledDirectoryCode.map (OnlineInstruction.core ∘ relocateArithmetic 277) ++
  (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) ++
  heapInitCode.map (OnlineInstruction.core ∘ relocateArithmetic 409) ++
  sampledLoopTail

private theorem traceLayout (K : ℕ) : sampledRefreshProgram K =
    exactEntryPrefix K ++ exactStorageOnlineProgram.map (OnlinePlacement.relocateOnline 143) ++ traceSuffix K := by
  simp only [sampledRefreshProgram, heapInitFront, forestInitFront, heapInitTail, forestInitTail,
    indexedScanFront, sampledScanFront, traceSuffix, scanPrefix, scanSetup, List.append_assoc]


end AdaptiveRefresh.Main.RAMImplementation.ExactDispatch
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation AdaptiveRefresh.Main.RAMImplementation.ExactDispatch
theorem solution (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ edge ∈ G, edge.weight = 1) (hη : 0 < η)
    (hex : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1) :
    ∃ k ≤ 47+25*G.length+(12*n+15*G.length+8+
      (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32)),
      let s := interaction (sampledRefreshProgram K) n m 0 T η G true S ω k
      s.machine.pc = 143 ∧ s.work = k ∧ s.machine.halted = false ∧
      s.machine.nr 0 = 0 ∧ s.done = false ∧ s.G = G ∧ s.outputs = [] := by
  have eqP : sampledRefreshProgram K = budgetRAMFront K (traceSuffix K) :=
    traceLayout K
  rw [eqP]
  obtain ⟨i,hi,hs,hwork,hpc,_⟩ := budgetRAMFront_entry K n m T η G S ω (traceSuffix K) hg hm hw hη
  exact ⟨i,hi,hpc.trans (if_pos hex),hwork,hs.running,hs.zero,hs.active,hs.live,hs.out⟩
