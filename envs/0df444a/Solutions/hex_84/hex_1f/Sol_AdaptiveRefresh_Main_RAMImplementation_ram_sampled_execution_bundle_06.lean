-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T00:06:52.823034+00:00
-- url     : https://prove2.me/submissions/1392b6d7-d70c-41ef-bd63-b4fd86e01bbc

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_36.hex_f1.Thm_AdaptiveRefresh_Main_RAMImplementation_degree_after_refresh_eq_of_not_adj

import Theorems.hex_fb.hex_12.Thm_AdaptiveRefresh_Main_RAMImplementation_halves_after_refresh_length

import Theorems.hex_0f.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_incidentForestMask_leafOrder

import Theorems.hex_5c.hex_86.Thm_AdaptiveRefresh_Main_RAMImplementation_packed_sampled_degree

import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate

import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate

import Theorems.hex_3b.hex_8e.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_edge_deletion

import Theorems.hex_fb.hex_bb.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_02

import Theorems.hex_54.hex_15.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_05

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

private theorem AdaptiveRefresh.Main.RAMImplementation.refreshPostCode_correct : type_of% (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02))) := @And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02))

private theorem AdaptiveRefresh.Main.RAMImplementation.sampledDeleteKernel_correct : type_of% (@AdaptiveRefresh.Main.RAMImplementation.ram_sampled_edge_deletion) := @AdaptiveRefresh.Main.RAMImplementation.ram_sampled_edge_deletion

private theorem AdaptiveRefresh.Main.RAMImplementation.sampledGraphInv_congr_below : type_of% (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))) := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_le {node x : ℕ} (hx : x ∈ heapUpdatePath node) : x ≤ node := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hx
    split at hx
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact le_rfl
      · exact (ih (n/2) (by omega) ht).trans (by omega)

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem swapPopAt_nodup (H : List ℕ) (hnd : H.Nodup) (hole : ℕ) (hhole : hole < H.length) :
    (swapPopAt H hole).Nodup := by
  unfold swapPopAt
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro k1 hk1 k2 hk2 heq
  rw [List.mem_range] at hk1 hk2
  have hlt1 : (if k1 = hole then H.length - 1 else k1) < H.length := by split <;> omega
  have hlt2 : (if k2 = hole then H.length - 1 else k2) < H.length := by split <;> omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
    List.getElem?_eq_getElem hlt2, Option.getD_some] at heq
  have hinj := (List.Nodup.getElem_inj_iff hnd).mp heq
  by_cases h1 : k1 = hole <;> by_cases h2 : k2 = hole <;> simp_all <;> omega

private theorem swapPopAt_mem_iff (H : List ℕ) (hnd : H.Nodup) (hole : ℕ) (hhole : hole < H.length)
    (x : ℕ) :
    x ∈ swapPopAt H hole ↔ x ∈ H.erase H[hole] := by
  have hmem_erase : x ∈ H.erase H[hole] ↔ x ∈ H ∧ x ≠ H[hole] := by
    rw [List.Nodup.mem_erase_iff hnd, and_comm]
  rw [hmem_erase]
  unfold swapPopAt
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    have hlt : (if k = hole then H.length - 1 else k) < H.length := by split <;> omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    refine ⟨List.getElem_mem hlt, ?_⟩
    intro heq
    have hinj := (List.Nodup.getElem_inj_iff hnd).mp heq
    split at hinj <;> omega
  · rintro ⟨hx, hne⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjne : j ≠ hole := fun hc => hne (by subst hc; rfl)
    by_cases hlast : j = H.length - 1
    · refine ⟨hole, List.mem_range.mpr (by omega), ?_⟩
      subst hlast
      simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some]
    · refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
      simp only [if_neg hjne, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some]

private theorem swapPopAt_perm (H : List ℕ) (hnd : H.Nodup) (hole : ℕ) (hhole : hole < H.length) :
    (swapPopAt H hole).Perm (H.erase H[hole]) :=
  (List.perm_ext_iff_of_nodup (swapPopAt_nodup H hnd hole hhole)
    (hnd.erase H[hole])).mpr (swapPopAt_mem_iff H hnd hole hhole)

private theorem sampledGraph_readOutput {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {s : ArithmeticState} (hinv : SampledGraphInv b G H halves w s.nm s.rm) :
    readOutput s = H.map fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩
      ⟨e.id, e.u, e.v, w idx⟩ := by
  unfold readOutput
  refine List.ext_getElem ?_ ?_
  · simp [hinv.len_eq]
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range, hinv.len_eq] at hk1
    have ho := hinv.out_edge k hk1
    have hmem : H[k] < G.length := hinv.memG _ (List.getElem_mem hk1)
    have hgd : G.getD H[k] ⟨0, 0, 0, 0⟩ = G[H[k]] := by
      simp [List.getD_eq_getElem?_getD, hmem]
    simp only [List.getElem_map, List.getElem_range, hgd]
    rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]

private theorem sampledGraph_half_bound {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ} (hinv : SampledGraphInv b G H halves w nm rm)
    {u x : ℕ} (hu : u < b.n) (hx : x ∈ halves u) :
    0 < x ∧ x < 2 * b.m + 1 := by
  obtain ⟨idx, _, hi, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := (hinv.half_spec u hu x).mp hx <;>
    have := hinv.gm <;> omega

private theorem sampledDeleteKernel_length :
    sampledDeleteKernel.length = 85 := by
  simp [sampledDeleteKernel, delMetaLoadCode, delMetaWriteCode, delCopyCode,
    delDegLinkCode, halfUnlinkKernel, delMidCode]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem ValidActiveTree.of_agree_below {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)) :
    ValidActiveTree rm' base alive d node := by
  induction d generalizing node with
  | zero =>
    change rm' (base + node) = _
    rw [hrm node (by simp)]; exact hv
  | succ d ih =>
    refine ⟨?_, ih (2 * node) hv.2.1 ?_, ih (2 * node + 1) hv.2.2 ?_⟩
    · change rm' (base + node) = _
      have hn : node < 2 ^ (d + 1) * (node + 1) := by
        have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      rw [hrm node hn]; exact hv.1
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1) := hx
        _ ≤ 2 ^ d * (2 * node + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * 2 ^ d * (node + 1) := by ring
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1 + 1) := hx
        _ = 2 * 2 ^ d * (node + 1) := by ring

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem removeIncidentKernel_length :
    removeIncidentKernel.length = 94 := by
  simp [removeIncidentKernel, removeIncidentHeaderCode, sampledDeleteKernel_length]

private theorem removeIncident_base_case (b : SampledBases) (s : ArithmeticState) (v : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h10 : s.nr 10 = v)
    (h104 : s.nr 104 = b.headHBase)
    (hhead : s.nm (b.headHBase + v) = 0) :
    ∃ s', (arithmeticStep removeIncidentKernel)^[5] s = s' ∧
      s'.halted = true ∧ s'.nm = s.nm ∧ s'.rm = s.rm ∧ s'.rr = s.rr ∧
      (∀ r < 10, s'.nr r = s.nr r) ∧ s'.nr 10 = v ∧
      (∀ r, 40 ≤ r → r < 90 → s'.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s'.nr r = s.nr r) := by
  have hget : ∀ i (hi : i < 7), removeIncidentKernel[i]? =
      some (removeIncidentHeaderCode[i]'(by simpa [removeIncidentHeaderCode] using hi)) := by
    intro i hi
    simp only [removeIncidentKernel, List.append_assoc]
    rw [List.getElem?_append_left (by simp [removeIncidentHeaderCode]; omega), List.getElem?_eq_getElem]
  have hget93 : removeIncidentKernel[93]? = some .halt := by
    simp only [removeIncidentKernel, List.append_assoc]
    rw [List.getElem?_append_right (by simp [removeIncidentHeaderCode])]
    have hlen : removeIncidentHeaderCode.length = 7 := rfl
    have hlen2 : (sampledDeleteKernel.map (relocateArithmetic 7)).length = 85 := by
      simp [sampledDeleteKernel_length]
    rw [List.getElem?_append_right (by omega)]
    simp [hlen, hlen2]
  have hrun4 : (arithmeticStep removeIncidentKernel)^[4] s =
      {s with pc := 93, nr := Function.update s.nr 11 0} := by
    have hs0 : removeIncidentKernel[0]? = some (.natAdd 11 0 104) := hget 0 (by omega)
    have hs1 : removeIncidentKernel[1]? = some (.natAdd 11 11 10) := hget 1 (by omega)
    have hs2 : removeIncidentKernel[2]? = some (.natLoad 11 11) := hget 2 (by omega)
    have hs3 : removeIncidentKernel[3]? = some (.natBranch 11 0 93 4) := hget 3 (by omega)
    simp [Function.iterate_succ_apply', arithmeticStep, hpc, hh, hs0, hs1, hs2, hs3,
      h0, h10, h104, hhead, Function.update_self]
  refine ⟨{s with pc := 93, halted := true, nr := Function.update s.nr 11 0}, ?_, rfl, rfl, rfl, rfl,
    fun r hr => ?_, ?_, fun r hr1 hr2 => ?_, fun r hr => ?_⟩
  · rw [show (5 : ℕ) = 1 + 4 by rfl, Function.iterate_add_apply, hrun4]
    simp [arithmeticStep, hh, hget93]
  · simp [Function.update_apply, show r ≠ 11 by omega]
  · simp [Function.update_apply, h10]
  · simp [Function.update_apply, show r ≠ 11 by omega]
  · simp [Function.update_apply, show r ≠ 11 by omega]

private theorem removeIncident_step_header (b : SampledBases) (s : ArithmeticState) (v h idx : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h10 : s.nr 10 = v)
    (h104 : s.nr 104 = b.headHBase) (h110 : s.nr 110 = b.halfEdgeIdxBase)
    (hhead : s.nm (b.headHBase + v) = h) (hhpos : 0 < h)
    (hidx : s.nm (b.halfEdgeIdxBase + h) = idx) :
    ∃ s1, (arithmeticStep removeIncidentKernel)^[7] s = s1 ∧
      s1.pc = 7 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 10, s1.nr r = s.nr r) ∧ s1.nr 10 = v ∧
      (∀ r, 40 ≤ r → r < 90 → s1.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s1.nr r = s.nr r) ∧ s1.nr 20 = idx := by
  have hget : ∀ i (hi : i < 7), removeIncidentKernel[i]? =
      some (removeIncidentHeaderCode[i]'(by simpa [removeIncidentHeaderCode] using hi)) := by
    intro i hi
    simp only [removeIncidentKernel, List.append_assoc]
    rw [List.getElem?_append_left (by simp [removeIncidentHeaderCode]; omega), List.getElem?_eq_getElem]
  have hne0 : h ≠ 0 := by omega
  have hrun : (arithmeticStep removeIncidentKernel)^[7] s =
      { pc := 7,
        nr := Function.update (Function.update (Function.update s.nr 11 h) 12 (b.halfEdgeIdxBase + h)) 20 idx,
        rr := s.rr, nm := s.nm, rm := s.rm, halted := s.halted } := by
    have hs0 : removeIncidentKernel[0]? = some (.natAdd 11 0 104) := hget 0 (by omega)
    have hs1 : removeIncidentKernel[1]? = some (.natAdd 11 11 10) := hget 1 (by omega)
    have hs2 : removeIncidentKernel[2]? = some (.natLoad 11 11) := hget 2 (by omega)
    have hs3 : removeIncidentKernel[3]? = some (.natBranch 11 0 93 4) := hget 3 (by omega)
    have hs4 : removeIncidentKernel[4]? = some (.natAdd 12 0 110) := hget 4 (by omega)
    have hs5 : removeIncidentKernel[5]? = some (.natAdd 12 12 11) := hget 5 (by omega)
    have hs6 : removeIncidentKernel[6]? = some (.natLoad 20 12) := hget 6 (by omega)
    simp [Function.iterate_succ_apply', arithmeticStep, hpc, hh, hs0, hs1, hs2, hs3, hs4, hs5, hs6,
      h0, h10, h104, h110, hhead, hne0, hidx, Function.update_self]
  refine ⟨_, hrun, rfl, hh, rfl, rfl, rfl, fun r hr => ?_, ?_, fun r hr1 hr2 => ?_, fun r hr => ?_, ?_⟩
  · simp [Function.update_apply, show r ≠ 11 by omega, show r ≠ 12 by omega, show r ≠ 20 by omega]
  · simp [Function.update_apply, h10]
  · simp [Function.update_apply, show r ≠ 11 by omega, show r ≠ 12 by omega, show r ≠ 20 by omega]
  · simp [Function.update_apply, show r ≠ 11 by omega, show r ≠ 12 by omega, show r ≠ 20 by omega]
  · simp [Function.update_apply]

private theorem filter_erase_of_not {α : Type*} [DecidableEq α] (l : List α) (a : α) (p : α → Bool)
    (hp : p a = false) : (l.erase a).filter p = l.filter p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; simp [hp]
    · simp only [beq_iff_eq, hxa, ↓reduceIte, List.filter_cons]
      by_cases hpx : p x = true
      · simp [hpx, ih]
      · simp [Bool.eq_false_iff.mpr hpx, ih]

private theorem erase_length_lt_of_mem {α : Type*} [DecidableEq α] (l : List α) {a : α}
    (ha : a ∈ l) : (l.erase a).length < l.length := by
  have h := List.length_erase_of_mem ha
  have hpos : 0 < l.length := List.length_pos_of_mem ha
  omega

private theorem removeIncidentKernel_correct_aux (b : SampledBases) (hdisj : DisjointSampledBases b)
    (G : Graph) (v : ℕ) (hv : v < b.n) :
    ∀ d (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (s : ArithmeticState),
      (halves v).length = d →
      SampledGraphInv b G H halves w s.nm s.rm →
      SampledBaseRegs b s.nr →
      s.pc = 0 → s.halted = false → s.nr 0 = 0 → s.nr 10 = v →
      ∃ steps ≤ 5 + 93 * d,
        let s' := (arithmeticStep removeIncidentKernel)^[steps] s
        ∃ (H' : List ℕ) (halves' : ℕ → List ℕ),
          s'.halted = true ∧
          SampledGraphInv b G H' halves' w s'.nm s'.rm ∧
          halves' v = [] ∧
          H'.Perm (H.filter fun idx =>
            let e := G.getD idx ⟨0, 0, 0, 0⟩
            decide (e.u ≠ v ∧ e.v ≠ v)) ∧
          (∀ r < 10, s'.nr r = s.nr r) ∧
          s'.nr 10 = v ∧
          (∀ r, 40 ≤ r → r < 90 → s'.nr r = s.nr r) ∧
          (∀ r, 100 ≤ r → s'.nr r = s.nr r) ∧
          (∀ r < 21, s'.rr r = s.rr r) ∧
          (∀ r, 22 ≤ r → s'.rr r = s.rr r) ∧
          (∀ addr, b.edgeIdBase ≤ addr → s'.nm addr = s.nm addr) ∧
          (∀ addr, b.m ≤ addr → s'.rm addr = s.rm addr) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H halves w s hd hinv hb hpc hh h0 h10
    cases hlist : halves v with
    | nil =>
      have hd0 : d = 0 := by rw [← hd, hlist]; rfl
      have hhead : s.nm (b.headHBase + v) = 0 := by
        have hi := hinv.half_inv v hv
        rw [hi.head_eq, hlist]; rfl
      obtain ⟨s', hrun, hhalt, hnm, hrm, hrr, hr10, hr_v, hr40, hr100⟩ :=
        removeIncident_base_case b s v hpc hh h0 h10 hb.hheadH hhead
      refine ⟨5, by omega, H, halves, ?_⟩
      dsimp only
      rw [hrun]
      refine ⟨hhalt, ?_, hlist, ?_, hr10, hr_v, hr40, hr100, fun r _ => ?_, fun r _ => ?_,
        fun addr _ => ?_, fun addr _ => ?_⟩
      · simpa [hnm, hrm] using hinv
      · have hfilt : H.filter (fun idx =>
            let e := G.getD idx ⟨0, 0, 0, 0⟩
            decide (e.u ≠ v ∧ e.v ≠ v)) = H := by
          rw [List.filter_eq_self]
          intro idx hmem
          have hi : idx < G.length := hinv.memG idx hmem
          have hgd : G.getD idx ⟨0, 0, 0, 0⟩ = G[idx] := by
            simp [List.getD_eq_getElem?_getD, hi]
          rw [hgd]
          simp only [decide_eq_true_eq]
          constructor
          · intro hc
            have hmem_h : 2 * idx + 1 ∈ halves v :=
              (hinv.half_spec v hv _).mpr ⟨idx, hmem, hi, Or.inl ⟨rfl, hc⟩⟩
            rw [hlist] at hmem_h; simp at hmem_h
          · intro hc
            have hmem_h : 2 * idx + 2 ∈ halves v :=
              (hinv.half_spec v hv _).mpr ⟨idx, hmem, hi, Or.inr ⟨rfl, hc⟩⟩
            rw [hlist] at hmem_h; simp at hmem_h
        rw [hfilt]
      · rw [hrr]
      · rw [hrr]
      · rw [hnm]
      · rw [hrm]
    | cons h hs =>
      have hhi := hinv.half_inv v hv
      have hhmem : h ∈ halves v := by rw [hlist]; exact List.mem_cons_self
      have hhpos : 0 < h := hhi.pos h hhmem
      have hhead : s.nm (b.headHBase + v) = h := by rw [hhi.head_eq, hlist]; rfl
      obtain ⟨idx, hidx_mem, hidx_lt, hspec⟩ := (hinv.half_spec v hv h).mp hhmem
      have hidx_nm : s.nm (b.halfEdgeIdxBase + h) = idx := by
        have htab := hinv.edge_tables idx hidx_lt
        rcases hspec with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact htab.2.2.2.1
        · exact htab.2.2.2.2
      obtain ⟨s1, hrun1, hpc1, hh1, hnm1, hrm1, hrr1, hr10_1, h10_1, hr40_1, hr100_1, h20_1⟩ :=
        removeIncident_step_header b s v h idx hpc hh h0 h10 hb.hheadH hb.hhalfIdx hhead hhpos hidx_nm
      let s1' : ArithmeticState := {s1 with pc := 0}
      have hinv1 : SampledGraphInv b G H halves w s1'.nm s1'.rm := by
        simpa [s1', hnm1, hrm1] using hinv
      have hb1 : SampledBaseRegs b s1'.nr := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (hr100_1 101 (by omega)).trans hb.hSlotIdx
        · exact (hr100_1 102 (by omega)).trans hb.hhSlot1
        · exact (hr100_1 103 (by omega)).trans hb.hdegH
        · exact (hr100_1 104 (by omega)).trans hb.hheadH
        · exact (hr100_1 105 (by omega)).trans hb.hnextH
        · exact (hr100_1 106 (by omega)).trans hb.hprevH
        · exact (hr100_1 107 (by omega)).trans hb.hedgeId
        · exact (hr100_1 108 (by omega)).trans hb.hedgeU
        · exact (hr100_1 109 (by omega)).trans hb.hedgeV
        · exact (hr100_1 110 (by omega)).trans hb.hhalfIdx
      have h0_1 : s1'.nr 0 = 0 := (hr10_1 0 (by omega)).trans h0
      obtain ⟨k_del, hk_del, hole, hhole, hHhole, hpc_del, hh_del, hr20_del, hr40_del, hr100_del,
          hrrlo_del, hrrhi_del, hnm_del, hrm_del, hinv_del⟩ :=
        sampledDeleteKernel_correct b hdisj G H halves w s1' idx hinv1 hb1 hidx_lt hidx_mem rfl hh1
          h0_1 h20_1
      set s2 := (arithmeticStep sampledDeleteKernel)^[k_del] s1'
      have hb_del : removeIncidentKernel = placedArithBlock removeIncidentHeaderCode
          sampledDeleteKernel [.jump 0, .halt] := by
        simp [removeIncidentKernel, placedArithBlock, removeIncidentHeaderCode]
      have hrun2 : (arithmeticStep removeIncidentKernel)^[k_del] s1 = arithmeticAt 7 s2 := by
        have hlen : removeIncidentHeaderCode.length = 7 := rfl
        have hs1_at : s1 = arithmeticAt 7 s1' := by
          rcases s1 with ⟨pc1, nr1, rr1, nm1, rm1, halted1⟩
          simp only [arithmeticAt, s1'] at hpc1 ⊢
          simp [hpc1]
        rw [hb_del, hs1_at, ← hlen,
          placed_arith_iterate _ sampledDeleteKernel _ k_del s1' hh_del, hlen]
      have hget92 : removeIncidentKernel[92]? = some (.jump 0) := by
        simp only [removeIncidentKernel, List.append_assoc]
        have hlen : removeIncidentHeaderCode.length = 7 := rfl
        have hlen2 : (sampledDeleteKernel.map (relocateArithmetic 7)).length = 85 := by
          simp [sampledDeleteKernel_length]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp [hlen, hlen2]
      let s3 := arithmeticStep removeIncidentKernel (arithmeticAt 7 s2)
      have hs3_eq : s3 = {s2 with pc := 0} := by
        dsimp only [s3]
        simp [arithmeticStep, arithmeticAt, hpc_del, hh_del, hget92]
      let e := G[idx]
      let halves1 := Function.update (Function.update halves e.u ((halves e.u).erase (2 * idx + 1)))
        e.v ((halves e.v).erase (2 * idx + 2))
      have he_valid := hinv.validG.2 e (List.getElem_mem hidx_lt)
      have huv : e.u ≠ e.v := he_valid.2.2.1
      have hhalves1_v : halves1 v = (halves v).erase h := by
        rcases hspec with ⟨rfl, heu⟩ | ⟨rfl, hev⟩
        · dsimp [halves1]
          have heu' : e.u = v := heu
          rw [Function.update_of_ne (by rw [← heu']; exact huv), heu', Function.update_self]
        · dsimp [halves1]
          have hev' : e.v = v := hev
          rw [hev', Function.update_self]
      have hd1_lt : (halves1 v).length < d := by
        rw [hhalves1_v, ← hd]
        exact erase_length_lt_of_mem (halves v) hhmem
      have hs3_0 : s3.nr 0 = 0 := by rw [hs3_eq]; exact (hr20_del 0 (by omega)).trans h0_1
      have hs3_10 : s3.nr 10 = v := by rw [hs3_eq]; exact (hr20_del 10 (by omega)).trans h10_1
      have hinv3 : SampledGraphInv b G (swapPopAt H hole) halves1 w s3.nm s3.rm := by
        simpa [hs3_eq] using hinv_del
      have hb3 : SampledBaseRegs b s3.nr := by
        rw [hs3_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (hr100_del 101 (by omega)).trans hb1.hSlotIdx
        · exact (hr100_del 102 (by omega)).trans hb1.hhSlot1
        · exact (hr100_del 103 (by omega)).trans hb1.hdegH
        · exact (hr100_del 104 (by omega)).trans hb1.hheadH
        · exact (hr100_del 105 (by omega)).trans hb1.hnextH
        · exact (hr100_del 106 (by omega)).trans hb1.hprevH
        · exact (hr100_del 107 (by omega)).trans hb1.hedgeId
        · exact (hr100_del 108 (by omega)).trans hb1.hedgeU
        · exact (hr100_del 109 (by omega)).trans hb1.hedgeV
        · exact (hr100_del 110 (by omega)).trans hb1.hhalfIdx
      obtain ⟨steps_rest, hsteps_rest, H', halves', hhalt', hinv', hhv', hperm',
          hr10', h10', hr40', hr100', hrrlo', hrrhi', hnm', hrm'⟩ :=
        ih (halves1 v).length hd1_lt (swapPopAt H hole) halves1 w s3 rfl hinv3 hb3
          (by rw [hs3_eq]) (by rw [hs3_eq]; exact hh_del) hs3_0 hs3_10
      refine ⟨steps_rest + (1 + (k_del + 7)), by omega, H', halves', ?_⟩
      have hcomp : (arithmeticStep removeIncidentKernel)^[steps_rest + (1 + (k_del + 7))] s =
          (arithmeticStep removeIncidentKernel)^[steps_rest] s3 := by
        rw [Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, hrun1, hrun2]
        simp [Function.iterate_one, s3]
      change _ ∧ _
      rw [hcomp]
      refine ⟨hhalt', hinv', hhv', ?_, ?_, h10', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hp_swap : (swapPopAt H hole).Perm (H.erase idx) := by
          simpa [hHhole] using swapPopAt_perm H hinv.nodupH hole hhole
        have hp_filt : ((swapPopAt H hole).filter fun i =>
              let e := G.getD i ⟨0, 0, 0, 0⟩
              decide (e.u ≠ v ∧ e.v ≠ v)).Perm
            ((H.erase idx).filter fun i =>
              let e := G.getD i ⟨0, 0, 0, 0⟩
              decide (e.u ≠ v ∧ e.v ≠ v)) :=
          hp_swap.filter _
        have hfalse : (let e := G.getD idx ⟨0, 0, 0, 0⟩; decide (e.u ≠ v ∧ e.v ≠ v)) = false := by
          have hgd : G.getD idx ⟨0, 0, 0, 0⟩ = e := by
            simp [e, List.getD_eq_getElem?_getD, hidx_lt]
          rw [hgd]
          simp only [decide_eq_false_iff_not]
          rintro ⟨h1, h2⟩
          rcases hspec with ⟨_, heu⟩ | ⟨_, hev⟩
          · exact h1 heu
          · exact h2 hev
        rw [filter_erase_of_not H idx _ hfalse] at hp_filt
        exact hperm'.trans hp_filt
      · intro r hr
        exact (hr10' r hr).trans (by rw [hs3_eq]; exact (hr20_del r (by omega)).trans (hr10_1 r hr))
      · intro r hr1 hr2
        exact (hr40' r hr1 hr2).trans (by rw [hs3_eq]; exact (hr40_del r hr1 hr2).trans (hr40_1 r hr1 hr2))
      · intro r hr
        exact (hr100' r hr).trans (by rw [hs3_eq]; exact (hr100_del r hr).trans (hr100_1 r hr))
      · intro r hr
        exact (hrrlo' r hr).trans (by rw [hs3_eq]; exact (hrrlo_del r hr).trans (by simp [s1', hrr1]))
      · intro r hr
        exact (hrrhi' r hr).trans (by rw [hs3_eq]; exact (hrrhi_del r hr).trans (by simp [s1', hrr1]))
      · intro addr ha
        exact (hnm' addr ha).trans (by rw [hs3_eq]; exact (hnm_del addr ha).trans (by simp [s1', hnm1]))
      · intro addr ha
        exact (hrm' addr ha).trans (by rw [hs3_eq]; exact (hrm_del addr ha).trans (by simp [s1', hrm1]))

private theorem removeIncidentKernel_correct (b : SampledBases) (hdisj : DisjointSampledBases b)
    (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
    (s : ArithmeticState) (v : ℕ) (hv : v < b.n)
    (hinv : SampledGraphInv b G H halves w s.nm s.rm)
    (hb : SampledBaseRegs b s.nr)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h10 : s.nr 10 = v) :
    ∃ steps ≤ 5 + 93 * (halves v).length,
      let s' := (arithmeticStep removeIncidentKernel)^[steps] s
      ∃ (H' : List ℕ) (halves' : ℕ → List ℕ),
        s'.halted = true ∧
        SampledGraphInv b G H' halves' w s'.nm s'.rm ∧
        halves' v = [] ∧
        H'.Perm (H.filter fun idx =>
          let e := G.getD idx ⟨0, 0, 0, 0⟩
          e.u ≠ v ∧ e.v ≠ v) ∧
        (∀ r < 10, s'.nr r = s.nr r) ∧
        s'.nr 10 = v ∧
        (∀ r, 40 ≤ r → r < 90 → s'.nr r = s.nr r) ∧
        (∀ r, 100 ≤ r → s'.nr r = s.nr r) ∧
        (∀ r < 21, s'.rr r = s.rr r) ∧
        (∀ r, 22 ≤ r → s'.rr r = s.rr r) ∧
        (∀ addr, b.edgeIdBase ≤ addr → s'.nm addr = s.nm addr) ∧
        (∀ addr, b.m ≤ addr → s'.rm addr = s.rm addr) := by
  obtain ⟨steps, hsteps, H', halves', hhalt, hinv', hhv, hperm, hr10, h10', hr40, hr100, hrrlo, hrrhi, hnm, hrm⟩ :=
    removeIncidentKernel_correct_aux b hdisj G v hv (halves v).length H halves w s rfl hinv hb hpc hh h0 h10
  refine ⟨steps, hsteps, H', halves', hhalt, hinv', hhv, ?_, hr10, h10', hr40, hr100, hrrlo, hrrhi, hnm, hrm⟩
  simpa using hperm

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem realToNatKernel_length : realToNatKernel.length = 17 := rfl

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem canonicalSampledBases_disjoint (n m : ℕ) :
    DisjointSampledBases (canonicalSampledBases n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [canonicalSampledBases] <;> omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem removeIncidentLoopCode_length : removeIncidentLoopCode.length = 93 := by
  simp [removeIncidentLoopCode, removeIncidentKernel_length]

private theorem refresh_get_249 (tail : OnlineProgram) :
    (vertexRefreshProgram tail)[249]? = some (.core (.jump 32)) := by
  have hlen : (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)] ++
      removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
      refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245)).length = 249 := by
    have hs : sampledBatchInsertKernel.length = 111 := rfl
    have hr : removeIncidentLoopCode.length = 93 := removeIncidentLoopCode_length
    simp [gapKernel, GuardedGapCollector.gapCollectorCode, refreshAfterGapArith,
      refreshPrepGapArith, hs, hr]
  rw [vertexRefreshProgram, GuardedGapCollector.gapCollectorProgram, onlineCorePrefix, refreshBody]
  have hdecomp :
      gapKernel.map OnlineInstruction.core ++ (GuardedGapCollector.gapCollectorCode ++
        (refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
          sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
          [.core (.jump 250)] ++
          removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
          refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
          [.core (.jump 32)] ++ tail)) =
      (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
        refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
        sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
        [.core (.jump 250)] ++
        removeIncidentLoopCode.map (OnlineInstruction.core ∘ relocateArithmetic 152) ++
        refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245)) ++
      ([.core (.jump 32)] ++ tail) := by
    simp only [List.append_assoc]
  rw [hdecomp, List.getElem?_append_right (by omega), hlen]
  rfl

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem degree_eq_incident_length (n : ℕ) (G : Graph) (hG : ValidGraph n G)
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

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem halves_length_lt_pow {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (v : Fin b.n) :
    (halves v.val).length ≤ 2 * b.m := by
  have hnodup : (halves v.val).Nodup := (hinv.half_inv v.val v.isLt).nodup
  have hsub : (halves v.val).toFinset ⊆ ((List.range (2 * b.m)).map (· + 1)).toFinset := by
    intro h hh
    rw [List.mem_toFinset] at hh ⊢
    obtain ⟨j, _, hjG, hdir⟩ := (hinv.half_spec v.val v.isLt h).mp hh
    have hjm : j < b.m := hjG.trans_le hinv.gm
    have hpos : 1 ≤ h ∧ h ≤ 2 * b.m := by rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    exact List.mem_map.mpr ⟨h - 1, List.mem_range.mpr (by omega), by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  exact hcard.trans (by simpa using List.toFinset_card_le ((List.range (2 * b.m)).map (· + 1)))

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapLeafUpdateCode_length : heapLeafUpdateCode.length = 28 := by
  simp [heapLeafUpdateCode, counterPathKernel, counterSummaryKernel]

private theorem degreeVertexUpdateCode_length : degreeVertexUpdateCode.length = 62 := by
  simp [degreeVertexUpdateCode, natToRealKernel, heapLeafUpdateCode_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem phase1Arith_length : phase1Arith.length = 31 := by
  simp [phase1Arith, heapLeafUpdateCode_length]

private theorem phase2PrefixArith_length : phase2PrefixArith.length = 6 := rfl

private theorem phase45Arith_length : phase45Arith.length = 42 := by
  simp [phase45Arith, phase4Arith, heapLeafUpdateCode_length]

private theorem rankKernel_length' : rankKernel.length = 17 := by
  simp [rankKernel]

private theorem counterContractCode_length : counterContractCode.length = 98 := by
  simp [counterContractCode, phase1Arith_length, phase2PrefixArith_length,
    rankKernel_length', phase45Arith_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem worklistDegreeUpdateCode_length : worklistDegreeUpdateCode.length = 134 := by
  simp [worklistDegreeUpdateCode, wPre1, wMid, wSuf2, degreeVertexUpdateCode_length]

private theorem linkedDegreeUpdateCode_length : linkedDegreeUpdateCode.length = 134 := by
  simp [linkedDegreeUpdateCode, lPre1, lMid, lSuf2, degreeVertexUpdateCode_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem refreshPrepCode_length : refreshPrepCode.length = 38 := by
  simp [refreshPrepCode, rpPre, saveIncidentCode, rpMid, realToNatKernel_length]

private theorem refreshPostCode_length : refreshPostCode.length = 334 := by
  simp [refreshPostCode, rpoPre, rpoMid1, rpoMid2,
    degreeVertexUpdateCode_length, worklistDegreeUpdateCode_length, linkedDegreeUpdateCode_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem arithmeticAt_pc_zero_eq (off : ℕ) (x : ArithmeticState) (hx : x.pc = off) :
    arithmeticAt off { x with pc := 0 } = x := by
  rcases x with ⟨pc, nr, rr, nm, rm, halted⟩
  simp [arithmeticAt] at hx ⊢
  exact hx.symm

private theorem repairSubroutine_length : repairSubroutine.length = 726 := by
  have hv : (vertexRefreshProgram []).length = 250 := by
    have hs : sampledBatchInsertKernel.length = 111 := rfl
    have hr : removeIncidentLoopCode.length = 93 := removeIncidentLoopCode_length
    simp [vertexRefreshProgram, GuardedGapCollector.gapCollectorProgram, onlineCorePrefix,
      gapKernel, GuardedGapCollector.gapCollectorCode, refreshBody, refreshAfterGapArith,
      refreshPrepGapArith, hs, hr]
  simp [repairSubroutine, counterContractCode_length, refreshPrepCode_length,
    hv, refreshPostCode_length]

private theorem validGraph_of_sublist' {n : ℕ} {G L : Graph} (hg : ValidGraph n G) (hsub : L.Sublist G) :
    ValidGraph n L :=
  ⟨(hsub.map Edge.id).nodup hg.1, fun e he => hg.2 e (hsub.subset he)⟩

private theorem activeLeaves_live_degree (n d : ℕ) (G live : Graph) (liveBool : ℕ → Bool)
    (rm : ℕ → ℝ) (base : ℕ)
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hcap : G.length ≤ 2 ^ d)
    (hlive : live = ((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩))
    (hsub : live.Sublist G) (u : Fin n)
    (hvalid : ValidActiveTree rm base (incidentForestMask G d liveBool u.val) d 1) :
    rm (base + 1) = degree n live u := by
  have hroot : rm (base + 1) =
      ((activeTreeLeaves (incidentForestMask G d liveBool u.val) d 1).length : ℝ) := by
    cases hd : d with
    | zero => rw [hd] at hvalid; exact hvalid
    | succ _ => rw [hd] at hvalid; exact hvalid.1
  rw [hroot]
  have hord := incidentForestMask_leafOrder G d u.val liveBool hcap
  have hlen : (activeTreeLeaves (incidentForestMask G d liveBool u.val) d 1).length =
      (incident live u.val).length := by
    rw [hlive]
    simpa [List.length_map] using congrArg List.length hord
  rw [hlen]
  exact (degree_eq_incident_length n live (validGraph_of_sublist' hg hsub)
    (fun e he => hw e (hsub.subset he)) u).symm

private theorem filter_getD_sublist (G : Graph) (liveBool : ℕ → Bool) :
    (((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)).Sublist G := by
  have hsub : ((List.range G.length).filter liveBool).Sublist (List.range G.length) := List.filter_sublist
  have hm := hsub.map (fun j => G.getD j ⟨0, 0, 0, 0⟩)
  have hG : (List.range G.length).map (fun j => G.getD j ⟨0, 0, 0, 0⟩) = G := by
    apply List.ext_getElem (by simp)
    intro i _ h2
    simp [List.getD_eq_getElem?_getD, h2]
  rwa [hG] at hm

private theorem validHalfFor_mem_graph {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (u : Fin b.n)
    {x : ℕ} (hx : x ∈ halves u.val) :
    ∃ (idx : ℕ) (hidx : idx < G.length), idx ∈ H ∧
      nm (b.halfEdgeIdxBase + x) = idx ∧
      (G[idx].u = u.val ∨ G[idx].v = u.val) := by
  obtain ⟨idx, hmem, hlt, ⟨rfl, hu⟩ | ⟨rfl, hv⟩⟩ := (hinv.half_spec u.val u.isLt x).mp hx
  · exact ⟨idx, hlt, hmem, (hinv.edge_tables idx hlt).2.2.2.1, Or.inl hu⟩
  · exact ⟨idx, hlt, hmem, (hinv.edge_tables idx hlt).2.2.2.2, Or.inr hv⟩

private theorem degree_readOutput_eq_halves_mul {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {s : ArithmeticState}
    (hinv : SampledGraphInv b G H halves w s.nm s.rm) (v : Fin b.n) (weight : ℝ)
    (hw : ∀ idx ∈ H, w idx = weight) :
    ((halves v.val).length : ℝ) * weight = degree b.n (readOutput s) v := by
  rw [packed_sampled_degree b G H halves w s v weight hinv hw, hinv.deg_eq v.val v.isLt]

set_option maxRecDepth 8192 in
private theorem heapInitFront_nil_length (K : ℕ) : (heapInitFront K []).length = 532 := by
  have len409 : (forestInitFront K []).length = 409 := by
    have len294 : (indexedScanFront K []).length = 294 := rfl
    have hbf : buildForestEntry.length = 48 := rfl
    have hfa : forestAddressCode.length = 15 := rfl
    have hfp : forestParentCode.length = 11 := rfl
    have hfl : forestLeafTablesCode.length = 9 := rfl
    have hfc : (forestCapacityCode K).length = 28 := by
      simp [forestCapacityCode, placedArithBlock, log2Kernel, forestParamCode]
    have lenPre : (forestInitPrefix K).length = 115 := by
      simp [forestInitPrefix, placedOnlineBlock, forestPrepOnline, forestBuildArith,
        hfc, hfa, hfp, hfl, hbf]
    have hlay : forestInitFront K [] = indexedScanFront K [] ++
        (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) := by
      simp only [forestInitFront, forestInitTail, indexedScanFront, sampledScanFront,
        List.append_nil, List.append_assoc]
    rw [hlay, List.length_append, List.length_map, len294, lenPre]
  have h123 : heapInitCode.length = 123 := by
    simp [heapInitCode, heapAddrCode, counterHeapInitCode, degreeHeapInitCode]
    decide
  have hsplit : heapInitFront K [] =
      forestInitFront K [] ++ heapInitCode.map (OnlineInstruction.core ∘ relocateArithmetic 409) := by
    simp only [heapInitFront, heapInitTail, forestInitFront, forestInitTail,
      indexedScanFront, sampledScanFront, List.append_nil, List.append_assoc]
  rw [hsplit, List.length_append, List.length_map, len409, h123]

private theorem sampledRefreshProgram_split_tail (K : ℕ) :
    sampledRefreshProgram K = heapInitFront K [] ++ sampledLoopTail := by
  simp [sampledRefreshProgram, heapInitFront, forestInitFront, heapInitTail,
    forestInitTail, indexedScanFront, sampledScanFront, List.append_assoc]

private theorem vertexTreeBase_end_le (arena d n u : ℕ) (hu : u < n) :
    vertexTreeBase arena d u + 2 ^ (d + 1) ≤ arena + n * (2 * 2 ^ d) := by
  have h1 : (u + 1) * (2 * 2 ^ d) ≤ n * (2 * 2 ^ d) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hu)
  have h2 : u * (2 ^ d * 2) + 2 ^ (d + 1) = (u + 1) * (2 * 2 ^ d) := by
    rw [Nat.succ_mul, pow_succ]; ring
  dsimp [vertexTreeBase]
  rw [Nat.add_assoc, h2]
  exact Nat.add_le_add_left h1 arena

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem repairBefore544_len (K : ℕ) : (repairBefore544 K).length = 544 := by
  simp only [repairBefore544, heapInitFront_nil_length, repairChoiceCode,
    List.length_append, List.length_map, List.length_cons, List.length_nil]

private theorem repairBefore545_len (K : ℕ) : (repairBefore545 K).length = 545 := by
  simp only [repairBefore545, repairBefore544_len, List.length_append, List.length_cons, List.length_nil]

private theorem repairBefore643_len (K : ℕ) : (repairBefore643 K).length = 643 := by
  simp only [repairBefore643, repairBefore545_len, counterContractCode_length, List.length_append, List.length_map]

private theorem repairBefore681_len (K : ℕ) : (repairBefore681 K).length = 681 := by
  simp only [repairBefore681, repairBefore643_len, refreshPrepCode_length, List.length_append, List.length_map]

private theorem repairCode681_reloc :
    repairCode681.map (OnlineInstruction.core ∘ relocateArithmetic 681) =
      [.core (.realConst 40 1), .core (.realSub 40 40 131), .core (.jump 836)] := rfl

private theorem repairBefore684_len (K : ℕ) : (repairBefore684 K).length = 684 := by
  simp only [repairBefore684, repairBefore681_len, repairCode681,
    List.length_append, List.length_map, List.length_cons, List.length_nil]

private theorem repairBefore934_len (K : ℕ) : (repairBefore934 K).length = 934 := by
  have hv : (vertexRefreshProgram []).length = 250 := by
    have hs : sampledBatchInsertKernel.length = 111 := rfl
    have hr : removeIncidentLoopCode.length = 93 := removeIncidentLoopCode_length
    simp only [vertexRefreshProgram, GuardedGapCollector.gapCollectorProgram, onlineCorePrefix,
      gapKernel, GuardedGapCollector.gapCollectorCode, refreshBody, refreshAfterGapArith,
      refreshPrepGapArith, hs, hr, List.length_append, List.length_map, List.length_cons, List.length_nil]
  simp only [repairBefore934, repairBefore684_len, hv, List.length_append, List.length_map]

private theorem repair_get934 (K : ℕ) :
    (sampledRefreshProgram K)[934]? = some (.core (.natAdd 10 150 0)) := by
  have hP : sampledRefreshProgram K = repairBefore934 K ++ [.core (.natAdd 10 150 0)] ++
      (refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935) ++
        [.core (.jump 532)] ++ yieldSubroutine) := by
    simp only [repairBefore934, repairBefore684, repairBefore681, repairBefore643, repairBefore545,
      repairBefore544, sampledRefreshProgram_split_tail, sampledLoopTail, repairSubroutine,
      repairCode681_reloc, List.append_assoc]
  rw [hP, List.append_assoc, List.getElem?_append_right (by rw [repairBefore934_len]),
    repairBefore934_len]
  rfl

private theorem repairBefore935_len (K : ℕ) : (repairBefore935 K).length = 935 := by
  simp only [repairBefore935, repairBefore934_len, List.length_append, List.length_cons, List.length_nil]

private theorem repair_placed935 (K : ℕ) :
    placedOnlineBlock (repairBefore935 K) refreshPostCode repairSuffix935 = sampledRefreshProgram K := by
  dsimp only [placedOnlineBlock]
  rw [repairBefore935_len]
  simp only [repairBefore935, repairBefore934, repairBefore684, repairBefore681, repairBefore643,
    repairBefore545, repairBefore544, repairSuffix935, sampledRefreshProgram_split_tail,
    sampledLoopTail, repairSubroutine, repairCode681_reloc, List.append_assoc]

private def repairBefore1269 (K : ℕ) : OnlineProgram :=
  repairBefore935 K ++ refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935)

private theorem repairBefore1269_len (K : ℕ) : (repairBefore1269 K).length = 1269 := by
  simp only [repairBefore1269, repairBefore935_len, refreshPostCode_length, List.length_append, List.length_map]

private theorem repair_get1269 (K : ℕ) :
    (sampledRefreshProgram K)[1269]? = some (.core (.jump 532)) := by
  have hP : sampledRefreshProgram K =
      repairBefore1269 K ++ [.core (.jump 532)] ++ yieldSubroutine := by
    simp only [repairBefore1269, repairBefore935, repairBefore934, repairBefore684, repairBefore681,
      repairBefore643, repairBefore545, repairBefore544, sampledRefreshProgram_split_tail,
      sampledLoopTail, repairSubroutine, repairCode681_reloc, List.append_assoc]
  rw [hP, List.append_assoc, List.getElem?_append_right (by rw [repairBefore1269_len]),
    repairBefore1269_len]
  rfl

set_option maxHeartbeats 1200000 in
private theorem repairSubroutine_part2 (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s t6 : InteractionState) (H H_rem selectedEdges : List ℕ)
    (halves halves' : ℕ → List ℕ) (w w' : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score est' : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (hscore_cover : ∀ v : Fin n, v ≠ u →
      (∀ x ∈ halves u.val,
        let idx := s.machine.nm ((canonicalSampledBases n m).halfEdgeIdxBase + x)
        (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ v.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ v.val) →
      score v = if η * initialMaxDegree n G / 2 < |degree n ref.H v - degree n ref.live v| then 1 else 0)
    (ht6_pc : t6.machine.pc = 935) (ht6_hh : t6.machine.halted = false) (ht6_hd : t6.done = false)
    (ht6_G : t6.G = s.G) (ht6_nr0 : t6.machine.nr 0 = 0) (ht6_nr10 : t6.machine.nr 10 = u.val)
    (ht6_147 : t6.machine.nr 147 = s.machine.nr 137 + (halves u.val).length)
    (ht6_nr100 : ∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
      t6.machine.nr r = s.machine.nr r)
    (ht6_rr20 : t6.machine.rr 20 = (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹)
    (ht6_rr131 : t6.machine.rr 131 = budgetSamplingRate K m η (initialMaxDegree n G))
    (ht6_rr140 : t6.machine.rr 140 = 8 * initialMaxDegree n G)
    (ht6_rr141 : t6.machine.rr 141 = η * initialMaxDegree n G / 2)
    (hinv3 : SampledGraphInv (canonicalSampledBases n m) G (H_rem ++ selectedEdges) halves' w'
      t6.machine.nm t6.machine.rm)
    (hperm3 : H_rem.Perm (H.filter (fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)))
    (hw3_sel : ∀ j ∈ selectedEdges, w' j = (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹)
    (hw3_out : ∀ j ∉ selectedEdges, w' j = w j)
    (hsel_len : selectedEdges.length =
      (gapSelect (1 - budgetSamplingRate K m η (initialMaxDegree n G)) ω (s.history.2.2.length + 1) 0
        (incident ref.live u.val).length).length)
    (hsel_spec : ∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val)
    (hest'_eq : est' = (contract u true false (ω s.history.2.2.length) ref).estimated)
    (hest'_nonneg : ∀ v, 0 ≤ est' v)
    (hheap1_t6 : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 135) est' t6.machine.nm t6.machine.rm)
    (hheap_deg_t6 : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score t6.machine.nm t6.machine.rm)
    (hbuf_t6 : ∀ (i : ℕ) (hi : i < (halves u.val).length),
      t6.machine.nm (s.machine.nr 137 + i) = (halves u.val)[i]'hi)
    (ht6_nm_lo : ∀ addr, (canonicalSampledBases n m).edgeIdBase ≤ addr → addr < s.machine.nr 135 →
      t6.machine.nm addr = s.machine.nm addr)
    (ht6_rm_lo : ∀ addr, m ≤ addr → addr < s.machine.nr 135 →
      t6.machine.rm addr = s.machine.rm addr) :
    let d := (max 2 m).log2 + 1
    let len := (incident ref.live u.val).length
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    let bound34 := (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1
    ∃ k34 ≤ bound34,
      let t := (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)^[k34] t6
      let ref' := { ref with
        H := readOutput t.machine
        estimated := est' }
      SampledLoopInv K n m T η G t (H_rem ++ selectedEdges) halves' w' liveBool ref' ∧
      t.work = t6.work + k34 ∧
      t.history = t6.history ∧ t.outputs = t6.outputs ∧ t.message = t6.message := by
  dsimp only
  let P := sampledRefreshProgram K
  let b := canonicalSampledBases n m
  let d := (max 2 m).log2 + 1
  let width := 2 ^ d
  let stride := 2 * width
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let table := s.machine.nr 151
  let leaf := table + n
  let dense := leaf + stride
  let links := dense + m
  let arena := links + stride
  let counterHeapBase := arena + n * stride
  let degreeHeapBase := counterHeapBase + stride
  let worklistBase := degreeHeapBase + stride
  let posStart := worklistBase + (2 * m + 2)
  let gapScratchBase := posStart + (m + 2)
  let mask := incidentForestMask G d liveBool
  let xs := halves u.val
  let len := (incident ref.live u.val).length
  let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
  have hinv0 := hinv_base.inv
  have hdisj := canonicalSampledBases_disjoint n m
  have hcap_m : m < width := (le_max_right 2 m).trans_lt Nat.lt_log2_self
  have hcap_G : G.length ≤ width := hm.trans hcap_m.le
  have hle_n : n ≤ width := hdense.le.trans hcap_G
  have h119_le : s.machine.nr 119 ≤ table := hinv_base.dir_le.2
  have h119_eq : s.machine.nr 119 = b.halfEdgeIdxBase + 2 * m + n + 1 := hinv_base.dir_le.1
  have hbm_eq : b.m = m := rfl
  have hbn_eq : b.n = n := rfl
  have h113_s : s.machine.nr 113 = width := hinv_base.nr113
  have h114_s : s.machine.nr 114 = d := hinv_base.nr114
  have h117_s : s.machine.nr 117 = leaf := hinv_base.nr117
  have h118_s : s.machine.nr 118 = links := hinv_base.nr118
  have h120_s : s.machine.nr 120 = table := hinv_base.table_eq
  have h133_s : s.machine.nr 133 = 1 := hinv_base.nr133
  have h135_s : s.machine.nr 135 = counterHeapBase := hinv_base.nr135
  have h136_s : s.machine.nr 136 = degreeHeapBase := by
    have := hinv_base.nr136
    change s.machine.nr 136 = s.machine.nr 135 + stride at this
    rwa [h135_s] at this
  have h137_s : s.machine.nr 137 = worklistBase := by
    have := hinv_base.nr137
    change s.machine.nr 137 = s.machine.nr 136 + stride at this
    rwa [h136_s] at this
  have h153_s : s.machine.nr 153 = arena := hinv_base.nr153
  have hdisj_b : DisjointSampledBases b := hdisj
  have hb_edgeId_edgeU : b.edgeIdBase + m ≤ b.edgeUBase := hdisj_b.hedgeU
  have hb_edgeU_edgeV : b.edgeUBase + m ≤ b.edgeVBase := hdisj_b.hedgeV
  have hb_edgeV_half : b.edgeVBase + m ≤ b.halfEdgeIdxBase := hdisj_b.hhalfIdx
  have hb_prev_edgeId : b.prevHBase + (2 * m + 1) ≤ b.edgeIdBase := hdisj_b.hedgeId
  have hb_next_prev : b.nextHBase + (2 * m + 1) ≤ b.prevHBase := hdisj_b.hprevH
  have hb_head_next : b.headHBase + n ≤ b.nextHBase := hdisj_b.hnextH
  have hb_deg_head : b.degHBase + n ≤ b.headHBase := hdisj_b.hheadH
  have hb_half_table : b.halfEdgeIdxBase + 2 * m + n + 1 ≤ table := by linarith [h119_eq, h119_le]
  have hb_edgeId_table : b.edgeIdBase ≤ table := by omega
  have htable_le_leaf : table + n = leaf := rfl
  have hleaf_le_links : leaf + stride ≤ links := by dsimp [links, dense]; omega
  have hlinks_le_ch : links + stride ≤ counterHeapBase := by dsimp [counterHeapBase, arena]; omega
  have hch_le_deg : counterHeapBase + stride = degreeHeapBase := rfl
  have hdeg_le_wl : degreeHeapBase + stride = worklistBase := rfl
  have hwl_le_pos : worklistBase + (2 * m + 2) = posStart := rfl
  have hpos_le_gap : posStart + (m + 2) = gapScratchBase := rfl
  have hstride_def : stride = 2 * width := rfl
  have htree_end_ch (v : Fin n) : vertexTreeBase arena d v.val + 2 ^ (d + 1) ≤ counterHeapBase :=
    (vertexTreeBase_end_le arena d n v.val v.isLt).trans_eq rfl
  have htab_s : ∀ j < n, s.machine.nm (table + j) = vertexTreeBase arena d j := by
    intro j hj; have := hinv_base.table_ptrs j hj
    change s.machine.nm (table + j) = vertexTreeBase (s.machine.nr 153) d j at this
    rwa [h153_s] at this
  have hlinks_s : ∀ x < 2 ^ d * 2, s.machine.nm (links + x) = x / 2 := by
    intro x hx; have := hinv_base.links_ok x hx
    change s.machine.nm (s.machine.nr 118 + x) = x / 2 at this
    rwa [h118_s] at this
  have hfor_s : ∀ v : Fin n, ValidActiveTree s.machine.rm (vertexTreeBase arena d v.val) (mask v.val) d 1 := by
    intro v; have := hinv_base.forest_inv.tree v.val v.isLt
    change ValidActiveTree s.machine.rm (vertexTreeBase (s.machine.nr 153) d v.val) (mask v.val) d 1 at this
    rwa [h153_s] at this
  have hselEdges_nd : selectedEdges.Nodup := (List.nodup_append.mp hinv3.nodupH).2.1
  have hselEdges_inc : ∀ idx ∈ selectedEdges,
      idx < G.length ∧ (let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) :=
    fun idx h => ⟨(hsel_spec idx h).1, (hsel_spec idx h).2.2⟩
  -- Step 7: refreshPostCode (334 instrs at 935 -> 1269)

  let H' := H_rem ++ selectedEdges
  have hw'_eq : ∀ j ∈ H', w' j = p⁻¹ := by
    intro j hj
    rcases List.mem_append.mp hj with hr | hs
    · have hnotin : j ∉ selectedEdges := by
        intro hs'
        have hdis := (List.nodup_append.mp hinv3.nodupH).2.2
        exact hdis j hr j hs' rfl
      have hjH : j ∈ H := (List.mem_filter.mp (hperm3.mem_iff.mp hr)).1
      exact (hw3_out j hnotin).trans (hinv_base.weights j hjH)
    · exact hw3_sel j hs
  let a6 : ArithmeticState := { t6.machine with pc := 0 }
  have ha6_nm : a6.nm = t6.machine.nm := rfl
  have ha6_rm : a6.rm = t6.machine.rm := rfl
  have ha6_nr100 : ∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
      a6.nr r = s.machine.nr r := ht6_nr100
  have ha6_147 : a6.nr 147 = worklistBase + xs.length := ht6_147.trans (by rw [h137_s])
  have ha6_nm_lo : ∀ addr, b.edgeIdBase ≤ addr → addr < counterHeapBase → a6.nm addr = s.machine.nm addr := by
    intro addr h0 h1; exact ht6_nm_lo addr h0 (by rwa [h135_s])
  have ha6_rm_lo : ∀ addr, m ≤ addr → addr < counterHeapBase → a6.rm addr = s.machine.rm addr := by
    intro addr h0 h1; exact ht6_rm_lo addr h0 (by rwa [h135_s])
  have ha6_inv : SampledGraphInv b G H' halves' w' a6.nm a6.rm := hinv3
  have ha6_tab_ptrs (v : Fin n) : a6.nm (table + v.val) = vertexTreeBase arena d v.val := by
    have hlt_ch : table + v.val < counterHeapBase := by
      dsimp [table, leaf, dense, links, arena, counterHeapBase, stride, width]; omega
    have hge_id : b.edgeIdBase ≤ table + v.val := by
      dsimp [table] at hb_half_table ⊢; omega
    exact (ha6_nm_lo (table + v.val) hge_id hlt_ch).trans (htab_s v.val v.isLt)
  have ha6_degG (v : Fin n) : a6.rm (a6.nm (table + v.val) + 1) = degree n ref.live v := by
    rw [ha6_tab_ptrs v]
    have htree_end := vertexTreeBase_end_le arena d n v.val v.isLt
    have hv_valid : ValidActiveTree a6.rm (vertexTreeBase arena d v.val) (mask v.val) d 1 := by
      apply ValidActiveTree.of_agree_below d 1 (hfor_s v)
      intro x hx
      have hx' : x < 2 ^ (d + 1) := by rw [pow_succ]; exact hx
      have hlt_ch : vertexTreeBase arena d v.val + x < counterHeapBase := by
        dsimp [counterHeapBase, stride, width] at htree_end ⊢; omega
      have hm_lo : m ≤ vertexTreeBase arena d v.val + x := by
        dsimp [vertexTreeBase, arena, links, dense, leaf, table, stride, width]; omega
      exact ha6_rm_lo _ hm_lo hlt_ch
    exact activeLeaves_live_degree n d G ref.live liveBool a6.rm (vertexTreeBase arena d v.val)
      hg hw hcap_G hinv_base.live_sub (hinv_base.live_sub ▸ filter_getD_sublist G liveBool) v hv_valid
  let degH' : Fin n → ℝ := fun v => degree n (readOutput a6) v
  let degG : Fin n → ℝ := fun v => degree n ref.live v
  have ha6_count (v : Fin n) : a6.nm (b.degHBase + v.val) < 2 ^ (d + 1) ∧
      (a6.nm (b.degHBase + v.val) : ℝ) * p⁻¹ = degH' v := by
    have hdeg_eq : a6.nm (b.degHBase + v.val) = (halves' v.val).length := hinv3.deg_eq v.val v.isLt
    have hbd : (halves' v.val).length ≤ 2 * m := halves_length_lt_pow hinv3 ⟨v.val, v.isLt⟩
    have hpow : 2 ^ d = width := rfl
    refine ⟨?_, ?_⟩
    · rw [hdeg_eq, pow_succ']; omega
    · exact (packed_sampled_degree b G H' halves' w' a6 v p⁻¹ hinv3 hw'_eq).symm
  have ha6_sepDeg : ∀ v : Fin n, b.degHBase + v.val < degreeHeapBase := by
    intro v
    have := v.isLt
    dsimp [table, leaf, dense, links, arena, counterHeapBase, degreeHeapBase, stride, width] at hb_half_table ⊢
    omega
  have ha6_sepTab : ∀ v : Fin n, table + v.val < degreeHeapBase ∧ a6.nm (table + v.val) + 1 < degreeHeapBase := by
    intro v
    rw [ha6_tab_ptrs v]
    have htree_ch := htree_end_ch v
    have hhp : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
    have := v.isLt
    exact ⟨by omega, by omega⟩
  have ha6_links : ∀ x < 2 ^ d * 2, a6.nm (links + x) = x / 2 := by
    intro x hx
    have hlt_ch : links + x < counterHeapBase := by change x < width * 2 at hx; omega
    have hge_id : b.edgeIdBase ≤ links + x := by omega
    exact (ha6_nm_lo _ hge_id hlt_ch).trans (hlinks_s x hx)
  have ha6_work : degreeHeapBase + 2 * 2 ^ d ≤ worklistBase := by
    change degreeHeapBase + 2 * width ≤ worklistBase; omega
  have ha6_edge_old : ∀ i, worklistBase ≤ i → i < worklistBase + xs.length →
      let h := a6.nm i
      let idx := a6.nm (b.halfEdgeIdxBase + h)
      ∃ (_ : idx < G.length),
        a6.nm (b.edgeUBase + idx) = G[idx].u ∧ a6.nm (b.edgeVBase + idx) = G[idx].v ∧
        G[idx].u < n ∧ G[idx].v < n ∧
        b.halfEdgeIdxBase + h < degreeHeapBase ∧
        b.edgeUBase + idx < degreeHeapBase ∧
        b.edgeVBase + idx < degreeHeapBase := by
    intro i hi1 hi2
    have hi_lt : i - worklistBase < (halves u.val).length := by dsimp only [xs] at hi2; omega
    have hnm_i : a6.nm i = xs[i - worklistBase]'hi_lt := by
      have := hbuf_t6 (i - worklistBase) hi_lt
      rw [h137_s] at this
      rwa [show worklistBase + (i - worklistBase) = i by omega] at this
    have hmem_h : a6.nm i ∈ halves u.val := by rw [hnm_i]; exact List.getElem_mem hi_lt
    obtain ⟨idx, hlt, _, hnm_idx, _⟩ := validHalfFor_mem_graph hinv0 u hmem_h
    have hxb : a6.nm i < 2 * m + 1 := (sampledGraph_half_bound hinv0 u.isLt hmem_h).2
    have hlt_ch_idx : b.halfEdgeIdxBase + a6.nm i < counterHeapBase := by omega
    have hge_id_idx : b.edgeIdBase ≤ b.halfEdgeIdxBase + a6.nm i := by omega
    have ha6_idx : a6.nm (b.halfEdgeIdxBase + a6.nm i) = idx :=
      (ha6_nm_lo _ hge_id_idx hlt_ch_idx).trans hnm_idx
    dsimp only
    rw [ha6_idx]
    have het := hinv3.edge_tables idx hlt
    have hvg := hg.2 _ (List.getElem_mem hlt)
    have hlt_chU : b.edgeUBase + idx < counterHeapBase := by
      have := hlt.trans_le hm; omega
    have hlt_chV : b.edgeVBase + idx < counterHeapBase := by
      have := hlt.trans_le hm; omega
    refine ⟨hlt, het.2.1, het.2.2.1, hvg.1, hvg.2.1, by omega, by omega, by omega⟩
  have ha6_list_new : ∀ x ∈ halves' u.val,
      let idx := a6.nm (b.halfEdgeIdxBase + x)
      0 < x ∧ b.nextHBase + x < degreeHeapBase ∧ a6.nm (b.nextHBase + x) = listNext (halves' u.val) x ∧
      ∃ (_ : idx < G.length),
        a6.nm (b.edgeUBase + idx) = G[idx].u ∧ a6.nm (b.edgeVBase + idx) = G[idx].v ∧
        G[idx].u < n ∧ G[idx].v < n ∧
        b.halfEdgeIdxBase + x < degreeHeapBase ∧
        b.edgeUBase + idx < degreeHeapBase ∧
        b.edgeVBase + idx < degreeHeapBase := by
    intro x hx
    have hx_half := hinv3.half_inv u.val u.isLt
    have hxb : 0 < x ∧ x < 2 * m + 1 := sampledGraph_half_bound hinv3 u.isLt hx
    obtain ⟨idx, hlt, _, hnm_idx, _⟩ := validHalfFor_mem_graph hinv3 u hx
    have het := hinv3.edge_tables idx hlt
    have hvg := hg.2 _ (List.getElem_mem hlt)
    have hlt_m : idx < m := hlt.trans_le hm
    dsimp only
    rw [hnm_idx]
    exact ⟨hxb.1, by omega, hx_half.next_eq x hx, hlt, het.2.1, het.2.2.1,
      hvg.1, hvg.2.1, by omega, by omega, by omega⟩
  have ha6_heap_deg : MaxHeapInv n (2 ^ d) degreeHeapBase score a6.nm a6.rm := by
    rw [← h136_s]; exact hheap_deg_t6
  have ha6_cover : ∀ v : Fin n,
      score v = (if η * Δ / 2 < |degH' v - degG v| then (1 : ℝ) else 0) ∨
      v = u ∨
      (∃ i, worklistBase ≤ i ∧ i < worklistBase + xs.length ∧
        let idx := a6.nm (b.halfEdgeIdxBase + a6.nm i)
        (G.getD idx ⟨0, 0, 0, 0⟩).u = v.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = v.val) ∨
      (∃ x ∈ halves' u.val,
        let idx := a6.nm (b.halfEdgeIdxBase + x)
        (G.getD idx ⟨0, 0, 0, 0⟩).u = v.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = v.val) := by
    intro v
    by_cases hvu : v = u
    · exact Or.inr (Or.inl hvu)
    · by_cases hold : ∃ x ∈ halves u.val,
          let idx := s.machine.nm (b.halfEdgeIdxBase + x)
          (G.getD idx ⟨0, 0, 0, 0⟩).u = v.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = v.val
      · obtain ⟨x, hx, hxv⟩ := hold
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        refine Or.inr (Or.inr (Or.inl ⟨worklistBase + j, by omega, by dsimp only [xs]; omega, ?_⟩))
        have hnm_buf : a6.nm (worklistBase + j) = (halves u.val)[j]'hj := by
          have := hbuf_t6 j hj; rwa [h137_s] at this
        have hxb : (halves u.val)[j]'hj < 2 * m + 1 :=
          (sampledGraph_half_bound hinv0 u.isLt hx).2
        have hlt_ch2 : b.halfEdgeIdxBase + (halves u.val)[j]'hj < counterHeapBase := by omega
        have hnm_e : a6.nm (b.halfEdgeIdxBase + a6.nm (worklistBase + j)) =
            s.machine.nm (b.halfEdgeIdxBase + (halves u.val)[j]'hj) := by
          rw [hnm_buf]
          exact ha6_nm_lo _ (by omega) hlt_ch2
        simpa [hnm_e] using hxv
      · by_cases hnew : ∃ x ∈ halves' u.val,
            let idx := a6.nm (b.halfEdgeIdxBase + x)
            (G.getD idx ⟨0, 0, 0, 0⟩).u = v.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = v.val
        · exact Or.inr (Or.inr (Or.inr hnew))
        · push Not at hold hnew
          left
          rw [hscore_cover v hvu (fun x hx => by simpa [b, not_or] using hold x hx)]
          have hlen_vv : (halves' v.val).length = (halves v.val).length :=
            degree_after_refresh_eq_of_not_adj hinv0 hinv3 ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩
              (by simp [Fin.ext_iff]; exact Fin.val_ne_of_ne hvu)
              (List.Perm.refl _) hperm3 hselEdges_inc
              (fun x hx => by simpa [b, not_or] using hold x hx)
              (fun x hx => by simpa [b, not_or] using hnew x hx)
          have hdeg_same : degH' v = degree n ref.H v := by
            have h1 : degree n (readOutput a6) v = (halves' v.val).length * p⁻¹ :=
              (degree_readOutput_eq_halves_mul hinv3 v p⁻¹ hw'_eq).symm
            have h2 : degree n ref.H v = (halves v.val).length * p⁻¹ := by
              have h2' := (degree_readOutput_eq_halves_mul hinv0 v p⁻¹ hinv_base.weights).symm
              rw [hinv_base.ro_eq] at h2'
              exact h2'
            dsimp only [degH']
            rw [h1, hlen_vv, ← h2]
          rw [hdeg_same]
  have ha6_0 : a6.nr 0 = 0 := ht6_nr0
  have ha6_head_new : a6.nm (b.headHBase + u.val) = (halves' u.val).headD 0 :=
    (hinv3.half_inv u.val u.isLt).head_eq
  have ha6_head_b : b.headHBase + u.val < degreeHeapBase := by
    have := u.isLt
    dsimp [table, leaf, dense, links, arena, counterHeapBase, degreeHeapBase, stride, width] at hb_half_table ⊢
    omega
  have hpost := refreshPostCode_correct a6 G d b.degHBase b.headHBase b.nextHBase b.edgeUBase b.edgeVBase
    b.halfEdgeIdxBase links table degreeHeapBase worklistBase xs.length u (halves' u.val) p⁻¹
    (η * Δ / 2) degH' degG score rfl ht6_hh hle_n
    ha6_0 ht6_nr10
    ((ha6_nr100 103 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.bases.hdegH)
    ((ha6_nr100 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.bases.hheadH)
    ((ha6_nr100 105 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.bases.hnextH)
    ((ha6_nr100 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.bases.hedgeU)
    ((ha6_nr100 109 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.bases.hedgeV)
    ((ha6_nr100 110 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.bases.hhalfIdx)
    ((ha6_nr100 113 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h113_s)
    ((ha6_nr100 114 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h114_s)
    ((ha6_nr100 118 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h118_s)
    ((ha6_nr100 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h120_s)
    ((ha6_nr100 133 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h133_s)
    ((ha6_nr100 136 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h136_s)
    ((ha6_nr100 137 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h137_s)
    ha6_147 ht6_rr20 ht6_rr141
    ha6_sepDeg ha6_sepTab ha6_count ha6_degG ha6_links
    (by dsimp [links, dense, leaf, table, stride, width] at hb_half_table ⊢; omega)
    ha6_work ha6_edge_old ha6_head_new ha6_head_b
    (hinv3.half_inv u.val u.isLt).nodup ha6_list_new ha6_heap_deg ha6_cover
  obtain ⟨k4, hk4, pc4, hh4, hheap4, nr4, rr4, hframe4⟩ := hpost
  have hpl5 := placed_online_iterate (repairBefore935 K) repairSuffix935 refreshPostCode n m 0 T k4 η G true S ω t6 a6 ht6_hd hh4
  rw [repair_placed935, repairBefore935_len, arithmeticAt_pc_zero_eq 935 t6.machine ht6_pc] at hpl5
  let m7 := (arithmeticStep refreshPostCode)^[k4] a6
  let t7 : InteractionState := { t6 with machine := arithmeticAt 935 m7, work := t6.work + k4 }
  have ht7_step : (onlineStep P n m 0 T η G true S ω)^[k4] t6 = t7 := hpl5
  have ht7_pc : t7.machine.pc = 1269 := by change 935 + m7.pc = 1269; rw [pc4]
  -- Step 8: 1 step jump 532 (1269 -> 532)
  have hget1269 : P[1269]? = some (.core (.jump 532)) := repair_get1269 K
  have ht7_hh : t7.machine.halted = false := hh4
  have ht7_hd : t7.done = false := ht6_hd
  let t8 : InteractionState := { t7 with machine := { t7.machine with pc := 532 }, work := t7.work + 1 }
  have ht8_step : onlineStep P n m 0 T η G true S ω t7 = t8 := by
    simp [P, onlineStep, ht7_hh, ht7_hd, ht7_pc, hget1269, arithmeticStep, t8]
  have hcomp : (onlineStep P n m 0 T η G true S ω)^[1 + k4] t6 = t8 := by
    rw [Function.iterate_add_apply, Function.iterate_one, ht7_step, ht8_step]
  -- Bound lengths and assemble all postconditions
  have hhalves'_len : (halves' u.val).length = selected.length := by
    have he := halves_after_refresh_length hinv3 ⟨u.val, u.isLt⟩ (List.Perm.refl _) hselEdges_nd
      (fun idx hr => of_decide_eq_true (List.mem_filter.mp (hperm3.mem_iff.mp hr)).2) hselEdges_inc
    exact he.trans hsel_len
  have hk_bound : 1 + k4 ≤
      ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32 +
        (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * ((halves u.val).length + selected.length) + 6) + 1 := by
    dsimp only [xs] at hk4
    rw [hhalves'_len] at hk4; omega
  refine ⟨1 + k4, hk_bound, ?_⟩
  have ht8_nm : ∀ addr, addr < degreeHeapBase ∨ degreeHeapBase + 2 * 2 ^ d ≤ addr →
      t8.machine.nm addr = a6.nm addr ∧ t8.machine.rm addr = a6.rm addr := by
    intro addr haddr
    exact hframe4 addr haddr
  have ht8_nr : ∀ r, (r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) →
      r ≠ 14 → r ≠ 144 → r ≠ 148 → r ≠ 149 → t8.machine.nr r = a6.nr r := by
    intro r hr h14 h144 h148 h149
    exact nr4 r hr h14 h144 h148 h149
  have ht8_nr100 : ∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 148 → r ≠ 149 → r ≠ 150 →
      t8.machine.nr r = s.machine.nr r := by
    intro r hr h144 h145 h146 h147 h148 h149 h150
    rw [ht8_nr r (Or.inr ⟨by omega, Or.inr (by omega)⟩) (by omega) h144 h148 h149]
    exact ha6_nr100 r hr h144 h145 h146 h147 h150
  have ht8_inv : SampledGraphInv b G H' halves' w' t8.machine.nm t8.machine.rm := by
    apply sampledGraphInv_congr_below hdisj ha6_inv
    · intro addr ha
      change addr < b.halfEdgeIdxBase + (2 * b.m + 1) at ha
      rw [hbm_eq] at ha
      have hlt : addr < degreeHeapBase := by omega
      exact (ht8_nm addr (Or.inl hlt)).1
    · intro addr ha
      rw [hbm_eq] at ha
      have hlt : addr < degreeHeapBase := by omega
      exact (ht8_nm addr (Or.inl hlt)).2
  have hro_t8 : readOutput t8.machine = readOutput a6 := by
    rw [sampledGraph_readOutput ht8_inv, sampledGraph_readOutput ha6_inv]
  let ref' := { ref with H := readOutput t8.machine, estimated := est' }
  have hscore_t8 : (fun v : Fin n => if η * Δ / 2 < |degH' v - degG v| then (1 : ℝ) else 0) =
      degreeViolationScore ref' η Δ := by
    funext v
    dsimp only [degreeViolationScore, ref', degH', degG]
    rw [hro_t8]
  rw [hcomp]
  refine ⟨?_, by dsimp only [t8, t7]; omega, rfl, rfl, rfl⟩
  · refine ⟨⟨rfl, hh4, ht6_hd, ht8_inv, hw'_eq, ?_, rfl, ?_, hinv_base.live_sub,
      hinv_base.liveBool_hi, hinv_base.liveBool_spec, hinv_base.pending_empty, hinv_base.stopped_false,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact (ht8_nr100 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by first
            | exact hinv_base.bases.hSlotIdx | exact hinv_base.bases.hhSlot1
            | exact hinv_base.bases.hdegH | exact hinv_base.bases.hheadH
            | exact hinv_base.bases.hnextH | exact hinv_base.bases.hprevH
            | exact hinv_base.bases.hedgeId | exact hinv_base.bases.hedgeU
            | exact hinv_base.bases.hedgeV | exact hinv_base.bases.hhalfIdx)
    · exact (rfl : t8.G = t6.G).trans (ht6_G.trans hinv_base.live_eq)
    · exact hest'_nonneg
    · constructor
      · rw [ht8_nr100 119 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h119_eq
      · rw [ht8_nr100 119 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h119_le
    · intro j hj
      rw [ht8_nr100 119 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hd := hinv_base.dir_map j hj
      have hlt_ch : s.machine.nr 119 + G[j].id < counterHeapBase := by
        have := hd.2; dsimp [table, leaf, dense, links, arena, counterHeapBase, stride, width] at this ⊢; omega
      have hlt_deg : s.machine.nr 119 + G[j].id < degreeHeapBase := by
        dsimp [degreeHeapBase, counterHeapBase, stride, width] at hlt_ch ⊢; omega
      have hge_id : b.edgeIdBase ≤ s.machine.nr 119 + G[j].id := by
        dsimp [table] at hb_half_table ⊢; omega
      rw [(ht8_nm _ (Or.inl hlt_deg)).1, ha6_nm_lo _ hge_id hlt_ch]
      exact hd
    · rw [ht8_nr100 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.table_eq
    · exact (ht8_nr 0 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans ha6_0
    · exact (ht8_nr100 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.nr100
    · exact (ht8_nr100 111 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.nr111
    · exact (ht8_nr100 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.nr112
    · exact (ht8_nr100 113 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.nr113
    · exact (ht8_nr100 114 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.nr114
    · rw [ht8_nr100 117 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr117
    · rw [ht8_nr100 118 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr118
    · rw [ht8_nr100 121 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr121
    · rw [ht8_nr100 122 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr122
    · exact (ht8_nr100 133 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.nr133
    · exact (ht8_nr100 134 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv_base.nr134
    · rw [ht8_nr100 135 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr135
    · rw [ht8_nr100 136 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 135 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr136
    · rw [ht8_nr100 137 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 136 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr137
    · rw [ht8_nr100 138 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 137 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr138
    · rw [ht8_nr100 139 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 138 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr139
    · rw [ht8_nr100 140 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 135 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr140
    · rw [ht8_nr100 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 136 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr141
    · rw [ht8_nr100 153 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr153
    · rw [ht8_nr100 156 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 135 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hinv_base.nr156
    · exact (rr4 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht6_rr20
    · exact (rr4 131 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht6_rr131
    · exact (rr4 140 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht6_rr140
    · exact (rr4 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht6_rr141
    · intro j hj
      rw [ht8_nr100 151 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 153 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hlt : table + j < degreeHeapBase := by omega
      have hge_id : b.edgeIdBase ≤ table + j := by omega
      have hlt_ch : table + j < counterHeapBase := by omega
      rw [(ht8_nm _ (Or.inl hlt)).1, ha6_nm_lo _ hge_id hlt_ch, h153_s]
      exact htab_s j hj
    · intro x hx
      rw [ht8_nr100 118 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      change x < width * 2 at hx
      have hlt : s.machine.nr 118 + x < degreeHeapBase := by rw [h118_s]; omega
      have hge_id : b.edgeIdBase ≤ s.machine.nr 118 + x := by rw [h118_s]; omega
      have hlt_ch : s.machine.nr 118 + x < counterHeapBase := by rw [h118_s]; omega
      rw [(ht8_nm _ (Or.inl hlt)).1, ha6_nm_lo _ hge_id hlt_ch, h118_s]
      exact hlinks_s x hx
    · intro j hj
      rw [ht8_nr100 117 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht8_nr100 121 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hj_lt : j < width := hj.trans_le hcap_G
      have h121_s : s.machine.nr 121 = leaf + stride := hinv_base.nr121
      have hw1 : s.machine.nr 117 + (width + j) < counterHeapBase := by rw [h117_s]; omega
      have hw2 : s.machine.nr 121 + j < counterHeapBase := by rw [h121_s]; omega
      have hg1 : b.edgeIdBase ≤ s.machine.nr 117 + (width + j) := by rw [h117_s]; omega
      have hg2 : b.edgeIdBase ≤ s.machine.nr 121 + j := by rw [h121_s]; omega
      have hd1' : s.machine.nr 117 + (width + j) < degreeHeapBase := by rw [h117_s]; omega
      have hd2' : s.machine.nr 121 + j < degreeHeapBase := by rw [h121_s]; omega
      constructor
      · rw [(ht8_nm _ (Or.inl hd1')).1, ha6_nm_lo _ hg1 hw1]
        exact (hinv_base.leaves_ok j hj).1
      · rw [(ht8_nm _ (Or.inl hd2')).1, ha6_nm_lo _ hg2 hw2]
        exact (hinv_base.leaves_ok j hj).2
    · rw [ht8_nr100 153 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      refine ⟨fun w hw => ?_, fun w hw l hlo hhi hact x hx => ?_⟩
      · apply ValidActiveTree.of_agree_below d 1 (hinv_base.forest_inv.tree w hw)
        intro x hx
        have htree_ch := htree_end_ch ⟨w, hw⟩
        have hx' : x < 2 ^ (d + 1) := by rw [pow_succ']; change x < 2 ^ d * 2 at hx; omega
        have hlt_ch : vertexTreeBase arena d w + x < counterHeapBase := by dsimp only at htree_ch; omega
        have hlt_deg : vertexTreeBase arena d w + x < degreeHeapBase := by omega
        have hm_lo : m ≤ vertexTreeBase arena d w + x := by
          have : arena ≤ vertexTreeBase arena d w := Nat.le_add_right _ _
          have : links + stride ≤ arena := le_rfl
          have : dense + m ≤ links := le_rfl
          omega
        change t8.machine.rm (vertexTreeBase (s.machine.nr 153) d w + x) =
          s.machine.rm (vertexTreeBase (s.machine.nr 153) d w + x)
        rw [h153_s, (ht8_nm _ (Or.inl hlt_deg)).2, ha6_rm_lo _ hm_lo hlt_ch]
      · have hxp : x < 2 ^ d * 2 := (heapUpdatePath_le hx).trans_lt hhi
        have htree_ch := htree_end_ch ⟨w, hw⟩
        have hlt_ch : vertexTreeBase arena d w + x < counterHeapBase := by
          have : 2 ^ d * 2 = 2 ^ (d + 1) := (pow_succ 2 d).symm
          dsimp only at htree_ch; omega
        have hlt_deg : vertexTreeBase arena d w + x < degreeHeapBase := by omega
        have hge_id : b.edgeIdBase ≤ vertexTreeBase arena d w + x := by
          have : arena ≤ vertexTreeBase arena d w := Nat.le_add_right _ _
          have : table ≤ arena := by omega
          omega
        have hpar : s.machine.nm (vertexTreeBase arena d w + x) = x / 2 := by
          have hpar0 := hinv_base.forest_inv.parents w hw l hlo hhi hact x hx
          change s.machine.nm (vertexTreeBase (s.machine.nr 153) d w + x) = x / 2 at hpar0
          rwa [h153_s] at hpar0
        rw [h153_s, (ht8_nm _ (Or.inl hlt_deg)).1, ha6_nm_lo _ hge_id hlt_ch]
        exact hpar
    · rw [ht8_nr100 135 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      intro j hj
      have hlt_deg : counterHeapBase + j < degreeHeapBase := by
        change j < 2 * width at hj; omega
      rw [h135_s, (ht8_nm _ (Or.inl hlt_deg)).1, (ht8_nm _ (Or.inl hlt_deg)).2, ← h135_s]
      exact hheap1_t6 j hj
    · rw [ht8_nr100 136 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      have ht8_nm_eq : t8.machine.nm = ((arithmeticStep refreshPostCode)^[k4] a6).nm := rfl
      have ht8_rm_eq : t8.machine.rm = ((arithmeticStep refreshPostCode)^[k4] a6).rm := rfl
      rw [h136_s, ht8_nm_eq, ht8_rm_eq, ← hscore_t8]
      exact hheap4

end AdaptiveRefresh.Main.RAMImplementation

end

set_option maxHeartbeats 3000000 in
theorem solution : (type_of% (@AdaptiveRefresh.Main.RAMImplementation.activeLeaves_live_degree)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.refresh_get_249)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.removeIncidentKernel_correct)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.repairBefore684_len)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_length)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part2)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.repair_get934)) :=
  ⟨@AdaptiveRefresh.Main.RAMImplementation.activeLeaves_live_degree,
    @AdaptiveRefresh.Main.RAMImplementation.refresh_get_249,
    @AdaptiveRefresh.Main.RAMImplementation.removeIncidentKernel_correct,
    @AdaptiveRefresh.Main.RAMImplementation.repairBefore684_len,
    @AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_length,
    @AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part2,
    @AdaptiveRefresh.Main.RAMImplementation.repair_get934⟩


