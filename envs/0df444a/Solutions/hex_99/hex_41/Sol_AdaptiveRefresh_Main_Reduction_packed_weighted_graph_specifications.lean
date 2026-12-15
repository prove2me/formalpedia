-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.packed_weighted_graph_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:19:52.642492+00:00
-- url     : https://prove2.me/submissions/87296590-691e-4ce7-af90-b99102ad33f9

import Definitions.hex_1a.hex_23.Def_AdaptiveRefresh_Main_Reduction_PackedWeightedGraph

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

open private packedInsertState packedInsertNatural from Definitions.hex_1a.hex_23.Def_AdaptiveRefresh_Main_Reduction_PackedWeightedGraph

namespace AdaptiveRefresh.Main.Reduction

theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

theorem exactDeleteMemory_count (nm : ℕ → ℕ) (base id : ℕ) :
    exactDeleteMemory nm base id 0 = nm 0 - 1 := by
  simp [exactDeleteMemory]

theorem exactDeleteMemory_output_cells (nm : ℕ → ℕ) (base id j k field : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1)
    (hj : j < nm 0) (hk : k < nm 0 - 1) (hf : field < 3) :
    exactDeleteMemory nm base id (3*k + 1 + field) =
      nm (3 * (if k = j then nm 0 - 1 else k) + 1 + field) := by
  have hz : 3*k + 1 + field ≠ 0 := by omega
  have hsep (moved : ℕ) : 3*k + 1 + field ≠ base + moved := by omega
  have hd (moved : ℕ) : base + moved ≠ 3*k + 1 + field := (hsep moved).symm
  simp only [exactDeleteMemory, hpos, Nat.add_sub_cancel, exactOutputHead_eq,
    Function.update_apply, Ne.symm hz, if_false, hd]
  by_cases hkj : k = j
  · subst k
    have hfield : field = 0 ∨ field = 1 ∨ field = 2 := by omega
    rcases hfield with rfl | rfl | rfl <;> simp <;> omega
  · have h0 : 3*j + 1 ≠ 3*k + 1 + field := by omega
    have h1 : 3*j + 1 + 1 ≠ 3*k + 1 + field := by omega
    have h2 : 3*j + 1 + 1 + 1 ≠ 3*k + 1 + field := by omega
    simp [hkj, h0.symm, h1.symm, h2.symm, hsep]

private def swapDeleteIndex (len slot i : ℕ) : ℕ :=
  if i = slot then len - 1 else i

private theorem swapDeleteIndex_in_range {len slot i : ℕ} (h : slot < len) (hi : i < len - 1) :
    swapDeleteIndex len slot i < len ∧ swapDeleteIndex len slot i ≠ slot := by
  unfold swapDeleteIndex
  split <;> omega

private theorem swapDeleteIndex_injective {len slot i j : ℕ}
    (hi : i < len - 1) (hj : j < len - 1)
    (h : swapDeleteIndex len slot i = swapDeleteIndex len slot j) : i = j := by
  unfold swapDeleteIndex at h
  split at h <;> split at h <;> omega

private theorem swapDeleteIndex_surjective {len slot j : ℕ}
    (hslot : slot < len) (hj : j < len) (hne : j ≠ slot) :
    ∃ i < len - 1, swapDeleteIndex len slot i = j := by
  by_cases hj' : j = len - 1
  · exact ⟨slot, by omega, by simp [swapDeleteIndex, hj']⟩
  · exact ⟨j, by omega, by simp [swapDeleteIndex, hne]⟩

theorem swapDelete_perm_filter (pre post : Graph) (slot id : ℕ)
    (hslot : slot < pre.length) (hId : (pre[slot]?).map Edge.id = some id)
    (hnd : (pre.map Edge.id).Nodup)
    (hlen : post.length = pre.length - 1)
    (hslots : ∀ i < post.length, post[i]? = pre[swapDeleteIndex pre.length slot i]?) :
    post.Perm (pre.filter (fun e => e.id ≠ id)) := by
  classical
  have hpre := List.Nodup.of_map Edge.id hnd
  have hmatch (j : ℕ) (hj : j < pre.length) : pre[j].id = id ↔ j = slot := by
    have hh : pre[slot].id = id := by simpa [List.getElem?_eq_getElem hslot] using hId
    rw [← hh]
    have hj' : j < (pre.map Edge.id).length := by simpa using hj
    have hs' : slot < (pre.map Edge.id).length := by simpa using hslot
    have he := hnd.getElem_inj_iff (i := j) (j := slot) (hi := hj') (hj := hs')
    simpa only [List.getElem_map] using he
  have hpost : post.Nodup := by
    apply List.nodup_iff_getElem?_ne_getElem?.mpr
    intro a b hab hb h
    have ha : a < post.length := hab.trans hb
    rw [hlen] at ha hb
    have ha' := (swapDeleteIndex_in_range hslot ha).1
    have hb' := (swapDeleteIndex_in_range hslot hb).1
    rw [hslots a (by rwa [hlen]), hslots b (by rwa [hlen]),
        List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb', Option.some.injEq] at h
    exact (Nat.ne_of_lt hab) (swapDeleteIndex_injective ha hb (hpre.getElem_inj_iff.mp h))
  apply (List.perm_ext_iff_of_nodup hpost (hpre.filter _)).mpr
  intro e
  constructor
  · intro he
    obtain ⟨i, he'⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp he'
    rw [hslots i hi] at he'
    have hk := swapDeleteIndex_in_range hslot (by rwa [← hlen] : i < pre.length - 1)
    rw [List.getElem?_eq_getElem hk.1, Option.some.injEq] at he'
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · rw [← he']
      exact List.getElem_mem hk.1
    · exact decide_eq_true (fun h => hk.2 ((hmatch _ hk.1).mp (he' ▸ h)))
  · intro he
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨hj', hval⟩ := List.getElem?_eq_some_iff.mp hj
    have hne' : j ≠ slot := by
      intro heq
      have hh : e.id ≠ id := of_decide_eq_true hne
      apply hh
      rw [← hval]
      exact (hmatch j hj').mpr heq
    obtain ⟨i, hi, hsource⟩ := swapDeleteIndex_surjective hslot hj' hne'
    exact List.mem_iff_getElem?.mpr ⟨i, by rw [hslots i (by rwa [hlen]), hsource, hj]⟩

theorem packedWeightedDelete_cost : packedWeightedDelete.length = 28 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem packedWeightedDelete_correct (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id : ℕ) :
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    final.nm = Function.update (exactDeleteMemory nm base id) (base + id) 0 ∧
      final.rm = Function.update rm (nm (base + id) - 1) (rm (nm 0 - 1)) ∧
      final.pc = 28 ∧ final.halted = false := by
  simp [Function.iterate_succ_apply', arithmeticStep, packedWeightedDelete, exactDeleteKernel,
    exactDeleteRegisters, exactDeleteMemory, exactOutputHead]

theorem packedWeightedDelete_readOutput (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id slot : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = slot + 1) (hslot : slot < nm 0) :
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    (readOutput final).length = nm 0 - 1 ∧
      ∀ i < nm 0 - 1, (readOutput final)[i]? =
        (readOutput initial)[if i = slot then nm 0 - 1 else i]? := by
  let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
  let final := (arithmeticStep packedWeightedDelete)^[28] initial
  change (readOutput final).length = nm 0 - 1 ∧
    ∀ i < nm 0 - 1, (readOutput final)[i]? =
      (readOutput initial)[if i = slot then nm 0 - 1 else i]?
  have hn : final.nm = Function.update (exactDeleteMemory nm base id) (base + id) 0 :=
    (packedWeightedDelete_correct nm rm base id).1
  have hr : final.rm = Function.update rm (nm (base + id) - 1) (rm (nm 0 - 1)) :=
    (packedWeightedDelete_correct nm rm base id).2.1
  have hLen : (Function.update (exactDeleteMemory nm base id) (base + id) 0) 0 =
      nm 0 - 1 := by
    rw [Function.update_of_ne (by omega), exactDeleteMemory_count]
  refine ⟨by simp [readOutput, hn, hLen], ?_⟩
  intro i hi
  let q := if i = slot then nm 0 - 1 else i
  have hq : q < nm 0 := by unfold q; split <;> omega
  change (readOutput final)[i]? = (readOutput initial)[q]?
  simp only [readOutput, hn, hr, hLen, initial, List.getElem?_map, List.getElem?_range,
    hi, hq, Option.map_some, Option.some.injEq]
  have hField (j : ℕ) (hj : j < 3) :
      Function.update (exactDeleteMemory nm base id) (base + id) 0 (3 * i + 1 + j) =
        nm (3 * q + 1 + j) := by
    rw [Function.update_of_ne (by omega)]
    exact exactDeleteMemory_output_cells nm base id slot i j hbase hpos hslot hi hj
  have h0 := hField 0 (by decide)
  have h1 := hField 1 (by decide)
  have h2 := hField 2 (by decide)
  simp only [Nat.add_zero] at h0
  rw [show 3*i+1+1 = 3*i+2 by omega, show 3*q+1+1 = 3*q+2 by omega] at h1
  rw [show 3*i+1+2 = 3*i+3 by omega, show 3*q+1+2 = 3*q+3 by omega] at h2
  have hw : Function.update rm (nm (base + id) - 1) (rm (nm 0 - 1)) i = rm q := by
    by_cases heq : i = slot <;> simp [hpos, Function.update_apply, q, heq]
  rw [h0, h1, h2, hw]

set_option maxHeartbeats 700000 in
theorem packedWeightedDelete_perm (s : ArithmeticState) (base id slot : ℕ)
    (hbase : 3 * s.nm 0 < base) (hpos : s.nm (base + id) = slot + 1)
    (hslot : slot < s.nm 0) (hId : ((readOutput s)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s).map Edge.id).Nodup) :
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := s.nm, rm := s.rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    (readOutput final).Perm ((readOutput s).filter fun e => e.id ≠ id) := by
  let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := s.nm, rm := s.rm}
  let final := (arithmeticStep packedWeightedDelete)^[28] initial
  change (readOutput final).Perm ((readOutput s).filter fun e => e.id ≠ id)
  have h : (readOutput final).length = s.nm 0 - 1 ∧
      ∀ i < s.nm 0 - 1, (readOutput final)[i]? =
        (readOutput s)[if i = slot then s.nm 0 - 1 else i]? :=
    packedWeightedDelete_readOutput s.nm s.rm base id slot hbase hpos hslot
  have hLen : (readOutput s).length = s.nm 0 := by simp [readOutput]
  refine swapDelete_perm_filter (readOutput s) (readOutput final) slot id
    (hLen.symm ▸ hslot) hId hnd (h.1.trans (congrArg (fun len => len - 1) hLen).symm) ?_
  intro i hi
  have hi' : i < s.nm 0 - 1 := h.1 ▸ hi
  change (readOutput final)[i]? =
    (readOutput s)[if i = slot then (readOutput s).length - 1 else i]?
  rw [hLen]
  exact h.2 i hi'

theorem packedWeightedInsert_cost : packedWeightedInsert.length = 14 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem packedWeightedInsert_correct (s : ArithmeticState) (base : ℕ) (e : Edge) :
    let final := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    final.nm = packedInsertNatural s.nm base e ∧
      final.rm = Function.update s.rm (s.nm 0) e.weight ∧
      final.pc = 14 ∧ final.halted = false := by
  simp [Function.iterate_succ_apply', arithmeticStep, packedWeightedInsert,
    packedInsertState, packedInsertNatural, exactOutputHead]

theorem packedWeightedInsert_readOutput (s : ArithmeticState) (base : ℕ) (e : Edge)
    (hBase : 3 * (s.nm 0 + 1) < base) :
    let final := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    readOutput final = readOutput s ++ [e] := by
  let f := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
  change readOutput f = readOutput s ++ [e]
  have hn : f.nm = packedInsertNatural s.nm base e := (packedWeightedInsert_correct s base e).1
  have hr : f.rm = Function.update s.rm (s.nm 0) e.weight :=
    (packedWeightedInsert_correct s base e).2.1
  have hLen : f.nm 0 = s.nm 0 + 1 := by simp [hn, packedInsertNatural]
  have hPrev (i : ℕ) (hi : i < s.nm 0) (j : ℕ) (hj : j < 3) :
      f.nm (3 * i + 1 + j) = s.nm (3 * i + 1 + j) := by
    rw [hn]
    unfold packedInsertNatural
    rw [exactOutputHead_eq]
    repeat rw [Function.update_of_ne (by omega)]
  have hNew :
      f.nm (3 * s.nm 0 + 1) = e.id ∧ f.nm (3 * s.nm 0 + 2) = e.u ∧
        f.nm (3 * s.nm 0 + 3) = e.v := by
    have hDict (j : ℕ) (hj : j < 3) : 3 * s.nm 0 + 1 + j ≠ base + e.id := by omega
    simp only [hn, packedInsertNatural, exactOutputHead_eq,
      show 3 * s.nm 0 + 2 = 3 * s.nm 0 + 1 + 1 by omega,
      show 3 * s.nm 0 + 3 = 3 * s.nm 0 + 1 + 1 + 1 by omega]
    have h0 := hDict 0 (by decide)
    have h1 := hDict 1 (by decide)
    have h2 := hDict 2 (by decide)
    simp only [Nat.add_zero] at h0
    rw [show 3 * s.nm 0 + 1 + 2 = 3 * s.nm 0 + 1 + 1 + 1 by omega] at h2
    simp [h0, h1, h2]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < s.nm 0
  · rw [List.getElem?_append_left (by simpa [readOutput] using hi)]
    have hSmaller : i < s.nm 0 + 1 := by omega
    simp only [readOutput, hLen, List.getElem?_map, List.getElem?_range, hSmaller, hi,
      Option.map_some, Option.some.injEq]
    have hW : f.rm i = s.rm i := by rw [hr, Function.update_of_ne (by omega)]
    have h0 := hPrev i hi 0 (by decide)
    have h1 := hPrev i hi 1 (by decide)
    have h2 := hPrev i hi 2 (by decide)
    simp only [Nat.add_zero] at h0
    rw [show 3 * i + 1 + 1 = 3 * i + 2 by omega] at h1
    rw [show 3 * i + 1 + 2 = 3 * i + 3 by omega] at h2
    rw [h0, h1, h2, hW]
  · have hGe : (readOutput s).length ≤ i := by simp [readOutput]; omega
    rw [List.getElem?_append_right hGe]
    by_cases heq : i = s.nm 0
    · subst i
      obtain ⟨h0, h1, h2⟩ := hNew
      cases e
      simp [readOutput, hLen, h0, h1, h2, hr]
    · have hNone : ¬ i < s.nm 0 + 1 := by omega
      have hTail : i - s.nm 0 ≠ 0 := by omega
      simp [readOutput, hLen, hNone, hTail]

theorem packedInsert_liveState (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base : ℕ) (hb : s.nr 2 = base) (e : Edge)
    (hid : s.nr 3 = e.id) (hu : s.nr 8 = e.u) (hv : s.nr 9 = e.v) (hw : s.rr 0 = e.weight)
    (hcap : 3*(s.nm 0+1) < base) :
    let f := (arithmeticStep packedWeightedInsert)^[14] s
    f.pc = 14 ∧ f.halted = false ∧ readOutput f = readOutput s ++ [e] ∧
    (∀ id, f.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)) ∧
    (∀ i, i ≤ 3 ∨ 11 < i → f.nr i = s.nr i) ∧ f.rr = s.rr := by
  let f := (arithmeticStep packedWeightedInsert)^[14] s
  have hc : f.pc = 14 ∧ f.halted = false ∧ f.nm = packedInsertNatural s.nm base e ∧
      f.rm = Function.update s.rm (s.nm 0) e.weight ∧
      (∀ i, i ≤ 3 ∨ 11 < i → f.nr i = s.nr i) ∧ f.rr = s.rr := by
    simp [f, packedWeightedInsert, Function.iterate_succ_apply', arithmeticStep, hp, hh,
      hz, h1, hb, hid, hu, hv, hw, packedInsertNatural, exactOutputHead]
    intro i hi
    simp [Function.update_apply]
    split_ifs <;> omega
  obtain ⟨hpc, hlive, hn, hr, hregs, hreal⟩ := hc
  refine ⟨hpc, hlive, ?_, ?_, hregs, hreal⟩
  · let g := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    have hg := packedWeightedInsert_correct s base e
    change readOutput f = _
    calc
      readOutput f = readOutput g := by
        unfold readOutput
        rw [hn, hr, show g.nm = _ from hg.1, show g.rm = _ from hg.2.1]
      _ = _ := packedWeightedInsert_readOutput s base e hcap
  · intro id
    change f.nm _ = _
    rw [hn]
    simp only [packedInsertNatural, exactOutputHead_eq, Function.update_apply]
    split_ifs <;> first | rfl | omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem packedDelete_liveState (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base id : ℕ) (hb : s.nr 2 = base)
    (hid : s.nr 3 = id) :
    let f := (arithmeticStep packedWeightedDelete)^[28] s
    f.pc = 28 ∧ f.halted = false ∧
      f.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0 ∧
      f.rm = Function.update s.rm (s.nm (base+id)-1) (s.rm (s.nm 0-1)) ∧
      (∀ i, i ≤ 3 ∨ 19 < i → f.nr i = s.nr i) := by
  simp [packedWeightedDelete, exactDeleteKernel, Function.iterate_succ_apply',
    arithmeticStep, exactDeleteMemory, exactOutputHead, hp, hh, hz, h1, hb, hid]
  intro i hi
  simp only [
    Function.update_of_ne (show i ≠ 4 by omega),
    Function.update_of_ne (show i ≠ 5 by omega),
    Function.update_of_ne (show i ≠ 6 by omega),
    Function.update_of_ne (show i ≠ 7 by omega),
    Function.update_of_ne (show i ≠ 8 by omega),
    Function.update_of_ne (show i ≠ 9 by omega),
    Function.update_of_ne (show i ≠ 10 by omega),
    Function.update_of_ne (show i ≠ 11 by omega),
    Function.update_of_ne (show i ≠ 12 by omega),
    Function.update_of_ne (show i ≠ 13 by omega),
    Function.update_of_ne (show i ≠ 14 by omega),
    Function.update_of_ne (show i ≠ 15 by omega),
    Function.update_of_ne (show i ≠ 16 by omega),
    Function.update_of_ne (show i ≠ 17 by omega),
    Function.update_of_ne (show i ≠ 18 by omega),
    Function.update_of_ne (show i ≠ 19 by omega)]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id : ℕ),
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    final.nm = Function.update (exactDeleteMemory nm base id) (base + id) 0 ∧
      final.rm = Function.update rm (nm (base + id) - 1) (rm (nm 0 - 1)) ∧
      final.pc = 28 ∧ final.halted = false) ∧
  (∀ (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id slot : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = slot + 1) (hslot : slot < nm 0),
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    (readOutput final).length = nm 0 - 1 ∧
      ∀ i < nm 0 - 1, (readOutput final)[i]? =
        (readOutput initial)[if i = slot then nm 0 - 1 else i]?) ∧
  (∀ (s : ArithmeticState) (base id slot : ℕ)
    (hbase : 3 * s.nm 0 < base) (hpos : s.nm (base + id) = slot + 1)
    (hslot : slot < s.nm 0) (hId : ((readOutput s)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s).map Edge.id).Nodup),
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := s.nm, rm := s.rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    (readOutput final).Perm ((readOutput s).filter fun e => e.id ≠ id)) ∧
  (∀ (s : ArithmeticState) (base : ℕ) (e : Edge),
    let final := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    final.nm = packedInsertNatural s.nm base e ∧
      final.rm = Function.update s.rm (s.nm 0) e.weight ∧
      final.pc = 14 ∧ final.halted = false) ∧
  (∀ (s : ArithmeticState) (base : ℕ) (e : Edge)
    (hBase : 3 * (s.nm 0 + 1) < base),
    let final := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    readOutput final = readOutput s ++ [e]) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base : ℕ) (hb : s.nr 2 = base) (e : Edge)
    (hid : s.nr 3 = e.id) (hu : s.nr 8 = e.u) (hv : s.nr 9 = e.v) (hw : s.rr 0 = e.weight)
    (hcap : 3*(s.nm 0+1) < base),
    let f := (arithmeticStep packedWeightedInsert)^[14] s
    f.pc = 14 ∧ f.halted = false ∧ readOutput f = readOutput s ++ [e] ∧
    (∀ id, f.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)) ∧
    (∀ i, i ≤ 3 ∨ 11 < i → f.nr i = s.nr i) ∧ f.rr = s.rr) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base id : ℕ) (hb : s.nr 2 = base)
    (hid : s.nr 3 = id),
    let f := (arithmeticStep packedWeightedDelete)^[28] s
    f.pc = 28 ∧ f.halted = false ∧
      f.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0 ∧
      f.rm = Function.update s.rm (s.nm (base+id)-1) (s.rm (s.nm 0-1)) ∧
      (∀ i, i ≤ 3 ∨ 19 < i → f.nr i = s.nr i)) :=
  ⟨@packedWeightedDelete_correct,
    @packedWeightedDelete_readOutput,
    @packedWeightedDelete_perm,
    @packedWeightedInsert_correct,
    @packedWeightedInsert_readOutput,
    @packedInsert_liveState,
    @packedDelete_liveState⟩

#print axioms solution
