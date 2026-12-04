-- Prove2me | solution 1 for DynStrings.Supplement.lazy_array_wordram
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:18:40.475878+00:00
-- url     : https://prove2.me/submissions/b4e8e8bc-2fba-4860-ae3d-4335c5465bc7

import Definitions.hex_ec.hex_7f.Def_DynStrings_Supplement_SparseArray

namespace DynStrings.Supplement
namespace SparseArray

private theorem fitsConstants {w : ℕ} (hw : 2 ≤ w) :
    1 % 2 ^ w = 1 ∧ 2 % 2 ^ w = 2 ∧ 3 % 2 ^ w = 3 := by
  have h : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hw
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)⟩

theorem present_iff {w : ℕ} {m : Mem w} {root : ℕ} {capacity : BitVec w}
    {fallback : Val w} (A : SparseArray m root capacity fallback)
    (i p : BitVec w) (hp : A.reverse.data i.toNat = .word p) :
    A.Present i ↔ p.toNat < A.count.toNat ∧ A.dense.data p.toNat = .word i := by
  simp [Present, hp]

theorem room_of_missing {w : ℕ} {m : Mem w} {root : ℕ} {capacity : BitVec w}
    {fallback : Val w} (A : SparseArray m root capacity fallback)
    (hc : A.count.toNat ≤ capacity.toNat) (hpack : A.Packed)
    (i : BitVec w) (hi : i.toNat < capacity.toNat) (hmiss : ¬ A.Present i) :
    A.count.toNat < capacity.toNat := by
  classical
  by_contra! hh
  have hcEq : A.count.toNat = capacity.toNat := le_antisymm hc hh
  have hslot (j : Fin capacity.toNat) := hpack j (by simpa [hcEq] using j.isLt)
  let f (j : Fin capacity.toNat) : Fin capacity.toNat :=
    ⟨(hslot j).choose.toNat, (hslot j).choose_spec.1⟩
  have hj₁ (j : Fin capacity.toNat) :
      A.dense.data j = .word (hslot j).choose := (hslot j).choose_spec.2.1
  have hj₂ (j : Fin capacity.toNat) :
      A.reverse.data (f j : ℕ) = .word (BitVec.ofNat w j) := (hslot j).choose_spec.2.2
  have hj₃ (j : Fin capacity.toNat) : (BitVec.ofNat w j).toNat = j :=
    Nat.mod_eq_of_lt (j.isLt.trans capacity.isLt)
  have hf : Function.Injective f := by
    intro a b hab
    have hrev : A.reverse.data (f a : ℕ) = A.reverse.data (f b : ℕ) := by rw [hab]
    rw [hj₂, hj₂] at hrev
    injection hrev with hbits
    exact Fin.ext (by simpa only [hj₃] using congrArg BitVec.toNat hbits)
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hf (⟨i.toNat, hi⟩ : Fin capacity.toNat)
  have hjNat : (f j : ℕ) = i.toNat := congrArg Fin.val hj
  have hiEq : (hslot j).choose = i := BitVec.eq_of_toNat_eq hjNat
  apply hmiss
  refine ⟨BitVec.ofNat w j, ?_, ?_, ?_⟩
  · simpa only [hjNat] using hj₂ j
  · simpa only [hj₃, hcEq] using j.isLt
  · simpa only [hj₃, hiEq] using hj₁ j

private def writeCell {w : ℕ} (B : Block w) (i : ℕ) (v : Val w) : Block w :=
  { B with data := Function.update B.data i v }

private def heapOverwrite {w : ℕ} {m : Mem w} {root : ℕ} {capacity : BitVec w}
    {fallback : Val w} (A : SparseArray m root capacity fallback) (i : BitVec w) (v : Val w) :
    ℕ → Option (Block w) :=
  Function.update m.heap A.valueAddr (some (writeCell A.values i.toNat v))

private def heapAppend {w : ℕ} {m : Mem w} {root : ℕ} {capacity : BitVec w}
    {fallback : Val w} (A : SparseArray m root capacity fallback) (i : BitVec w) (v : Val w) :
    ℕ → Option (Block w) :=
  Function.update
    (Function.update
      (Function.update
        (Function.update m.heap A.denseAddr
          (some (writeCell A.dense A.count.toNat (.word i))))
        A.reverseAddr (some (writeCell A.reverse i.toNat (.word A.count))))
      root (some (writeCell A.descriptor 0 (.word (A.count + 1)))))
    A.valueAddr (some (writeCell A.values i.toNat v))

set_option maxHeartbeats 3000000 in
theorem sparse_read {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap i : BitVec w) (fallback : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable) (hi : i.toNat < cap.toNat) :
    let c : Config w := ⟨0, (m.setReg 0 (.ptr root)).setReg 1 (.word i), .running⟩
    let f := run junk sparseRead ω c 20
    f.status = .halted ∧ f.mem.regs 0 = A.valueAt i ∧ f.mem.heap = m.heap ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  obtain ⟨h, _, _, _, _, _, _, hwords⟩ := hA
  obtain ⟨hroot, hm, hv, hd, hr, hs₁, hs₂, hvs, hds, hrs, hcount,
    hc, hvp, hmp, hdp, hrp, hf⟩ := h
  obtain ⟨p, hp⟩ := hwords _ hi
  obtain ⟨hm₁, hm₂, _⟩ := fitsConstants hw
  have hw₀ : w ≠ 0 := by omega
  have hpr := A.present_iff i p hp
  classical
  by_cases hpn : p.toNat < A.count.toNat
  · have hpF : p.toNat < cap.toNat := hpn.trans_le hcount
    by_cases hmatch : A.dense.data p.toNat = .word i
    · have he := hpr.mpr ⟨hpn, hmatch⟩
      simp [run, Function.iterate_succ_apply', step, sparseRead, sparseProbe,
        Mem.setReg, Function.update, BinOp.eval, valueAt, *]
    · have he : ¬ A.Present i := fun h => hmatch (hpr.mp h).2
      simp [run, Function.iterate_succ_apply', step, sparseRead, sparseProbe,
        Mem.setReg, Function.update, BinOp.eval, valueAt, *]
  · have he : ¬ A.Present i := fun h => hpn (hpr.mp h).1
    simp [run, Function.iterate_succ_apply', step, sparseRead, sparseProbe,
      Mem.setReg, Function.update, BinOp.eval, valueAt, *]

set_option maxHeartbeats 4000000 in
private theorem sparse_write_ram {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap i : BitVec w) (fallback v : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable) (hpck : A.Packed)
    (hi : i.toNat < cap.toNat) :
    let c : Config w :=
      ⟨0, ((m.setReg 0 (.ptr root)).setReg 1 (.word i)).setReg 2 v, .running⟩
    let f := run junk sparseWrite ω c 24
    open Classical in
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.heap = if A.Present i then heapOverwrite A i v else heapAppend A i v := by
  obtain ⟨h, hdiff, hown₀, hownM, hownV, hownD, hownR, hwords⟩ := hA
  obtain ⟨hroot, hm, hv, hd, hr, hs₁, hs₂, hvs, hds, hrs, hcount,
    hc, hvp, hmp, hdp, hrp, hf⟩ := h
  obtain ⟨p, hp⟩ := hwords _ hi
  obtain ⟨hm₁, hm₂, _⟩ := fitsConstants hw
  have hw₀ : w ≠ 0 := by omega
  have hpr := A.present_iff i p hp
  have hneq : A.reverseAddr ≠ A.denseAddr ∧ root ≠ A.denseAddr ∧
      root ≠ A.reverseAddr ∧ A.valueAddr ≠ A.denseAddr ∧
      A.valueAddr ≠ A.reverseAddr ∧ A.valueAddr ≠ root := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hdiff
    tauto
  obtain ⟨hnRD, hn₀D, hn₀R, hnVD, hnVR, hnV₀⟩ := hneq
  have hnew (he : ¬ A.Present i) : A.count.toNat < cap.toNat :=
    A.room_of_missing hcount hpck i hi he
  classical
  by_cases hpn : p.toNat < A.count.toNat
  · have hpF : p.toNat < cap.toNat := hpn.trans_le hcount
    by_cases hmatch : A.dense.data p.toNat = .word i
    · have he := hpr.mpr ⟨hpn, hmatch⟩
      simp [run, Function.iterate_succ_apply', step, sparseWrite, sparseProbe,
        Mem.setReg, Function.update, BinOp.eval, heapOverwrite, writeCell, *]
    · have he : ¬ A.Present i := fun h => hmatch (hpr.mp h).2
      have hroom := hnew he
      simp [run, Function.iterate_succ_apply', step, sparseWrite, sparseProbe,
        Mem.setReg, Function.update, BinOp.eval, heapAppend, writeCell, *]
  · have he : ¬ A.Present i := fun h => hpn (hpr.mp h).1
    have hroom := hnew he
    simp [run, Function.iterate_succ_apply', step, sparseWrite, sparseProbe,
      Mem.setReg, Function.update, BinOp.eval, heapAppend, writeCell, *]

private def overwriteRep {w : ℕ} {m m' : Mem w} {root : ℕ} {cap : BitVec w}
    {fallback : Val w} (A : SparseArray m root cap fallback) (i : BitVec w) (v : Val w) :
    SparseArray m' root cap fallback :=
  ⟨A.metaAddr, A.valueAddr, A.denseAddr, A.reverseAddr, A.descriptor, A.metadata,
    writeCell A.values i.toNat v, A.dense, A.reverse, A.count⟩

private def appendRep {w : ℕ} {m m' : Mem w} {root : ℕ} {cap : BitVec w}
    {fallback : Val w} (A : SparseArray m root cap fallback) (i : BitVec w) (v : Val w) :
    SparseArray m' root cap fallback :=
  ⟨A.metaAddr, A.valueAddr, A.denseAddr, A.reverseAddr,
    writeCell A.descriptor 0 (.word (A.count + 1)), A.metadata,
    writeCell A.values i.toNat v, writeCell A.dense A.count.toNat (.word i),
    writeCell A.reverse i.toNat (.word A.count), A.count + 1⟩

private theorem append_present {w : ℕ} {m m' : Mem w} {root : ℕ} {cap : BitVec w}
    {fallback : Val w} (A : SparseArray m root cap fallback) (i j : BitVec w) (v : Val w)
    (hinc : (A.count + 1).toNat = A.count.toNat + 1) :
    ((appendRep A i v : SparseArray m' root cap fallback).Present j) ↔
      j = i ∨ A.Present j := by
  by_cases hji : j = i
  · subst j
    refine iff_of_true ?_ (Or.inl rfl)
    refine ⟨A.count, ?_, ?_, ?_⟩
    · exact Function.update_self _ _ _
    · change A.count.toNat < (A.count + 1).toNat
      rw [hinc]
      exact Nat.lt_succ_self _
    · exact Function.update_self _ _ _
  · have hjin : j.toNat ≠ i.toNat := fun he => hji (BitVec.eq_of_toNat_eq he)
    simp only [hji, false_or, Present, appendRep, writeCell, hinc, Function.update_of_ne hjin]
    constructor
    · rintro ⟨p, hp, hc, hd⟩
      by_cases hpN : p.toNat = A.count.toNat
      · rw [hpN, Function.update_self] at hd
        exact False.elim (hji (Val.word.inj hd).symm)
      · rw [Function.update_of_ne hpN] at hd
        exact ⟨p, hp, by omega, hd⟩
    · rintro ⟨p, hp, hc, hd⟩
      exact ⟨p, hp, by omega, by rw [Function.update_of_ne (by omega), hd]⟩

private theorem append_packed {w : ℕ} {m m' : Mem w} {root : ℕ} {cap : BitVec w}
    {fallback : Val w} (A : SparseArray m root cap fallback) (i : BitVec w) (v : Val w)
    (hpck : A.Packed) (hi : i.toNat < cap.toNat) (he : ¬ A.Present i)
    (hinc : (A.count + 1).toNat = A.count.toNat + 1) :
    (appendRep A i v : SparseArray m' root cap fallback).Packed := by
  intro j hj
  change j < (A.count + 1).toNat at hj
  rw [hinc] at hj
  change ∃ k : BitVec w, k.toNat < cap.toNat ∧
    Function.update A.dense.data A.count.toNat (.word i) j = .word k ∧
    Function.update A.reverse.data i.toNat (.word A.count) k.toNat = .word (BitVec.ofNat w j)
  by_cases hEq : j = A.count.toNat
  · subst j
    exact ⟨i, hi, by simp, by simp⟩
  · have hj' : j < A.count.toNat := by omega
    obtain ⟨k, hk, hd, hr⟩ := hpck j hj'
    have hjw : (BitVec.ofNat w j).toNat = j := Nat.mod_eq_of_lt (hj'.trans A.count.isLt)
    have hki : k.toNat ≠ i.toNat := by
      intro hn
      have heq : k = i := BitVec.eq_of_toNat_eq hn
      subst k
      exact he ⟨BitVec.ofNat w j, hr, by rwa [hjw], by rwa [hjw]⟩
    exact ⟨k, hk, by rwa [Function.update_of_ne hEq], by rwa [Function.update_of_ne hki]⟩

private theorem nodup_addresses {root metaAddr value dense reverse : ℕ}
    (h : [root, metaAddr, value, dense, reverse].Nodup) :
    root ≠ metaAddr ∧ root ≠ value ∧ root ≠ dense ∧ root ≠ reverse ∧
      metaAddr ≠ value ∧ metaAddr ≠ dense ∧ metaAddr ≠ reverse ∧
      value ≠ dense ∧ value ≠ reverse ∧ dense ≠ reverse := by
  simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, and_assoc] using h

private theorem written_heap_preserves {w : ℕ} (hw : 2 ≤ w)
    {m m' : Mem w} {root : ℕ} {cap i : BitVec w} {fallback v : Val w}
    (A : SparseArray m root cap fallback) (hA : A.Writable) (hpck : A.Packed)
    (hi : i.toNat < cap.toNat)
    (hheap : open Classical in
      m'.heap = if A.Present i then heapOverwrite A i v else heapAppend A i v) :
    ∃ A' : SparseArray m' root cap fallback, A'.Writable ∧ A'.Packed ∧
      (∀ j, A'.valueAt j = if j = i then v else A.valueAt j) ∧
      (∀ b, b ≠ root → b ≠ A.valueAddr → b ≠ A.denseAddr → b ≠ A.reverseAddr →
        m'.heap b = m.heap b) := by
  obtain ⟨h, hdiff, hown₀, hownM, hownV, hownD, hownR, hwords⟩ := hA
  obtain ⟨hroot, hm, hv, hd, hr, hs₁, hs₂, hvs, hds, hrs, hcount,
    hc, hvp, hmp, hdp, hrp, hf⟩ := h
  obtain ⟨hn₀M, hn₀V, hn₀D, hn₀R, hnMV, hnMD, hnMR, hnVD, hnVR, hnDR⟩ :=
    nodup_addresses hdiff
  by_cases he : A.Present i
  · rw [if_pos he] at hheap
    refine ⟨overwriteRep A i v, ?_, hpck, ?_, ?_⟩
    · simp [Writable, loadable, overwriteRep, writeCell, hheap, heapOverwrite,
        hnVD.symm, hnVR.symm, *]
      exact hwords
    · intro j
      have hpr : (overwriteRep A i v : SparseArray m' root cap fallback).Present j ↔ A.Present j :=
        Iff.rfl
      by_cases hj : j = i
      · subst j
        have hpi : (overwriteRep A i v : SparseArray m' root cap fallback).Present i := he
        rw [valueAt, if_pos hpi, if_pos (show i = i from rfl)]
        exact Function.update_self i.toNat v A.values.data
      · have hj' : j.toNat ≠ i.toNat := fun h => hj (BitVec.eq_of_toNat_eq h)
        simp only [valueAt, hpr, if_neg hj]
        have hv : (overwriteRep A i v : SparseArray m' root cap fallback).values.data j.toNat =
            A.values.data j.toNat := Function.update_of_ne hj' _ _
        rw [hv]
        by_cases hP : A.Present j
        · rw [if_pos (hpr.mpr hP), if_pos hP]
        · rw [if_neg (fun h => hP (hpr.mp h)), if_neg hP]
    · intro b _ hV _ _
      simp [hheap, heapOverwrite, hV]
  · rw [if_neg he] at hheap
    have hroom := A.room_of_missing hcount hpck i hi he
    have hfit : A.count.toNat + 1 ≤ cap.toNat := by omega
    have hinc : (A.count + 1).toNat = A.count.toNat + 1 := by
      obtain ⟨hm₁, _⟩ := fitsConstants hw
      rw [BitVec.toNat_add]
      change (A.count.toNat + 1 % 2 ^ w) % 2 ^ w = _
      rw [hm₁, Nat.mod_eq_of_lt (hfit.trans_lt cap.isLt)]
    let A' : SparseArray m' root cap fallback := appendRep A i v
    have hpr (j : BitVec w) := append_present (m' := m') A i j v hinc
    refine ⟨A', ?_, append_packed A i v hpck hi he hinc, ?_, ?_⟩
    · have hwords' (j : ℕ) (hj : j < cap.toNat) :
          ∃ p, Function.update A.reverse.data i.toNat (.word A.count) j = .word p := by
        by_cases hji : j = i.toNat
        · subst j
          simp
        · rw [Function.update_of_ne hji]
          exact hwords j hj
      simp [A', Writable, loadable, appendRep, writeCell, hheap, heapAppend, heapOverwrite,
        hn₀M.symm, hn₀V.symm, hn₀D.symm, hn₀R.symm, hnVD.symm, hnVR.symm,
        hnDR.symm, hinc, hfit, hwords', *]
      have hfit' : (A.count + 1).toNat ≤ cap.toNat := by rwa [hinc]
      exact ⟨by simpa using hfit', hwords'⟩
    · intro j
      by_cases hj : j = i
      · subst j
        have hpi : A'.Present i := (hpr i).2 (Or.inl rfl)
        simp only [valueAt, if_pos hpi, if_pos rfl]
        exact Function.update_self _ _ _
      · have hj' : j.toNat ≠ i.toNat := fun h => hj (BitVec.eq_of_toNat_eq h)
        have heq : A'.Present j ↔ A.Present j := by simpa only [hj, false_or] using hpr j
        simp only [valueAt, heq, if_neg hj]
        have hv : A'.values.data j.toNat = A.values.data j.toNat := Function.update_of_ne hj' _ _
        rw [hv]
        by_cases hP : A.Present j
        · rw [if_pos (heq.mpr hP), if_pos hP]
        · rw [if_neg (fun h => hP (heq.mp h)), if_neg hP]
    · intro b h₀ hV hD hR
      simp [hheap, heapAppend, heapOverwrite, h₀, hV, hD, hR]

/-- A sparse-array write halts in at most 24 instructions, preserves the
packed-prefix invariant, and changes exactly the specified entry. -/
theorem sparse_write {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap i : BitVec w) (fallback v : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable) (hpck : A.Packed)
    (hi : i.toNat < cap.toNat) :
    let c : Config w :=
      ⟨0, ((m.setReg 0 (.ptr root)).setReg 1 (.word i)).setReg 2 v, .running⟩
    let f := run junk sparseWrite ω c 24
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ A' : SparseArray f.mem root cap fallback, A'.Writable ∧ A'.Packed ∧
        (∀ j, A'.valueAt j = if j = i then v else A.valueAt j) ∧
        (∀ b, b ≠ root → b ≠ A.valueAddr → b ≠ A.denseAddr → b ≠ A.reverseAddr →
          f.mem.heap b = m.heap b) := by
  have h := sparse_write_ram hw junk ω m root cap i fallback v A hA hpck hi
  exact ⟨h.1, h.2.1, h.2.2.1, written_heap_preserves hw A hA hpck hi h.2.2.2⟩

private def junkBlock {w : ℕ} (junk : ℕ → ℕ → BitVec w) (addr size : ℕ) : Block w :=
  ⟨size, fun i => .word (junk addr i), false⟩

private def createRep {w : ℕ} (junk : ℕ → ℕ → BitVec w) (root : ℕ) (cap : BitVec w)
    (fallback : Val w) (m' : Mem w) : SparseArray m' root cap fallback :=
  let desc := junkBlock junk root 3
  let md := junkBlock junk (root + 1) 3
  ⟨root + 1, root + 2, root + 3, root + 4,
    writeCell (writeCell (writeCell desc 0 (.word 0)) 1 (.ptr (root + 2))) 2 (.ptr (root + 1)),
    writeCell (writeCell (writeCell md 0 (.ptr (root + 3))) 1 (.ptr (root + 4))) 2 fallback,
    junkBlock junk (root + 2) cap.toNat, junkBlock junk (root + 3) cap.toNat,
    junkBlock junk (root + 4) cap.toNat, 0⟩

set_option maxHeartbeats 4000000 in
/-- Five fixed allocations and six descriptor writes suffice for every
capacity, regardless of the original contents of newly allocated words. -/
theorem sparse_create {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (cap : BitVec w) (fallback : Val w) :
    let c : Config w := ⟨0, (m.setReg 0 (.word cap)).setReg 1 fallback, .running⟩
    let f := run junk sparseCreate ω c 17
    f.status = .halted ∧ f.mem.regs 0 = .ptr m.next ∧
      f.mem.next = m.next + 5 ∧ f.mem.coin = m.coin ∧
      (∀ j, j < m.next ∨ m.next + 5 ≤ j → f.mem.heap j = m.heap j) ∧
      ∃ A : SparseArray f.mem m.next cap fallback,
        A.Writable ∧ A.Packed ∧ A.count = 0 ∧
        (∀ i, A.valueAt i = fallback) ∧
        A.descriptor.size + A.metadata.size + A.values.size + A.dense.size + A.reverse.size + 5 =
          11 + 3 * cap.toNat := by
  intro c f
  obtain ⟨h₁, h₂, h₃⟩ := fitsConstants hw
  have h14 : m.next + 1 ≠ m.next + 4 := by omega
  have h13 : m.next + 1 ≠ m.next + 3 := by omega
  have h12 : m.next + 1 ≠ m.next + 2 := by omega
  have h10 : m.next + 1 ≠ m.next := by omega
  have h24 : m.next + 2 ≠ m.next + 4 := by omega
  have h23 : m.next + 2 ≠ m.next + 3 := by omega
  have h20 : m.next + 2 ≠ m.next := by omega
  have h34 : m.next + 3 ≠ m.next + 4 := by omega
  have h30 : m.next + 3 ≠ m.next := by omega
  have h40 : m.next + 4 ≠ m.next := by omega
  let A : SparseArray f.mem m.next cap fallback := createRep junk m.next cap fallback f.mem
  let allocated : Mem w :=
    { regs := Function.update (Function.update (Function.update (Function.update
          (Function.update (((c.mem.setReg 2 (.word 0)).setReg 3 (.word 1)).setReg 4 (.word 2)
            |>.setReg 5 (.word 3)).regs 6 (.ptr m.next))
          7 (.ptr (m.next + 1))) 8 (.ptr (m.next + 2)))
          9 (.ptr (m.next + 3))) 10 (.ptr (m.next + 4))
      heap := Function.update (Function.update (Function.update (Function.update
          (Function.update m.heap m.next (some (junkBlock junk m.next 3)))
          (m.next + 1) (some (junkBlock junk (m.next + 1) 3)))
          (m.next + 2) (some (junkBlock junk (m.next + 2) cap.toNat)))
          (m.next + 3) (some (junkBlock junk (m.next + 3) cap.toNat)))
          (m.next + 4) (some (junkBlock junk (m.next + 4) cap.toNat))
      next := m.next + 5
      coin := m.coin }
  have halloc : run junk sparseCreate ω c 9 = ⟨9, allocated, .running⟩ := by
    simp [c, allocated, run, Function.iterate_succ_apply', step, sparseCreate, Mem.setReg,
      Function.update, junkBlock, h₁, h₂, h₃, Nat.add_assoc]
  have hfin : f = run junk sparseCreate ω ⟨9, allocated, .running⟩ 8 := by
    calc
      f = run junk sparseCreate ω (run junk sparseCreate ω c 9) 8 := by
        simp only [f, run, ← Function.iterate_add_apply]
      _ = _ := by rw [halloc]
  have hrun : f.status = .halted ∧ f.mem.regs 0 = .ptr m.next ∧
      f.mem.next = m.next + 5 ∧ f.mem.coin = m.coin ∧
      f.mem.heap = Function.update
        (Function.update
          (Function.update (Function.update (Function.update m.heap m.next (some A.descriptor))
            (m.next + 1) (some A.metadata))
            (m.next + 2) (some A.values))
          (m.next + 3) (some A.dense))
        (m.next + 4) (some A.reverse) := by
    simp [hfin, allocated, c, run, Function.iterate_succ_apply', step, sparseCreate, Mem.setReg,
      Function.update, A, createRep, junkBlock, writeCell, Nat.add_assoc, h10, h20, h30, h40,
      h10.symm, h20.symm, h30.symm, h40.symm, h12, h13, h14, h23, h24, h34, h₁, h₂,
      h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
    funext j
    by_cases h₀ : j = m.next <;> by_cases h₁ : j = m.next + 1 <;>
      by_cases h₂ : j = m.next + 2 <;> by_cases h₃ : j = m.next + 3 <;>
      by_cases h₄ : j = m.next + 4 <;> simp_all
    all_goals omega
  obtain ⟨hs, hptr, hnext, hcoin, hheap⟩ := hrun
  refine ⟨hs, hptr, hnext, hcoin, ?_, A, ?_, ?_, rfl, ?_, ?_⟩
  · intro j hj
    have hout (k : ℕ) (hk : k ≤ 4) : j ≠ m.next + k := by omega
    simp [hheap, hout 0 (by decide), hout 1 (by decide), hout 2 (by decide),
      hout 3 (by decide), hout 4 (by decide), show j ≠ m.next by omega]
  · simp [Writable, loadable, createRep, junkBlock, writeCell, A, hheap, h20.symm, h30.symm,
      h40.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm, h10, h20, h30, h40,
      h12, h13, h14, h23, h24, h34]
  · simp [Packed, A, createRep]
  · intro i
    simp [valueAt, Present, A, createRep]
  · change 3 + 3 + cap.toNat + cap.toNat + cap.toNat + 5 = _
    omega

set_option maxHeartbeats 1200000 in
/-- Destroying the directory takes thirteen instructions and releases all
five blocks while retaining every unrelated block. -/
theorem sparse_destroy {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap : BitVec w) (fallback : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable) :
    let c : Config w := ⟨0, m.setReg 0 (.ptr root), .running⟩
    let f := run junk sparseDestroy ω c 13
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∀ j, f.mem.heap j =
        if j ∈ [root, A.metaAddr, A.valueAddr, A.denseAddr, A.reverseAddr]
        then none else m.heap j := by
  obtain ⟨h, hdiff, hown₀, hownM, hownV, hownD, hownR, _⟩ := hA
  obtain ⟨hroot, hm, hv, hd, hr, hs₁, hs₂, _, _, _, _, _, hval, hmeta, hdense, hreverse, _⟩ := h
  obtain ⟨hn₀M, hn₀V, hn₀D, hn₀R, hnMV, hnMD, hnMR, hnVD, hnVR, hnDR⟩ :=
    nodup_addresses hdiff
  obtain ⟨h₁, h₂, _⟩ := fitsConstants hw
  simp [run, Function.iterate_succ_apply', step, sparseDestroy, Mem.setReg, Function.update,
    h₁, h₂, hroot, hm, hv, hd, hr, hs₁, hs₂, hval, hmeta, hdense, hreverse,
    hown₀, hownV, hownD, hownR, hownM, hn₀M, hn₀V, hn₀D, hn₀R, hnMV, hnMD, hnMR,
    hnVD.symm, hnVR.symm, hnDR.symm]
  intro j
  by_cases hj₀ : j = root
  · simp [hj₀]
  by_cases hjm : j = A.metaAddr
  · simp [hj₀, hjm]
  by_cases hjv : j = A.valueAddr
  · simp [hj₀, hjm, hjv]
  by_cases hjd : j = A.denseAddr
  · simp [hj₀, hjm, hjv, hjd]
  by_cases hjr : j = A.reverseAddr
  · simp [hj₀, hjm, hjv, hjd, hjr]
  simp [hj₀, hjm, hjv, hjd, hjr]

end SparseArray
end DynStrings.Supplement

open DynStrings.Supplement

theorem solution :
    (∀ {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (cap : BitVec w) (fallback : Val w),
    let c : Config w := ⟨0, (m.setReg 0 (.word cap)).setReg 1 fallback, .running⟩
    let f := run junk sparseCreate ω c 17
    f.status = .halted ∧ f.mem.regs 0 = .ptr m.next ∧
      f.mem.next = m.next + 5 ∧ f.mem.coin = m.coin ∧
      (∀ j, j < m.next ∨ m.next + 5 ≤ j → f.mem.heap j = m.heap j) ∧
      ∃ A : SparseArray f.mem m.next cap fallback,
        A.Writable ∧ A.Packed ∧ A.count = 0 ∧
        (∀ i, A.valueAt i = fallback) ∧
        A.descriptor.size + A.metadata.size + A.values.size + A.dense.size + A.reverse.size + 5 =
          11 + 3 * cap.toNat) ∧
    (∀ {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap i : BitVec w) (fallback : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable) (hi : i.toNat < cap.toNat),
    let c : Config w := ⟨0, (m.setReg 0 (.ptr root)).setReg 1 (.word i), .running⟩
    let f := run junk sparseRead ω c 20
    f.status = .halted ∧ f.mem.regs 0 = A.valueAt i ∧ f.mem.heap = m.heap ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin) ∧
    (∀ {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap i : BitVec w) (fallback v : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable) (hpck : A.Packed)
    (hi : i.toNat < cap.toNat),
    let c : Config w :=
      ⟨0, ((m.setReg 0 (.ptr root)).setReg 1 (.word i)).setReg 2 v, .running⟩
    let f := run junk sparseWrite ω c 24
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ A' : SparseArray f.mem root cap fallback, A'.Writable ∧ A'.Packed ∧
        (∀ j, A'.valueAt j = if j = i then v else A.valueAt j) ∧
        (∀ b, b ≠ root → b ≠ A.valueAddr → b ≠ A.denseAddr → b ≠ A.reverseAddr →
          f.mem.heap b = m.heap b)) ∧
    (∀ {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap : BitVec w) (fallback : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable),
    let c : Config w := ⟨0, m.setReg 0 (.ptr root), .running⟩
    let f := run junk sparseDestroy ω c 13
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∀ j, f.mem.heap j =
        if j ∈ [root, A.metaAddr, A.valueAddr, A.denseAddr, A.reverseAddr]
        then none else m.heap j) := by
  exact ⟨SparseArray.sparse_create, SparseArray.sparse_read, SparseArray.sparse_write,
    SparseArray.sparse_destroy⟩
