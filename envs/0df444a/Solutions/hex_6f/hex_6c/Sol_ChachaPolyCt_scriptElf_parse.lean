-- Prove2me | solution 1 for ChachaPolyCt.scriptElf_parse
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T16:01:33.373645+00:00
-- url     : https://prove2.me/submissions/bfed75e7-fd57-4928-aec1-b652b6065b50

import Definitions.hex_ee.hex_c0.Def_ChachaPolyCt_Elf
import Definitions.hex_57.hex_f0.Def_Arm64v080_Process_Loader

open Arm64 Arm64.Process ChachaPolyCt

namespace ChachaPolyCt.ParseDev

theorem fb_length (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem fb_zero (o : Nat) : fileBytes o 0 = [] := rfl

theorem fb_succ (o n : Nat) :
    fileBytes o (n + 1) = scriptElfAt o :: fileBytes (o + 1) n := by
  unfold fileBytes
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  show scriptElfAt (o + (i + 1)) = scriptElfAt (o + 1 + i)
  congr 1
  omega

theorem fb_drop (o n k : Nat) : (fileBytes o n).drop k = fileBytes (o + k) (n - k) := by
  induction k generalizing o n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp [fb_zero]
    | succ n =>
      rw [fb_succ, List.drop_succ_cons, ih]
      congr 1 <;> omega

theorem fb_take (o n m : Nat) : (fileBytes o n).take m = fileBytes o (min m n) := by
  unfold fileBytes
  rw [← List.map_take, List.take_range]

theorem scriptElf_eq : scriptElf = fileBytes 0 58184 := by
  unfold scriptElf fileBytes scriptElfLen
  apply List.map_congr_left
  intro i _
  rw [Nat.zero_add]

theorem getByte_fb (o n k : Nat) (h : k < n) :
    listGetByte (fileBytes o n) k = (scriptElfAt (o + k)).toNat := by
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
  unfold listGetByte
  rw [fb_drop, hm, fb_succ]
  rfl

theorem u16_fb (o n k : Nat) (h : k + 2 ≤ n) :
    listReadU16LE (fileBytes o n) k =
      (scriptElfAt (o + k)).toNat ||| ((scriptElfAt (o + k + 1)).toNat <<< 8) := by
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 + 1 := ⟨n - k - 2, by omega⟩
  unfold listReadU16LE
  rw [fb_drop, hm, fb_succ, fb_succ]

theorem u32_fb (o n k : Nat) (h : k + 4 ≤ n) :
    listReadU32LE (fileBytes o n) k =
      (scriptElfAt (o + k)).toNat ||| ((scriptElfAt (o + k + 1)).toNat <<< 8) |||
      ((scriptElfAt (o + k + 1 + 1)).toNat <<< 16) |||
      ((scriptElfAt (o + k + 1 + 1 + 1)).toNat <<< 24) := by
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 + 1 + 1 + 1 := ⟨n - k - 4, by omega⟩
  unfold listReadU32LE
  rw [fb_drop, hm, fb_succ, fb_succ, fb_succ, fb_succ]

theorem u64_fb (o n k : Nat) (h : k + 8 ≤ n) :
    listReadU64LE (fileBytes o n) k =
      (scriptElfAt (o + k)).toNat ||| ((scriptElfAt (o + k + 1)).toNat <<< 8) |||
      ((scriptElfAt (o + k + 1 + 1)).toNat <<< 16) |||
      ((scriptElfAt (o + k + 1 + 1 + 1)).toNat <<< 24) |||
      ((scriptElfAt (o + k + 1 + 1 + 1 + 1)).toNat <<< 32) |||
      ((scriptElfAt (o + k + 1 + 1 + 1 + 1 + 1)).toNat <<< 40) |||
      ((scriptElfAt (o + k + 1 + 1 + 1 + 1 + 1 + 1)).toNat <<< 48) |||
      ((scriptElfAt (o + k + 1 + 1 + 1 + 1 + 1 + 1 + 1)).toNat <<< 56) := by
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := ⟨n - k - 8, by omega⟩
  unfold listReadU64LE
  rw [fb_drop, hm, fb_succ, fb_succ, fb_succ, fb_succ, fb_succ, fb_succ, fb_succ, fb_succ]

attribute [local irreducible] fileBytes

/-- The values the loader reads from one program header. -/
structure PhVals (o : Nat) (ty fl off va fsz msz : Nat) : Prop where
  ty : listReadU32LE (fileBytes o (58184 - o)) 0 = ty
  fl : listReadU32LE (fileBytes o (58184 - o)) 4 = fl
  off : listReadU64LE (fileBytes o (58184 - o)) 8 = off
  va : listReadU64LE (fileBytes o (58184 - o)) 16 = va
  fsz : listReadU64LE (fileBytes o (58184 - o)) 32 = fsz
  msz : listReadU64LE (fileBytes o (58184 - o)) 40 = msz

theorem phVals (o ty fl off va fsz msz : Nat) (ho : o + 56 ≤ 58184)
    (h1 : ((scriptElfAt (o + 0)).toNat ||| ((scriptElfAt (o + 0 + 1)).toNat <<< 8) |||
      ((scriptElfAt (o + 0 + 1 + 1)).toNat <<< 16) |||
      ((scriptElfAt (o + 0 + 1 + 1 + 1)).toNat <<< 24)) = ty)
    (h2 : ((scriptElfAt (o + 4)).toNat ||| ((scriptElfAt (o + 4 + 1)).toNat <<< 8) |||
      ((scriptElfAt (o + 4 + 1 + 1)).toNat <<< 16) |||
      ((scriptElfAt (o + 4 + 1 + 1 + 1)).toNat <<< 24)) = fl)
    (h3 : listReadU64LE (fileBytes (o + 8) 8) 0 = off)
    (h4 : listReadU64LE (fileBytes (o + 16) 8) 0 = va)
    (h5 : listReadU64LE (fileBytes (o + 32) 8) 0 = fsz)
    (h6 : listReadU64LE (fileBytes (o + 40) 8) 0 = msz) :
    PhVals o ty fl off va fsz msz := by
  have key : ∀ k, k + 8 ≤ 56 →
      listReadU64LE (fileBytes o (58184 - o)) k = listReadU64LE (fileBytes (o + k) 8) 0 := by
    intro k hk
    rw [u64_fb o _ k (by omega), u64_fb (o + k) 8 0 (by omega)]
    simp only [Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u32_fb o _ 0 (by omega)]; exact h1
  · rw [u32_fb o _ 4 (by omega)]; exact h2
  · rw [key 8 (by omega)]; exact h3
  · rw [key 16 (by omega)]; exact h4
  · rw [key 32 (by omega)]; exact h5
  · rw [key 40 (by omega)]; exact h6

theorem ph0 : PhVals 64 6 4 64 16777280 448 448 :=
  phVals _ _ _ _ _ _ _ (by decide) rfl rfl
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
theorem ph1 : PhVals 120 1 4 0 16777216 1692 1692 :=
  phVals _ _ _ _ _ _ _ (by decide) rfl rfl
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
theorem ph2 : PhVals 176 1 5 1728 16783040 55120 55120 :=
  phVals _ _ _ _ _ _ _ (by decide) rfl rfl
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
theorem ph3 : PhVals 232 1 6 56848 16842256 104 496 :=
  phVals _ _ _ _ _ _ _ (by decide) rfl rfl
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
theorem ph4 : PhVals 288 1 6 56952 16846456 256 4016 :=
  phVals _ _ _ _ _ _ _ (by decide) rfl rfl
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
theorem ph5 : PhVals 344 1685382482 4 56848 16842256 104 496 :=
  phVals _ _ _ _ _ _ _ (by decide) rfl rfl
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
theorem ph6 : PhVals 400 1685382480 4 1456 16778672 36 36 :=
  phVals _ _ _ _ _ _ _ (by decide) rfl rfl
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
theorem ph7 : PhVals 456 1685382481 6 0 0 0 16777216 :=
  phVals _ _ _ _ _ _ _ (by decide) rfl rfl
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)
    (by rw [u64_fb _ _ _ (by decide)]; rfl) (by rw [u64_fb _ _ _ (by decide)]; rfl)

/-- One step of the program header loop. -/
theorem step (n o : Nat) (regs : List Snapshot.Region) (phdr : BitVec 64) (mx : Nat)
    (r : List Snapshot.Region × BitVec 64 × Nat)
    (h : parseProgramHeader (fileBytes 0 58184) 58184 (fileBytes o (58184 - o)) 64 448 regs phdr mx
      = .ok r) :
    parseProgramHeaders (fileBytes 0 58184) 58184 64 448 (n + 1) (fileBytes o (58184 - o))
        regs phdr mx
      = parseProgramHeaders (fileBytes 0 58184) 58184 64 448 n (fileBytes (o + 56) (58184 - (o + 56)))
        r.1 r.2.1 r.2.2 := by
  have hd : (fileBytes o (58184 - o)).drop 56 = fileBytes (o + 56) (58184 - (o + 56)) := by
    rw [fb_drop]; congr 1 <;> omega
  rw [parseProgramHeaders, h, hd]
  rfl

def reg1 : Snapshot.Region :=
  { start := 0x1000000#64, perm := { r := true, w := false, x := false },
    bytes := fileBytes 0x0 0x1000, nonAnonLen := 0x1000 }
def reg2 : Snapshot.Region :=
  { start := 0x1001000#64, perm := { r := true, w := false, x := true },
    bytes := fileBytes 0x0 0xe000, nonAnonLen := 0xe000 }
def reg3 : Snapshot.Region :=
  { start := 0x100f000#64, perm := { r := true, w := true, x := false },
    bytes := fileBytes 0xd000 0xe78 ++ List.replicate 0x188 0#8, nonAnonLen := 0x1000 }
def reg4 : Snapshot.Region :=
  { start := 0x1010000#64, perm := { r := true, w := true, x := false },
    bytes := fileBytes 0xd000 0xf78 ++ List.replicate 0x1088 0#8, nonAnonLen := 0x1000 }

/-- The bytes of a segment that is read as file contents followed by zeros. -/
theorem seg_bytes (start len : Nat) (h : start + len ≤ 58184) :
    ((fileBytes 0 58184).drop start).take len = fileBytes start len := by
  rw [fb_drop, fb_take]
  congr 1
  · omega
  · omega

theorem e0 (mx : Nat) :
    parseProgramHeader (fileBytes 0 58184) 58184 (fileBytes 64 (58184 - 64)) 64 448 [] 0#64 mx
      = .ok ([], 0x1000040#64, mx) := by
  unfold parseProgramHeader
  rw [ph0.ty, ph0.fl, ph0.off, ph0.va, ph0.fsz, ph0.msz]
  rfl

theorem e1 :
    parseProgramHeader (fileBytes 0 58184) 58184 (fileBytes 120 (58184 - 120)) 64 448 []
      0x1000040#64 0 = .ok ([reg1], 0x1000040#64, 0x1001000) := by
  unfold parseProgramHeader
  rw [ph1.ty, ph1.fl, ph1.off, ph1.va, ph1.fsz, ph1.msz]
  have h : ((fileBytes 0 58184).drop 0).take 0x1000 = fileBytes 0 0x1000 := seg_bytes 0 0x1000 (by decide)
  show (Except.ok ([{ reg1 with bytes := ((fileBytes 0 58184).drop 0).take 0x1000 }],
    0x1000040#64, 0x1001000) : Except String _) = _
  rw [h]
  rfl

theorem e2 :
    parseProgramHeader (fileBytes 0 58184) 58184 (fileBytes 176 (58184 - 176)) 64 448 [reg1]
      0x1000040#64 0x1001000 = .ok ([reg1, reg2], 0x1000040#64, 0x100f000) := by
  unfold parseProgramHeader
  rw [ph2.ty, ph2.fl, ph2.off, ph2.va, ph2.fsz, ph2.msz]
  have h : ((fileBytes 0 58184).drop 0).take 0xe000 = fileBytes 0 0xe000 := seg_bytes 0 0xe000 (by decide)
  show (Except.ok ([reg1, { reg2 with bytes := ((fileBytes 0 58184).drop 0).take 0xe000 }],
    0x1000040#64, 0x100f000) : Except String _) = _
  rw [h]
  rfl

theorem e3 :
    parseProgramHeader (fileBytes 0 58184) 58184 (fileBytes 232 (58184 - 232)) 64 448 [reg1, reg2]
      0x1000040#64 0x100f000 = .ok ([reg1, reg2, reg3], 0x1000040#64, 0x1010000) := by
  unfold parseProgramHeader
  rw [ph3.ty, ph3.fl, ph3.off, ph3.va, ph3.fsz, ph3.msz]
  have h : ((fileBytes 0 58184).drop 0xd000).take 0xe78 = fileBytes 0xd000 0xe78 :=
    seg_bytes 0xd000 0xe78 (by decide)
  show (Except.ok ([reg1, reg2, { reg3 with
    bytes := ((fileBytes 0 58184).drop 0xd000).take 0xe78 ++ List.replicate 0x188 0#8 }],
    0x1000040#64, 0x1010000) : Except String _) = _
  rw [h]
  rfl

theorem e4 :
    parseProgramHeader (fileBytes 0 58184) 58184 (fileBytes 288 (58184 - 288)) 64 448
      [reg1, reg2, reg3] 0x1000040#64 0x1010000
      = .ok ([reg1, reg2, reg3, reg4], 0x1000040#64, 0x1012000) := by
  unfold parseProgramHeader
  rw [ph4.ty, ph4.fl, ph4.off, ph4.va, ph4.fsz, ph4.msz]
  have h : ((fileBytes 0 58184).drop 0xd000).take 0xf78 = fileBytes 0xd000 0xf78 :=
    seg_bytes 0xd000 0xf78 (by decide)
  show (Except.ok ([reg1, reg2, reg3, { reg4 with
    bytes := ((fileBytes 0 58184).drop 0xd000).take 0xf78 ++ List.replicate 0x1088 0#8 }],
    0x1000040#64, 0x1012000) : Except String _) = _
  rw [h]
  rfl

theorem e5 (regs : List Snapshot.Region) (p : BitVec 64) (mx : Nat) :
    parseProgramHeader (fileBytes 0 58184) 58184 (fileBytes 344 (58184 - 344)) 64 448 regs p mx
      = .ok (regs, p, mx) := by
  unfold parseProgramHeader
  rw [ph5.ty, ph5.fl, ph5.off, ph5.va, ph5.fsz, ph5.msz]
  rfl

theorem e6 (regs : List Snapshot.Region) (p : BitVec 64) (mx : Nat) :
    parseProgramHeader (fileBytes 0 58184) 58184 (fileBytes 400 (58184 - 400)) 64 448 regs p mx
      = .ok (regs, p, mx) := by
  unfold parseProgramHeader
  rw [ph6.ty, ph6.fl, ph6.off, ph6.va, ph6.fsz, ph6.msz]
  rfl

theorem e7 (regs : List Snapshot.Region) (p : BitVec 64) (mx : Nat) :
    parseProgramHeader (fileBytes 0 58184) 58184 (fileBytes 456 (58184 - 456)) 64 448 regs p mx
      = .ok (regs, p, mx) := by
  unfold parseProgramHeader
  rw [ph7.ty, ph7.fl, ph7.off, ph7.va, ph7.fsz, ph7.msz]
  rfl

theorem headers :
    parseProgramHeaders (fileBytes 0 58184) 58184 64 448 8 (fileBytes 64 (58184 - 64)) [] 0#64 0
      = .ok ([reg1, reg2, reg3, reg4], 0x1000040#64, 0x1012000) := by
  rw [step 7 64 _ _ _ _ (e0 _), step 6 120 _ _ _ _ e1, step 5 176 _ _ _ _ e2,
    step 4 232 _ _ _ _ e3, step 3 288 _ _ _ _ e4, step 2 344 _ _ _ _ (e5 _ _ _),
    step 1 400 _ _ _ _ (e6 _ _ _), step 0 456 _ _ _ _ (e7 _ _ _)]
  rfl

/-- The section header table has no symbol table section. -/
theorem noSymtab :
    ∀ (n o : Nat), o + 64 * n ≤ 58184 →
      (∀ i < n, listReadU32LE (fileBytes (o + 64 * i) 8) 4 ≠ 2) →
      findSymtabShdr n (fileBytes o (58184 - o)) = none := by
  intro n
  induction n with
  | zero => intro o _ _; rfl
  | succ n ih =>
    intro o ho h
    have h0 := h 0 (by omega)
    have e : listReadU32LE (fileBytes o (58184 - o)) 4 = listReadU32LE (fileBytes (o + 64 * 0) 8) 4 := by
      rw [u32_fb o _ 4 (by omega), u32_fb _ 8 4 (by omega)]
    have hd : (fileBytes o (58184 - o)).drop 64 = fileBytes (o + 64) (58184 - (o + 64)) := by
      rw [fb_drop]; congr 1 <;> omega
    rw [findSymtabShdr, e, if_neg (by simpa using h0), hd]
    apply ih (o + 64) (by omega)
    intro i hi
    have := h (i + 1) (by omega)
    rwa [show o + 64 * (i + 1) = o + 64 + 64 * i by omega] at this

theorem shTypes : ∀ i < 13, listReadU32LE (fileBytes (57352 + 64 * i) 8) 4 ≠ 2 := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    (rw [u32_fb _ _ _ (by decide)]; exact Nat.ne_of_beq_eq_false rfl)

theorem symtab : parseSymtab (fileBytes 0 58184) 58184 57352 64 13 = .ok [] := by
  have hd : (fileBytes 0 58184).drop 57352 = fileBytes 57352 (58184 - 57352) := by
    rw [fb_drop, Nat.zero_add]
  have hn : findSymtabShdr 13 (fileBytes 57352 (58184 - 57352)) = none :=
    noSymtab 13 57352 (by decide) shTypes
  unfold parseSymtab
  rw [hd]
  simp only [hn]
  rfl

theorem valid_of (r : Snapshot.Region) (n : Nat) (hn : r.bytes.length = n)
    (h : (r.start.toNat ≥ Obj.pageSize && r.start.toNat % Obj.pageSize == 0 && n > 0 &&
      n % Obj.pageSize == 0 && r.start.toNat + n ≤ 2 ^ 48 && !(r.perm.w && r.perm.x) &&
      (r.perm.r || r.perm.w || r.perm.x)) = true) :
    regionAlignedValid r = true := by
  unfold regionAlignedValid
  rw [hn]
  exact h

theorem l1 : reg1.bytes.length = 0x1000 := by
  show (fileBytes 0 0x1000).length = 0x1000
  exact fb_length _ _
theorem l2 : reg2.bytes.length = 0xe000 := by
  show (fileBytes 0 0xe000).length = 0xe000
  exact fb_length _ _
theorem l3 : reg3.bytes.length = 0x1000 := by
  show (fileBytes 0xd000 0xe78 ++ List.replicate 0x188 0#8).length = 0x1000
  rw [List.length_append, fb_length, List.length_replicate]
theorem l4 : reg4.bytes.length = 0x2000 := by
  show (fileBytes 0xd000 0xf78 ++ List.replicate 0x1088 0#8).length = 0x2000
  rw [List.length_append, fb_length, List.length_replicate]

theorem s1 : reg1.start.toNat = 0x1000000 := rfl
theorem s2 : reg2.start.toNat = 0x1001000 := rfl
theorem s3 : reg3.start.toNat = 0x100f000 := rfl
theorem s4 : reg4.start.toNat = 0x1010000 := rfl

theorem wf : (scriptImg).WellFormed = true := by
  have hs : scriptImg.segments = [reg1, reg2, reg3, reg4] := rfl
  have hd : regionsDisjointAndAligned [reg1, reg2, reg3, reg4] = true := by
    simp only [regionsDisjointAndAligned, valid_of reg1 _ l1 rfl, valid_of reg2 _ l2 rfl,
      valid_of reg3 _ l3 rfl, valid_of reg4 _ l4 rfl, l1, l2, l3, s1, s2, s3, s4]
    rfl
  have he : entryInExecRegion scriptImg.entry [reg1, reg2, reg3, reg4] = true := by
    unfold entryInExecRegion
    simp only [List.any_cons, List.any_nil, l1, l2, l3, l4, s1, s2, s3, s4]
    rfl
  have ha : [reg1, reg2, reg3, reg4].all
      (fun r => r.start.toNat + r.bytes.length ≤ scriptImg.brkStart.toNat) = true := by
    simp only [List.all_cons, List.all_nil, l1, l2, l3, l4, s1, s2, s3, s4]
    rfl
  unfold ElfImage.WellFormed
  rw [hs, hd, he, ha]
  rfl

theorem parse : ElfImage.parse scriptElf = .ok scriptImg := by
  rw [scriptElf_eq]
  have b0 : listGetByte (fileBytes 0 58184) 0 = 0x7f := by
    rw [getByte_fb _ _ _ (by decide)]; rfl
  have b1 : listGetByte (fileBytes 0 58184) 1 = 0x45 := by
    rw [getByte_fb _ _ _ (by decide)]; rfl
  have b2 : listGetByte (fileBytes 0 58184) 2 = 0x4c := by
    rw [getByte_fb _ _ _ (by decide)]; rfl
  have b3 : listGetByte (fileBytes 0 58184) 3 = 0x46 := by
    rw [getByte_fb _ _ _ (by decide)]; rfl
  have b4 : listGetByte (fileBytes 0 58184) 4 = 2 := by
    rw [getByte_fb _ _ _ (by decide)]; rfl
  have b5 : listGetByte (fileBytes 0 58184) 5 = 1 := by
    rw [getByte_fb _ _ _ (by decide)]; rfl
  have b6 : listGetByte (fileBytes 0 58184) 6 = 1 := by
    rw [getByte_fb _ _ _ (by decide)]; rfl
  have h16 : listReadU16LE (fileBytes 0 58184) 16 = 2 := by
    rw [u16_fb _ _ _ (by decide)]; rfl
  have h18 : listReadU16LE (fileBytes 0 58184) 18 = 183 := by
    rw [u16_fb _ _ _ (by decide)]; rfl
  have h24 : listReadU64LE (fileBytes 0 58184) 24 = 16783040 := by
    rw [u64_fb _ _ _ (by decide)]; rfl
  have h32 : listReadU64LE (fileBytes 0 58184) 32 = 64 := by
    rw [u64_fb _ _ _ (by decide)]; rfl
  have h40 : listReadU64LE (fileBytes 0 58184) 40 = 57352 := by
    rw [u64_fb _ _ _ (by decide)]; rfl
  have h54 : listReadU16LE (fileBytes 0 58184) 54 = 56 := by
    rw [u16_fb _ _ _ (by decide)]; rfl
  have h56 : listReadU16LE (fileBytes 0 58184) 56 = 8 := by
    rw [u16_fb _ _ _ (by decide)]; rfl
  have h58 : listReadU16LE (fileBytes 0 58184) 58 = 64 := by
    rw [u16_fb _ _ _ (by decide)]; rfl
  have h60 : listReadU16LE (fileBytes 0 58184) 60 = 13 := by
    rw [u16_fb _ _ _ (by decide)]; rfl
  have hd : (fileBytes 0 58184).drop 64 = fileBytes 64 (58184 - 64) := by
    rw [fb_drop, Nat.zero_add]
  have e : (8 * 56 : Nat) = 448 := rfl
  have himg : ({ entry := BitVec.ofNat 64 16783040, phdrVaddr := 0x1000040#64, phent := 56,
                 phnum := 8, segments := [reg1, reg2, reg3, reg4],
                 brkStart := BitVec.ofNat 64 0x1012000, symbols := [] } : ElfImage) = scriptImg := rfl
  unfold ElfImage.parse
  simp only [fb_length, b0, b1, b2, b3, b4, b5, b6, h16, h18, h24, h32, h40, h54, h56, h58, h60,
    e, hd, headers, symtab]
  have w := wf
  rw [← himg] at w ⊢
  simp only [reduceIte, Nat.reduceLT, Nat.reduceAdd, Nat.reduceBEq, gt_iff_lt,
    Bool.false_eq_true, Bool.or_self, bind, Except.bind, pure, Except.pure, bne_self_eq_false, w,
    Bool.not_true]

end ChachaPolyCt.ParseDev

theorem solution : ElfImage.parse scriptElf = .ok scriptImg :=
  ChachaPolyCt.ParseDev.parse
