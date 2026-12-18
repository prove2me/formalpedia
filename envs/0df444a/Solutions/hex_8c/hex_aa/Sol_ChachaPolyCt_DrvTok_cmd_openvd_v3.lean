-- Prove2me | solution 1 for ChachaPolyCt.DrvTok.cmd_openvd_v3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T21:38:02.279303+00:00
-- url     : https://prove2.me/submissions/1ef18c46-cbf2-41e6-a0cc-3346d075244e

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_54.hex_0b.Def_Q850V000
import Theorems.hex_fe.hex_4a.Thm_Q850_Vec_vec_rest_q850v

section
-- module Solutions.Q850V3.Q810D.Base
/-!
# q810: from the first-form command contracts (with one extra fact) to `TokGoal_v2`

`TokGoalX` is `TokGoal` plus: each running final state is at the loop head or has file
descriptor 0 as at the token's entry. With `TokEntry_v2` it gives `TokGoal_v2`: at the loop head
the interpreter's step succeeded, and `take?` succeeds only within standard input; elsewhere the
offset `p'.pos` is the entry's `p.pos`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q810D

theorem take?_pos {stdin : Bytes} {st : St} {n : Nat} {r : Bytes × St}
    (h : take? stdin st n = some r) : r.2.pos ≤ stdin.length := by
  unfold take? at h
  split at h
  · cases h; assumption
  · cases h

theorem takeAll_pos {stdin : Bytes} :
    ∀ {st : St} {ns : List Nat} {r : List Bytes × St}, takeAll stdin st ns = some r →
      st.pos ≤ stdin.length → r.2.pos ≤ stdin.length
  | st, [], r, h, hp => by
    simp only [takeAll, Option.some.injEq] at h; subst h; exact hp
  | st, n :: ns, r, h, _ => by
    simp only [takeAll] at h
    cases h1 : take? stdin st n with
    | none => simp [h1] at h
    | some x =>
      cases h2 : takeAll stdin x.2 ns with
      | none => simp [h1, h2] at h
      | some y =>
        simp [h1, h2] at h
        subst h
        exact takeAll_pos (r := y) h2 (take?_pos h1)

theorem tokStep_pos {stdin : Bytes} {st st' : St} {t : Bytes} {v : Option Bool}
    (h : tokStep stdin st t = some (st', v)) (hp : st.pos ≤ stdin.length) :
    st'.pos ≤ stdin.length := by
  unfold tokStep at h
  cases hpt : parseTok t with
  | none => simp [hpt] at h
  | some tok =>
    simp only [hpt, Option.bind_some] at h
    cases tok <;> simp only [stepTok] at h
    all_goals
      first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hp)
      | skip
    all_goals
      first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hp)
      | skip
    all_goals
      first
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq] at h
         obtain ⟨c, -, x, hx, h⟩ := h
         have hx' := takeAll_pos hx hp
         first
         | (obtain ⟨rfl, -⟩ := h; exact hx')
         | (split at h <;> simp_all))
      | skip
    all_goals
      first
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq] at h
         obtain ⟨c, -, h⟩ := h
         obtain ⟨rfl, -⟩ := h
         exact hp)
      | skip
    all_goals
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨x, hx, h⟩ := h
      have hx' := take?_pos hx
      split at h <;> (simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hx')

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem toV1 {s : Bool → State} (he : TokEntry_v2 H E C env p s) : TokEntry H E C env p s :=
  ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, fun b => (he.2.2.2.2.1 b).1, he.2.2.2.2.2⟩

theorem post_v2 {s₀ s : State} {w : DrvArgs} (hpre : TokPre_v2 H E C env p s₀)
    (hpost : TokPost H E C env p w s₀ s)
    (hx : s.status = .Running → s.pc = loopHead ∨ w.pos = p.pos ∨
      ∀ st, DrvRep C env p s₀ st →
        ∃ st' v, tokStep s₀.os.fs.stdin st p.tok = some (st', v) ∧ st'.pos = w.pos) :
    TokPost_v2 H E C env p w s₀ s := by
  refine ⟨hpost, fun hr => ?_⟩
  obtain ⟨hfr, -, -, -, -, -, -, -, -, -, -, -, -, hloop⟩ := hpost hr
  have hstdin : s.os.fs.stdin = s₀.os.fs.stdin := hfr.2.2.2.2.1
  show w.pos ≤ s.os.fs.stdin.length
  rw [hstdin]
  rcases hx hr with hpc | hw | hst
  · obtain ⟨-, -, -, -, -, -, st, hrep, -⟩ := hpre.1
    obtain ⟨-, -, hstep⟩ := hloop hpc
    obtain ⟨st', v, hts, hrep'⟩ := hstep st hrep
    rw [← hrep'.1]
    exact tokStep_pos hts (hrep.1 ▸ hpre.2)
  · rw [hw]; exact hpre.2
  · obtain ⟨-, -, -, -, -, -, st, hrep, -⟩ := hpre.1
    obtain ⟨st', v, hts, hpos⟩ := hst st hrep
    rw [← hpos]
    exact tokStep_pos hts (hrep.1 ▸ hpre.2)

theorem goal_v2_of_X {s S' : Bool → State} (he : TokEntry_v2 H E C env p s)
    (h : TokGoalX H E C env p s S') : TokGoal_v2 H E C env p s S' := by
  obtain ⟨i1, i2, w, hl, p1, p2, hx⟩ := h
  exact ⟨i1, i2, w, hl, post_v2 (he.2.2.2.2.1 false) p1 (hx false),
    post_v2 (he.2.2.2.2.1 true) p2 (hx true)⟩

theorem treach_mono' {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q Q' : (Bool → State) → Prop} (h : TReach k St S Q) (hq : ∀ S', Q S' → Q' S') :
    TReach k St S Q' := by
  obtain ⟨tr, S', h1, h2, h3⟩ := h
  exact ⟨tr, S', h1, h2, hq _ h3⟩

theorem cmd_v2_of_X {k : State → State} {s : Bool → State} {T : BitVec 64} {M : Prop}
    (he : TokEntry_v2 H E C env p s) (h : CmdX k H E C env p s T M) : Cmd_v2 k H E C env p s T M :=
  fun V hV hM => treach_mono' (h V hV hM) (fun _ hq => goal_v2_of_X he hq)

end Q810D
end

section
-- module Solutions.Q850V3.Q810D.Q786.Common
/-!
# q786 (copied from q771): determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

set_option maxRecDepth 100000

namespace Q786

/-! ## Instruction fetch from `ImageLoaded` -/

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) := by
  have e : a.toNat = 0x1001000 + o := by rw [ha, BitVec.toNat_ofNat]; omega
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = scriptElfAt (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = 0x1001000#64 + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e']; exact this
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [e0, Nat.add_zero] at k0
  have a1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have a2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : a + BitVec.ofNat 64 2 + 1#64 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc]; rfl
  have hexec : m.canExec a 4 = true := by
    unfold Mem.canExec
    simp only [Mem.allPerm, a2, a3]
    rw [a1, k0.1, k1.1, k2.1, k3.1]
    rfl
  have hread : m.read32 a = word o := by
    unfold Mem.read32 word
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Mem
/-!
# q786 (copied from q771): reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

theorem isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  refine ⟨(perm_write8 m a x v).trans h.1, ?_⟩
  by_cases e : x = a
  · subst e
    unfold Mem.metaReadable Mem.write8
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · have h2 := h.2
    unfold Mem.metaReadable at h2 ⊢
    unfold Mem.write8
    simp only [if_neg e]
    exact h2

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem code_write8 {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : Code m) (ha : IsRw m a) :
    Code (m.write8 a v) := by
  intro i hi
  have hi' := h i hi
  have ne : 0x1001000#64 + BitVec.ofNat 64 i ≠ a := by
    intro e
    rw [e, ha.1] at hi'
    exact absurd hi'.1 (by decide)
  rw [perm_write8, read8_write8, if_neg ne]
  exact hi'

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

theorem code_write64 {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : Code m) (ha : RwN m a 8) :
    Code (m.write64 a v) := by
  unfold Mem.write64
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _
    (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (k 4 (by omega)))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (k 5 (by omega))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 6 (by omega)))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 7 (by omega))))))))

theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write32_off (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Off x a 4) :
    (m.write32 a v).read8 x = m.read8 x := by
  unfold Mem.write32
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

theorem bytes32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read32_write32_same (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  unfold Mem.read32 Mem.write32
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes32 v

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

theorem read32_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 4 a 8) :
    (m.write64 a v).read32 x = m.read32 x :=
  read32_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

theorem read64_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 8 a 4) :
    (m.write32 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TExec
/-!
# q786: lockstep execution of two runs to an arbitrary stop (the driver's token)

`TReach k St S Q`: the two states `S false`, `S true` run, each to the first state where its stop
`St b` holds, with constant-time equivalent effect traces, to states satisfying `Q`. This is
q771's `Reach` (calls, stop `NStop`) with the stop a parameter, so that `main`'s token code, which
stops at `TokStop` and runs inside `main`, can be executed the same way.

- `TReach.done`, `tstep` (one instruction, the same in both runs, same clean effects), `tstepA`
  (no effects of its own), `tstepLdr`, `tstepStr`;
- `treach_call`: an inner call under its `CtCallOut` contract (its `StaysNested` keeps its states
  off any stop whose running states are in `main`);
- `ctRun_of_treach`: the `CtRun` of the code from `entry` to `stop`, from `TReach` of every
  admissible pair.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

theorem ctTraceEquiv_append {a b c d : List Effect} (h1 : ctTraceEquiv a b)
    (h2 : ctTraceEquiv c d) : ctTraceEquiv (a ++ c) (b ++ d) := by
  obtain ⟨t, ha, hb⟩ := h1
  obtain ⟨u, hc, hd⟩ := h2
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ha hc, app _ _ _ _ hb hd⟩

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) :=
  ctTraceEquiv_append (ctTraceEquiv_of_clean hc) h

variable {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
  {Q : (Bool → State) → Prop}

theorem _root_.ChachaPolyCt.DrvTok.TReach.done (hs : ∀ b, St b (S b)) (h : Q S) : TReach k St S Q :=
  ⟨fun _ => [], S, fun b => .here (hs b), ⟨[], rfl, rfl⟩, h⟩

/-- One instruction, the same in both runs, with the same clean effects. -/
theorem tstep (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, ctTraceEquiv_prefix hcl' hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
    rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
  have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

/-- A DIT-covered instruction without effects of its own. -/
theorem tstepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  refine tstep pcv o i [] f hdec ha ho h4 hi hg hpc hns hx (fun b => ?_) clean_nil h
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

/-- A load from readable memory, the same address in both runs. -/
theorem tstepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : TReach k St (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) h
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- A store to writable memory, the same address in both runs. -/
theorem tstepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : TReach k St (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_write _ _) h
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-! ## Inner calls -/

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Dispatch
/-!
# q786: leaf calls from `main` inside a token (the dispatch chain's `strncmp`/`strcmp`)

`CallInv env p s₀ S R`: both runs at `main`'s stack pointer, the image loaded, the shared
environment, memory changed since the token's entry `s₀` only in the scratch stack and the extra
bytes `R` (permissions and VM metadata not at all), the operating-system state and the thread
pointer unchanged, and the two runs low-equivalent for the token's secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem metaReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) : m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p, v⟩, c⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, c'⟩ <;>
    rw [h1] at hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  rw [hv]

theorem isRw_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp.trans h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem isReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) : IsReadable m' a :=
  ⟨by rw [hp]; exact h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem inWritableImage_inImage {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h
  unfold InImage InRange
  have e1 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e2 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  have e3 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1, e2] at h; rw [e3]
  omega

theorem memFrame_mono {A B : BitVec 64 → Prop} {s₁ s₂ : State} (h : MemFrame A s₁ s₂)
    (hab : ∀ a, A a → B a) : MemFrame B s₁ s₂ :=
  fun a ha => h a (fun h' => ha (hab a h'))

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Frame
/-!
# q786: `DrvMem` survives code that writes only `main`'s frame and the scratch stack

`drvMem_of_frame`: from `DrvMem` at `s₀`, a later state with the same permissions, VM metadata,
operating-system state, thread pointer and stack pointer, whose bytes differ only in `main`'s frame
and the scratch stack below it, satisfies `DrvMem` for the same parameter. (The representations
`HInv` and `EInv` are carried by the families' `frame` clauses.) This covers every stretch of a
token between calls that change other memory: `main`'s own stores to its locals, and leaf calls
that write only their own stack.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem toNat_add_ofNat (a : BitVec 64) (j : Nat) (h : a.toNat + j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem readLe_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a n = readLe m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
    show (m'.read8 a).toNat + 256 * readLe m' (a + 1#64) n =
      (m.read8 a).toNat + 256 * readLe m (a + 1#64) n
    rw [h0, ih (fun j hj => ?_)]
    rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]]
    exact h (j + 1) (by omega)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

theorem hooks_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *
  omega

theorem drvGlobals_image {a : BitVec 64} (h : DrvGlobals a) : InImage a := by
  simp only [DrvGlobals, InRange, InImage, slotsAddr, BitVec.toNat_ofNat] at *
  omega

/-- A byte at offset `j < n` of a range `[x, x + n)` that does not wrap. -/
theorem inRange_off (x : BitVec 64) (n j : Nat) (hj : j < n) (hx : x.toNat + n ≤ 2 ^ 64) :
    InRange x n (x + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [toNat_add_ofNat x j (by omega)]
  omega

/-- Every byte of a range inside the image. -/
theorem img_range (x : BitVec 64) (n : Nat) (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000) :
    ∀ j, j < n → InImage (x + BitVec.ofNat 64 j) := by
  intro j hj
  unfold InImage InRange
  rw [toNat_add_ofNat x j (by omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem drvMem_of_frame {prog : Program}
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {env : HeapEnv} {p : DrvArgs} {s₀ s : State}
    (hd : DrvMem H E env p s₀) (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hos : s.os = s₀.os) (htp : s.tpidrEl0 = s₀.tpidrEl0) : DrvMem H E env p s := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have nOth : ∀ a, ¬ env.others a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => ha (dReg a h).1)
  have nImg : ∀ a, InImage a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    nOth a (fun h => env.others_offImage a h ha)
  have hlive := (hH.live env p.L p.R p.b p.n p.t s₀ dH).2
  have nLive : ∀ e ∈ p.L, ∀ a, InRange e.1 e.2 a → s.mem.read8 a = s₀.mem.read8 a :=
    fun e he a ha => nOth a ((hlive e he).2 a ha).2.1
  have rd : ∀ a, IsReadable s₀.mem a → IsReadable s.mem a := fun a h =>
    isReadable_of_pv (hpv a).1 (hpv a).2 h
  have rw' : ∀ a, IsRw s₀.mem a → IsRw s.mem a := fun a h => isRw_of_pv (hpv a).1 (hpv a).2 h
  have imgLe : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → InImage (x + BitVec.ofNat 64 j)) →
      readLe s.mem x n = readLe s₀.mem x n := fun x n h =>
    readLe_congr fun j hj => nImg _ (h j hj)
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => dDis a h ha)
  refine ⟨hst, hsp.trans d2, ?_, ?_, dB, ?_, ?_, ?_, ?_, ?_, ?_, dLe, dC0, ?_, ?_, dAb, dPb,
    hos ▸ dIn, hos ▸ dOut, fun a ha => ⟨(dReg a ha).1, rw' a (dReg a ha).2⟩, dAo, dDis, ?_, dAl,
    dLo, dHi⟩
  · -- the allocator's representation
    refine hH.frame env p.L p.R p.b p.n p.t s₀ s dH ⟨fun a => hpv a, fun a _ ho _ => nOth a ho,
      by rw [hos], by rw [hos], by show s.os.physMemAvail = s₀.os.physMemAvail; rw [hos], htp⟩
  · -- the error queue's
    refine hE.frame env p.O p.Q s₀ s dE ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, ?_⟩, htp⟩
    rcases ha with ha | ⟨e, he, ha⟩
    · exact nImg a (errStatic_image ha)
    · exact nLive e (dB.2.2.1 e he) a ha
  · -- the contexts' size prefixes
    intro x hx
    rw [← dPre x hx]
    obtain ⟨hL, -⟩ := dB.2.2.2.2.1 x hx
    have hb := (hlive _ hL).1
    refine readLe_congr fun j hj => nLive _ hL _ (inRange_off _ _ _ (by simp [ctxBlock]; omega)
      (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rd a (dHk a ha).1, (nImg a (hooks_image ha)).trans (dHk a ha).2⟩
  · refine ⟨htp.trans dEnv.1, fun a ha => rw' a (dEnv.2.1 a ha), fun a ha => ?_⟩
    refine (nImg a ?_).trans (dEnv.2.2 a ha)
    simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
    omega
  · rw [← dSl]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals; exact (inRange_off slotsAddr 24 j (by omega) (by decide)))
  · rw [← dNs]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (8 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · rw [← dCap]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (16 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · -- the table's entries
    intro j hj
    have hcap : p.cap ≠ 0 := by omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := by
      have := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
      exact this.1
    have hb := (hlive _ hT).1
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho =>
      nLive _ hT _ (inRange_off _ _ _ (by simp only at hb ⊢; omega) (by simp only at hb ⊢; omega))
    have h0 := dEnt j hj
    revert h0
    cases p.slots[j]'hj with
    | none => intro h0; show s.mem.read8 _ = _; rw [tb 9 (by omega)]; exact h0
    | some x =>
      rintro ⟨e1, e2, e3⟩
      refine ⟨?_, by rw [tb 8 (by omega)]; exact e2, by rw [tb 9 (by omega)]; exact e3⟩
      rw [← e1]
      refine readLe_congr fun i hi => ?_
      have := tb i (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · -- the command line
    obtain ⟨a1, a2, a3⟩ := dArgv
    refine ⟨a1, fun j hj => ⟨?_, ?_⟩, fun a ha => rd a (a3 a ha)⟩
    · rw [← (a2 j hj).1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · refine (readBytes_congr fun i hi => hDis _ (Or.inr ⟨j, hj, ?_⟩)).trans (a2 j hj).2
      exact inRange_off _ _ _ hi (by have := dPb j hj; omega)
  · -- the exit path's view
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := dExit
    have il : ∀ (x : BitVec 64) (n : Nat), 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 →
        readLe s.mem x n = readLe s₀.mem x n := fun x n h => imgLe x n (img_range x n h)
    refine ⟨fun a ha => rd a (x1 a ha), fun a ha => rw' a (x2 a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x3
    · rw [il _ _ (by decide)]; exact x4
    · rw [il _ _ (by decide)]; exact x5
    · rw [nImg _ (by simp only [InImage, InRange, libcAddr, BitVec.reduceAdd, BitVec.toNat_ofNat]; omega)]
      exact x6
    · rw [il _ _ (by decide)]; exact x7
    · rw [il _ _ (by decide)]; exact x8
    · rw [il _ _ (by decide)]; exact x9
    · rw [il _ _ (by decide)]; exact x10
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x11
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x12

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Steps
/-!
# q786: the effects of the register and branch instructions `main`'s dispatch uses
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem exec_movx (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, shift64]

theorem exec_adrp (s : State) (d : BitVec 5) (off v : BitVec 64) (hd : (d == 31#5) = false)
    (h : (s.pc &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]
  rw [addWC_add]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_cbz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 false (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Probe
/-!
# q786: one probe of `main`'s dispatch chain

`mov x0, x27; adrp x1, 0x1000000; add x1, x1, #lit; mov w2, #n; bl strncmp; cbz w0, target`:
both runs call `strncmp(tok, lit, n)` and branch the same way on its public result.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

theorem tokLike_tokStop (s : Bool → State) : TokLike (fun b => TokStop (s b)) := by
  intro b u h hr
  rcases h with ⟨-, -, (⟨h, -⟩ | h)⟩ | ⟨c, h⟩ | ⟨c, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

theorem not_stop {St : Bool → State → Prop} (h : TokLike St) {u : State} {b : Bool}
    (hr : u.status = .Running) (h1 : u.pc ≠ loopHead) (h2 : u.pc ≠ mainEpilogue) : ¬ St b u :=
  fun hs => (h b u hs hr).elim h1 h2

/-- Changing registers and `pc` keeps `CallInv` when every register outside `x0`–`x18` ends equal
in the two runs. -/
theorem callInv_regs {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, pc := pc' }) R := by
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, sp, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11,
      l12, l13, l14, l15⟩⟩

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Lits
/-!
# Strings the dispatch compares: literals in read-only data, the token on the command line

`CStrAt` facts for the dispatch's `strncmp`/`strcmp` arguments, their transport along a
`MemFrame`, and the secrecy facts (`drvSec` memory is off the image and off the command line).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- `CStrAt` along a memory frame that misses the string. -/
theorem cstrAt_frame {fp : BitVec 64 → Prop} {s₀ s : State} {a : BitVec 64} {u : Bytes}
    (hf : MemFrame fp s₀ s) (h : CStrAt s₀.mem a u)
    (hd : ∀ j, j ≤ u.length → ¬ fp (a + BitVec.ofNat 64 j)) : CStrAt s.mem a u := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [← h.2.2.1]; unfold readBytes
    refine List.map_congr_left (fun j hj => ?_)
    have hj := List.mem_range.mp hj
    exact (hf _ (hd j (by omega))).2.2
  · intro j hj
    obtain ⟨hp, hv, -⟩ := hf _ (hd j hj)
    obtain ⟨⟨q, hq, hr⟩, hm⟩ := h.2.2.2 j hj
    refine ⟨⟨q, by rw [hp]; exact hq, hr⟩, ?_⟩
    rw [metaReadable_of_pv hp hv]; exact hm

theorem cstr_tok (p : DrvArgs) : cstr (p.args.getD (p.i - 1) []) = tokStr p ++ [0#8] := by
  unfold cstr tokStr DrvArgs.tok; rw [List.getD_eq_getElem?_getD]

theorem tokStr_nz (p : DrvArgs) : ∀ b ∈ tokStr p, b ≠ 0#8 := by
  intro b hb
  unfold tokStr at hb
  have := List.all_takeWhile (p := fun x : BitVec 8 => decide (x ≠ 0#8)) (l := p.tok)
  rw [List.all_eq_true] at this
  simpa using this b hb

/-- The token is a C string on the command line, and every byte of it is command line. -/
theorem tok_cstrAt {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : DrvArgs}
    {s : State} (hd : DrvMem H E env p s) (hi1 : 1 ≤ p.i) (hi2 : p.i ≤ p.args.length) :
    CStrAt s.mem (tokAddr p) (tokStr p) ∧
      readLe s.mem (p.argv + BitVec.ofNat 64 (8 * p.i)) 8 = (tokAddr p).toNat ∧
      ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hav, -, hb48, -⟩ := hd
  obtain ⟨hlen, hj, hrd⟩ := hav
  have hlt : p.i - 1 < p.argp.length := by omega
  have ht : tokAddr p = p.argp[p.i - 1]'hlt := by
    unfold tokAddr; rw [List.getElem?_eq_getElem hlt]; rfl
  obtain ⟨hle, hbytes⟩ := hj (p.i - 1) hlt
  have hcl := cstr_tok p
  have hlen' : (cstr (p.args.getD (p.i - 1) [])).length = (tokStr p).length + 1 := by
    rw [hcl, List.length_append, List.length_singleton]
  have hmem : ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
    intro a ha
    refine Or.inr ⟨p.i - 1, hlt, ?_⟩
    rw [hlen', ← ht]; exact ha
  have h48 := hb48 (p.i - 1) hlt
  rw [hlen', ← ht] at h48
  refine ⟨⟨by omega, tokStr_nz p, ?_, ?_⟩, ?_, hmem⟩
  · rw [← hlen', ht, hbytes, hcl]
  · intro j hj
    apply hrd; apply hmem
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [ht, ← hle]; congr 2; congr 1; omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.BlCall
/-! # q786: `bl strncmp` / `bl strcmp` from `main`, through the call to its return site -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem bl_step {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (offbl tgt : BitVec 64)
    (hdec : decode (word o) = some (.bl offbl)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hbl : BitVec.ofNat 64 (0x1001000 + o) + offbl = tgt)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (h : TReach k St (fun b => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt (S b)) Q) :
    TReach k St S Q := by
  refine tstepA _ o _ (fun _ s => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt s)
    hdec rfl ho h4 (by simp) rfl (fun _ _ => rfl) hg hpc
    (fun b => not_stop htl (hg b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => ?_) h
  have e1 : (S b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4) := by
    rw [hpc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have e2 : (S b).pc + offbl = tgt := by rw [hpc b, hbl]
  rw [exec_bl]
  simp only [e1, e2, blS]

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Entry
/-!
# q786: the token's entry and the dispatch invariant `DAt`

From an admissible entry pair (`TokEntry`) at the loop head: the stack facts every call needs,
`CallInv` at the start, and `DAt` (the dispatch invariant: `CallInv`, the `pc`, the callee-saved
registers as at entry except `x27`, which holds the token's address).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tokEntry_drvMem {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvMem H E env p (s b) := (h.2.2.2.2.1 b).1.1

theorem tokEntry_drvAt {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvAt H E env p (s b) := (h.2.2.2.2.1 b).1

/-- The stack facts from the driver's state. -/
theorem stack_facts {s : State} (hd : DrvMem H E env p s) :
    (∀ a, DrvScratch p a → IsRw s.mem a ∧ ¬ InImage a) ∧
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat ≤ 2 ^ 48 ∧ p.sp.toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, hal, hlo, h48⟩ := hd
  refine ⟨fun a ha => ⟨(hreg a (Or.inr ha)).2, env.others_offImage a (hreg a (Or.inr ha)).1⟩,
    hlo, by simp only [mainFrameSize] at h48; omega, hal⟩

/-- The token's string, at any point of the dispatch. -/
theorem tok_at {s : Bool → State} (h : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    (hR : ROk p R) {U : Bool → State} (hU : CallInv p s U R) (b : Bool) :
    CStrAt (U b).mem (tokAddr p) (tokStr p) := by
  have hd := tokEntry_drvMem h b
  have hi := tokEntry_drvAt h b
  obtain ⟨ht, -, hm⟩ := tok_cstrAt hd hi.2.2.2.2.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.2
  refine cstrAt_frame (hU.fr b) ht (fun j hj => ?_)
  have ha : ArgvMem p (tokAddr p + BitVec.ofNat 64 j) := by
    apply hm; unfold InRange
    rw [toNat_add_ofNat _ _ (by have := ht.1; omega)]; omega
  rintro (hs | hr)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdisj, -⟩ := hd
    exact hdisj _ (Or.inr hs) ha
  · exact (hR _ hr).1 ha

end Q786

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `DAt` after callee-saved registers were kept. -/
theorem dAt_of {s U V : Bool → State} {R : BitVec 64 → Prop} {pc pc' : BitVec 64}
    (hU : DAt p s R pc U) (hV : CallInv p s V R) (hpc : ∀ b, (V b).pc = pc')
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (U b).regs.read i) :
    DAt p s R pc' V :=
  ⟨hV, hpc, fun b i h1 h2 h27 => (hcs b i h1 h2).trans (hU.cs b i h1 h2 h27),
    fun b => (hcs b 27#5 (by decide) (by decide)).trans (hU.x27 b)⟩

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Head
/-!
# q786: the loop head: `ldr x27, [x25, x24, lsl #3]` and the first probe (`strncmp(tok, "new:", 4)`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Chain
/-!
# q786: the dispatch's standard probes, `0x1001770` to `0x10018a7`

Thirteen `strncmp` probes in a row (`init:` … `getiv:`), each a `probeD`. Every match goes to
its command's code (a hypothesis here); no match goes on to the `taglen:` probe at `0x10018a8`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem dAt_pc {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop} {pc pc' : BitVec 64}
    {U : Bool → State} (h : DAt p s R pc U) (e : pc = pc') : DAt p s R pc' U := e ▸ h

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Store
/-! # q786: an 8-byte store of a public value inside the frame `R` keeps `CallInv` -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem vmMeta_write8_of {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : m.metaReadable a = true)
    (x : BitVec 64) : (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    unfold Mem.vmMeta Mem.write8
    unfold Mem.metaReadable at h
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩
    · rfl
    · rfl
    · rw [hc] at h
      simp only [VmMeta.readable, VmMeta.onWrite, Bool.not_eq_true'] at h ⊢
      cases w; simp only at h ⊢; rw [h]
  · exact vmMeta_write8_ne m a x v e

theorem write64_pv {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : RwN m a 8) (x : BitVec 64) :
    (m.write64 a v).perm x = m.perm x ∧ (m.write64 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 8 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 8 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write64
  refine step _ 7 _ (by omega) (step _ 6 _ (by omega) (step _ 5 _ (by omega) (step _ 4 _ (by omega)
    (step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))))))) x

theorem read8_write64_congr {m m' : Memory} (a v x : BitVec 64) (h : m.read8 x = m'.read8 x) :
    (m.write64 a v).read8 x = (m'.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8, h]

theorem off_of_ne {x a : BitVec 64} (h : ∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) : Off x a 8 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 8 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

/-- An 8-byte store of the same value at the same address in both runs, every byte in `R`,
writable and off the image, keeps `CallInv`. -/
theorem callInv_store {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea v pc' : BitVec 64) (hw : ∀ b, RwN (S b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write64 ea v, pc := pc' }) R := by
  have hpv := fun b => write64_pv (m := (S b).mem) v (hw b)
  have img : ∀ x, InImage x → Off x ea 8 := fun x hx =>
    off_of_ne (fun i hi e => hni i hi (e ▸ hx))
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · exact code_write64 v (g b).1 (hw b)
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hoff : Off (r.start + BitVec.ofNat 64 i) ea 8 := off_of_ne (fun j hj e => by
        have hrw := ((hw b) j hj).1
        rw [← e, a1] at hrw
        have hp : r.perm = Perm.rw := Option.some.inj hrw
        rw [hp] at hf
        revert hf; decide)
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ hoff]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ (img _ hin)]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [read8_write64_off _ _ _ _ (img _ hin)]; exact e3 a ha
  · have hoff : Off x ea 8 := off_of_ne (fun i hi e => hx (Or.inr (e ▸ hR i hi)))
    obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (read8_write64_off _ _ _ _ hoff).trans f3⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      fun a ha => read8_write64_congr _ _ _ (l7 a ha), l8, rfl, l10, l11, l12, l13, l14, l15⟩

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Tail
/-!
# q786: generic dispatch steps (`dstep`, `pstep`) and the frame slot `main` writes

`dstep`: one pure instruction writing a low register (`x0`–`x18`) in both runs, in terms of
`DAt`. `pstep`: one pure instruction changing only `pc`. `slot p`: the local at `sp + 0x70`
(`stur x24, [x29, #-0x30]`), the only memory the dispatch writes outside the calls.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop}

theorem dstep (htl : TokLike St) (o : Nat) (i : Instr) (d : BitVec 5) (hd : d.toNat ≤ 18)
    (val : Bool → BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    {U : Bool → State} (hU : DAt p s R (BitVec.ofNat 64 (0x1001000 + o)) U)
    (hx : ∀ b, execInstPure i (U b) = wrS d (val b) ((U b).pc + 4#64) (U b))
    (h : DAt p s R (BitVec.ofNat 64 (0x1001000 + (o + 4)))
        (fun b => wrS d (val b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) →
      TReach k St (fun b => wrS d (val b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) Q) :
    TReach k St U Q := by
  have epc : ∀ b, (U b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := fun b => by
    rw [hU.pc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
      Nat.add_assoc]
  refine tstepA _ o i (fun b u => wrS d (val b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) u)
    hdec rfl ho h4 hi hcov hbase (fun b => hU.inv.good b) hU.pc
    (fun b => not_stop htl (hU.inv.good b).2.1 (by rw [hU.pc b]; exact hnl.1)
      (by rw [hU.pc b]; exact hnl.2)) (fun b => by rw [hx b, epc b]) (h ?_)
  have n27 : d ≠ 27#5 := fun e => by rw [e] at hd; simp at hd
  refine ⟨?_, fun b => rfl, fun b j h1 h2 h27 => ?_, fun b => ?_⟩
  · exact callInv_regs hU.inv (fun b => (U b).regs.write d (val b)) _ (fun j hj => by
      have nd : j ≠ d := fun e => hj (by rw [e]; exact hd)
      simp only [rd_write, nd, if_false]
      exact hU.inv.low.1 j (by simpa [drvSec] using hj))
  · have nd : j ≠ d := fun e => by rw [e] at h1; omega
    simp only [wrS, rd_write, nd, if_false]; exact hU.cs b j h1 h2 h27
  · simp only [wrS, rd_write, Ne.symm n27, if_false]; exact hU.x27 b

theorem slot_mainLocals {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainLocals p a := by
  unfold slot InRange at h
  unfold MainLocals InRange mainLocalsSize
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem slot_mainFrame {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainFrame p a := by
  have := slot_mainLocals h48 h
  unfold MainLocals InRange mainLocalsSize at this
  unfold MainFrame InRange mainFrameSize
  omega

theorem rOk_slot {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {u : State}
    (hd : DrvMem H E env p u) : ROk p (slot p) := by
  intro a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -, -, -, h48⟩ := hd
  have hf := slot_mainFrame h48 ha
  exact ⟨hdisj a (Or.inl hf), env.others_offImage a (hreg a (Or.inl hf)).1⟩

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Probes2
/-!
# q786: the dispatch's last probes (`taglen:` with its `stur`, `query:`, `err`, `clear`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `x29` at any point of the dispatch. -/
theorem dAt_x29 {s U : Bool → State} {R : BitVec 64 → Prop} {pc : BitVec 64}
    (he : TokEntry H E C env p s) (hU : DAt p s R pc U) (b : Bool) :
    (U b).regs.read 29#5 = p.sp + 0xa0#64 := by
  rw [hU.cs b 29#5 (by decide) (by decide) (by decide)]
  exact (tokEntry_drvAt he b).2.2.2.2.2.2.2.2.1

/-- `x24` at any point of the dispatch. -/
theorem dAt_x24 {s U : Bool → State} {R : BitVec 64 → Prop} {pc : BitVec 64}
    (he : TokEntry H E C env p s) (hU : DAt p s R pc U) (b : Bool) :
    (U b).regs.read 24#5 = BitVec.ofNat 64 p.i := by
  rw [hU.cs b 24#5 (by decide) (by decide) (by decide)]
  exact (tokEntry_drvAt he b).2.2.2.2.2.1

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Epi
/-!
# q786: a token that stops at `main`'s epilogue with `p' = p`

`epi_goal`: from the dispatch invariant at `mainEpilogue` with `x0` equal in both runs, the
token's goal `Q810D.TokGoalX` holds with the next parameter `p` (nothing allocated, nothing freed).
`malformed`: the malformed-token exit (`mov w0, #2` at `0x1002948`, then the epilogue).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem lowEq_exit {p : DrvArgs} {u v : State} (h : LowEq (drvSec p false) u v)
    (h0 : u.regs.read 0 = v.regs.read 0) : LowEq (drvSec p true) u v := by
  obtain ⟨l1, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases e : i = 0#5
  · subst e; exact h0
  · exact l1 i (fun h' => hi (by simp only [drvSec] at h' ⊢; exact ⟨h'.1, fun ⟨_, e'⟩ => e e'⟩))

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TailExec
/-! # q786: exec lemmas for the next-token tail (`ldp`, `mov w0, wzr`, `cmp`, `b.ne`, `b`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, awc_sub]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_ne (x y : BitVec 64) : ConditionHolds .NE (cmp64 x y) = decide (x ≠ y) := by
  show (!(cmp64 x y).z) = _
  rw [cmp64_z, ← decide_not]

theorem exec_cmpx (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := cmp64 (s.regs.read n) (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, hm, shift64, cmp64,
    CpuState.setPState]

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rfl

theorem exec_bne (s : State) (off : BitVec 64) :
    execInstPure (.bCond .NE off) s
      = { s with pc := if ConditionHolds .NE s.pstate then s.pc + off else s.pc + 4#64 } := by
  simp only [execInstPure]
  split <;> rfl

theorem exec_b (s : State) (off : BitVec 64) : execInstPure (.b off) s = { s with pc := s.pc + off } :=
  rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-- `ldp x_d1, x_d2` of two doublewords without write-back, the same address in both runs. -/
theorem tstepLdp {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : TReach k St (fun b => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) (S b)) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) s)
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b, ldpS]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.NextTok
/-!
# q786: the next-token tail at `0x1001c24`

`ldp x24, x8, [x29, #-0x30]; mov w0, wzr; add x24, x24, #1; cmp x24, x8; b.ne loop; b epilogue`.
`next_tail`: from a state at `0x1001c24` meeting `TokPost` without its loop-head clause
(`TokPostM`), with the interpreter's step, the token stops at the loop head (index `i + 1`) or,
after the last token, at `main`'s epilogue, and `Q810D.TokGoalX` holds.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- A register, flags and `pc` change keeps `TokPostM`. -/
theorem tokPostM_regs {prog : Program}
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {env : HeapEnv} {p p' : DrvArgs} {s₀ w : State}
    (h : TokPostM H E env p p' s₀ w) (R : RegFile) (ps : PState) (pc : BitVec 64) :
    TokPostM H E env p p' s₀ { w with regs := R, pstate := ps, pc := pc } := by
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3, hd⟩ := h
  exact ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3,
    drvMem_of_frame hH hE hd hd.1 rfl (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl rfl⟩

/-- A slot representation depends only on memory. -/
theorem slotRep_mem {prog : Program} {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop} (hC : CtxOk prog H E C) {env : HeapEnv}
    {s s' : State} (hm : s'.mem = s.mem) (x : Option SlotPub) (c : Option Ctx)
    (h : SlotRep C env s x c) : SlotRep C env s' x c := by
  cases x <;> cases c <;> simp only [SlotRep] at h ⊢
  exact ⟨hC.frame env _ _ s s' h.1 (fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩), h.2⟩

theorem drvRep_mem {prog : Program} {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop} (hC : CtxOk prog H E C) {env : HeapEnv}
    {p : DrvArgs} {s s' : State} (hm : s'.mem = s.mem) {st : St} (h : DrvRep C env p s st) :
    DrvRep C env p s' st :=
  ⟨h.1, h.2.1, fun x hx => slotRep_mem hC hm x.1 x.2 (h.2.2 x hx)⟩

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q788.Exec
/-!
# q788: exec lemmas for `write_u64`, `aead_of` and the `query:` command
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

theorem exec_subsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) s
      = { s with sp := s.sp - imm.setWidth 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [awc_sub]

theorem exec_addsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp imm false) s
      = { s with sp := s.sp + imm.setWidth 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add]

theorem exec_addspr (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp + imm.setWidth 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rw [addWC_add]

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [addWC_add]

theorem exec_subr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n - s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [awc_sub]

theorem exec_bcond (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  simp only [execInstPure]
  split <;> rfl

theorem exec_movxzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, shift64]

theorem exec_stp (s : State) (a c : BitVec 5) (off ea : BitVec 64)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off)) s
      = { s with mem := (s.mem.write64 ea (s.regs.read a)).write64 (ea + 8#64) (s.regs.read c), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, MemWidth.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, ha, hc, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC]

theorem eff_stp (s s' : State) (a c : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off))
      = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  have h2 : s.mem.canWrite (ea + BitVec.ofNat 64 8) 8 = true := canWrite_rw hw2
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode,
    CpuState.readReg64, hea, pairMemWidth, MemWidth.bytes, canWrite_rw hw1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false]

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.Inv
/-!
# q788: `CallInv` for states off `main`'s stack pointer (the shadow `WInv`)

Inside a function `main` calls, the stack pointer is below `p.sp`, so `CallInv` (which fixes
`sp = p.sp`) does not hold. `WInv p s₀ R Y` asks `CallInv` of the shadow states `Y b` with `sp`
reset to `p.sp` and `pc` to `0`: all of `CallInv` except the stack pointer and `pc`, which are
tracked by hand.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

/-- Change registers, stack pointer, `pc` and flags: keeps `CallInv` with `sp := p.sp` when the
registers outside `x0`–`x18` agree. -/
theorem callInv_set {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, sp := p.sp, pc := pc', pstate := ps b }) R := by
  obtain ⟨g, il, _, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, fun _ => rfl, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, fun hf => absurd trivial hf, l5, l6,
      l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩⟩

theorem wInv_of {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) : WInv p s₀ R S :=
  callInv_set h (fun b => (S b).regs) 0#64 (fun b => (S b).pstate)
    (fun i hi => h.low.1 i (by simpa [drvSec] using hi))

theorem wInv_set {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (Rf : Bool → RegFile) (spf pcf : Bool → BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    WInv p s₀ R (fun b => { Y b with regs := Rf b, sp := spf b, pc := pcf b, pstate := ps b }) :=
  callInv_set h Rf 0#64 ps hpub

/-- Back to `CallInv` once the stack pointer is `p.sp` again. -/
theorem callInv_of_wInv {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (pc' : BitVec 64) :
    CallInv p s₀ (fun b => { Y b with sp := p.sp, pc := pc' }) R :=
  callInv_set h (fun b => (Y b).regs) pc' (fun b => (Y b).pstate)
    (fun i hi => h.low.1 i (by simpa [drvSec] using hi))

theorem wInv_good {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) : Good Y := fun b => h.good b

theorem wInv_low {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (i : BitVec 5) (hi : 18 < i.toNat) :
    (Y false).regs.read i = (Y true).regs.read i :=
  h.low.1 i (by simp [drvSec]; omega)

theorem callInv_frame {p : DrvArgs} {s₀ S : Bool → State} {R R' : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (hR : ∀ a, DrvScratch p a ∨ R a → DrvScratch p a ∨ R' a) :
    CallInv p s₀ S R' :=
  ⟨h.good, h.il, h.sp, h.envok, fun b => memFrame_mono (h.fr b) hR, h.pv, h.os, h.tp, h.low⟩

/-- An 8-byte store to the scratch stack (values may differ in the two runs: the scratch stack is
secret) keeps `CallInv`. -/
theorem callInv_storeS {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea pc' : BitVec 64) (v : Bool → BitVec 64)
    (hw : ∀ b, RwN (S b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hscr : ∀ i, i < 8 → DrvScratch p (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write64 ea (v b), pc := pc' }) R := by
  have hpv := fun b => write64_pv (m := (S b).mem) (v b) (hw b)
  have img : ∀ x, InImage x → Off x ea 8 := fun x hx =>
    off_of_ne (fun i hi e => hni i hi (e ▸ hx))
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · exact code_write64 (v b) (g b).1 (hw b)
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hoff : Off (r.start + BitVec.ofNat 64 i) ea 8 := off_of_ne (fun j hj e => by
        have hrw := ((hw b) j hj).1
        rw [← e, a1] at hrw
        have hp : r.perm = Perm.rw := Option.some.inj hrw
        rw [hp] at hf
        revert hf; decide)
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ hoff]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ (img _ hin)]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [read8_write64_off _ _ _ _ (img _ hin)]; exact e3 a ha
  · have hoff : Off x ea 8 := off_of_ne (fun i hi e => hx (Or.inr (e ▸ hR i hi)))
    obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (read8_write64_off _ _ _ _ hoff).trans f3⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    refine ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      fun a ha => ?_, l8, rfl, l10, l11, l12, l13, l14, l15⟩
    have hoff : Off a ea 8 := off_of_ne (fun i hi e => ha (Or.inr (e ▸ hscr i hi)))
    simp only
    rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
    exact l7 a ha

theorem wInv_store {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (ea : BitVec 64) (v pcf : Bool → BitVec 64)
    (hw : ∀ b, RwN (Y b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hscr : ∀ i, i < 8 → DrvScratch p (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    WInv p s₀ R (fun b => { Y b with mem := (Y b).mem.write64 ea (v b), pc := pcf b }) :=
  callInv_storeS h ea 0#64 v hw hR hscr hni

/-- Two 8-byte ranges at offsets `a`, `c` from one base are apart. -/
theorem apart_q (q : BitVec 64) (a c : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    Apart (q + BitVec.ofNat 64 a) 8 (q + BitVec.ofNat 64 c) 8 := by
  intro i hi
  unfold Off
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.WriteU64
/-!
# q788: `write_u64` (`0x1003718`) called from `main` inside a token

```
1003718 sub sp, sp, #0x30          1003748 cmp x0, #0
100371c stp x20, x19, [sp, #32]    100374c add x19, x19, x0
1003720 add x19, sp, #0x8          1003750 sub x20, x20, x0
1003724 mov w20, #0x8              1003754 b.gt 0x1003734
1003728 stp x29, x30, [sp, #16]    1003758 mov w0, wzr
100372c add x29, sp, #0x10         100375c ldp x20, x19, [sp, #32]
1003730 str x0, [sp, #8]           1003760 ldp x29, x30, [sp, #16]
1003734 mov w0, #0x1               1003764 add sp, sp, #0x30
1003738 cbz x20, 0x100375c         1003768 ret
100373c mov x1, x19
1003740 mov x2, x20
1003744 bl write
```
`write(1, buf, 8)` returns 8 (`IoOk.write`), so the loop runs once and `write_u64` returns 1.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- One effect-free instruction on states under `WInv`. -/
theorem wstepA {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop} {Y : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hW : WInv p s₀ R Y) (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (Y b) = f b (Y b))
    (h : TReach k St (fun b => f b (Y b)) Q) : TReach k St Y Q :=
  tstepA _ o i f hdec rfl ho h4 hi hcov hbase (wInv_good hW) hpc
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b]; exact hnl.1)
      (by rw [hpc b]; exact hnl.2)) hx h

theorem spAligned_of {x : BitVec 64} (h : x.toNat % 16 = 0) :
    ((x &&& 0b1111#64) == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem q_add8 (q : BitVec 64) (o : Nat) : q + BitVec.ofNat 64 o + 8#64 = q + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]


end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.Leaf
/-!
# q788: leaf calls from `main` (`CtxOk.aeadFn`, `CtxOk.query`), and `write_u64` with its frame
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Change registers, `pc` and flags (the stack pointer stays). -/
theorem callInv_gen {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, pc := pc', pstate := ps b }) R := by
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, sp, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, fun hf => absurd trivial hf, l5, l6,
      l7, l8, rfl, l10, l11, l12, l13, l14, l15⟩⟩

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.TokSupp
/-!
# q788: the driver's state across a change of the output trace, its interpreter representation
across a frame, and the token's bytes
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem mem_ctxs {x : SlotPub} (hx : some x ∈ p.slots) : x ∈ p.ctxs := by
  unfold DrvArgs.ctxs
  exact List.mem_filterMap.2 ⟨some x, hx, rfl⟩

/-- The interpreter's view of the slots survives a frame outside `main`'s frame and the scratch
stack. -/
theorem drvRep_frame {prog : Program} (hH : HeapOk_v2 prog H) (hC : CtxOk prog H E C) {s₀ s : State}
    (hd : DrvMem H E env p s₀)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    {st : St} (h : DrvRep C env p s₀ st) : DrvRep C env p s st := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x hx => ?_⟩
  have hr := h3 x hx
  obtain ⟨x1, x2⟩ := x
  cases x1 with
  | none => cases x2 <;> simpa [SlotRep] using hr
  | some y =>
    cases x2 with
    | none => simp [SlotRep] at hr
    | some c =>
      obtain ⟨hc, r2, r3, r4⟩ := hr
      refine ⟨hC.frame env y.q c s₀ s hc fun a ha => ⟨(hpv a).1, (hpv a).2, hby a ?_⟩, r2, r3, r4⟩
      have hy : y ∈ p.ctxs := mem_ctxs (List.of_mem_zip hx).1
      obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hd
      obtain ⟨hL, -⟩ := dB.2.2.2.2.1 y hy
      have hlive := (hH.live env p.L p.R p.b p.n p.t s₀ dH).2 _ hL
      intro hm
      apply ((hlive.2 a ?_).2.1) (hreg a hm).1
      obtain ⟨hq, a1, a2⟩ := ha
      have hb := hlive.1
      unfold ctxBlock at hb ⊢
      unfold InRange
      simp only at hb ⊢
      have hq8 : 8 ≤ y.q.toNat := by
        rcases Nat.lt_or_ge y.q.toNat 8 with hlt | hge
        · exfalso
          rw [BitVec.toNat_sub] at hb
          simp only [BitVec.toNat_ofNat] at hb
          have := y.q.isLt
          rw [Nat.mod_eq_of_lt (by omega)] at hb
          simp only [ctxSize] at hb
          omega
        · exact hge
      have he : (y.q - 8#64).toNat = y.q.toNat - 8 := by
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        have := y.q.isLt
        omega
      rw [he] at hb ⊢
      constructor <;> omega

/-- A byte of a C string. -/
theorem cstr_byte {m : Memory} {a : BitVec 64} {bs : Bytes} (h : CStrAt m a bs) (j : Nat)
    (hj : j ≤ bs.length) : (bs ++ [0#8])[j]? = some (m.read8 (a + BitVec.ofNat 64 j)) := by
  rw [← h.2.2.1]
  unfold readBytes
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.AeadOf
/-!
# q788: `aead_of` (`0x1003808`), the `query:` command's AEAD from its letter

```
1003808 and w8, w0, #0xff        100381c b 0x1003a7c   (EVP_aead_chacha20_poly1305)
100380c cmp w8, #0x78            1003820 b 0x1003a88   (EVP_aead_xchacha20_poly1305)
1003810 b.eq 0x1003820           1003824 mov x0, xzr
1003814 cmp w8, #0x63            1003828 ret
1003818 b.ne 0x1003824
```
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop}

theorem exec_b (s : State) (off : BitVec 64) : execInstPure (.b off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.setPC]

/-- One effect-free instruction under `CallInv` (registers, `pc`, flags). -/
theorem cstep {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64) (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hinv : CallInv p s₀ T R) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i)
    (h : CallInv p s₀ (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) R →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q :=
  tstepA _ o i (fun b _ => { T b with regs := Rf b, pc := pc', pstate := ps b }) hdec rfl ho h4 hi
    hcov hbase hinv.good hpc
    (fun b => not_stop htl (hinv.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx (h (callInv_gen hinv Rf pc' ps hpub))

theorem pub_write {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) (hd : d.toNat ≤ 18) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  have : i ≠ d := fun e => hi (e ▸ hd)
  simp only [rd_write, this, if_false]
  exact hR i hi

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.Query
/-!
# q788: the `query:` command (`0x1002374`)

```
1002374 ldrb w0, [x27, #6]        1002390 bl EVP_AEAD_key_length      ...
1002378 cbz w0, malformed         1002394 bl write_u64                10023c0 bl EVP_AEAD_max_tag_len
100237c bl aead_of                1002398 cbz w0, exit(2)             10023c4 bl write_u64
1002380 cbz x0, malformed         100239c mov x0, x24                 10023c8 cbnz w0, next token
1002384 ldrb w8, [x27, #7]        10023a0 bl EVP_AEAD_nonce_length    10023cc b exit(2)
1002388 cbnz w8, malformed        ...
100238c mov x24, x0
```
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem exec_cbnz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 true (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + 4#64 else s.pc + off } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true, Bool.not_true, Bool.false_eq_true, if_false]; rfl
  · simp only [hz, if_false, Bool.false_eq_true, Bool.not_false, if_true]; rfl

theorem w32_zero (s : State) (d : BitVec 5) (v : BitVec 64) (hv : s.regs.read d = v) (hd : (d == 31#5) = false) :
    (s.readReg .W32 (.gpr d) == 0#64) = (v.setWidth 32 == 0#32) := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd, Bool.false_eq_true,
    if_false, hv]
  by_cases h : v.setWidth 32 = 0#32
  · rw [show BitVec.truncate 32 v = v.setWidth 32 from rfl, h]; rfl
  · have : BitVec.zeroExtend 64 (BitVec.truncate 32 v) ≠ 0#64 := by
      intro e; apply h
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat e
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] at this ⊢
      simp only [BitVec.toNat_ofNat] at this ⊢
      have : v.toNat % 2 ^ 32 < 2 ^ 64 := by omega
      omega
    rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 h]

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q796.ErrCall
/-!
# q796: an error-queue call from `main` (`ERR_clear_error`, `ERR_get_error`)

`errArgs p`: the queue call's public parameter at the token's parameter `p` (the token's secrets,
its blocks, credits and queue). `errNext p N Q'`: the token's parameter after the call, with the
first-use blocks `N` (now nonempty by `FreshBlock`'s `0 < n`) added to the live blocks and the
queue's, the credits of a first use spent, and the queue `Q'`.

- `errPre_of`: the queue call's precondition from the driver's state and the token's credits;
- `drvBlocks_errNext`: `DrvBlocks` after the call (the first-use blocks are fresh and nonempty);
- `errPost_facts`: what the token's postcondition needs after the call (frame, credits, `DrvMem`
  at the next parameter, the interpreter view, `main`'s frame kept).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `main`'s frame is apart from the scratch stack. -/
theorem mainFrame_not_scratch {a : BitVec 64} (h : MainFrame p a) : ¬ DrvScratch p a := by
  unfold MainFrame InRange at h
  unfold DrvScratch stackBelow
  omega

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.NextTok2
/-!
# q796: q786's `next_tail` asking only for the callee-saved registers the loop head reads

`next_tail'` is `Q786.next_tail` (copied) with `x19`, `x23` and `x28` free: the `err` command saves
`argv` in `x19` and never restores it; the loop head (`DrvAt`) reads `x20`–`x22`, `x25`, `x26`, `x29`.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The next-token tail. -/
theorem next_tail' {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (p' : DrvArgs) (hi' : p'.i = p.i + 1)
    {W : Bool → State} (hg : Good W) (hil : ∀ b, ImageLoaded (W b))
    (hpc : ∀ b, (W b).pc = 0x1001c24#64)
    (hlow : LowEq (drvSec p' false) (W false) (W true))
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
      i ≠ 19#5 → i ≠ 23#5 → i ≠ 28#5 → (W b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hargc : ∀ b, readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (hpm : ∀ b, TokPostM H E env p p' (s b) (W b))
    (hrep : ∀ b st, DrvRep C env p (s b) st → ∃ st' v,
      tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ DrvRep C env p' (W b) st') :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have hda := tokEntry_drvAt he
  have hi1 := (hda false).2.2.2.2.2.2.2.2.2.2.1
  have hi2 := (hda false).2.2.2.2.2.2.2.2.2.2.2
  have hdW : ∀ b, DrvMem H E env p' (W b) := fun b => (hpm b).2.2.2.2.2.2.2.2.2.2.2.2
  have hsp' : p'.sp = p.sp := (hpm false).2.2.2.2.1
  have hWsp : ∀ b, (W b).sp = p.sp := fun b => ((hdW b).2.1).trans hsp'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hab, -⟩ := hdW false
  have hargs' : p'.args = p.args := (hpm false).2.2.2.1
  have hlen : p.args.length + 1 < 2 ^ 64 := by
    rw [hargs'] at hab; omega
  have hrw : ∀ b j, j < 16 → IsRw (W b).mem (p.sp + 0x70#64 + BitVec.ofNat 64 j) := by
    intro b j hj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, -, -, h48⟩ := hdW b
    refine (hreg _ (Or.inl ?_)).2
    simp only [mainFrameSize, hsp'] at h48
    have e : (p.sp + 0x70#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x70 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    unfold MainFrame InRange
    rw [hsp', e]
    simp only [mainFrameSize]
    omega
  let i1 := BitVec.ofNat 64 p.i
  let ac := BitVec.ofNat 64 (p.args.length + 1)
  have run : ∀ b, (W b).status = .Running := fun b => (hg b).2.1
  have nst : ∀ (U : Bool → State) (c : BitVec 64), (∀ b, (U b).status = .Running) →
      (∀ b, (U b).pc = c) → c ≠ loopHead → c ≠ mainEpilogue → ∀ b, ¬ TokStop (s b) (U b) :=
    fun U c hr hp h1 h2 b => not_stop (tokLike_tokStop s) (hr b) (by rw [hp b]; exact h1)
      (by rw [hp b]; exact h2)
  -- ldp x24, x8, [x29, #-0x30]
  refine tstepLdp 0x1001c24#64 0xc24 24#5 8#5 (.Offset (.gpr 29#5) 0xffffffffffffffd0#64)
    (p.sp + 0x70#64) (fun _ => i1) (fun _ => ac) rfl rfl (by decide) (by decide) rfl rfl hg hpc
    (nst W _ run hpc (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b j hj => ?_)
    (fun b j hj => ?_) hslot (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64,
      show ((29#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    have h29 : (s b).regs.read 29#5 = p.sp + 0xa0#64 := (hda b).2.2.2.2.2.2.2.2.1
    rw [hcs b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h29, BitVec.add_assoc]; rfl
  · exact hrw b j (by omega)
  · have := hrw b (8 + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show p.sp + 0x70#64 + 8#64 = p.sp + 0x78#64 by rw [BitVec.add_assoc]; rfl,
      hargc b]
    simp only [ac, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hlen).symm
  -- mov w0, wzr; add x24, x24, #1; cmp x24, x8
  let R1 : Bool → RegFile := fun b => ((W b).regs.write 24#5 i1).write 8#5 ac
  let R2 : Bool → RegFile := fun b => (R1 b).write 0#5 0#64
  let R3 : Bool → RegFile := fun b => (R2 b).write 24#5 ((R2 b).read 24#5 + (1#12 : BitVec 12).zeroExtend 64)
  let ps : PState := cmp64 (i1 + 1#64) ac
  have r24 : ∀ b, (R3 b).read 24#5 = i1 + 1#64 := fun b => by simp [R3, R2, R1, rd_write]
  have r8 : ∀ b, (R3 b).read 8#5 = ac := fun b => by simp [R3, R2, R1, rd_write]
  have r0 : ∀ b, (R3 b).read 0#5 = 0#64 := fun b => by simp [R3, R2, R1, rd_write]
  have rhi : ∀ b (j : BitVec 5), 18 < j.toNat → j ≠ 24#5 → (R3 b).read j = (W b).regs.read j :=
    fun b j hj h24 => by
      have n8 : j ≠ 8#5 := fun e => by rw [e] at hj; simp at hj
      have n0 : j ≠ 0#5 := fun e => by rw [e] at hj; simp at hj
      simp [R3, R2, R1, rd_write, h24, n8, n0]
  refine tstepA _ 0xc28 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun b _ => { W b with regs := R2 b, pc := 0x1001c24#64 + 4#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (nst _ _ run (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [_root_.Q786.exec_movwzr _ _ rfl]; rfl) ?_
  refine tstepA _ 0xc2c (.addSubImm .W64 .ADD (.gpr 24#5) (.gpr 24#5) 1#12 false)
    (fun b _ => { W b with regs := R3 b, pc := 0x1001c24#64 + 4#64 + 4#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (nst _ _ run (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_addi _ _ _ _ rfl rfl]) ?_
  refine tstepA _ 0xc30 (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 8#5) .LSL 0)
    (fun b _ => tailS (R3 b) ps (0x1001c24#64 + 4#64 + 4#64 + 4#64 + 4#64) (W b))
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (nst _ _ run (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_cmpx _ _ _ rfl rfl]; simp only [r24, r8]; rfl) ?_
  -- the final states and their goal
  have goal : ∀ pc : BitVec 64, (pc = loopHead → p.i ≠ p.args.length) →
      (pc = loopHead ∨ pc = mainEpilogue) →
      Q810D.TokGoalX H E C env p s (fun b => tailS (R3 b) ps pc (W b)) := by
    intro pc hne hpc'
    have post : ∀ b, TokPost H E C env p p' (s b) (tailS (R3 b) ps pc (W b)) := by
      intro b _
      obtain ⟨f, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3, hd⟩ :=
        tokPostM_regs hH hE (hpm b) (R3 b) ps pc
      refine ⟨f, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3, hd, fun hl => ?_⟩
      have hnl := hne hl
      have d := hda b
      refine ⟨hi', ⟨hd, (hg b).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by rw [hi', e3]; omega⟩,
        fun st hst => ?_⟩
      · show (R3 b).read 20#5 = _
        rw [rhi b 20#5 (by decide) (by decide), hcs b 20#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.1
      · show (R3 b).read 21#5 = _
        rw [rhi b 21#5 (by decide) (by decide), hcs b 21#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.2.1
      · show (R3 b).read 22#5 = _
        rw [rhi b 22#5 (by decide) (by decide), hcs b 22#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.2.2.1
      · show (R3 b).read 24#5 = _
        rw [r24 b, hi']; simp only [i1]; rw [BitVec.ofNat_add]
      · show (R3 b).read 25#5 = _
        rw [rhi b 25#5 (by decide) (by decide), hcs b 25#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), e1]; exact d.2.2.2.2.2.2.1
      · show (R3 b).read 26#5 = _
        rw [rhi b 26#5 (by decide) (by decide), hcs b 26#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.2.2.2.2.2.1
      · show (R3 b).read 29#5 = _
        rw [rhi b 29#5 (by decide) (by decide), hcs b 29#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), e4]; exact d.2.2.2.2.2.2.2.2.1
      · show readLe (W b).mem _ 8 = _
        rw [e4, e3]; exact hargc b
      · obtain ⟨st', v, h1, h2⟩ := hrep b st hst
        exact ⟨st', v, h1, drvRep_mem (s := W b) (s' := tailS (R3 b) ps pc (W b)) hC rfl h2⟩
    refine ⟨hil false, hil true, p', ?_, post false, post true, fun b _ => Or.inr (Or.inr
      fun st hst => (hrep b st hst).imp fun st' ⟨v, h1, h2⟩ => ⟨v, h1, h2.1⟩)⟩
    unfold drvSecOut
    rw [if_pos (show (tailS (R3 false) ps pc (W false)).status = .Running from run false)]
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := hlow
    refine ⟨fun j hj => ?_, l2, l3, fun h => absurd trivial h, l5, l6, l7, l8, rfl, l10, l11, l12,
      l13, l14, l15⟩
    show (R3 false).read j = (R3 true).read j
    by_cases h0 : j = 0#5
    · rw [h0, r0, r0]
    by_cases h24 : j = 24#5
    · rw [h24, r24, r24]
    have hj' : 18 < j.toNat := by
      rcases Nat.lt_or_ge 18 j.toNat with h | h
      · exact h
      · exact absurd ⟨h, fun ⟨_, e⟩ => h0 e⟩ hj
    rw [rhi false j hj' h24, rhi true j hj' h24]
    exact l1 j (fun h => by simp only [drvSec] at h; omega)
  -- b.ne
  have hcnd : ConditionHolds .NE ps = decide (i1 + 1#64 ≠ ac) := cond_ne _ _
  by_cases hc : i1 + 1#64 ≠ ac
  · have hne : p.i ≠ p.args.length := fun e => hc (by simp only [i1, ac]; rw [e, BitVec.ofNat_add])
    refine tstepA _ 0xc34 (.bCond .NE 0xfffffffffffffb24#64)
      (fun b _ => tailS (R3 b) ps loopHead (W b))
      rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
      (nst _ _ run (fun _ => rfl) (by decide) (by decide))
      (fun b => by
        have e1 : (0x1001c24#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) + 0xfffffffffffffb24#64
            = loopHead := by decide
        rw [exec_bne]
        simp only [tailS, hcnd, decide_eq_true hc, decide_true, if_true, e1]) ?_
    exact TReach.done (fun b => Or.inl ⟨run b, (hWsp b).trans (tokEntry_drvMem he b).2.1.symm,
      Or.inl ⟨rfl, by show (R3 b).read 24#5 = _; rw [r24 b, (hda b).2.2.2.2.2.1]⟩⟩)
      (goal loopHead (fun _ => hne) (Or.inl rfl))
  · refine tstepA _ 0xc34 (.bCond .NE 0xfffffffffffffb24#64)
      (fun b _ => tailS (R3 b) ps (0x1001c38#64) (W b))
      rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
      (nst _ _ run (fun _ => rfl) (by decide) (by decide))
      (fun b => by
        have e1 : (0x1001c24#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) + 4#64 = 0x1001c38#64 := by
          decide
        rw [exec_bne]
        simp only [tailS, hcnd, decide_eq_false hc, Bool.false_eq_true, if_false, e1]) ?_
    refine tstepA _ 0xc38 (.b 0xd14#64) (fun b _ => tailS (R3 b) ps mainEpilogue (W b))
      rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
      (nst _ _ run (fun _ => rfl) (by decide) (by decide))
      (fun b => by rw [exec_b]; rfl) ?_
    exact TReach.done (fun b => Or.inl ⟨run b, (hWsp b).trans (tokEntry_drvMem he b).2.1.symm,
      Or.inr rfl⟩) (goal mainEpilogue (fun h => absurd h (by decide)) (Or.inr rfl))

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Store32
/-!
# q796: 32-bit and 8-bit stores under `CallInv`

`callInv_mem`: any memory update that keeps the code, every permission and VM metadata, the bytes
outside a frame `R` (off the image), and makes the two runs agree on public bytes, keeps `CallInv`.
`callInv_store32` / `callInv_store8`: a `str w` / `strb w` of the same value in both runs.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q796

theorem write32_pv {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : RwN m a 4) (x : BitVec 64) :
    (m.write32 a v).perm x = m.perm x ∧ (m.write32 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 4 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 4 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write32
  exact step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))) x

theorem read8_write32_congr {m m' : Memory} (a : BitVec 64) (v : BitVec 32) (x : BitVec 64)
    (h : m.read8 x = m'.read8 x) : (m.write32 a v).read8 x = (m'.write32 a v).read8 x := by
  unfold Mem.write32
  simp only [read8_write8, h]

theorem off_of_ne4 {x a : BitVec 64} (h : ∀ i, i < 4 → x ≠ a + BitVec.ofNat 64 i) : Off x a 4 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 4 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

/-- A memory update of both runs that keeps `CallInv`. -/
theorem callInv_mem {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (m' : Bool → Memory) (pc' : BitVec 64)
    (hcode : ∀ b, Code (m' b))
    (hpv : ∀ b x, (m' b).perm x = (S b).mem.perm x ∧ (m' b).vmMeta x = (S b).mem.vmMeta x)
    (hoff : ∀ b x, ¬ R x → (m' b).read8 x = (S b).mem.read8 x)
    (hni : ∀ x, R x → ¬ InImage x)
    (hRrw : ∀ b x, R x → (S b).mem.perm x = some Perm.rw)
    (hlow : ∀ x, ¬ (drvSec p false).mem x → (m' false).read8 x = (m' true).read8 x) :
    CallInv p s₀ (fun b => { S b with mem := m' b, pc := pc' }) R := by
  have img : ∀ b x, InImage x → (m' b).read8 x = (S b).mem.read8 x := fun b x hx =>
    hoff b x (fun h => hni x h hx)
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨hcode b, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hoff b _ (fun hR => ?_)]
        · exact a3
        · have hrw := hRrw b _ hR
          rw [a1] at hrw
          have hp : r.perm = Perm.rw := Option.some.inj hrw
          rw [hp] at hf; revert hf; decide
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [img b _ hin]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [img b _ hin]; exact e3 a ha
  · obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (hoff b x (fun h => hx (Or.inr h))).trans f3⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, _, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      hlow, l8, rfl, l10, l11, l12, l13, l14, l15⟩

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.WriteMain
/-!
# q796: `write(1, sp + 0x98, n)` from `main`'s own frame (`n ≤ 8`)

The `err` command and the shared status block write their bytes from `main`'s local at
`x29 - 8 = sp + 0x98`. `wm_call` crosses the call under `CallInv` (adapted from q788's `wu_call`,
whose buffer is in `write_u64`'s frame).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem pc_add4 (x : BitVec 64) (o : Nat) (h : x = BitVec.ofNat 64 (0x1001000 + o)) :
    x + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
  rw [h, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.ErrTail
/-!
# q796: the `err` command after `ERR_get_error` (`0x1002618` to the next-token tail)

```
1002618 sub  x24, x29, #8
100261c mov  w25, #4
1002620 stur w0, [x29, #-8]
1002624 cbz  x25, 1002684        ; write_all(sp + 0x98, 4): one write of 4 bytes
...     (the loop of `wloop`)
1002684 mov  x25, x19
1002688 b    1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem addWC_sub96 (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem exec_subi96 (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub96]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse0
/-!
# q796: instruction lemmas for the driver's parsers (`slot_field`, `field`)
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem exec_subwI (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (subwI (s.regs.read n) imm), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    subwI, evalAddSub]
  try rfl

theorem exec_cmpwI (s : State) (op : AddSubOp) (hop : op = .SUBS ∨ op = .ADDS) (n : BitVec 5)
    (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 op .xzr (.gpr n) imm false) s
      = { s with pstate := flagsWI op (s.regs.read n) imm, pc := s.pc + 4#64 } := by
  rcases hop with rfl | rfl <;>
  simp only [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn,
    Bool.false_eq_true, if_false, flagsWI, evalAddSub] <;> try rfl

theorem exec_andwI (s : State) (d n : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) s
      = { s with regs := s.regs.write d (andwI (s.regs.read n) mask), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    andwI, evalLogical]
  try rfl

theorem exec_eorI (s : State) (d n : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .EOR (.gpr d) (.gpr n) mask) s
      = { s with regs := s.regs.write d (s.regs.read n ^^^ mask), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    evalLogical]
  try rfl

theorem exec_movz64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm hw) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, Bool.false_eq_true, if_false]
  try rfl

theorem exec_movk64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVK (.gpr d) imm hw) s
      = { s with regs := s.regs.write d ((s.regs.read d &&& ~~~(0xffff#64 <<< hw)) ||| imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true, if_false]
  try rfl

theorem exec_umulh (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr m) .xzr) s
      = { s with regs := s.regs.write d (BitVec.ofNat 64 ((s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64)), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execDataProc3, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false]
  have e : BitVec.truncate 64 ((BitVec.zeroExtend 128 (s.regs.read n) * BitVec.zeroExtend 128 (s.regs.read m)) >>> 64)
      = BitVec.ofNat 64 ((s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have hx := (s.regs.read n).isLt
    have hy := (s.regs.read m).isLt
    have hp : (s.regs.read n).toNat * (s.regs.read m).toNat < 2 ^ 128 := by
      calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
        _ = 2 ^ 128 := by rfl
    have hq : (s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; calc _ < 2 ^ 128 := hp
        _ = 2 ^ 64 * 2 ^ 64 := by rfl
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := (s.regs.read n).toNat) (by omega),
      Nat.mod_eq_of_lt (a := (s.regs.read m).toNat) (by omega), Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt hq]
  rw [e]

theorem exec_lslv (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc2 .W64 .LSLV (.gpr d) (.gpr n) (.gpr m)) s
      = { s with regs := s.regs.write d (shift64 (s.regs.read n) .LSL (s.regs.read m).toNat), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execDataProc2, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false]
  try rfl

theorem exec_tstr (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := { n := (s.regs.read n &&& s.regs.read m).msb, z := (s.regs.read n &&& s.regs.read m) == 0#64, c := false, v := false }, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm, evalLogical, shiftVal, shift64]

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, evalLogical, shiftVal, shift32]

theorem exec_madd' (s : State) (d rn rm ra : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (rn == 31#5) = false) (hm : (rm == 31#5) = false) (ha : (ra == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr rn) (.gpr rm) (.gpr ra)) s
      = { s with regs := s.regs.write d ((s.regs.read ra) + (s.regs.read rn) * (s.regs.read rm)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, hd, hn, hm, ha]

theorem exec_orrI (s : State) (d : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.logicalImm .W64 .ORR (.gpr d) .xzr imm) s
      = { s with regs := s.regs.write d imm, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_addlsl' (s : State) (d n m : BitVec 5) (sh : Nat) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) s
      = { s with regs := s.regs.write d (s.regs.read n + shift64 (s.regs.read m) .LSL sh), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false, evalAddSub,
    shiftVal]
  simp only [addWC_add]
  try rfl

theorem exec_ret' (s : State) (tgt : BitVec 64) (h : s.regs.read 30#5 = tgt) :
    execInstPure (.ret (.gpr 30#5)) s = { s with pc := tgt } := by
  show s.setPC (s.readReg64 (.gpr 30#5)) = _
  rw [show s.readReg64 (.gpr 30#5) = s.regs.read 30#5 from rfl, h]; rfl

theorem exec_ldrbPre (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n + off) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr d) (.PreIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d ((s.mem.read8 (s.regs.read n + off)).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, ldVal]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse1
/-!
# q796: flags and byte facts for the parsers
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem cmp64_c' (x y : BitVec 64) : (cmp64 x y).c = decide (y.toNat ≤ x.toNat) := by
  have : (cmp64 x y).c
      = ((1#65 : BitVec 65) + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb := rfl
  rw [this, BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z' (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, addWC_sub96]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_hi' (x y : BitVec 64) : ConditionHolds .HI (cmp64 x y) = decide (y.toNat < x.toNat) := by
  show ((cmp64 x y).c && !(cmp64 x y).z) = _
  rw [cmp64_c', cmp64_z', Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.lt_of_le_of_ne h1 (fun e => h2 (BitVec.eq_of_toNat_eq e.symm))
  · intro h
    exact ⟨by omega, fun e => by rw [e] at h; omega⟩

theorem cond_cs' (x y : BitVec 64) : ConditionHolds .CS (cmp64 x y) = decide (y.toNat ≤ x.toNat) :=
  cmp64_c' x y

/-- Every byte. -/
theorem byte_all {P : BitVec 8 → Prop} (h : ∀ n, n < 256 → P (BitVec.ofNat 8 n)) : ∀ c, P c := by
  intro c
  have := h c.toNat c.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem digit?_of {c : BitVec 8} (h : isDig c) : digit? c = some (c.toNat - 48) := by
  unfold digit?; exact if_pos h

theorem digit?_none {c : BitVec 8} (h : ¬ isDig c) : digit? c = none := by
  unfold digit?; exact if_neg h

theorem b_ne3a : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (c ≠ 0x3a#8) :=
  byte_all (by decide +kernel)

theorem b_cs : ∀ c : BitVec 8,
    ConditionHolds .CS (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = decide (isDig c) :=
  byte_all (by decide +kernel)

theorem b_cc : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = decide (isDig c) :=
  byte_all (by decide +kernel)

theorem b_and : ∀ c : BitVec 8, isDig c →
    andwI (zb8 c) 0x0000000f0000000f#64 = BitVec.ofNat 64 (c.toNat - 48) :=
  byte_all (by decide +kernel)

theorem b_hi3a : ∀ c : BitVec 8, ConditionHolds .HI (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (58 < c.toNat) :=
  byte_all (by decide +kernel)

theorem b_delim : ∀ c : BitVec 8, c.toNat ≤ 58 →
    ((shift64 1#64 .LSL (zb8 c).toNat &&& 0x0400100000000001#64) == 0#64) =
      decide (¬ (c = 0#8 ∨ c = 0x2c#8 ∨ c = 0x3a#8)) :=
  byte_all (by decide +kernel)

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfLoop
/-!
# q796: the digit loop of `slot_field` (`0x1003624`-`0x1003648`)

```
1003624 and   w14, w11, #0xf
1003628 sub   x11, x8, x14          ; x8 = 2^40 (MAXLEN)
100362c umulh x11, x11, x12         ; x12 = 0x199999999999999a: (2^40 - d) / 10
1003630 cmp   x9, x11
1003634 b.hi  1003608               ; overflow: return -1
1003638 madd  x9, x9, x13, x14      ; x13 = 10
100363c ldrb  w11, [x10, #1]!
1003640 sub   w14, w11, #0x30
1003644 cmp   w14, #0xa
1003648 b.lo  1003624
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem addr_succ (A : BitVec 64) (i : Nat) : A + BitVec.ofNat 64 i + 1#64 = A + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem tok_drop_cons {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) :
    (tokStr p).drop i = tb p i :: (tokStr p).drop (i + 1) := by
  unfold tb
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  exact List.drop_eq_getElem_cons hi

theorem tb_len (p : DrvArgs) : tb p (tokStr p).length = 0#8 := by
  unfold tb; simp

theorem tb_lt_of_nz {p : DrvArgs} {i : Nat} (hi : i ≤ (tokStr p).length) (h : tb p i ≠ 0#8) :
    i < (tokStr p).length := by
  rcases Nat.lt_or_ge i (tokStr p).length with h' | h'
  · exact h'
  · exfalso; apply h; rw [show i = (tokStr p).length by omega, tb_len]

theorem isDig_nz {c : BitVec 8} (h : isDig c) : c ≠ 0#8 := by
  intro e; subst e; unfold isDig at h; simp at h

/-- The overflow test of `slot_field`. -/
theorem sf_sub (d : Nat) (hd : d ≤ 9) :
    (0x10000000000#64 - BitVec.ofNat 64 d).toNat = 0x10000000000 - d := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)]
  omega

theorem sf_umulh (d : Nat) (hd : d ≤ 9) :
    (BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
      (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64)).toNat = (0x10000000000 - d) / 10 := by
  rw [sf_sub d hd, show (0x199999999999999a#64 : BitVec 64).toNat = 0x199999999999999a from
    BitVec.toNat_ofNat _ _]
  have hq : (0x10000000000 - d) * 0x199999999999999a / 2 ^ 64 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
  omega

theorem madd_val (x d : Nat) (h : x * 10 + d < 2 ^ 64) :
    BitVec.ofNat 64 d + BitVec.ofNat 64 x * 10#64 = BitVec.ofNat 64 (x * 10 + d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem digits_cons_dig {max x d : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = some d) (hle : ¬ x * 10 + d > max) :
    digits max x any (b :: bs) = digits max (x * 10 + d) true bs := by
  rw [digits, hb]; simp only [hle, if_false]

theorem digits_cons_over {max x d : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = some d) (hgt : x * 10 + d > max) :
    digits max x any (b :: bs) = none := by
  rw [digits, hb]; simp only [hgt, if_true]

theorem digits_cons_nd {max x : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = none) : digits max x any (b :: bs) = some (x, any, b :: bs) := by
  rw [digits, hb]

theorem digits_nil' (max x : Nat) (any : Bool) : digits max x any [] = some (x, any, []) := by
  rw [digits]

theorem rws (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

theorem rwn (r : RegFile) {d i : BitVec 5} (v : BitVec 64) (h : i ≠ d) : (r.write d v).read i = r.read i := by
  rw [rd_write, if_neg h]

theorem maxLen_eq : maxLen = 0x10000000000 := by unfold maxLen; rfl

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfCall
/-!
# q796: `slot_field` (`0x10035e8`), its exits and its whole contract
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem shl4 (v : Nat) (h : v < 2 ^ 59) : shift64 (BitVec.ofNat 64 v) .LSL 4 = BitVec.ofNat 64 (16 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [shift64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), show 2 ^ (4 % 64) = 16 from rfl]
  omega

theorem zx_ldb : ∀ e : BitVec 8,
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if false = true then BitVec.signExtend 64 e else BitVec.zeroExtend 64 e))
      = zb8 e := byte_all (by decide +kernel)

theorem cond_eq_z (q : PState) : ConditionHolds .EQ q = q.z := rfl

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfField
/-!
# q796: `slot_field`'s contract against the specification's `field maxLen`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem digits_suffix {max : Nat} : ∀ (s : Bytes) (x : Nat) (any : Bool) (x' : Nat) (a' : Bool) (r : Bytes),
    digits max x any s = some (x', a', r) → ∃ k, r = s.drop k
  | [], x, any, x', a', r, h => by
    rw [digits_nil'] at h; cases h; exact ⟨0, rfl⟩
  | b :: bs, x, any, x', a', r, h => by
    rcases hd : digit? b with _ | d
    · rw [digits_cons_nd hd] at h; cases h; exact ⟨0, rfl⟩
    · by_cases hgt : x * 10 + d > max
      · rw [digits_cons_over hd hgt] at h; cases h
      · rw [digits_cons_dig hd hgt] at h
        obtain ⟨k, hk⟩ := digits_suffix bs _ _ _ _ _ h
        exact ⟨k + 1, by rw [hk]; rfl⟩

theorem ascii_colon : ascii ':' = 0x3a#8 := by decide
theorem ascii_comma : ascii ',' = 0x2c#8 := by decide

theorem field_colon {mx : Nat} {L : Bytes} {c : BitVec 8} (hc : c = 0x3a#8) : field mx (c :: L) = num mx L := by
  subst hc; simp only [field, ascii_colon, if_true]

theorem digits_zero_any {max : Nat} {b : BitVec 8} {bs : Bytes} (hd : isDig b) (hm : 9 ≤ max) (a a' : Bool) :
    digits max 0 a (b :: bs) = digits max 0 a' (b :: bs) := by
  have hb := digit?_of hd
  have hle : ¬ 0 * 10 + (b.toNat - 48) > max := by unfold isDig at hd; omega
  rw [digits_cons_dig hb hle, digits_cons_dig hb hle]

/-- The digit loop's end: `field` exactly when a delimiter follows. -/
theorem field_some_loop {mx : Nat} (hm9 : 9 ≤ mx) {p : DrvArgs} {j : Nat} (hjl : j < (tokStr p).length)
    (hc : tb p j = 0x3a#8)
    (hd : isDig (tb p (j + 1))) {x' : Nat} {r : Bytes}
    (hs : digits mx 0 true ((tokStr p).drop (j + 1)) = some (x', true, r)) :
    field mx ((tokStr p).drop j) =
      if Dl (tb p ((tokStr p).length - r.length)) then some (x', r) else none := by
  have hl' : j + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (isDig_nz hd)
  obtain ⟨k, hk⟩ := digits_suffix _ _ _ _ _ _ hs
  rw [List.drop_drop] at hk
  rw [tok_drop_cons hjl, field_colon hc]
  unfold num
  rw [tok_drop_cons hl'] at hs ⊢
  rw [digits_zero_any hd hm9 false true, hs]
  rcases r with _ | ⟨b, bs⟩
  · simp only [List.length_nil, Nat.sub_zero, tb_len]
    rw [if_pos (Or.inl rfl)]
  · have hlt : j + 1 + k < (tokStr p).length := by
      rcases Nat.lt_or_ge (j + 1 + k) (tokStr p).length with h' | h'
      · exact h'
      · rw [List.drop_of_length_le h'] at hk; cases hk
    have hlen : (b :: bs).length = (tokStr p).length - (j + 1 + k) := by rw [hk, List.length_drop]
    have hb : tb p ((tokStr p).length - (b :: bs).length) = b := by
      rw [hlen, show (tokStr p).length - ((tokStr p).length - (j + 1 + k)) = j + 1 + k by omega]
      have := tok_drop_cons hlt
      rw [← hk] at this
      exact (List.cons.inj this).1.symm
    rw [hb]
    have hb0 : b ≠ 0#8 := tokStr_nz p b (by
      have : b ∈ (tokStr p).drop (j + 1 + k) := by rw [← hk]; exact List.mem_cons_self
      exact List.mem_of_mem_drop this)
    simp only [ascii_colon, ascii_comma]
    by_cases h1 : b = 0x3a#8
    · rw [if_pos (Or.inl h1), if_pos (Or.inr (Or.inr h1))]
    · by_cases h2 : b = 0x2c#8
      · rw [if_pos (Or.inr h2), if_pos (Or.inr (Or.inl h2))]
      · rw [if_neg (fun h' => h'.elim h1 h2), if_neg (fun h' => h'.elim hb0 (fun h'' => h''.elim h2 h1))]

theorem maxLen_ge9 : 9 ≤ maxLen := by rw [maxLen_eq]; omega

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagFacts
/-!
# q796: the slot table as `slot_field` reads it, from `DrvMem`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem off_of_others {s : State} {x P : BitVec 64} (hd : DrvMem H E env p s)
    (hP : ∀ i, i < 8 → MainFrame p (P + BitVec.ofNat 64 i)) (hx : ¬ env.others x) : Off x P 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hd
  exact off_of_ne fun i hi e => hx (e ▸ (dReg _ (Or.inl (hP i hi))).1)

theorem wimg_slots (j : Nat) (hj : j < 24) : InWritableImage (0x1011008#64 + BitVec.ofNat 64 j) := by
  unfold InWritableImage InRange
  right
  rw [toNat_add_ofNat _ _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem sf_facts {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    (P : BitVec 64) (hP : ∀ i, i < 8 → MainFrame p (P + BitVec.ofNat 64 i)) :
    s.mem.read64 (0x1011000#64 + 0x10#64) = BitVec.ofNat 64 p.slots.length ∧
    s.mem.canRead (0x1011000#64 + 0x10#64) 8 = true ∧
    Apart (0x1011000#64 + 0x10#64) 8 P 8 ∧
    s.mem.read64 (0x1011000#64 + 8#64) = p.tab ∧
    s.mem.canRead (0x1011000#64 + 8#64) 8 = true ∧
    Apart (0x1011000#64 + 8#64) 8 P 8 ∧
    p.slots.length < 2 ^ 64 ∧
    ∀ v, v < p.slots.length → Off (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) P 8 ∧
      s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) = entB p v ∧
      s.mem.canRead (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) 1 = true := by
  have hd' := hd
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hlive := (hH.live env p.L p.R p.b p.n p.t s dH).2
  have eNs : (0x1011000#64 + 0x10#64 : BitVec 64) = 0x1011008#64 + BitVec.ofNat 64 8 := by decide
  have eSl : (0x1011000#64 + 8#64 : BitVec 64) = 0x1011008#64 + BitVec.ofNat 64 0 := by decide
  have rwg : ∀ o, o + 8 ≤ 24 → RwN s.mem (0x1011008#64 + BitVec.ofNat 64 o) 8 := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact dEnv.2.1 _ (wimg_slots _ (by omega))
  have apg : ∀ o, o + 8 ≤ 24 → Apart (0x1011008#64 + BitVec.ofNat 64 o) 8 P 8 := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine off_of_others hd' hP (fun h => env.others_offImage _ h ?_)
    exact inWritableImage_inImage (wimg_slots _ (by omega))
  have hlen : p.slots.length < 2 ^ 64 := by
    have := (s.mem.read64 nslotsAddr).isLt
    rw [readLe_read64, dNs] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hlen, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show (0x1011000#64 + 0x10#64 : BitVec 64) = nslotsAddr by decide, dNs,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  · rw [eNs]; exact canRead_rw (rwg 8 (by omega))
  · rw [eNs]; exact apg 8 (by omega)
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show (0x1011000#64 + 8#64 : BitVec 64) = slotsAddr by decide, dSl]
  · rw [eSl]; exact canRead_rw (rwg 0 (by omega))
  · rw [eSl]; exact apg 0 (by omega)
  · intro v hv
    have hcap : p.cap ≠ 0 := by omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])).1
    have hb := (hlive _ hT).1
    have ea : p.tab + BitVec.ofNat 64 (16 * v) + 9#64 = p.tab + BitVec.ofNat 64 (16 * v + 9) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hin : InRange p.tab (16 * p.cap) (p.tab + BitVec.ofNat 64 (16 * v + 9)) :=
      inRange_off _ _ _ (by omega) (by simp only at hb; omega)
    have hl := (hlive _ hT).2 _ hin
    rw [ea]
    refine ⟨off_of_others hd' hP hl.2.1, ?_, canRead_rw (fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]; exact hl.1)⟩
    have he := dEnt v hv
    unfold entB
    rw [List.getElem?_eq_getElem hv]
    revert he
    cases p.slots[v] with
    | none => intro he; exact he
    | some x => intro he; exact he.2.2

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagSpec
/-!
# q796: the specification side of `taglen:`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- After `Pre p n lit` (a literal without `0` of length `n`), the token starts with `lit`. -/
theorem tokStr_pre {p : DrvArgs} {n : Nat} {lit : Bytes} (hl : lit.length = n) (h0 : (0#8 : BitVec 8) ∉ lit)
    (hpre : (tokStr p ++ [0#8]).take n = (lit ++ [0#8]).take n) : ∃ r, tokStr p = lit ++ r := by
  have en : (lit ++ [0#8]).take n = lit := by rw [List.take_append_of_le_length (by omega), ← hl, List.take_length]
  rw [en] at hpre
  rcases Nat.lt_or_ge (tokStr p).length n with hlt | hge
  · exfalso
    rw [List.take_append, List.take_of_length_le (by omega)] at hpre
    obtain ⟨m, hm⟩ : ∃ m, n - (tokStr p).length = m + 1 := ⟨n - (tokStr p).length - 1, by omega⟩
    rw [hm] at hpre
    apply h0
    rw [← hpre]; simp
  · rw [List.take_append_of_le_length hge] at hpre
    exact ⟨(tokStr p).drop n, by rw [← hpre, List.take_append_drop]⟩

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewKLoop
/-!
# q804 `new:`: the key length's digit loop (`0x10019b0`-`0x10019dc`)

```
10019b0 and   w12, w10, #0xf
10019b4 sub   x8, x21, x12          ; x21 = 2^40 (MAXLEN)
10019b8 umulh x8, x8, x22           ; x22 = 0x199999999999999a
10019bc cmp   x28, x8
10019c0 b.hi  1002948               ; overflow: malformed
10019c4 madd  x28, x28, x20, x12    ; x20 = 10
10019c8 ldrb  w10, [x9], #1
10019cc mov   x8, x11
10019d0 sub   w11, w10, #0x30
10019d4 cmp   w11, #0xa
10019d8 add   x11, x8, #1
10019dc b.lo  10019b0
```
A port of q796's `sf_loop` (as q804 `Slotop.sl_loop`): the value in `x28`, the byte in `x10`, the
cursor `x9` post-indexed, and `x11` = the cursor + 3 (`x8` at the exit).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem exec_ldrbPost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d ((s.mem.read8 (s.regs.read n)).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewTLoop
/-!
# q804 `new:`: the tag length's digit loop (`0x10019fc`-`0x1001a24`)

```
10019fc and   w10, w9, #0xf
1001a00 sub   x9, x21, x10
1001a04 umulh x9, x9, x22
1001a08 cmp   x26, x9
1001a0c b.hi  1002948
1001a10 madd  x26, x26, x20, x10
1001a14 ldurb w9, [x8, #-1]
1001a18 add   x8, x8, #1
1001a1c sub   w10, w9, #0x30
1001a20 cmp   w10, #0xa
1001a24 b.lo  10019fc
```
The value in `x26`, the byte in `x9`, `x8` = its address + 2.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem addr_pred (A : BitVec 64) (j : Nat) :
    A + BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff#64 = A + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc]
  have : BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [this]

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewPExec
/-!
# q804 `new:`: instruction lemmas for the parse (`csinc`, `csel`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

theorem exec_csinc64 (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSINC (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m + 1#64), pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, hc]

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewParse
/-!
# q804 `new:`: the whole parse (`0x100190c` to `0x1001a9c`)

`new_parse`: from the command's entry, either the malformed exit (any parse failure) or the state at
`0x1001a9c` (`PAt`) with the kind in `x19`, the AEAD in `x27`, the key length in `x28`, the tag
length in `x26`, the direction in `x10`, the loop index in `x13`, and `parseTok` of the token.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tb_pre {lit r : Bytes} (h : tokStr p = lit ++ r) (j : Nat) (hj : j < lit.length) :
    tb p j = lit.getD j 0#8 := by
  unfold tb
  rw [h, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
    List.getD_eq_getElem?_getD]

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewX
/-!
# q804 `new:`: lockstep execution with an arbitrary secret set (`XI`)

`CallInv` fixes the secrets to the token's (`drvSec p false`). Once `secret` has read a key into
a fresh heap block, that block is secret too, and `CallInv` no longer holds. `XI S U` is the part
of `CallInv` that execution needs, for any secret set `S`: both runs good, image loaded, in the
shared environment, low-equivalent for `S`. Memory and operating-system facts are tracked by hand.

- `xi_regs`, `xstepR`: an effect-free instruction (registers, `sp`, `pc`, flags);
- `xi_mem`: any memory update keeping permissions, the protected image bytes, and public bytes;
- `xi_store64`, `xi_store8`, `xi_store32`: stores;
- `xstepLdr`: a load.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Registers -/

theorem xi_regs {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile)
    (spv pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true) :
    XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, hfl, l5, l6, l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- One effect-free instruction under `XI` (registers, stack pointer, `pc`, flags). -/
theorem xstepR {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (spv pc' : BitVec 64)
    (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h : XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) →
      TReach k St (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q :=
  tstepA _ o i (fun b _ => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) hdec rfl
    ho h4 hi hcov hbase hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx (h (xi_regs hX Rf spv pc' ps hpub hfl))

/-- `xstepR` when the instruction keeps `sp` and the flags. -/
theorem xstepR' {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc' })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (h : XI S (fun b => { T b with regs := Rf b, pc := pc' }) →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc' }) Q) :
    TReach k St T Q := by
  have hsp : ∀ b, (T b).sp = (T false).sp := fun b => by
    cases b
    · rfl
    · exact hX.low.2.2.2.2.2.2.2.1.symm
  have e : ∀ b, ({ T b with regs := Rf b, pc := pc' } : State) =
      { T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } := fun b => by
    rw [← hsp b]
  refine xstepR htl o i Rf (T false).sp pc' (fun b => (T b).pstate) hdec ho h4 hi hcov hbase hnl hX
    hpc (fun b => by rw [hx b, e b]) hpub (fun hf => hX.low.2.2.2.1 hf) ?_
  intro hX'
  have ee : (fun b => ({ T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } : State))
      = (fun b => ({ T b with regs := Rf b, pc := pc' } : State)) := funext fun b => (e b).symm
  rw [ee] at hX' ⊢
  exact h hX'

/-! ## Memory -/

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecret
/-!
# q804: `secret(n, room)` (`0x100382c`), its prologue

```
100382c stp  x29, x30, [sp, #-48]!     1003844 mov  x29, sp
1003830 cmp  x0, x1                    1003848 cmp  x8, #1
1003834 stp  x20, x19, [sp, #32]       100384c csinc x0, x8, xzr, hi
1003838 mov  x19, x0                   1003850 bl   OPENSSL_malloc
100383c csel x8, x0, x1, hi
1003840 str  x21, [sp, #16]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}


/-! ## Small helpers -/

theorem treach_congr {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : TReach k St U' Q) :
    TReach k St U Q := by
  have : U = U' := funext e
  subst this; exact h

theorem xi_congr {S : Secrets} {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : XI S U) : XI S U' := by
  have : U = U' := funext e
  subst this; exact h

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewApp
/-!
# q804 `new:`: `DrvMem` after the appended free slot (`app_dm`)

From `DrvMem p` at `u0` (before the table's growth, if any) to `DrvMem p1` at `u'`, where `p1` has
the slots `p.slots ++ [none]`, the table at `p1.tab` (its first entries copied from the old table),
and the new entry's live byte zero.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem readLe_congr2 {m m' : Memory} {a a' : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a' + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a' n = readLe m a n := by
  induction n generalizing a a' with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a,
      show a' + BitVec.ofNat 64 0 = a' from BitVec.add_zero a'] at h0
    show (m'.read8 a').toNat + 256 * readLe m' (a' + 1#64) n =
      (m.read8 a).toNat + 256 * readLe m (a + 1#64) n
    rw [h0, ih (fun j hj => ?_)]
    rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)],
      show a' + 1#64 + BitVec.ofNat 64 j = a' + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]]
    exact h (j + 1) (by omega)

end Q804.New
end

section
-- module Solutions.Q850V3.SealDig
/-!
# q850 `seal:`/`open:`: the inlined digit loops of `do_seal_open`

All five loops (`0x10029f4`, `0x1002aa0`, `0x1002af8`, `0x1002b50`, `0x1002bac`) are
```
o      and   wdg, wc, #0xf
o+4    sub   xc, xK, xdg
o+8    umulh xc, xc, xM
o+12   cmp   xA, xc
o+16   b.hi  fail                  ; x * 10 + d > 2^40
o+20   madd  xA, xA, xT, xdg
o+24   ldurb wc, [x8, #off]
o+28   add   x8, x8, #1
o+32   sub   wdg, wc, #0x30
o+36   cmp   wdg, #10
o+40   b.cc  o
```
`sdcore`: the first six (a port of the `do_vec` job's `dcore`); `dg_loop`: the whole loop against
the specification's `digits`, generic in `o`, the registers and `off`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem kval : ((0x0100#16 : BitVec 16).zeroExtend 64 <<< 32 : BitVec 64) = 0x10000000000#64 := by decide
theorem mval : (0x9999999999999999#64 ^^^ 0x8000000000000003#64 : BitVec 64) = 0x199999999999999a#64 := by decide
theorem tval : ((0x000a#16 : BitVec 16).zeroExtend 64 : BitVec 64) = 10#64 := by decide

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealSpec
/-!
# q850 `seal:`/`open:`: the specification side of the parse

`soBody sealing r`: `parseTok`'s branch for `seal:`/`open:` followed by `r`; `parse_so`;
`fields_snoc` (one more field); `so_ok` (five fields and the in-place tail give the token).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796

namespace Q850.Seal

theorem fields_snoc : ∀ (k : Nat) (s : Bytes) (vs : List Nat) (r : Bytes) (x : Nat) (r' : Bytes),
    fields k s = some (vs, r) → field maxLen r = some (x, r') → fields (k + 1) s = some (vs ++ [x], r')
  | 0, s, vs, r, x, r', h1, h2 => by
    simp only [fields, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [fields, h2, List.nil_append]
    rfl
  | k + 1, s, vs, r, x, r', h1, h2 => by
    rw [fields] at h1 ⊢
    rcases hf : field maxLen s with _ | ⟨v, r1⟩
    · simp only [hf, Option.bind_eq_bind, Option.bind_none] at h1; cases h1
    · simp only [hf, Option.bind_eq_bind, Option.bind_some] at h1 ⊢
      rcases hk : fields k r1 with _ | ⟨vs1, r2⟩
      · simp only [hk, Option.bind_none] at h1; cases h1
      · simp only [hk, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have := fields_snoc k r1 vs1 _ x r' hk h2
        simp only [this, Option.bind_some, Option.pure_def, List.cons_append]

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealF1
/-!
# q850 `seal:`/`open:`: the first field (the slot), `0x10029f4`-`0x1002a78`

After the digit loop (`x26`, from `t[5]`, ldurb offset `-5`):
```
1a20 cmp  w9, #0x3a          1a48 adrp x10, 0x1011000       1a64 add  x10, x10, x26, lsl #4
1a24 mov  w0, wzr            1a4c ldr  x10, [x10, #0x10]    1a68 ldrb w10, [x10, #9]
1a28 b.hi 19bc               1a50 cmp  x26, x10             1a6c cmp  w10, #1
1a2c mov  w10, #1            1a54 b.cs 19b8                 1a70 b.ne 19bc
1a30 mov  x11, #1            1a58 adrp x21, 0x1011000       1a74 cmp  w9, #0x3a
1a34 lsl  x10, x10, x9       1a5c mov  w0, wzr              1a78 b.ne 19bc
1a38 movk x11, #0x1000, lsl #32   1a60 ldr x10, [x21, #8]
1a3c movk x11, #0x400, lsl #48
1a40 tst  x10, x11
1a44 b.eq 19bc
```
`PS`: the pair at a field's start `B` after the fields `vs`; `f1`: from `L1` to `PS` at `0x1002a7c`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

theorem b_ne1 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x001#12) = decide (c ≠ 1#8) :=
  byte_all (by decide +kernel)

theorem mask_val : ((((1#64 &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32) &&&
    ~~~(0xffff#64 <<< 48)) ||| (0x0400#16 : BitVec 16).zeroExtend 64 <<< 48 : BitVec 64) = 0x0400100000000001#64 := by
  decide

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealFld
/-!
# q850 `seal:`/`open:`: one middle field of `do_seal_open` (fields 2-4)

At `B` (`0x1002a7c`, `0x1002ad4`, `0x1002b2c`; accumulator `x20`, `x27`, `x19`), the cursor `x8`
with `[x8, #offA]` the byte after the previous field's `:`:
```
B      ldurb w9, [x8, #offA]
B+4    sub   w10, w9, #0x3a
B+8    cmn   w10, #10
B+12   b.cc  0x10029b8             ; not a digit
B+16   mov   x11, #0x9999999999999999
B+20   mov   xA, xzr
B+24   mov   x10, #0x10000000000
B+28   eor   x11, x11, #0x8000000000000003
B+32   mov   w12, #10
B+36   (dg_loop, ldurb offset offA + 1)
B+80   cmp   w9, #':'
B+84   b.ne  0x10029b8
```
`mid_field`: to `0x10029b8` or to `B + 88` with `field maxLen` of the token from the `:`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem b_ccA : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = decide (¬ isDig c) :=
  byte_all (by decide +kernel)


end Q850.Seal
end

section
-- module Solutions.Q850V3.VecFrame
/-!
# q850 Task B: `do_vec`'s frame (`sp = p.sp - 0xf0`) under `WInv`

`do_vec` saves `x29, x30` at `sp + 0x90`, `x28, x27` at `+0xa0`, `x26, x25` at `+0xb0`,
`x24, x23` at `+0xc0`, `x22, x21` at `+0xd0`, `x20, x19` at `+0xe0`; `x29 = sp + 0x90`.
Ports of q788's `scr_q`, `rwN_q`, `wstp` from a `0x30`-byte frame to `0xf0`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem scr_vq {p : DrvArgs} (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (o i : Nat)
    (hoi : o + i < 0xf0) : DrvScratch p (vq p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold DrvScratch stackBelow vq
  have := p.sp.isLt
  simp only [drvStackNeed] at hlo
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem vq_al {p : DrvArgs} (hal : p.sp.toNat % 16 = 0) (hlo : 0xf0 ≤ p.sp.toNat) :
    (vq p).toNat % 16 = 0 := by
  unfold vq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem rwN_vq {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (hW : WInv p s₀ R Y) (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (b : Bool) (o : Nat) (ho : o + 8 ≤ 0xf0) :
    RwN (Y b).mem (vq p + BitVec.ofNat 64 o) 8 := fun i hi => by
  have hs := scr_vq hlo o i (by omega)
  exact isRw_of_pv (hW.pv b _).1 (hW.pv b _).2 (hstk b _ hs).1

/-- `stp xa, xc, [sp, #oo]` in `do_vec`'s frame under `WInv`. -/
theorem vstp {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (a c : BitVec 5) (oo : Nat)
    (hdec : decode (word o) = some (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp (BitVec.ofNat 64 oo))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false) (hoo : oo + 16 ≤ 0xf0)
    (hW : WInv p s₀ R Y) (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + o)) (hsp : ∀ b, (Y b).sp = vq p)
    (h : WInv p s₀ R (fun b => { Y b with
        mem := ((Y b).mem.write64 (vq p + BitVec.ofNat 64 oo) ((Y b).regs.read a)).write64
          (vq p + BitVec.ofNat 64 (oo + 8)) ((Y b).regs.read c), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) →
      TReach k St (fun b => { Y b with
        mem := ((Y b).mem.write64 (vq p + BitVec.ofNat 64 oo) ((Y b).regs.read a)).write64
          (vq p + BitVec.ofNat 64 (oo + 8)) ((Y b).regs.read c), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St Y Q := by
  have hqal : (vq p).toNat % 16 = 0 := vq_al hal (by simp only [drvStackNeed] at hlo; omega)
  have hqa : ∀ b, (Y b).spAligned = true := fun b => by
    show (((Y b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hqal
  let ea := vq p + BitVec.ofNat 64 oo
  have hw1 : ∀ b, RwN (Y b).mem ea 8 := fun b => rwN_vq hW hstk hlo b oo (by omega)
  have hw2 : ∀ b, RwN (Y b).mem (ea + 8#64) 8 := fun b => by
    rw [q_add8]; exact rwN_vq hW hstk hlo b (oo + 8) (by omega)
  have hea : ∀ b, (Y b).sp + BitVec.ofNat 64 oo = ea := fun b => by rw [hsp b]
  refine tstep _ o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] (fun b s => { s with
      mem := (s.mem.write64 ea (s.regs.read a)).write64 (vq p + BitVec.ofNat 64 (oo + 8)) (s.regs.read c),
      pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 })
    hdec rfl ho h4 (by simp) (wInv_good hW) hpc
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => by rw [exec_stp _ _ _ _ _ ha hc (hqa b) (hea b) (hw1 b) (hw2 b), q_add8, hpc b])
    (fun b => eff_stp _ _ _ _ _ _ (wInv_good hW b).2.2 (hqa b) (hea b) (hw1 b) (hw2 b))
    (clean_write2 _ _ _ _) ?_
  have ni : ∀ (j i : Nat), j + i < 0xf0 → ¬ InImage (vq p + BitVec.ofNat 64 j + BitVec.ofNat 64 i) :=
    fun j i hji => (hstk false _ (scr_vq hlo j i hji)).2
  have hW1 := wInv_store hW ea (fun b => (Y b).regs.read a) (fun _ => 0#64) hw1
    (fun i hi => hRs _ (scr_vq hlo oo i (by omega))) (fun i hi => scr_vq hlo oo i (by omega))
    (fun i hi => ni oo i (by omega))
  have hW2 := wInv_store hW1 (vq p + BitVec.ofNat 64 (oo + 8)) (fun b => (Y b).regs.read c)
    (fun _ => BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    (fun b => by
      have := hw2 b; rw [q_add8] at this
      exact fun i hi => isRw_of_pv (write64_pv _ (hw1 b) _).1 (write64_pv _ (hw1 b) _).2 (this i hi))
    (fun i hi => hRs _ (scr_vq hlo (oo + 8) i (by omega))) (fun i hi => scr_vq hlo (oo + 8) i (by omega))
    (fun i hi => ni (oo + 8) i (by omega))
  exact h hW2

/-- `ldp xa, xc, [sp, #oo]` in `do_vec`'s frame under `WInv` (values known in each run). -/
theorem vldp {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (ra rc : BitVec 5) (oo : Nat) (v1 v2 : Bool → BitVec 64)
    (he1 : v1 false = v1 true) (he2 : v2 false = v2 true)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr ra) (.gpr rc) (.Offset .sp (BitVec.ofNat 64 oo))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (ha : (ra == 31#5) = false) (hc : (rc == 31#5) = false) (hoo : oo + 16 ≤ 0xf0)
    
    (hW : WInv p s₀ R Y)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + o)) (hsp : ∀ b, (Y b).sp = vq p)
    (hva : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 oo) = v1 b)
    (hvc : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 (oo + 8)) = v2 b)
    (h : WInv p s₀ R (fun b => { Y b with
        regs := ((Y b).regs.write ra (v1 b)).write rc (v2 b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) →
      TReach k St (fun b => { Y b with
        regs := ((Y b).regs.write ra (v1 b)).write rc (v2 b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St Y Q := by
  have hqal : (vq p).toNat % 16 = 0 := vq_al hal (by simp only [drvStackNeed] at hlo; omega)
  have hqa : ∀ b, checkAddrSPAligned (Y b) (.Offset .sp (BitVec.ofNat 64 oo)) = true := fun b => by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
    show (((Y b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hqal
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + o)) o ra rc (.Offset .sp (BitVec.ofNat 64 oo))
    (vq p + BitVec.ofNat 64 oo) v1 v2 hdec rfl ho h4 ha hc (wInv_good hW) hpc
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hqa (fun b => by simp [evalAddrMode, CpuState.readReg64, hsp b])
    (fun b => rwN_vq hW hstk hlo b oo (by omega))
    (fun b => by rw [q_add8]; exact rwN_vq hW hstk hlo b (oo + 8) (by omega))
    (fun b => hva b) (fun b => by rw [q_add8]; exact hvc b) ?_
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  have hW1 := wInv_set hW (fun b => ((Y b).regs.write ra (v1 b)).write rc (v2 b)) (fun b => (Y b).sp)
    (fun _ => BitVec.ofNat 64 (0x1001000 + o) + 4#64) (fun b => (Y b).pstate) (fun i hi => by
      simp only [rd_write]; split
      · exact he2
      split
      · exact he1
      · exact pY i hi)
  exact h hW1

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecEpi
/-!
# q850 Task B: `do_vec`'s epilogue and its `return 0` exits

```
1002e78 mov  w0, wzr
1002e7c ldp  x20, x19, [sp, #0xe0]
1002e80 ldp  x22, x21, [sp, #0xd0]
1002e84 ldp  x24, x23, [sp, #0xc0]
1002e88 ldp  x26, x25, [sp, #0xb0]
1002e8c ldp  x28, x27, [sp, #0xa0]
1002e90 ldp  x29, x30, [sp, #0x90]
1002e94 add  sp, sp, #0xf0
1002e98 ret
```
`vec_epi`: the epilogue under `WInv` with the saved registers (`VSaved`) in the frame.
`vret_fail`: back in `main` with `w0 = 0` and memory changed only in the scratch stack and the
slot: `VRet` with `p' = p`. `vec_fail`: both, from `0x1002e78` or from `0x1002e7c` with `w0 = 0`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem cs_cases : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
    i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨
      i = 28#5 ∨ i = 29#5 := by decide

theorem epiRegs_cs (s : State) (tok : BitVec 64) (r : RegFile) (i : BitVec 5) (h1 : 19 ≤ i.toNat)
    (h2 : i.toNat ≤ 29) (h27 : i ≠ 27#5) : (epiRegs s tok r).read i = s.regs.read i := by
  unfold epiRegs
  rcases cs_cases i h1 h2 h27 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rd_write]

theorem epiRegs_lo (s : State) (tok : BitVec 64) (r : RegFile) (i : BitVec 5) (h : i.toNat ≤ 18) :
    (epiRegs s tok r).read i = r.read i := by
  unfold epiRegs
  have n : ∀ j : Nat, 19 ≤ j → j < 32 → i ≠ BitVec.ofNat 5 j := fun j h1 h2 e => by
    rw [e] at h; simp only [BitVec.toNat_ofNat] at h; omega
  simp only [rd_write, n 19 (by omega) (by omega), n 20 (by omega) (by omega), n 21 (by omega) (by omega),
    n 22 (by omega) (by omega), n 23 (by omega) (by omega), n 24 (by omega) (by omega),
    n 25 (by omega) (by omega), n 26 (by omega) (by omega), n 27 (by omega) (by omega),
    n 28 (by omega) (by omega), n 29 (by omega) (by omega), n 30 (by omega) (by omega)]
  rfl

theorem epiRegs_27 (s : State) (tok : BitVec 64) (r : RegFile) : (epiRegs s tok r).read 27#5 = tok := by
  unfold epiRegs; simp [rd_write]

theorem epiRegs_30 (s : State) (tok : BitVec 64) (r : RegFile) : (epiRegs s tok r).read 30#5 = vRetAddr := by
  unfold epiRegs; simp [rd_write]

theorem epiRegs_31 (s : State) (tok : BitVec 64) (r : RegFile) : (epiRegs s tok r).read 31#5 = r.read 31#5 := by
  unfold epiRegs; simp [rd_write]

theorem hi_cases : ∀ i : BitVec 5, 18 < i.toNat →
    (19 ≤ i.toNat ∧ i.toNat ≤ 29 ∧ i ≠ 27#5) ∨ i = 27#5 ∨ i = 30#5 ∨ i = 31#5 := by decide

theorem epiRegs_pub {s₁ s₂ : State} {tok : BitVec 64} {r₁ r₂ : RegFile}
    (hs : ∀ i : BitVec 5, 18 < i.toNat → s₁.regs.read i = s₂.regs.read i)
    (hr : ∀ i : BitVec 5, 18 < i.toNat → r₁.read i = r₂.read i) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (epiRegs s₁ tok r₁).read i = (epiRegs s₂ tok r₂).read i := by
  intro i hi
  rcases hi_cases i (by omega) with ⟨h1, h2, h3⟩ | rfl | rfl | rfl
  · rw [epiRegs_cs _ _ _ _ h1 h2 h3, epiRegs_cs _ _ _ _ h1 h2 h3]; exact hs i (by omega)
  · rw [epiRegs_27, epiRegs_27]
  · rw [epiRegs_30, epiRegs_30]
  · rw [epiRegs_31, epiRegs_31]; exact hr _ (by decide)

/-- `vldp` on a pair written as `Y` with registers `Rf` and `pc` (no nested updates). -/
theorem vldpF {s₀ Y : Bool → State} {R : BitVec 64 → Prop} (Rf : Bool → RegFile)
    (htl : TokLike St) (o : Nat) (ra rc : BitVec 5) (oo : Nat) (v1 v2 : Bool → BitVec 64)
    (he1 : v1 false = v1 true) (he2 : v2 false = v2 true)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr ra) (.gpr rc) (.Offset .sp (BitVec.ofNat 64 oo))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (ha : (ra == 31#5) = false) (hc : (rc == 31#5) = false) (hoo : oo + 16 ≤ 0xf0)
    (hW : WInv p s₀ R (fun b => { Y b with regs := Rf b, pc := BitVec.ofNat 64 (0x1001000 + o) }))
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hsp : ∀ b, (Y b).sp = vq p)
    (hva : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 oo) = v1 b)
    (hvc : ∀ b, (Y b).mem.read64 (vq p + BitVec.ofNat 64 (oo + 8)) = v2 b)
    (h : WInv p s₀ R (fun b => { Y b with
        regs := ((Rf b).write ra (v1 b)).write rc (v2 b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) →
      TReach k St (fun b => { Y b with
        regs := ((Rf b).write ra (v1 b)).write rc (v2 b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St (fun b => { Y b with regs := Rf b, pc := BitVec.ofNat 64 (0x1001000 + o) }) Q :=
  vldp htl o ra rc oo v1 v2 he1 he2 hdec ho h4 hnl ha hc hoo hW hstk hlo hal (fun _ => rfl) hsp hva hvc h

/-- **The epilogue** (`0x1002e7c`-`0x1002e98`) under `WInv`. -/
theorem vec_epi {s : Bool → State} {R : BitVec 64 → Prop} {Y : Bool → State}
    (htl : TokLike St) (hW : WInv p s R Y)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hs : ∀ i : BitVec 5, 18 < i.toNat → (s false).regs.read i = (s true).regs.read i)
    (hpc : ∀ b, (Y b).pc = 0x1002e7c#64) (hsp : ∀ b, (Y b).sp = vq p) (hsv : VSaved p s Y)
    (h : CallInv p s (fun b => { Y b with
        regs := epiRegs (s b) (tokAddr p) (Y b).regs, sp := p.sp, pc := vRetAddr }) R →
      TReach k St (fun b => { Y b with
        regs := epiRegs (s b) (tokAddr p) (Y b).regs, sp := p.sp, pc := vRetAddr }) Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, 18 < i.toNat → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i hi
  have pE := epiRegs_pub (tok := tokAddr p) hs pY
  have e0 : ∀ b, Y b = { Y b with regs := (Y b).regs, pc := BitVec.ofNat 64 (0x1001000 + 0x1e7c) } :=
    fun b => by
      rw [show BitVec.ofNat 64 (0x1001000 + 0x1e7c) = (Y b).pc from (hpc b).symm]
  refine Q804.New.treach_congr e0 ?_
  replace hW : WInv p s R (fun b => { Y b with regs := (Y b).regs, pc := BitVec.ofNat 64 (0x1001000 + 0x1e7c) }) :=
    wInv_set hW (fun b => (Y b).regs) (fun b => (Y b).sp) (fun _ => BitVec.ofNat 64 (0x1001000 + 0x1e7c))
      (fun b => (Y b).pstate) (fun i hi => pY i (by omega))
  refine vldpF _ htl 0x1e7c 20#5 19#5 0xe0 (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW hstk hlo hal hsp hsv.me0 hsv.me8 ?_
  intro hW1
  refine vldpF _ htl 0x1e80 22#5 21#5 0xd0 (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW1 hstk hlo hal hsp hsv.md0 hsv.md8 ?_
  intro hW2
  refine vldpF _ htl 0x1e84 24#5 23#5 0xc0 (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW2 hstk hlo hal hsp hsv.mc0 hsv.mc8 ?_
  intro hW3
  refine vldpF _ htl 0x1e88 26#5 25#5 0xb0 (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW3 hstk hlo hal hsp hsv.mb0 hsv.mb8 ?_
  intro hW4
  refine vldpF _ htl 0x1e8c 28#5 27#5 0xa0 (fun b => (s b).regs.read 28#5) (fun _ => tokAddr p)
    (hs _ (by decide)) rfl rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW4 hstk hlo hal hsp hsv.ma0 hsv.ma8 ?_
  intro hW5
  refine vldpF _ htl 0x1e90 29#5 30#5 0x90 (fun b => (s b).regs.read 29#5) (fun _ => vRetAddr)
    (hs _ (by decide)) rfl rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW5 hstk hlo hal hsp hsv.m90 hsv.m98 ?_
  intro hW6
  -- add sp, sp, #0xf0
  refine wstepA htl 0x1e94 (.addSubImm .W64 .ADD .sp .sp 0xf0#12 false)
    (fun b s' => { s' with sp := p.sp, pc := 0x1002e98#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW6 (fun _ => rfl)
    (fun b => by
      rw [exec_addsp]
      have e : (Y b).sp + (0xf0#12 : BitVec 12).setWidth 64 = p.sp := by
        rw [hsp b, show (0xf0#12 : BitVec 12).setWidth 64 = 0xf0#64 by rfl]
        unfold vq
        rw [BitVec.sub_add_cancel]
      simp only [e]
      rfl) ?_
  have hW7 := wInv_set hW (fun b => epiRegs (s b) (tokAddr p) (Y b).regs) (fun _ => p.sp)
    (fun _ => 0x1002e98#64) (fun b => (Y b).pstate) pE
  -- ret
  refine wstepA htl 0x1e98 (.ret (.gpr 30#5)) (fun b s' => { s' with pc := vRetAddr })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW7 (fun _ => rfl)
    (fun b => exec_ret' _ _ (epiRegs_30 _ _ _)) ?_
  have hW8 := wInv_set hW (fun b => epiRegs (s b) (tokAddr p) (Y b).regs) (fun _ => p.sp)
    (fun _ => vRetAddr) (fun b => (Y b).pstate) pE
  exact h (callInv_of_wInv hW8 vRetAddr)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecFail
/-!
# q850 Task B: `do_vec` returning 0 before any allocation

`vret_fail`: back in `main` at `0x1002264` under `CallInv` (memory changed only in the scratch
stack and the slot) with `w0 = 0`: `VRet` with `p' = p`. `vec_fail`: from `0x1002e78`
(`mov w0, wzr`) or from `0x1002e7c` with `w0 = 0`, through the epilogue.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem argc_bytes (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (j : Nat) (hj : j < 8) :
    MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) ∧ ¬ slot p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
  have e : (p.sp + 0x78#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x78 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
    simp only [mainFrameSize] at h48; omega
  have e2 : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; simp only [mainFrameSize] at h48; omega
  refine ⟨?_, ?_⟩
  · unfold MainFrame InRange; rw [e]; simp only [mainFrameSize] at h48 ⊢; omega
  · unfold slot InRange; rw [e, e2]; omega

/-- Back in `main` with `w0 = 0` and the memory of the token's entry outside the scratch stack and
the slot. -/
theorem vret_fail {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {V : Bool → State}
    (hV : CallInv p s V (slot p)) (hpc : ∀ b, (V b).pc = vRetAddr)
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (V b).regs.read i = (s b).regs.read i)
    (hsl : ∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (h0 : ∀ b, (V b).regs.read 0#5 = 0#64) :
    VRet H E C env p s V p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have run : ∀ b, (V b).status = .Running := fun b => (hV.good b).2.1
  refine ⟨hV.good, hV.il, hpc, hcs, hsl, fun b => ?_, hV.low, fun b => ?_, Or.inl ⟨h0, rfl⟩⟩
  · rw [← (tokEntry_drvAt he b).2.2.2.2.2.2.2.2.2.1]
    refine Q804.New.readLe_congr2 fun j hj => ?_
    have ⟨hmf, hns⟩ := argc_bytes h48 j hj
    exact ((hV.fr b) _ (fun h => h.elim (mainFrame_not_scratch hmf) hns)).2.2
  · have hd := tokEntry_drvMem he b
    have hos := hV.os b
    refine ⟨⟨memFrame_mono (hV.fr b) (fun a ha => ?_), hV.tp b, by rw [hos], by rw [hos],
      by rw [hos], fun fd _ _ => by rw [hos], by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩
    · rcases ha with ha | ha
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (slot_mainLocals h48 ha))))
    · rw [(hV.good b).2.2, (tokEntry_drvAt he b).2.1]
    · refine drvMem_of_frame hH hE hd (run b) (by rw [hV.sp b, hd.2.1]) (hV.pv b)
        (fun a ha => ((hV.fr b) a (fun h => ha ?_)).2.2) hos (hV.tp b)
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (slot_mainFrame h48 h)

/-- `do_vec`'s `return 0` from `0x1002e7c` (`w0 = 0` already) to `VRet` with `p' = p`. -/
theorem vec_fail0 {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St) {Y : Bool → State}
    (hW : WInv p s (slotS p) Y) (hpc : ∀ b, (Y b).pc = 0x1002e7c#64) (hsp : ∀ b, (Y b).sp = vq p)
    (hsv : VSaved p s Y) (h0 : ∀ b, (Y b).regs.read 0#5 = 0#64)
    (hsl : ∀ b, (Y b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hret : ∀ W : Bool → State, VRet H E C env p s W p → TReach k St W Q) :
    TReach k St Y Q := by
  obtain ⟨hstk, hlo, -, hal⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk' : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  have hs : ∀ i : BitVec 5, 18 < i.toNat → (s false).regs.read i = (s true).regs.read i :=
    fun i hi => he.2.2.2.2.2.1 i (by simp [drvSec]; omega)
  refine vec_epi htl hW hstk' hlo hal hs hpc hsp hsv fun hV => hret _ ?_
  refine vret_fail hH hE he (callInv_frame hV (fun a h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h)) (fun _ => rfl) (fun b i h1 h2 h27 => epiRegs_cs _ _ _ i h1 h2 h27)
    (fun b => hsl b) (fun b => ?_)
  show (epiRegs (s b) (tokAddr p) (Y b).regs).read 0#5 = 0#64
  rw [epiRegs_lo _ _ _ _ (by decide)]; exact h0 b

/-- `do_vec`'s `return 0` from `0x1002e78` (`mov w0, wzr`). -/
theorem vec_fail {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St) {Y : Bool → State}
    (hW : WInv p s (slotS p) Y) (hpc : ∀ b, (Y b).pc = 0x1002e78#64) (hsp : ∀ b, (Y b).sp = vq p)
    (hsv : VSaved p s Y)
    (hsl : ∀ b, (Y b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hret : ∀ W : Bool → State, VRet H E C env p s W p → TReach k St W Q) :
    TReach k St Y Q := by
  refine wstepA htl 0x1e78 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun b s' => { s' with regs := s'.regs.write 0#5 0#64, pc := 0x1002e7c#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW (fun b => by rw [hpc b])
    (fun b => by rw [Q796.exec_movwzr _ _ rfl, hpc b]; rfl) ?_
  have hW1 := wInv_set hW (fun b => (Y b).regs.write 0#5 0#64) (fun b => (Y b).sp) (fun _ => 0x1002e7c#64)
    (fun b => (Y b).pstate) (fun i hi => by
      rw [rd_write, rd_write]; split
      · rfl
      · exact wInv_low hW i (by omega))
  exact vec_fail0 hH hE he htl hW1 (fun _ => rfl) hsp
    ⟨hsv.m90, hsv.m98, hsv.ma0, hsv.ma8, hsv.mb0, hsv.mb8, hsv.mc0, hsv.mc8, hsv.md0, hsv.md8, hsv.me0,
      hsv.me8⟩ (fun b => rws _ _ _) hsl hret

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPro
/-!
# q850 Task B: `do_vec`'s prologue (`0x1002e2c`-`0x1002e64`)

```
1002e2c sub  sp, sp, #0xf0            1002e4c stp  x26, x25, [sp, #0xb0]
1002e30 mov  w8, #5                   1002e50 ldrb w10, [x9]           ; t[5] (t[6] for openvd)
1002e34 cmp  w1, #2                   1002e54 stp  x24, x23, [sp, #0xc0]
1002e38 stp  x29, x30, [sp, #0x90]    1002e58 stp  x22, x21, [sp, #0xd0]
1002e3c cinc x8, x8, cs               1002e5c cmp  w10, #':'
1002e40 stp  x28, x27, [sp, #0xa0]    1002e60 stp  x20, x19, [sp, #0xe0]
1002e44 add  x29, sp, #0x90           1002e64 b.ne 0x1002e78           ; return 0
1002e48 add  x9, x0, x8
```
`vec_pro`: to `0x1002e68` (the byte after the keyword is `:`) or `0x1002e78` (`return 0`), with
the saved registers in the frame (`VSaved`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The keyword: the token is `lit ++ r` with `lit` of length `kwLen kind + 1` ending in `:`. -/
theorem vpre_tok {kind : Nat} (hk : kind ≤ 2) (h : VPre p kind) :
    kwLen kind < (tokStr p).length ∧ tb p (kwLen kind) = 0x3a#8 := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · obtain ⟨r, hr⟩ := tokStr_pre (lit := litSealv) rfl (by decide) h
    refine ⟨by rw [hr]; simp [litSealv, kwLen], ?_⟩
    show tb p 5 = _; rw [Q804.New.tb_pre hr 5 (by decide)]; rfl
  · obtain ⟨r, hr⟩ := tokStr_pre (lit := litOpenv) rfl (by decide) h
    refine ⟨by rw [hr]; simp [litOpenv, kwLen], ?_⟩
    show tb p 5 = _; rw [Q804.New.tb_pre hr 5 (by decide)]; rfl
  · obtain ⟨r, hr⟩ := tokStr_pre (lit := litOpenvd) rfl (by decide) h
    refine ⟨by rw [hr]; simp [litOpenvd, kwLen], ?_⟩
    show tb p 6 = _; rw [Q804.New.tb_pre hr 6 (by decide)]; rfl

/-- A token byte under `WInv` (memory of the token's entry outside the scratch stack and slot). -/
theorem tok_memW {s Y : Bool → State} (he : TokEntry H E C env p s) (hW : WInv p s (slotS p) Y)
    (b : Bool) (i : Nat) (hi : i ≤ (tokStr p).length) :
    (Y b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
    (Y b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := by
  have hR : ROk p (slotS p) := by
    intro a ha
    rcases ha with ha | ha
    · exact rOk_slot (tokEntry_drvMem he false) a ha
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -⟩ :=
        tokEntry_drvMem he false
      exact ⟨fun hm => hdisj a (Or.inr ha) hm, env.others_offImage a (hreg a (Or.inr ha)).1⟩
  have hc := tok_at he hR hW b
  refine ⟨?_, canRead_of 1 _ (fun j hj => by
    have : j = 0 := by omega
    subst this
    simpa using hc.2.2.2 i hi)⟩
  have := cstr_byte hc i hi
  unfold tb
  rw [List.getD_eq_getElem?_getD, this]
  rfl


/-! ## Flat states -/

theorem vst_regs (U : State) (R R' : RegFile) (o : Nat) (ps : PState) (m : Memory) :
    ({ vst p U R (BitVec.ofNat 64 (0x1001000 + o)) ps m with
        regs := R',
        pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 } : State) =
      vst p U R' (BitVec.ofNat 64 (0x1001000 + (o + 4))) ps m := by
  rw [pc_add4 _ o rfl]; rfl

theorem winv_congr {s₀ : Bool → State} {R : BitVec 64 → Prop} {Y Y' : Bool → State}
    (e : ∀ b, Y b = Y' b) (h : WInv p s₀ R Y) : WInv p s₀ R Y' := by
  have : Y = Y' := funext e
  subst this; exact h

theorem vq_ap (a c : Nat) (ha : a < 0x100) (hc : c < 0x100) (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    Apart (vq p + BitVec.ofNat 64 a) 8 (vq p + BitVec.ofNat 64 c) 8 :=
  apart_q _ a c (by omega) (by omega) h

theorem proMem_90 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0x90) = r.read 29#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xe0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xd8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xd0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xc8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xc0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xb8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xb0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xa8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0xa0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x90) _ (vq_ap 0x90 0x98 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_98 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0x98) = r.read 30#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xe0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xd8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xd0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xc8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xc0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xb8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xb0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xa8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0x98) _ (vq_ap 0x98 0xa0 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_a0 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xa0) = r.read 28#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa0) _ (vq_ap 0xa0 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa0) _ (vq_ap 0xa0 0xe0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa0) _ (vq_ap 0xa0 0xd8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa0) _ (vq_ap 0xa0 0xd0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa0) _ (vq_ap 0xa0 0xc8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa0) _ (vq_ap 0xa0 0xc0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa0) _ (vq_ap 0xa0 0xb8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa0) _ (vq_ap 0xa0 0xb0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa0) _ (vq_ap 0xa0 0xa8 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_a8 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xa8) = r.read 27#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa8) _ (vq_ap 0xa8 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa8) _ (vq_ap 0xa8 0xe0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa8) _ (vq_ap 0xa8 0xd8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa8) _ (vq_ap 0xa8 0xd0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa8) _ (vq_ap 0xa8 0xc8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa8) _ (vq_ap 0xa8 0xc0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa8) _ (vq_ap 0xa8 0xb8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xa8) _ (vq_ap 0xa8 0xb0 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_b0 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xb0) = r.read 26#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb0) _ (vq_ap 0xb0 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb0) _ (vq_ap 0xb0 0xe0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb0) _ (vq_ap 0xb0 0xd8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb0) _ (vq_ap 0xb0 0xd0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb0) _ (vq_ap 0xb0 0xc8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb0) _ (vq_ap 0xb0 0xc0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb0) _ (vq_ap 0xb0 0xb8 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_b8 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xb8) = r.read 25#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb8) _ (vq_ap 0xb8 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb8) _ (vq_ap 0xb8 0xe0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb8) _ (vq_ap 0xb8 0xd8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb8) _ (vq_ap 0xb8 0xd0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb8) _ (vq_ap 0xb8 0xc8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xb8) _ (vq_ap 0xb8 0xc0 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_c0 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xc0) = r.read 24#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xc0) _ (vq_ap 0xc0 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xc0) _ (vq_ap 0xc0 0xe0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xc0) _ (vq_ap 0xc0 0xd8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xc0) _ (vq_ap 0xc0 0xd0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xc0) _ (vq_ap 0xc0 0xc8 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_c8 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xc8) = r.read 23#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xc8) _ (vq_ap 0xc8 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xc8) _ (vq_ap 0xc8 0xe0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xc8) _ (vq_ap 0xc8 0xd8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xc8) _ (vq_ap 0xc8 0xd0 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_d0 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xd0) = r.read 22#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xd0) _ (vq_ap 0xd0 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xd0) _ (vq_ap 0xd0 0xe0 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xd0) _ (vq_ap 0xd0 0xd8 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_d8 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xd8) = r.read 21#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xd8) _ (vq_ap 0xd8 0xe8 (by decide) (by decide) (by decide)), read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xd8) _ (vq_ap 0xd8 0xe0 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_e0 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xe0) = r.read 20#5 := by
  unfold proMem; rw [read64_write64_apart _ _ (vq p + BitVec.ofNat 64 0xe0) _ (vq_ap 0xe0 0xe8 (by decide) (by decide) (by decide))]; exact read64_write64_same _ _ _

theorem proMem_e8 (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (vq p + BitVec.ofNat 64 0xe8) = r.read 19#5 := by
  unfold proMem; exact read64_write64_same _ _ _

/-- The slot is apart from `do_vec`'s frame. -/
theorem slot_apart_vq (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (hlo : 0xf0 ≤ p.sp.toNat) (o : Nat)
    (ho : o + 8 ≤ 0xf0) : Apart (p.sp + 0x70#64) 8 (vq p + BitVec.ofNat 64 o) 8 := by
  intro i hi
  unfold Off vq
  have := p.sp.isLt
  simp only [mainFrameSize] at h48
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem proMem_slot (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (hlo : 0xf0 ≤ p.sp.toNat)
    (m : Memory) (r : RegFile) :
    (proMem p m r).read64 (p.sp + 0x70#64) = m.read64 (p.sp + 0x70#64) := by
  unfold proMem
  simp (disch := exact slot_apart_vq h48 hlo _ (by decide)) only [read64_write64_apart]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPro2
/-!
# q850 Task B: `do_vec`'s prologue, the proof

`vstepR` (a register/flags instruction) and `vstpV` (an `stp` in the frame) on the flat states
`vst`; `vec_pro`: from `VEntry` to `VPro` at `0x1002e68` (the keyword's `:` checked).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem vpub_write {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  simp only [rd_write]
  split
  · rfl
  · exact hR i hi

/-- A register/flags-only instruction on flat states. -/
theorem vstepR {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (i : Instr)
    (Ra Rb : Bool → RegFile) (psa psb : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hW : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)))
    (hx : ∀ b, execInstPure i (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) =
      vst p (U b) (Rb b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (psb b) (m b))
    (hpub : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rb false).read j = (Rb true).read j)
    (h : WInv p s₀ R (fun b => vst p (U b) (Rb b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (psb b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rb b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (psb b) (m b)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) Q :=
  wstepA htl o i (fun b _ => vst p (U b) (Rb b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (psb b) (m b))
    hdec ho h4 hi hcov hbase hnl hW (fun _ => rfl) hx
    (h (winv_congr (fun b => rfl)
      (wInv_set hW Rb (fun _ => vq p) (fun _ => BitVec.ofNat 64 (0x1001000 + (o + 4))) psb hpub)))

/-- `stp xa, xc, [sp, #oo]` on flat states. -/
theorem vstpV {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (a c : BitVec 5)
    (oo oo8 : Nat) (e8 : oo + 8 = oo8) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (va vc : Bool → BitVec 64) (hva : ∀ b, (Ra b).read a = va b) (hvc : ∀ b, (Ra b).read c = vc b)
    (hdec : decode (word o) = some (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp (BitVec.ofNat 64 oo))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false) (hoo : oo + 16 ≤ 0xf0)
    (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hW : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (h : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (vq p + BitVec.ofNat 64 oo) (va b)).write64 (vq p + BitVec.ofNat 64 oo8) (vc b))) →
      TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (vq p + BitVec.ofNat 64 oo) (va b)).write64 (vq p + BitVec.ofNat 64 oo8) (vc b))) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  subst e8
  have e : ∀ b, ({ vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b) with
        mem := (((vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).mem.write64
          (vq p + BitVec.ofNat 64 oo)
          ((vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).regs.read a)).write64
          (vq p + BitVec.ofNat 64 (oo + 8))
          ((vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).regs.read c)),
        pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 } : State) =
      vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (vq p + BitVec.ofNat 64 oo) (va b)).write64 (vq p + BitVec.ofNat 64 (oo + 8)) (vc b)) :=
    fun b => by
      rw [pc_add4 _ o rfl]
      show vst p (U b) (Ra b) _ (ps b) ((((m b).write64 _ ((Ra b).read a)).write64 _ ((Ra b).read c))) = _
      rw [hva b, hvc b]
  exact vstp htl o a c oo hdec ho h4 hnl ha hc hoo hW hRs hstk hlo hal (fun _ => rfl) (fun _ => rfl)
    (fun hW' => Q804.New.treach_congr e (h (winv_congr e hW')))

theorem kw_val (kind : Nat) (hk : kind ≤ 2) :
    (if ConditionHolds .CC (flagsWI .SUBS (BitVec.ofNat 64 kind) 0x002#12) = true then 5#64 else 5#64 + 1#64)
      = BitVec.ofNat 64 (kwLen kind) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide

/-- `do_vec`'s prologue. -/
theorem vec_pro {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    {kind : Nat} {U : Bool → State} (hU : VEntry p s U kind)
    (h : ∀ Y, VPro p s Y kind → TReach k St Y Q) : TReach k St U Q := by
  obtain ⟨hstk0, hlo, -, hal⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  have hlo' : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hRs : ∀ x, DrvScratch p x → slotS p x := fun x hx => Or.inr hx
  have hinv : CallInv p s U (slotS p) := callInv_frame hU.dat.inv (fun a h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  have pU : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (U false).regs.read j = (U true).regs.read j :=
    fun j hj => hinv.low.1 j (by simpa [drvSec] using hj)
  have hkp := vpre_tok hU.kle hU.pre
  -- sub sp, sp, #0xf0
  let R0 : Bool → RegFile := fun b => (U b).regs
  refine wstepA htl 0x1e2c (.addSubImm .W64 .SUB .sp .sp 0x0f0#12 false)
    (fun b _ => vst p (U b) (R0 b) (BitVec.ofNat 64 (0x1001000 + (0x1e2c + 4))) (U b).pstate (U b).mem)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) (wInv_of hinv)
    (fun b => by rw [hU.dat.pc b])
    (fun b => by
      rw [exec_subsp, hU.dat.pc b, hinv.sp b]
      rfl) ?_
  have hW0 := winv_congr (fun b => rfl)
    (wInv_set (wInv_of hinv) R0 (fun _ => vq p) (fun _ => BitVec.ofNat 64 (0x1001000 + (0x1e2c + 4)))
      (fun b => (U b).pstate) pU)
  -- mov w8, #5
  let R1 : Bool → RegFile := fun b => (R0 b).write 8#5 5#64
  refine vstepR htl 0x1e30 (.moveWide .W32 .MOVZ (.gpr 8) 5#16 0) R0 R1 (fun b => (U b).pstate)
    (fun b => (U b).pstate) (fun b => (U b).mem) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hW0
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1e30 rfl]; rfl)
    (pub_write pU 8#5 _ (by decide)) fun hW1 => ?_
  -- cmp w1, #2
  let ps1 : Bool → PState := fun _ => flagsWI .SUBS (BitVec.ofNat 64 kind) 0x002#12
  refine vstepR htl 0x1e34 (.addSubImm .W32 .SUBS .xzr (.gpr 1) 0x002#12 false) R1 R1
    (fun b => (U b).pstate) ps1 (fun b => (U b).mem) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hW1
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1e34 rfl]
      have : (R1 b).read 1 = BitVec.ofNat 64 kind := by
        rw [rwn _ _ (by decide)]; exact hU.x1 b
      rw [this])
    (pub_write pU 8#5 _ (by decide)) fun hW2 => ?_
  -- stp x29, x30, [sp, #0x90]
  refine vstpV htl 0x1e38 29#5 30#5 0x90 0x98 rfl R1 ps1 (fun b => (U b).mem)
    (fun b => (U b).regs.read 29#5) (fun b => (U b).regs.read 30#5) (fun b => rwn _ _ (by decide))
    (fun b => rwn _ _ (by decide)) rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hRs hstk hlo hal hW2 fun hW3 => ?_
  have pR1 := pub_write (R := R0) pU 8#5 5#64 (by decide)
  -- cinc x8, x8, cs
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (BitVec.ofNat 64 (kwLen kind))
  have pR2 := pub_write (R := R1) pR1 8#5 (BitVec.ofNat 64 (kwLen kind)) (by decide)
  let m1 : Bool → Memory := fun b => (((U b).mem.write64 (vq p + BitVec.ofNat 64 0x90) ((U b).regs.read 29#5)).write64
    (vq p + BitVec.ofNat 64 0x98) ((U b).regs.read 30#5))
  refine vstepR htl 0x1e3c (.condSelect .W64 .CSINC (.gpr 8) (.gpr 8) (.gpr 8) .CC) R1 R2 ps1 ps1 m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3
    (fun b => by
      rw [Q804.New.exec_csinc64 _ _ _ _ _ rfl rfl rfl]; simp only [vst]; rw [pc_add4 _ 0x1e3c rfl]
      have e8 : (R1 b).read 8 = 5#64 := rws _ _ _
      rw [e8]
      show vst p (U b) ((R1 b).write 8 _) _ _ _ = vst p (U b) ((R1 b).write 8 _) _ _ _
      congr 2; exact kw_val kind hU.kle) pR2 fun hW4 => ?_
  -- stp x28, x27, [sp, #0xa0]
  refine vstpV htl 0x1e40 28#5 27#5 0xa0 0xa8 rfl R2 ps1 m1
    (fun b => (U b).regs.read 28#5) (fun b => (U b).regs.read 27#5)
    (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide)])
    (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide)])
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) hRs hstk hlo hal hW4 fun hW5 => ?_
  let m2 : Bool → Memory := fun b => (((m1 b).write64 (vq p + BitVec.ofNat 64 0xa0) ((U b).regs.read 28#5)).write64
    (vq p + BitVec.ofNat 64 0xa8) ((U b).regs.read 27#5))
  -- add x29, sp, #0x90
  let R3 : Bool → RegFile := fun b => (R2 b).write 29#5 (vq p + 0x90#64)
  have pR3 := vpub_write (R := R2) pR2 29#5 (vq p + 0x90#64)
  refine vstepR htl 0x1e44 (.addSubImm .W64 .ADD (.gpr 29) .sp 0x090#12 false) R2 R3 ps1 ps1 m2 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW5
    (fun b => by
      rw [exec_addspr _ _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1e44 rfl]; rfl) pR3 fun hW6 => ?_
  -- add x9, x0, x8
  let R4 : Bool → RegFile := fun b => (R3 b).write 9#5 (tokAddr p + BitVec.ofNat 64 (kwLen kind))
  have pR4 := pub_write (R := R3) pR3 9#5 (tokAddr p + BitVec.ofNat 64 (kwLen kind)) (by decide)
  refine vstepR htl 0x1e48 (.addSubShift .W64 .ADD (.gpr 9) (.gpr 0) (.gpr 8) .LSL 0) R3 R4 ps1 ps1 m2 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW6
    (fun b => by
      rw [exec_addr _ _ _ _ rfl rfl rfl]; simp only [vst]; rw [pc_add4 _ 0x1e48 rfl]
      have e0 : (R3 b).read 0 = tokAddr p := by
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hU.x0 b
      have e8 : (R3 b).read 8 = BitVec.ofNat 64 (kwLen kind) := by
        rw [rwn _ _ (by decide)]; exact rws _ _ _
      rw [e0, e8]; rfl) pR4 fun hW7 => ?_
  -- stp x26, x25, [sp, #0xb0]
  refine vstpV htl 0x1e4c 26#5 25#5 0xb0 0xb8 rfl R4 ps1 m2
    (fun b => (U b).regs.read 26#5) (fun b => (U b).regs.read 25#5)
    (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)])
    (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)])
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) hRs hstk hlo hal hW7 fun hW8 => ?_
  let m3 : Bool → Memory := fun b => (((m2 b).write64 (vq p + BitVec.ofNat 64 0xb0) ((U b).regs.read 26#5)).write64
    (vq p + BitVec.ofNat 64 0xb8) ((U b).regs.read 25#5))
  -- ldrb w10, [x9]
  let R5 : Bool → RegFile := fun b => (R4 b).write 10#5 (zb8 0x3a#8)
  have pR5 := pub_write (R := R4) pR4 10#5 (zb8 0x3a#8) (by decide)
  have hb := fun b => tok_memW he hW8 b (kwLen kind) (Nat.le_of_lt hkp.1)
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + 0x1e50)) 0x1e50 .W32 .B8 10#5 (.Offset (.gpr 9) 0#64)
    (tokAddr p + BitVec.ofNat 64 (kwLen kind)) (fun _ => zb8 0x3a#8) rfl rfl (by decide) (by decide) rfl
    (wInv_good hW8) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW8 b).2.1
      (show BitVec.ofNat 64 (0x1001000 + (0x1e4c + 4)) ≠ loopHead by decide)
      (show BitVec.ofNat 64 (0x1001000 + (0x1e4c + 4)) ≠ mainEpilogue by decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false, vst]
      rw [show (R4 b).read 9 = tokAddr p + BitVec.ofNat 64 (kwLen kind) from rws _ _ _, BitVec.add_zero])
    (fun b => (hb b).2)
    (fun b => by simp only [ldVal, Mem.readSized]; rw [(hb b).1, hkp.2]; exact zx_ldb _) ?_
  refine Q804.New.treach_congr (fun b => vst_regs (U b) (R4 b) (R5 b) 0x1e50 (ps1 b) (m3 b)) ?_
  have hW9 := winv_congr (fun b => rfl)
    (wInv_set hW8 R5 (fun _ => vq p) (fun _ => BitVec.ofNat 64 (0x1001000 + (0x1e50 + 4))) ps1 pR5)
  -- stp x24, x23, [sp, #0xc0]; stp x22, x21, [sp, #0xd0]
  have r6 : ∀ b (i : BitVec 5), i ≠ 10#5 → i ≠ 9#5 → i ≠ 29#5 → i ≠ 8#5 → (R5 b).read i = (U b).regs.read i :=
    fun b i h1 h2 h3 h4 => by rw [rwn _ _ h1, rwn _ _ h2, rwn _ _ h3, rwn _ _ h4, rwn _ _ h4]
  refine vstpV htl 0x1e54 24#5 23#5 0xc0 0xc8 rfl R5 ps1 m3
    (fun b => (U b).regs.read 24#5) (fun b => (U b).regs.read 23#5)
    (fun b => r6 b _ (by decide) (by decide) (by decide) (by decide))
    (fun b => r6 b _ (by decide) (by decide) (by decide) (by decide))
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) hRs hstk hlo hal hW9 fun hW10 => ?_
  let m4 : Bool → Memory := fun b => (((m3 b).write64 (vq p + BitVec.ofNat 64 0xc0) ((U b).regs.read 24#5)).write64
    (vq p + BitVec.ofNat 64 0xc8) ((U b).regs.read 23#5))
  refine vstpV htl 0x1e58 22#5 21#5 0xd0 0xd8 rfl R5 ps1 m4
    (fun b => (U b).regs.read 22#5) (fun b => (U b).regs.read 21#5)
    (fun b => r6 b _ (by decide) (by decide) (by decide) (by decide))
    (fun b => r6 b _ (by decide) (by decide) (by decide) (by decide))
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) hRs hstk hlo hal hW10 fun hW11 => ?_
  let m5 : Bool → Memory := fun b => (((m4 b).write64 (vq p + BitVec.ofNat 64 0xd0) ((U b).regs.read 22#5)).write64
    (vq p + BitVec.ofNat 64 0xd8) ((U b).regs.read 21#5))
  -- cmp w10, #':'
  let ps2 : Bool → PState := fun _ => flagsWI .SUBS (zb8 0x3a#8) 0x03a#12
  refine vstepR htl 0x1e5c (.addSubImm .W32 .SUBS .xzr (.gpr 10) 0x03a#12 false) R5 R5 ps1 ps2 m5 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW11
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1e5c rfl]
      have : (R5 b).read 10 = zb8 0x3a#8 := rws _ _ _
      rw [this]) pR5 fun hW12 => ?_
  -- stp x20, x19, [sp, #0xe0]
  refine vstpV htl 0x1e60 20#5 19#5 0xe0 0xe8 rfl R5 ps2 m5
    (fun b => (U b).regs.read 20#5) (fun b => (U b).regs.read 19#5)
    (fun b => r6 b _ (by decide) (by decide) (by decide) (by decide))
    (fun b => r6 b _ (by decide) (by decide) (by decide) (by decide))
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) hRs hstk hlo hal hW12 fun hW13 => ?_
  let m6 : Bool → Memory := fun b => (((m5 b).write64 (vq p + BitVec.ofNat 64 0xe0) ((U b).regs.read 20#5)).write64
    (vq p + BitVec.ofNat 64 0xe8) ((U b).regs.read 19#5))
  -- b.ne (never taken)
  refine vstepR htl 0x1e64 (.bCond .NE 0x14#64) R5 R5 ps2 ps2 m6 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW13
    (fun b => by
      have hne : ConditionHolds .NE (ps2 b) = false :=
        (by decide : ConditionHolds .NE (flagsWI .SUBS (zb8 0x3a#8) 0x03a#12) = false)
      rw [exec_bcond]; simp only [vst, hne, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1e64 rfl]) pR5 fun hW14 => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have em : ∀ b, m6 b = proMem p (U b).mem (U b).regs := fun b => rfl
  have cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → i ≠ 27#5 → (U b).regs.read i = (s b).regs.read i :=
    fun b i h1 h2 h27 => hU.dat.cs b i h1 (by omega) h27
  refine h _ ⟨hW14, fun _ => rfl, fun _ => rfl, ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i h1 h2 h27 => ?_,
    hU.kle, hU.pre⟩
  · show (m6 b).read64 _ = _; rw [em, proMem_90]; exact hU.dat.cs b 29#5 (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_98]; exact hU.x30 b
  · show (m6 b).read64 _ = _; rw [em, proMem_a0]; exact cs b _ (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_a8]; exact hU.dat.x27 b
  · show (m6 b).read64 _ = _; rw [em, proMem_b0]; exact cs b _ (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_b8]; exact cs b _ (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_c0]; exact cs b _ (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_c8]; exact cs b _ (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_d0]; exact cs b _ (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_d8]; exact cs b _ (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_e0]; exact cs b _ (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_e8]; exact cs b _ (by decide) (by decide) (by decide)
  · show (m6 b).read64 _ = _; rw [em, proMem_slot h48 hlo']; exact hU.slotv b
  · show (R5 b).read 0#5 = _; rw [r6 b _ (by decide) (by decide) (by decide) (by decide)]; exact hU.x0 b
  · show (R5 b).read 1#5 = _; rw [r6 b _ (by decide) (by decide) (by decide) (by decide)]; exact hU.x1 b
  · show (R5 b).read 8#5 = _
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  · show (R5 b).read 9#5 = _; rw [rwn _ _ (by decide)]; exact rws _ _ _
  · show (R5 b).read 29#5 = _; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  · show (R5 b).read i = _
    have n : ∀ d : BitVec 5, d.toNat < 19 ∨ d.toNat = 29 → i ≠ d := fun d hd e => by subst e; omega
    rw [r6 b _ (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide))]
    exact cs b i h1 h2 h27

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecDig
/-!
# q850 Task B: the core of `do_vec`'s inlined digit loops

All four loops (`slot` at `0x1002eb8`, `nl` at `0x1002f6c`, `tl` at `0x1002ff8`, `mt` at
`0x1003078`) share six instructions, with registers `c` (the byte, then scratch), `dg` (the
digit), `K = 2^40`, `M = 0x199999999999999a`, `T = 10`, `A` (the value):
```
o      and   wdg, wc, #0xf
o+4    sub   xc, xK, xdg
o+8    umulh xc, xc, xM
o+12   cmp   xA, xc
o+16   b.hi  fail                  ; x * 10 + d > 2^40
o+20   madd  xA, xA, xT, xdg
```
`dcore`: on flat states `vst`, to `fail` (any registers, same memory) or to `o + 24` with
`A = x * 10 + d` and every register but `c`, `dg`, `A` unchanged.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A register/flags-only instruction on flat states, to any `pc`. -/
theorem vstepP {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (i : Instr)
    (Ra Rb : Bool → RegFile) (psa psb : Bool → PState) (m : Bool → Memory) (pc' : BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = []) (hnl : NLo o)
    (hW : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)))
    (hx : ∀ b, execInstPure i (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) =
      vst p (U b) (Rb b) pc' (psb b) (m b))
    (hpub : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rb false).read j = (Rb true).read j)
    (h : WInv p s₀ R (fun b => vst p (U b) (Rb b) pc' (psb b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rb b) pc' (psb b) (m b)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) Q :=
  wstepA htl o i (fun b _ => vst p (U b) (Rb b) pc' (psb b) (m b))
    hdec ho h4 hi hcov hbase hnl hW (fun _ => rfl) hx
    (h (winv_congr (fun b => rfl) (wInv_set hW Rb (fun _ => vq p) (fun _ => pc') psb hpub)))

/-- The six shared instructions of the digit loops. -/
theorem dcore {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat)
    (c dg K M T A : BitVec 5) (off tgt : BitVec 64)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (h0 : decode (word o) = some (.logicalImm .W32 .AND (.gpr dg) (.gpr c) 0x0000000f0000000f#64))
    (h1 : decode (word (o + 4)) = some (.addSubShift .W64 .SUB (.gpr c) (.gpr K) (.gpr dg) .LSL 0))
    (h2 : decode (word (o + 4 + 4)) = some (.dataProc3 .W64 .UMULH (.gpr c) (.gpr c) (.gpr M) .xzr))
    (h3 : decode (word (o + 4 + 4 + 4)) = some (.addSubShift .W64 .SUBS .xzr (.gpr A) (.gpr c) .LSL 0))
    (h4' : decode (word (o + 4 + 4 + 4 + 4)) = some (.bCond .HI off))
    (h5 : decode (word (o + 4 + 4 + 4 + 4 + 4)) =
      some (.dataProc3 .W64 .MADD (.gpr A) (.gpr A) (.gpr T) (.gpr dg)))
    (ho : o + 24 ≤ 0xe000) (h4 : o % 4 = 0)
    (n0 : NLo o) (n1 : NLo (o + 4)) (n2 : NLo (o + 4 + 4)) (n3 : NLo (o + 4 + 4 + 4))
    (n4 : NLo (o + 4 + 4 + 4 + 4)) (n5 : NLo (o + 4 + 4 + 4 + 4 + 4))
    (hc31 : (c == 31#5) = false) (hdg31 : (dg == 31#5) = false) (hK31 : (K == 31#5) = false)
    (hM31 : (M == 31#5) = false) (hT31 : (T == 31#5) = false) (hA31 : (A == 31#5) = false)
    (hc18 : c.toNat ≤ 18) (hdg18 : dg.toNat ≤ 18)
    (dc : dg ≠ c) (Kd : K ≠ dg) (Kc : K ≠ c) (Mc : M ≠ c) (Md : M ≠ dg) (Ac : A ≠ c) (Ad : A ≠ dg)
    (Tc : T ≠ c) (Td : T ≠ dg)
    (ch : BitVec 8) (hdig : isDig ch) (x : Nat) (hx : x ≤ maxLen)
    (hcv : ∀ b, (Ra b).read c = zb8 ch) (hKv : ∀ b, (Ra b).read K = 0x10000000000#64)
    (hMv : ∀ b, (Ra b).read M = 0x199999999999999a#64) (hTv : ∀ b, (Ra b).read T = 10#64)
    (hAv : ∀ b, (Ra b).read A = BitVec.ofNat 64 x)
    (hpub : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Ra false).read j = (Ra true).read j)
    (htgt : BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4)) + off = tgt)
    (hW : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hF : maxLen < x * 10 + (ch.toNat - 48) → ∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s₀ R (fun b => vst p (U b) (Rf b) tgt (psf b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rf b) tgt (psf b) (m b)) Q)
    (hN : x * 10 + (ch.toNat - 48) ≤ maxLen → ∀ (Rn : Bool → RegFile) (psn : Bool → PState),
      (∀ b, (Rn b).read A = BitVec.ofNat 64 (x * 10 + (ch.toNat - 48))) →
      (∀ b i, i ≠ c → i ≠ dg → i ≠ A → (Rn b).read i = (Ra b).read i) →
      (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rn false).read j = (Rn true).read j) →
      WInv p s₀ R (fun b => vst p (U b) (Rn b) (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4)))
        (psn b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rn b)
        (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4))) (psn b) (m b)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  have hd9 : ch.toNat - 48 ≤ 9 := by unfold isDig at hdig; omega
  have hxle : x ≤ 0x10000000000 := by rw [maxLen_eq] at hx; exact hx
  generalize hd : ch.toNat - 48 = d at hd9 hF hN
  -- and wdg, wc, #0xf
  let R1 : Bool → RegFile := fun b => (Ra b).write dg (BitVec.ofNat 64 d)
  have pR1 := vpub_write (R := Ra) hpub dg (BitVec.ofNat 64 d)
  refine vstepR htl o _ Ra R1 ps ps m h0 (by omega) h4 (by simp) rfl (fun _ _ => rfl) n0 hW
    (fun b => by
      rw [exec_andwI _ _ _ _ hdg31 hc31]; simp only [vst]; rw [pc_add4 _ o rfl, hcv b, b_and _ hdig, hd])
    pR1 fun hW1 => ?_
  -- sub xc, xK, xdg
  let R2 : Bool → RegFile := fun b => (R1 b).write c (0x10000000000#64 - BitVec.ofNat 64 d)
  have pR2 := vpub_write (R := R1) pR1 c (0x10000000000#64 - BitVec.ofNat 64 d)
  refine vstepR htl (o + 4) _ R1 R2 ps ps m h1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) n1
    hW1 (fun b => by
      rw [exec_subr _ _ _ _ hc31 hK31 hdg31]; simp only [vst]; rw [pc_add4 _ (o + 4) rfl]
      rw [show (R1 b).read K = 0x10000000000#64 by rw [rwn _ _ Kd]; exact hKv b,
        show (R1 b).read dg = BitVec.ofNat 64 d from rws _ _ _])
    pR2 fun hW2 => ?_
  -- umulh xc, xc, xM
  let q : Nat := (0x10000000000 - d) / 10
  let R3 : Bool → RegFile := fun b => (R2 b).write c (BitVec.ofNat 64 q)
  have pR3 := vpub_write (R := R2) pR2 c (BitVec.ofNat 64 q)
  refine vstepR htl (o + 4 + 4) _ R2 R3 ps ps m h2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    n2 hW2 (fun b => by
      rw [exec_umulh _ _ _ _ hc31 hc31 hM31]; simp only [vst]; rw [pc_add4 _ (o + 4 + 4) rfl]
      rw [show (R2 b).read c = 0x10000000000#64 - BitVec.ofNat 64 d from rws _ _ _,
        show (R2 b).read M = 0x199999999999999a#64 by
          rw [rwn _ _ Mc, rwn _ _ Md]; exact hMv b]
      have : BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
          (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64) = BitVec.ofNat 64 q := by
        apply BitVec.eq_of_toNat_eq
        rw [sf_umulh d hd9, ofNat_toNat_lt (by omega)]
      rw [this])
    pR3 fun hW3 => ?_
  -- cmp xA, xc
  let ps4 : Bool → PState := fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)
  have eA3 : ∀ b, (R3 b).read A = BitVec.ofNat 64 x := fun b => by
    rw [rwn _ _ Ac, rwn _ _ Ac, rwn _ _ Ad]; exact hAv b
  refine vstepR htl (o + 4 + 4 + 4) _ R3 R3 ps ps4 m h3 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) n3 hW3 (fun b => by
      rw [exec_cmpx _ _ _ hA31 hc31]; simp only [vst]; rw [pc_add4 _ (o + 4 + 4 + 4) rfl]
      rw [eA3 b, show (R3 b).read c = BitVec.ofNat 64 q from rws _ _ _])
    pR3 fun hW4 => ?_
  have hcond : ConditionHolds .HI (ps4 false) = decide (x * 10 + d > maxLen) := by
    show ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) = _
    rw [cond_hi', ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega), maxLen_eq]
    exact decide_eq_decide.mpr (by omega)
  by_cases hov : x * 10 + d > maxLen
  · refine vstepP htl (o + 4 + 4 + 4 + 4) _ R3 R3 ps4 ps4 m tgt h4' (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) n4 hW4 (fun b => by
        have hT : ConditionHolds .HI (ps4 b) = true := by
          rw [show ps4 b = ps4 false from rfl, hcond]; exact decide_eq_true hov
        rw [exec_bcond]; simp only [vst, hT, if_true]; rw [htgt])
      pR3 (hF hov R3 ps4)
  · have hxd : x * 10 + d ≤ maxLen := by omega
    have hxd' : x * 10 + d < 2 ^ 64 := by rw [maxLen_eq] at hxd; omega
    refine vstepR htl (o + 4 + 4 + 4 + 4) _ R3 R3 ps4 ps4 m h4' (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) n4 hW4 (fun b => by
        have hT : ConditionHolds .HI (ps4 b) = false := by
          rw [show ps4 b = ps4 false from rfl, hcond]; exact decide_eq_false hov
        rw [exec_bcond]; simp only [vst, hT, Bool.false_eq_true, if_false]
        rw [pc_add4 _ (o + 4 + 4 + 4 + 4) rfl])
      pR3 fun hW5 => ?_
    -- madd xA, xA, xT, xdg
    let R6 : Bool → RegFile := fun b => (R3 b).write A (BitVec.ofNat 64 (x * 10 + d))
    have pR6 := vpub_write (R := R3) pR3 A (BitVec.ofNat 64 (x * 10 + d))
    refine vstepR htl (o + 4 + 4 + 4 + 4 + 4) _ R3 R6 ps4 ps4 m h5 (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) n5 hW5 (fun b => by
        rw [exec_madd' _ _ _ _ _ hA31 hA31 hT31 hdg31]; simp only [vst]
        rw [pc_add4 _ (o + 4 + 4 + 4 + 4 + 4) rfl, eA3 b,
          show (R3 b).read dg = BitVec.ofNat 64 d by rw [rwn _ _ dc, rwn _ _ dc]; exact rws _ _ _,
          show (R3 b).read T = 10#64 by rw [rwn _ _ Tc, rwn _ _ Tc, rwn _ _ Td]; exact hTv b,
          madd_val x d hxd'])
      pR6 fun hW6 => hN hxd R6 ps4 (fun b => rws _ _ _) (fun b i hic hid hiA => by
        rw [rwn _ _ hiA, rwn _ _ hic, rwn _ _ hic, rwn _ _ hid]) pR6 hW6

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecSlot
/-!
# q850 Task B: `do_vec`'s slot digit loop (`0x1002eb8`-`0x1002ee0`)

```
1002eb8 dcore (c = x10, dg = x13, K = x8, M = x11, T = x12, A = x20; b.hi 0x1002e78)
1002ed0 ldurb w10, [x9, #-1]
1002ed4 add   x9, x9, #1
1002ed8 sub   w13, w10, #0x30
1002edc cmp   w13, #0xa
1002ee0 b.lo  1002eb8
```
At the head for the token's digit `i`: `x10` its byte, `x9 = tok + i + 2`, `x20` the value so far.
`vldb`: a byte load without write-back on flat states.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `ldrb wd, [addr]` (no write-back) on flat states, the same byte in both runs. -/
theorem vldb {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (c : BitVec 8)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) addr)) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hd31 : (d == 31#5) = false) (hd18 : d.toNat ≤ 18) (hnl : NLo o)
    (hW : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hpub : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Ra false).read j = (Ra true).read j)
    (hal : ∀ b, checkAddrSPAligned (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = true)
    (hea : ∀ b, evalAddrMode (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = (ea, none))
    (hc : ∀ b, (m b).read8 ea = c) (hr : ∀ b, (m b).canRead ea 1 = true)
    (h : WInv p s₀ R (fun b => vst p (U b) ((Ra b).write d (zb8 c)) (BitVec.ofNat 64 (0x1001000 + (o + 4)))
        (ps b) (m b)) →
      TReach k St (fun b => vst p (U b) ((Ra b).write d (zb8 c)) (BitVec.ofNat 64 (0x1001000 + (o + 4)))
        (ps b) (m b)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + o)) o .W32 .B8 d addr ea (fun _ => zb8 c) hdec rfl ho h4
    hd31 (wInv_good hW) (fun _ => rfl) (fun b => not_stop htl (wInv_good hW b).2.1 hnl.1 hnl.2) hal hea
    hr (fun b => by simp only [ldVal, Mem.readSized, vst]; rw [hc b]; exact zx_ldb _) ?_
  refine Q804.New.treach_congr (fun b => vst_regs (U b) (Ra b) ((Ra b).write d (zb8 c)) o (ps b) (m b)) ?_
  exact h (winv_congr (fun b => rfl) (wInv_set hW (fun b => (Ra b).write d (zb8 c)) (fun _ => vq p)
    (fun _ => BitVec.ofNat 64 (0x1001000 + (o + 4))) ps (vpub_write (R := Ra) hpub d (zb8 c))))

theorem nlo_ok {o : Nat} (h1 : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead)
    (h2 : BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue) : NLo o := ⟨h1, h2⟩

/-- The slot digit loop: overflow to `0x1002e78`, or the end of the digits at `0x1002ee4`. -/
theorem slot_loop {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (m : Bool → Memory)
    (hmem : ∀ b j, j ≤ (tokStr p).length →
      (m b).read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
      (m b).canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState), (tokStr p).length - i ≤ n →
    isDig (tb p i) → i < (tokStr p).length → x ≤ maxLen →
    (∀ b, (Ra b).read 20#5 = BitVec.ofNat 64 x) →
    (∀ b, (Ra b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 2)) →
    (∀ b, (Ra b).read 10#5 = zb8 (tb p i)) →
    (∀ b, (Ra b).read 8#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 11#5 = 0x199999999999999a#64) →
    (∀ b, (Ra b).read 12#5 = 10#64) →
    (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Ra false).read j = (Ra true).read j) →
    WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + 0x1eb8)) (ps b) (m b)) →
    (∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s₀ R (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) Q) →
    (∀ x' j, digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      ∀ (Rn : Bool → RegFile) (psn : Bool → PState),
      (∀ b, (Rn b).read 20#5 = BitVec.ofNat 64 x') →
      (∀ b, (Rn b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 2)) →
      (∀ b, (Rn b).read 10#5 = zb8 (tb p j)) →
      (∀ b (r : BitVec 5), r ≠ 9#5 → r ≠ 10#5 → r ≠ 13#5 → r ≠ 20#5 → (Rn b).read r = (Ra b).read r) →
      (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rn false).read j = (Rn true).read j) →
      WInv p s₀ R (fun b => vst p (U b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x1ee4)) (psn b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x1ee4)) (psn b) (m b)) Q) →
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + 0x1eb8)) (ps b) (m b)) Q := by
  intro n
  induction n with
  | zero => intro i x Ra ps hn _ hlt; exact absurd hlt (by omega)
  | succ n ih =>
  intro i x Ra ps hn hdig hlt hx h20 h9 h10 h8 h11 h12 hpub hW hF hD
  have hdg : digit? (tb p i) = some ((tb p i).toNat - 48) := digit?_of hdig
  have hdrop := tok_drop_cons hlt
  refine dcore htl 0x1eb8 10#5 13#5 8#5 11#5 12#5 20#5 0xffffffffffffffb0#64 0x1002e78#64 Ra ps m
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (tb p i) hdig x hx h10 h8 h11 h12 h20 hpub (by decide) hW (fun _ => hF) ?_
  intro hxd Rn psn hA hfr pRn hW1
  generalize hdd : (tb p i).toNat - 48 = d at hxd hA hdg
  have hi1 : i + 1 ≤ (tokStr p).length := hlt
  have e9 : ∀ b, (Rn b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 2) := fun b => by
    rw [hfr b 9#5 (by decide) (by decide) (by decide)]; exact h9 b
  -- ldurb w10, [x9, #-1]
  let c := tb p (i + 1)
  refine vldb htl (0x1eb8 + 4 + 4 + 4 + 4 + 4 + 4) 10#5 (.UnscaledOffset (.gpr 9#5) 0xffffffffffffffff#64)
    (tokAddr p + BitVec.ofNat 64 (i + 1)) c Rn psn m rfl (by decide) (by decide) rfl (by decide)
    (nlo_ok (by decide) (by decide)) hW1 pRn
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false, vst]
      show ((Rn b).read 9#5 + 0xffffffffffffffff#64, none) = _
      rw [e9 b, show i + 2 = (i + 1) + 1 by omega, Q804.New.addr_pred])
    (fun b => (hmem b (i + 1) hi1).1) (fun b => (hmem b (i + 1) hi1).2) fun hW2 => ?_
  let R7 : Bool → RegFile := fun b => (Rn b).write 10#5 (zb8 c)
  have pR7 := vpub_write (R := Rn) pRn 10#5 (zb8 c)
  -- add x9, x9, #1
  let R8 : Bool → RegFile := fun b => (R7 b).write 9#5 (tokAddr p + BitVec.ofNat 64 (i + 1 + 2))
  have pR8 := vpub_write (R := R7) pR7 9#5 (tokAddr p + BitVec.ofNat 64 (i + 1 + 2))
  refine vstepR htl (0x1eb8 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 0x001#12 false) R7 R8 psn psn m rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW2
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ (0x1eb8 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl,
        show (R7 b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 2) by rw [rwn _ _ (by decide)]; exact e9 b,
        show ((0x001#12 : BitVec 12).zeroExtend 64) = 1#64 by decide, addr_succ]) pR8 fun hW3 => ?_
  -- sub w13, w10, #0x30
  let R9 : Bool → RegFile := fun b => (R8 b).write 13#5 (subwI (zb8 c) 0x30#12)
  have pR9 := vpub_write (R := R8) pR8 13#5 (subwI (zb8 c) 0x30#12)
  refine vstepR htl (0x1eb8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUB (.gpr 13#5) (.gpr 10#5) 0x030#12 false) R8 R9 psn psn m rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ (0x1eb8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl,
        show (R8 b).read 10#5 = zb8 c by rw [rwn _ _ (by decide)]; exact rws _ _ _]) pR9 fun hW4 => ?_
  -- cmp w13, #0xa
  let ps5 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12
  refine vstepR htl (0x1eb8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUBS .xzr (.gpr 13#5) 0x00a#12 false) R9 R9 psn ps5 m rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW4
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ (0x1eb8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl,
        show (R9 b).read 13#5 = subwI (zb8 c) 0x30#12 from rws _ _ _]) pR9 fun hW5 => ?_
  have fr9 : ∀ b (r : BitVec 5), r ≠ 9#5 → r ≠ 10#5 → r ≠ 13#5 → r ≠ 20#5 → (R9 b).read r = (Ra b).read r :=
    fun b r n9 n10 n13 n20 => by
      rw [rwn _ _ n13, rwn _ _ n9, rwn _ _ n10]; exact hfr b r n10 n13 n20
  have e20 : ∀ b, (R9 b).read 20#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hA b
  have e9' : ∀ b, (R9 b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 1 + 2) := fun b => by
    rw [rwn _ _ (by decide)]; exact rws _ _ _
  have e10 : ∀ b, (R9 b).read 10#5 = zb8 c := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  have hov : ¬ x * 10 + d > maxLen := by omega
  have hstep : digits maxLen x true ((tokStr p).drop i) =
      digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
    rw [hdrop, digits_cons_dig hdg hov]
  by_cases hdc : isDig c
  · refine vstepP htl (0x1eb8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffd8#64)
      R9 R9 ps5 ps5 m (BitVec.ofNat 64 (0x1001000 + 0x1eb8)) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = true := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = true
          rw [b_cc]; exact decide_eq_true hdc
        rw [exec_bcond]; simp only [vst, hT, if_true]
        rfl) pR9 fun hW6 => ?_
    have hlt' : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
    refine ih (i + 1) (x * 10 + d) R9 ps5 (by omega) hdc hlt' (by omega) e20 e9' e10
      (fun b => by rw [fr9 b 8#5 (by decide) (by decide) (by decide) (by decide)]; exact h8 b)
      (fun b => by rw [fr9 b 11#5 (by decide) (by decide) (by decide) (by decide)]; exact h11 b)
      (fun b => by rw [fr9 b 12#5 (by decide) (by decide) (by decide) (by decide)]; exact h12 b)
      pR9 hW6 hF ?_
    intro x' j hr hij hjl hnd hx' Rn' psn' a20 a9 a10 afr pRn' hW7
    exact hD x' j (hstep.trans hr) (by omega) hjl hnd hx' Rn' psn' a20 a9 a10
      (fun b r n9 n10 n13 n20 => (afr b r n9 n10 n13 n20).trans (fr9 b r n9 n10 n13 n20)) pRn' hW7
  · refine vstepP htl (0x1eb8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffd8#64)
      R9 R9 ps5 ps5 m (BitVec.ofNat 64 (0x1001000 + 0x1ee4)) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = false := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = false
          rw [b_cc]; exact decide_eq_false hdc
        rw [exec_bcond]; simp only [vst, hT, Bool.false_eq_true, if_false]
        rfl) pR9 fun hW6 => ?_
    have hend : digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) =
        some (x * 10 + d, true, (tokStr p).drop (i + 1)) := by
      rcases Nat.lt_or_ge (i + 1) (tokStr p).length with hl | hl
      · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
      · rw [List.drop_eq_nil_of_le hl, digits_nil']
    exact hD (x * 10 + d) (i + 1) (hstep.trans hend) (by omega) hi1 hdc (by omega) R9 ps5 e20 e9' e10 fr9
      pR9 hW6

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLoads
/-!
# q850 Task B: byte loads with write-back on flat states

`vldbW`: `ldrb wd, [xn], #off` / `ldrb wd, [xn, #off]!` (the caller gives the executor's equation),
the same address and byte in both runs.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem vldbW {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (d n : BitVec 5)
    (addr : AddrMode) (ea nb : BitVec 64) (c : BitVec 8)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) addr)) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hd18 : d.toNat ≤ 18) (hn18 : n.toNat ≤ 18) (hnl : NLo o)
    (hW : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hpub : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Ra false).read j = (Ra true).read j)
    (hx : ∀ b, execInstPure (.ldr .W32 .B8 false (.gpr d) addr)
        (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) =
      vst p (U b) (((Ra b).write n nb).write d (zb8 c)) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b))
    (hal : ∀ b, checkAddrSPAligned (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = true)
    (hea : ∀ b, (evalAddrMode (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr).1 = ea)
    (hr : ∀ b, (m b).canRead ea 1 = true)
    (h : WInv p s₀ R (fun b => vst p (U b) (((Ra b).write n nb).write d (zb8 c))
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) →
      TReach k St (fun b => vst p (U b) (((Ra b).write n nb).write d (zb8 c))
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  refine tstep (BitVec.ofNat 64 (0x1001000 + o)) o _ [.memRead ea 1]
    (fun b _ => vst p (U b) (((Ra b).write n nb).write d (zb8 c)) (BitVec.ofNat 64 (0x1001000 + (o + 4)))
      (ps b) (m b))
    hdec rfl ho h4 (by simp) (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 hnl.1 hnl.2) hx (fun b => ?_) (clean_read _ _) ?_
  · have := eff_ldr (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b))
      (vst p (U b) (((Ra b).write n nb).write d (zb8 c)) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b))
      .W32 .B8 (.gpr d) addr ea (wInv_good hW b).2.2 (hal b) (hea b) (by simpa [vst] using hr b)
    simpa [MemWidth.bytes] using this
  · exact h (winv_congr (fun b => rfl) (wInv_set hW (fun b => ((Ra b).write n nb).write d (zb8 c))
      (fun _ => vq p) (fun _ => BitVec.ofNat 64 (0x1001000 + (o + 4))) ps
      (vpub_write (R := fun b => (Ra b).write n nb) (vpub_write (R := Ra) hpub n nb) d (zb8 c))))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecNl
/-!
# q850 Task B: `do_vec`'s `nl` digit loop (`0x1002f6c`-`0x1002f90`)

```
1002f6c dcore (c = x10, dg = x14, K = x11, M = x12, T = x13, A = x21; b.hi 0x1002e78)
1002f84 ldrb  w10, [x9], #1
1002f88 sub   w14, w10, #0x30
1002f8c cmp   w14, #0xa
1002f90 b.lo  1002f6c
```
At the head for the token's digit `i`: `x10` its byte, `x9 = tok + i + 1`, `x21` the value so far.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The `nl` digit loop: overflow to `0x1002e78`, or the end of the digits at `0x1002f94`. -/
theorem nl_loop {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (m : Bool → Memory)
    (hmem : ∀ b j, j ≤ (tokStr p).length →
      (m b).read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
      (m b).canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState), (tokStr p).length - i ≤ n →
    isDig (tb p i) → i < (tokStr p).length → x ≤ maxLen →
    (∀ b, (Ra b).read 21#5 = BitVec.ofNat 64 x) →
    (∀ b, (Ra b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 1)) →
    (∀ b, (Ra b).read 10#5 = zb8 (tb p i)) →
    (∀ b, (Ra b).read 11#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 12#5 = 0x199999999999999a#64) →
    (∀ b, (Ra b).read 13#5 = 10#64) →
    (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Ra false).read j = (Ra true).read j) →
    WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + 0x1f6c)) (ps b) (m b)) →
    (∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s₀ R (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) Q) →
    (∀ x' j, digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      ∀ (Rn : Bool → RegFile) (psn : Bool → PState),
      (∀ b, (Rn b).read 21#5 = BitVec.ofNat 64 x') →
      (∀ b, (Rn b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 1)) →
      (∀ b, (Rn b).read 10#5 = zb8 (tb p j)) →
      (∀ b (r : BitVec 5), r ≠ 9#5 → r ≠ 10#5 → r ≠ 14#5 → r ≠ 21#5 → (Rn b).read r = (Ra b).read r) →
      (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rn false).read j = (Rn true).read j) →
      WInv p s₀ R (fun b => vst p (U b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x1f94)) (psn b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x1f94)) (psn b) (m b)) Q) →
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + 0x1f6c)) (ps b) (m b)) Q := by
  intro n
  induction n with
  | zero => intro i x Ra ps hn _ hlt; exact absurd hlt (by omega)
  | succ n ih =>
  intro i x Ra ps hn hdig hlt hx h20 h9 h10 h8 h11 h12 hpub hW hF hD
  have hdg : digit? (tb p i) = some ((tb p i).toNat - 48) := digit?_of hdig
  have hdrop := tok_drop_cons hlt
  refine dcore htl 0x1f6c 10#5 14#5 11#5 12#5 13#5 21#5 0xfffffffffffffefc#64 0x1002e78#64 Ra ps m
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (tb p i) hdig x hx h10 h8 h11 h12 h20 hpub (by decide) hW (fun _ => hF) ?_
  intro hxd Rn psn hA hfr pRn hW1
  generalize hdd : (tb p i).toNat - 48 = d at hxd hA hdg
  have hi1 : i + 1 ≤ (tokStr p).length := hlt
  have e9 : ∀ b, (Rn b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 1) := fun b => by
    rw [hfr b 9#5 (by decide) (by decide) (by decide)]; exact h9 b
  -- ldrb w10, [x9], #1
  let c := tb p (i + 1)
  let R8 : Bool → RegFile := fun b => ((Rn b).write 9#5 (tokAddr p + BitVec.ofNat 64 (i + 1 + 1))).write 10#5 (zb8 c)
  have pR8 : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (R8 false).read j = (R8 true).read j :=
    vpub_write (R := fun b => (Rn b).write 9#5 (tokAddr p + BitVec.ofNat 64 (i + 1 + 1)))
      (vpub_write (R := Rn) pRn 9#5 _) 10#5 _
  refine vldbW htl (0x1f6c + 4 + 4 + 4 + 4 + 4 + 4) 10#5 9#5 (.PostIndex (.gpr 9#5) 1#64)
    (tokAddr p + BitVec.ofNat 64 (i + 1)) (tokAddr p + BitVec.ofNat 64 (i + 1 + 1)) c Rn psn m rfl
    (by decide) (by decide) (by decide) (by decide) (nlo_ok (by decide) (by decide)) hW1 pRn
    (fun b => by
      rw [Q804.New.exec_ldrbPost _ _ _ _ rfl rfl (by simp only [vst]; rw [e9 b]; exact (hmem b (i + 1) hi1).2)]
      simp only [vst]
      rw [e9 b, (hmem b (i + 1) hi1).1, addr_succ, pc_add4 _ (0x1f6c + 4 + 4 + 4 + 4 + 4 + 4) rfl])
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp only [evalAddrMode, CpuState.readReg64, vst]; rw [if_neg (by decide), e9 b])
    (fun b => (hmem b (i + 1) hi1).2) fun hW3 => ?_
  -- sub w13, w10, #0x30
  let R9 : Bool → RegFile := fun b => (R8 b).write 14#5 (subwI (zb8 c) 0x30#12)
  have pR9 := vpub_write (R := R8) pR8 14#5 (subwI (zb8 c) 0x30#12)
  refine vstepR htl (0x1f6c + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUB (.gpr 14#5) (.gpr 10#5) 0x030#12 false) R8 R9 psn psn m rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ (0x1f6c + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl,
        show (R8 b).read 10#5 = zb8 c from rws _ _ _]) pR9 fun hW4 => ?_
  -- cmp w13, #0xa
  let ps5 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12
  refine vstepR htl (0x1f6c + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUBS .xzr (.gpr 14#5) 0x00a#12 false) R9 R9 psn ps5 m rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW4
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ (0x1f6c + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl,
        show (R9 b).read 14#5 = subwI (zb8 c) 0x30#12 from rws _ _ _]) pR9 fun hW5 => ?_
  have fr9 : ∀ b (r : BitVec 5), r ≠ 9#5 → r ≠ 10#5 → r ≠ 14#5 → r ≠ 21#5 → (R9 b).read r = (Ra b).read r :=
    fun b r n9 n10 n13 n20 => by
      rw [rwn _ _ n13, rwn _ _ n10, rwn _ _ n9]; exact hfr b r n10 n13 n20
  have e20 : ∀ b, (R9 b).read 21#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hA b
  have e9' : ∀ b, (R9 b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 1 + 1) := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  have e10 : ∀ b, (R9 b).read 10#5 = zb8 c := fun b => by
    rw [rwn _ _ (by decide)]; exact rws _ _ _
  have hov : ¬ x * 10 + d > maxLen := by omega
  have hstep : digits maxLen x true ((tokStr p).drop i) =
      digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
    rw [hdrop, digits_cons_dig hdg hov]
  by_cases hdc : isDig c
  · refine vstepP htl (0x1f6c + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffdc#64)
      R9 R9 ps5 ps5 m (BitVec.ofNat 64 (0x1001000 + 0x1f6c)) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = true := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = true
          rw [b_cc]; exact decide_eq_true hdc
        rw [exec_bcond]; simp only [vst, hT, if_true]
        rfl) pR9 fun hW6 => ?_
    have hlt' : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
    refine ih (i + 1) (x * 10 + d) R9 ps5 (by omega) hdc hlt' (by omega) e20 e9' e10
      (fun b => by rw [fr9 b 11#5 (by decide) (by decide) (by decide) (by decide)]; exact h8 b)
      (fun b => by rw [fr9 b 12#5 (by decide) (by decide) (by decide) (by decide)]; exact h11 b)
      (fun b => by rw [fr9 b 13#5 (by decide) (by decide) (by decide) (by decide)]; exact h12 b)
      pR9 hW6 hF ?_
    intro x' j hr hij hjl hnd hx' Rn' psn' a20 a9 a10 afr pRn' hW7
    exact hD x' j (hstep.trans hr) (by omega) hjl hnd hx' Rn' psn' a20 a9 a10
      (fun b r n9 n10 n13 n20 => (afr b r n9 n10 n13 n20).trans (fr9 b r n9 n10 n13 n20)) pRn' hW7
  · refine vstepP htl (0x1f6c + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffdc#64)
      R9 R9 ps5 ps5 m (BitVec.ofNat 64 (0x1001000 + 0x1f94)) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = false := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = false
          rw [b_cc]; exact decide_eq_false hdc
        rw [exec_bcond]; simp only [vst, hT, Bool.false_eq_true, if_false]
        rfl) pR9 fun hW6 => ?_
    have hend : digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) =
        some (x * 10 + d, true, (tokStr p).drop (i + 1)) := by
      rcases Nat.lt_or_ge (i + 1) (tokStr p).length with hl | hl
      · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
      · rw [List.drop_eq_nil_of_le hl, digits_nil']
    exact hD (x * 10 + d) (i + 1) (hstep.trans hend) (by omega) hi1 hdc (by omega) R9 ps5 e20 e9' e10 fr9
      pR9 hW6

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecMt
/-!
# q850 Task B: `do_vec`'s `mt` digit loop (`0x1003078`-`0x100309c`, kind 0)

`dcore` (c = x10, dg = x14, K = x11, M = x12, T = x13, A = x22), then `ldrb w10, [x9, #1]!`,
`sub w14, w10, #0x30; cmp w14, #0xa; b.lo`. At the head: `x10` the byte `i`, `x9 = tok + i`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The `mt_loop` digit loop: overflow to `0x1002e78`, or the end of the digits. -/
theorem mt_loop {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (m : Bool → Memory)
    (hmem : ∀ b j, j ≤ (tokStr p).length →
      (m b).read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
      (m b).canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState), (tokStr p).length - i ≤ n →
    isDig (tb p i) → i < (tokStr p).length → x ≤ maxLen →
    (∀ b, (Ra b).read 22#5 = BitVec.ofNat 64 x) →
    (∀ b, (Ra b).read 9#5 = tokAddr p + BitVec.ofNat 64 i) →
    (∀ b, (Ra b).read 10#5 = zb8 (tb p i)) →
    (∀ b, (Ra b).read 11#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 12#5 = 0x199999999999999a#64) →
    (∀ b, (Ra b).read 13#5 = 10#64) →
    (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Ra false).read j = (Ra true).read j) →
    WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + 0x2078)) (ps b) (m b)) →
    (∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s₀ R (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) Q) →
    (∀ x' j, digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      ∀ (Rn : Bool → RegFile) (psn : Bool → PState),
      (∀ b, (Rn b).read 22#5 = BitVec.ofNat 64 x') →
      (∀ b, (Rn b).read 9#5 = tokAddr p + BitVec.ofNat 64 j) →
      (∀ b, (Rn b).read 10#5 = zb8 (tb p j)) →
      (∀ b (r : BitVec 5), r ≠ 9#5 → r ≠ 10#5 → r ≠ 14#5 → r ≠ 22#5 → (Rn b).read r = (Ra b).read r) →
      (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rn false).read j = (Rn true).read j) →
      WInv p s₀ R (fun b => vst p (U b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x20a0)) (psn b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x20a0)) (psn b) (m b)) Q) →
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + 0x2078)) (ps b) (m b)) Q := by
  intro n
  induction n with
  | zero => intro i x Ra ps hn _ hlt; exact absurd hlt (by omega)
  | succ n ih =>
  intro i x Ra ps hn hdig hlt hx h20 h9 h10 h8 h11 h12 hpub hW hF hD
  have hdg : digit? (tb p i) = some ((tb p i).toNat - 48) := digit?_of hdig
  have hdrop := tok_drop_cons hlt
  refine dcore htl 0x2078 10#5 14#5 11#5 12#5 13#5 22#5 0xfffffffffffffdf0#64 0x1002e78#64 Ra ps m
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (tb p i) hdig x hx h10 h8 h11 h12 h20 hpub (by decide) hW (fun _ => hF) ?_
  intro hxd Rn psn hA hfr pRn hW1
  generalize hdd : (tb p i).toNat - 48 = d at hxd hA hdg
  have hi1 : i + 1 ≤ (tokStr p).length := hlt
  have e9 : ∀ b, (Rn b).read 9#5 = tokAddr p + BitVec.ofNat 64 i := fun b => by
    rw [hfr b 9#5 (by decide) (by decide) (by decide)]; exact h9 b
  -- ldrb w10, [x9], #1
  let c := tb p (i + 1)
  let R8 : Bool → RegFile := fun b => ((Rn b).write 9#5 (tokAddr p + BitVec.ofNat 64 (i + 1))).write 10#5 (zb8 c)
  have pR8 : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (R8 false).read j = (R8 true).read j :=
    vpub_write (R := fun b => (Rn b).write 9#5 (tokAddr p + BitVec.ofNat 64 (i + 1)))
      (vpub_write (R := Rn) pRn 9#5 _) 10#5 _
  refine vldbW htl (0x2078 + 4 + 4 + 4 + 4 + 4 + 4) 10#5 9#5 (.PreIndex (.gpr 9#5) 1#64)
    (tokAddr p + BitVec.ofNat 64 (i + 1)) (tokAddr p + BitVec.ofNat 64 (i + 1)) c Rn psn m rfl
    (by decide) (by decide) (by decide) (by decide) (nlo_ok (by decide) (by decide)) hW1 pRn
    (fun b => by
      rw [Q796.exec_ldrbPre _ _ _ _ rfl rfl (by simp only [vst]; rw [e9 b, addr_succ]; exact (hmem b (i + 1) hi1).2)]
      simp only [vst]
      rw [e9 b, addr_succ, (hmem b (i + 1) hi1).1, pc_add4 _ (0x2078 + 4 + 4 + 4 + 4 + 4 + 4) rfl])
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp only [evalAddrMode, CpuState.readReg64, vst]; rw [if_neg (by decide), e9 b, addr_succ])
    (fun b => (hmem b (i + 1) hi1).2) fun hW3 => ?_
  -- sub w13, w10, #0x30
  let R9 : Bool → RegFile := fun b => (R8 b).write 14#5 (subwI (zb8 c) 0x30#12)
  have pR9 := vpub_write (R := R8) pR8 14#5 (subwI (zb8 c) 0x30#12)
  refine vstepR htl (0x2078 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUB (.gpr 14#5) (.gpr 10#5) 0x030#12 false) R8 R9 psn psn m rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ (0x2078 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl,
        show (R8 b).read 10#5 = zb8 c from rws _ _ _]) pR9 fun hW4 => ?_
  -- cmp w13, #0xa
  let ps5 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12
  refine vstepR htl (0x2078 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUBS .xzr (.gpr 14#5) 0x00a#12 false) R9 R9 psn ps5 m rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW4
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ (0x2078 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl,
        show (R9 b).read 14#5 = subwI (zb8 c) 0x30#12 from rws _ _ _]) pR9 fun hW5 => ?_
  have fr9 : ∀ b (r : BitVec 5), r ≠ 9#5 → r ≠ 10#5 → r ≠ 14#5 → r ≠ 22#5 → (R9 b).read r = (Ra b).read r :=
    fun b r n9 n10 n13 n20 => by
      rw [rwn _ _ n13, rwn _ _ n10, rwn _ _ n9]; exact hfr b r n10 n13 n20
  have e20 : ∀ b, (R9 b).read 22#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hA b
  have e9' : ∀ b, (R9 b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 1) := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  have e10 : ∀ b, (R9 b).read 10#5 = zb8 c := fun b => by
    rw [rwn _ _ (by decide)]; exact rws _ _ _
  have hov : ¬ x * 10 + d > maxLen := by omega
  have hstep : digits maxLen x true ((tokStr p).drop i) =
      digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
    rw [hdrop, digits_cons_dig hdg hov]
  by_cases hdc : isDig c
  · refine vstepP htl (0x2078 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffdc#64)
      R9 R9 ps5 ps5 m (BitVec.ofNat 64 (0x1001000 + 0x2078)) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = true := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = true
          rw [b_cc]; exact decide_eq_true hdc
        rw [exec_bcond]; simp only [vst, hT, if_true]
        rfl) pR9 fun hW6 => ?_
    have hlt' : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
    refine ih (i + 1) (x * 10 + d) R9 ps5 (by omega) hdc hlt' (by omega) e20 e9' e10
      (fun b => by rw [fr9 b 11#5 (by decide) (by decide) (by decide) (by decide)]; exact h8 b)
      (fun b => by rw [fr9 b 12#5 (by decide) (by decide) (by decide) (by decide)]; exact h11 b)
      (fun b => by rw [fr9 b 13#5 (by decide) (by decide) (by decide) (by decide)]; exact h12 b)
      pR9 hW6 hF ?_
    intro x' j hr hij hjl hnd hx' Rn' psn' a20 a9 a10 afr pRn' hW7
    exact hD x' j (hstep.trans hr) (by omega) hjl hnd hx' Rn' psn' a20 a9 a10
      (fun b r n9 n10 n13 n20 => (afr b r n9 n10 n13 n20).trans (fr9 b r n9 n10 n13 n20)) pRn' hW7
  · refine vstepP htl (0x2078 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffdc#64)
      R9 R9 ps5 ps5 m (BitVec.ofNat 64 (0x1001000 + 0x20a0)) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = false := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = false
          rw [b_cc]; exact decide_eq_false hdc
        rw [exec_bcond]; simp only [vst, hT, Bool.false_eq_true, if_false]
        rfl) pR9 fun hW6 => ?_
    have hend : digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) =
        some (x * 10 + d, true, (tokStr p).drop (i + 1)) := by
      rcases Nat.lt_or_ge (i + 1) (tokStr p).length with hl | hl
      · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
      · rw [List.drop_eq_nil_of_le hl, digits_nil']
    exact hD (x * 10 + d) (i + 1) (hstep.trans hend) (by omega) hi1 hdc (by omega) R9 ps5 e20 e9' e10 fr9
      pR9 hW6

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecTl
/-!
# q850 Task B: `do_vec`'s `tl` digit loop (`0x1002ff8`-`0x100301c`, kind 2)

`dcore` (c = x9, dg = x14, K = x11, M = x12, T = x13, A = x24), then `ldrb w9, [x10, #1]!`,
`sub w14, w9, #0x30; cmp w14, #0xa; b.lo`. At the head: `x9` the byte `i`, `x10 = tok + i`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The `tl_loop` digit loop: overflow to `0x1002e78`, or the end of the digits. -/
theorem tl_loop {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (m : Bool → Memory)
    (hmem : ∀ b j, j ≤ (tokStr p).length →
      (m b).read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
      (m b).canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState), (tokStr p).length - i ≤ n →
    isDig (tb p i) → i < (tokStr p).length → x ≤ maxLen →
    (∀ b, (Ra b).read 24#5 = BitVec.ofNat 64 x) →
    (∀ b, (Ra b).read 10#5 = tokAddr p + BitVec.ofNat 64 i) →
    (∀ b, (Ra b).read 9#5 = zb8 (tb p i)) →
    (∀ b, (Ra b).read 11#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 12#5 = 0x199999999999999a#64) →
    (∀ b, (Ra b).read 13#5 = 10#64) →
    (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Ra false).read j = (Ra true).read j) →
    WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + 0x1ff8)) (ps b) (m b)) →
    (∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s₀ R (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) Q) →
    (∀ x' j, digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      ∀ (Rn : Bool → RegFile) (psn : Bool → PState),
      (∀ b, (Rn b).read 24#5 = BitVec.ofNat 64 x') →
      (∀ b, (Rn b).read 10#5 = tokAddr p + BitVec.ofNat 64 j) →
      (∀ b, (Rn b).read 9#5 = zb8 (tb p j)) →
      (∀ b (r : BitVec 5), r ≠ 10#5 → r ≠ 9#5 → r ≠ 14#5 → r ≠ 24#5 → (Rn b).read r = (Ra b).read r) →
      (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rn false).read j = (Rn true).read j) →
      WInv p s₀ R (fun b => vst p (U b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x2020)) (psn b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x2020)) (psn b) (m b)) Q) →
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + 0x1ff8)) (ps b) (m b)) Q := by
  intro n
  induction n with
  | zero => intro i x Ra ps hn _ hlt; exact absurd hlt (by omega)
  | succ n ih =>
  intro i x Ra ps hn hdig hlt hx h20 h9 h10 h8 h11 h12 hpub hW hF hD
  have hdg : digit? (tb p i) = some ((tb p i).toNat - 48) := digit?_of hdig
  have hdrop := tok_drop_cons hlt
  refine dcore htl 0x1ff8 9#5 14#5 11#5 12#5 13#5 24#5 0xfffffffffffffe70#64 0x1002e78#64 Ra ps m
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (tb p i) hdig x hx h10 h8 h11 h12 h20 hpub (by decide) hW (fun _ => hF) ?_
  intro hxd Rn psn hA hfr pRn hW1
  generalize hdd : (tb p i).toNat - 48 = d at hxd hA hdg
  have hi1 : i + 1 ≤ (tokStr p).length := hlt
  have e9 : ∀ b, (Rn b).read 10#5 = tokAddr p + BitVec.ofNat 64 i := fun b => by
    rw [hfr b 10#5 (by decide) (by decide) (by decide)]; exact h9 b
  -- ldrb w10, [x9], #1
  let c := tb p (i + 1)
  let R8 : Bool → RegFile := fun b => ((Rn b).write 10#5 (tokAddr p + BitVec.ofNat 64 (i + 1))).write 9#5 (zb8 c)
  have pR8 : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (R8 false).read j = (R8 true).read j :=
    vpub_write (R := fun b => (Rn b).write 10#5 (tokAddr p + BitVec.ofNat 64 (i + 1)))
      (vpub_write (R := Rn) pRn 10#5 _) 9#5 _
  refine vldbW htl (0x1ff8 + 4 + 4 + 4 + 4 + 4 + 4) 9#5 10#5 (.PreIndex (.gpr 10#5) 1#64)
    (tokAddr p + BitVec.ofNat 64 (i + 1)) (tokAddr p + BitVec.ofNat 64 (i + 1)) c Rn psn m rfl
    (by decide) (by decide) (by decide) (by decide) (nlo_ok (by decide) (by decide)) hW1 pRn
    (fun b => by
      rw [Q796.exec_ldrbPre _ _ _ _ rfl rfl (by simp only [vst]; rw [e9 b, addr_succ]; exact (hmem b (i + 1) hi1).2)]
      simp only [vst]
      rw [e9 b, addr_succ, (hmem b (i + 1) hi1).1, pc_add4 _ (0x1ff8 + 4 + 4 + 4 + 4 + 4 + 4) rfl])
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp only [evalAddrMode, CpuState.readReg64, vst]; rw [if_neg (by decide), e9 b, addr_succ])
    (fun b => (hmem b (i + 1) hi1).2) fun hW3 => ?_
  -- sub w13, w10, #0x30
  let R9 : Bool → RegFile := fun b => (R8 b).write 14#5 (subwI (zb8 c) 0x30#12)
  have pR9 := vpub_write (R := R8) pR8 14#5 (subwI (zb8 c) 0x30#12)
  refine vstepR htl (0x1ff8 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUB (.gpr 14#5) (.gpr 9#5) 0x030#12 false) R8 R9 psn psn m rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ (0x1ff8 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl,
        show (R8 b).read 9#5 = zb8 c from rws _ _ _]) pR9 fun hW4 => ?_
  -- cmp w13, #0xa
  let ps5 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12
  refine vstepR htl (0x1ff8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUBS .xzr (.gpr 14#5) 0x00a#12 false) R9 R9 psn ps5 m rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW4
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ (0x1ff8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl,
        show (R9 b).read 14#5 = subwI (zb8 c) 0x30#12 from rws _ _ _]) pR9 fun hW5 => ?_
  have fr9 : ∀ b (r : BitVec 5), r ≠ 10#5 → r ≠ 9#5 → r ≠ 14#5 → r ≠ 24#5 → (R9 b).read r = (Ra b).read r :=
    fun b r n9 n10 n13 n20 => by
      rw [rwn _ _ n13, rwn _ _ n10, rwn _ _ n9]; exact hfr b r n10 n13 n20
  have e20 : ∀ b, (R9 b).read 24#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hA b
  have e9' : ∀ b, (R9 b).read 10#5 = tokAddr p + BitVec.ofNat 64 (i + 1) := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  have e10 : ∀ b, (R9 b).read 9#5 = zb8 c := fun b => by
    rw [rwn _ _ (by decide)]; exact rws _ _ _
  have hov : ¬ x * 10 + d > maxLen := by omega
  have hstep : digits maxLen x true ((tokStr p).drop i) =
      digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
    rw [hdrop, digits_cons_dig hdg hov]
  by_cases hdc : isDig c
  · refine vstepP htl (0x1ff8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffdc#64)
      R9 R9 ps5 ps5 m (BitVec.ofNat 64 (0x1001000 + 0x1ff8)) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = true := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = true
          rw [b_cc]; exact decide_eq_true hdc
        rw [exec_bcond]; simp only [vst, hT, if_true]
        rfl) pR9 fun hW6 => ?_
    have hlt' : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
    refine ih (i + 1) (x * 10 + d) R9 ps5 (by omega) hdc hlt' (by omega) e20 e9' e10
      (fun b => by rw [fr9 b 11#5 (by decide) (by decide) (by decide) (by decide)]; exact h8 b)
      (fun b => by rw [fr9 b 12#5 (by decide) (by decide) (by decide) (by decide)]; exact h11 b)
      (fun b => by rw [fr9 b 13#5 (by decide) (by decide) (by decide) (by decide)]; exact h12 b)
      pR9 hW6 hF ?_
    intro x' j hr hij hjl hnd hx' Rn' psn' a20 a9 a10 afr pRn' hW7
    exact hD x' j (hstep.trans hr) (by omega) hjl hnd hx' Rn' psn' a20 a9 a10
      (fun b r n9 n10 n13 n20 => (afr b r n9 n10 n13 n20).trans (fr9 b r n9 n10 n13 n20)) pRn' hW7
  · refine vstepP htl (0x1ff8 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffdc#64)
      R9 R9 ps5 ps5 m (BitVec.ofNat 64 (0x1001000 + 0x2020)) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = false := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = false
          rw [b_cc]; exact decide_eq_false hdc
        rw [exec_bcond]; simp only [vst, hT, Bool.false_eq_true, if_false]
        rfl) pR9 fun hW6 => ?_
    have hend : digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) =
        some (x * 10 + d, true, (tokStr p).drop (i + 1)) := by
      rcases Nat.lt_or_ge (i + 1) (tokStr p).length with hl | hl
      · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
      · rw [List.drop_eq_nil_of_le hl, digits_nil']
    exact hD (x * 10 + d) (i + 1) (hstep.trans hend) (by omega) hi1 hdc (by omega) R9 ps5 e20 e9' e10 fr9
      pR9 hW6

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF0
/-!
# q850 Task B: helpers for `do_vec`'s fields on flat states

`vst_self` (a state as a flat state), `vsaved_frame` (the saved registers after frame stores
below `0x90`), `vstr` (a 64/32-bit store into the frame), `vstpz` (`stp xzr, xzr, [x29, #off]`),
`vldr` (a load of a value known in both runs), frame read/write algebra.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem vst_self (U : State) (pc : BitVec 64) (h : U.sp = vq p) (hpc : U.pc = pc) :
    vst p U U.regs pc U.pstate U.mem = U := by
  subst hpc; unfold vst; rw [← h]

theorem vsaved_frame {Y Y' : Bool → State} (hY : VSaved p s Y)
    (h : ∀ b c, 0x90 ≤ c → c + 8 ≤ 0xf0 →
      (Y' b).mem.read64 (vq p + BitVec.ofNat 64 c) = (Y b).mem.read64 (vq p + BitVec.ofNat 64 c)) :
    VSaved p s Y' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hY
  exact ⟨fun b => (h b 0x90 (by omega) (by omega)).trans (a1 b),
    fun b => (h b 0x98 (by omega) (by omega)).trans (a2 b),
    fun b => (h b 0xa0 (by omega) (by omega)).trans (a3 b),
    fun b => (h b 0xa8 (by omega) (by omega)).trans (a4 b),
    fun b => (h b 0xb0 (by omega) (by omega)).trans (a5 b),
    fun b => (h b 0xb8 (by omega) (by omega)).trans (a6 b),
    fun b => (h b 0xc0 (by omega) (by omega)).trans (a7 b),
    fun b => (h b 0xc8 (by omega) (by omega)).trans (a8 b),
    fun b => (h b 0xd0 (by omega) (by omega)).trans (a9 b),
    fun b => (h b 0xd8 (by omega) (by omega)).trans (a10 b),
    fun b => (h b 0xe0 (by omega) (by omega)).trans (a11 b),
    fun b => (h b 0xe8 (by omega) (by omega)).trans (a12 b)⟩

theorem vq_apn (a c k n : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hk : k ≤ 8)
    (hn : n ≤ 8) (h : a + k ≤ c ∨ c + n ≤ a) :
    Apart (vq p + BitVec.ofNat 64 a) k (vq p + BitVec.ofNat 64 c) n := by
  intro i hi
  unfold Off
  have := (vq p).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem rd_w64 (m : Memory) (a c : Nat) (v : BitVec 64) (ha : a < 0x100) (hc : c < 0x100)
    (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    (m.write64 (vq p + BitVec.ofNat 64 a) v).read64 (vq p + BitVec.ofNat 64 c) =
      m.read64 (vq p + BitVec.ofNat 64 c) :=
  read64_write64_apart _ _ _ _ (vq_apn c a 8 8 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem rd_w32 (m : Memory) (a c : Nat) (v : BitVec 32) (ha : a < 0x100) (hc : c < 0x100)
    (h : a + 4 ≤ c ∨ c + 8 ≤ a) :
    (m.write32 (vq p + BitVec.ofNat 64 a) v).read64 (vq p + BitVec.ofNat 64 c) =
      m.read64 (vq p + BitVec.ofNat 64 c) :=
  read64_write32_apart _ _ _ _ (vq_apn c a 8 4 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem slot_w64 (he : TokEntry H E C env p s) (m : Memory) (a : Nat) (v : BitVec 64) (ha : a + 8 ≤ 0xf0) :
    (m.write64 (vq p + BitVec.ofNat 64 a) v).read64 (p.sp + 0x70#64) = m.read64 (p.sp + 0x70#64) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  obtain ⟨-, hlo, -, -⟩ := stack_facts (tokEntry_drvMem he false)
  exact read64_write64_apart _ _ _ _ (slot_apart_vq h48 (by simp only [drvStackNeed] at hlo; omega) a ha)

theorem slot_w32 (he : TokEntry H E C env p s) (m : Memory) (a : Nat) (v : BitVec 32) (ha : a + 8 ≤ 0xf0) :
    (m.write32 (vq p + BitVec.ofNat 64 a) v).read64 (p.sp + 0x70#64) = m.read64 (p.sp + 0x70#64) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  obtain ⟨-, hlo, -, -⟩ := stack_facts (tokEntry_drvMem he false)
  have hsl := slot_apart_vq h48 (by simp only [drvStackNeed] at hlo; omega) a ha
  exact read64_write32_apart _ _ _ _ fun i hi => Nat.le_trans (by decide) (hsl i hi)

/-- The region `slotS` is off the image and read-write. -/
theorem vslotS_facts (he : TokEntry H E C env p s) {Y : Bool → State} {R : BitVec 64 → Prop}
    (hW : WInv p s R Y) :
    (∀ x, slotS p x → ¬ InImage x) ∧ ∀ b x, slotS p x → IsRw (Y b).mem x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  refine ⟨fun x hx => ?_, fun b x hx => ?_⟩
  · rcases hx with hx | hx
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he false
      exact env.others_offImage _ (hreg _ (Or.inl (slot_mainFrame h48 hx))).1
    · exact ((stack_facts (tokEntry_drvMem he false)).1 x hx).2
  · have h0 : IsRw (s b).mem x := by
      rcases hx with hx | hx
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he b
        exact (hreg _ (Or.inl (slot_mainFrame h48 hx))).2
      · exact ((stack_facts (tokEntry_drvMem he b)).1 x hx).1
    exact isRw_of_pv (hW.pv b _).1 (hW.pv b _).2 h0

/-- A 32-bit store into the region `slotS` keeps `WInv`. -/
theorem vwinv_store32 (he : TokEntry H E C env p s) {Y : Bool → State}
    (hW : WInv p s (slotS p) Y) (ea : BitVec 64) (v : BitVec 32) (pcf : BitVec 64)
    (hw : ∀ b, RwN (Y b).mem ea 4) (hR : ∀ i, i < 4 → slotS p (ea + BitVec.ofNat 64 i)) :
    WInv p s (slotS p) (fun b => { Y b with mem := (Y b).mem.write32 ea v, pc := pcf }) := by
  obtain ⟨hni, hrw⟩ := vslotS_facts he hW
  have := callInv_mem hW (fun b => (Y b).mem.write32 ea v) 0#64
    (fun b => code_write32 v (hW.good b).1 (hw b))
    (fun b x => write32_pv v (hw b) x)
    (fun b x hx => read8_write32_off _ _ _ _ (off_of_ne4 fun i hi e => hx (e ▸ hR i hi)))
    hni (fun b x hx => (hrw b x hx).1)
    (fun x hx => read8_write32_congr ea v x (hW.low.2.2.2.2.2.2.1 x hx))
  exact this

theorem exec_stpz (s : State) (off ea : BitVec 64) (hea : s.regs.read 29#5 + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 .xzr .xzr (.Offset (.gpr 29#5) off)) s
      = { s with mem := (s.mem.write64 ea 0#64).write64 (ea + 8#64) 0#64, pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
    evalAddrMode, CpuState.readReg64, hea, MemWidth.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC, show ((29#5 : BitVec 5) == 31#5) = false from rfl]

theorem eff_stpz (s s' : State) (off ea : BitVec 64) (hdit : s.dit = true)
    (hea : s.regs.read 29#5 + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stp .W64 .xzr .xzr (.Offset (.gpr 29#5) off))
      = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  have h2 : s.mem.canWrite (ea + BitVec.ofNat 64 8) 8 = true := canWrite_rw hw2
  simp only [instEffects, hdit, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
    CpuState.readReg64, hea, pairMemWidth, MemWidth.bytes, canWrite_rw hw1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false, show ((29#5 : BitVec 5) == 31#5) = false from rfl]

/-- A 64-bit or 32-bit store of a value known in both runs into `do_vec`'s frame (`vq + oo`). -/
theorem vstr (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (sz : MemWidth) (rt : Reg) (addr : AddrMode) (oo : Nat) (v : BitVec 64)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.str sz rt addr)) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hnl : NLo o) (hsz : sz = .X64 ∨ sz = .W32) (hoo : oo + 8 ≤ 0xf0)
    (hal : ∀ b, checkAddrSPAligned (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = true)
    (hea : ∀ b, evalAddrMode (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr =
      (vq p + BitVec.ofNat 64 oo, none))
    (hv : ∀ b, (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).readReg64 rt = v)
    (hW : WInv p s (slotS p) (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (h : WInv p s (slotS p) (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        ((m b).writeSized sz (vq p + BitVec.ofNat 64 oo) v)) →
      TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        ((m b).writeSized sz (vq p + BitVec.ofNat 64 oo) v)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  obtain ⟨hstk0, hlo, -, -⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  have hw8 := fun b => rwN_vq hW hstk hlo b oo hoo
  have hw4 : ∀ b, RwN (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).mem
      (vq p + BitVec.ofNat 64 oo) 4 := fun b i hi => hw8 b i (by omega)
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + o)) o sz rt addr (vq p + BitVec.ofNat 64 oo) (fun _ => v)
    hdec rfl ho h4 (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 hnl.1 hnl.2) hal hea
    (fun b => by rcases hsz with rfl | rfl <;> first | exact hw8 b | exact hw4 b) hv ?_
  have e : ∀ b, ({ vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b) with
      mem := (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).mem.writeSized sz
        (vq p + BitVec.ofNat 64 oo) v,
      pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 } : State) =
      vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        ((m b).writeSized sz (vq p + BitVec.ofNat 64 oo) v) :=
    fun b => by rw [pc_add4 _ o rfl]; rfl
  refine Q804.New.treach_congr e (h ?_)
  rcases hsz with rfl | rfl
  · exact winv_congr (fun b => rfl) (wInv_store hW _ (fun _ => v)
      (fun _ => BitVec.ofNat 64 (0x1001000 + (o + 4))) hw8
      (fun i hi => Or.inr (scr_vq hlo oo i (by omega))) (fun i hi => scr_vq hlo oo i (by omega))
      (fun i hi => (hstk false _ (scr_vq hlo oo i (by omega))).2))
  · exact winv_congr (fun b => rfl) (vwinv_store32 he hW _ (v.truncate 32)
      (BitVec.ofNat 64 (0x1001000 + (o + 4))) hw4
      (fun i hi => Or.inr (scr_vq hlo oo i (by omega))))

/-- `stp xzr, xzr, [x29, #off]` into `do_vec`'s frame (`x29 + off = vq + oo`). -/
theorem vstpz (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (off : BitVec 64) (oo : Nat) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 .xzr .xzr (.Offset (.gpr 29#5) off))) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hnl : NLo o) (hoo : oo + 16 ≤ 0xf0)
    (hea : ∀ b, (Ra b).read 29#5 + off = vq p + BitVec.ofNat 64 oo)
    (hW : WInv p s (slotS p) (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (h : WInv p s (slotS p) (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (vq p + BitVec.ofNat 64 oo) 0#64).write64 (vq p + BitVec.ofNat 64 (oo + 8)) 0#64)) →
      TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (vq p + BitVec.ofNat 64 oo) 0#64).write64 (vq p + BitVec.ofNat 64 (oo + 8)) 0#64)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  obtain ⟨hstk0, hlo, -, -⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  let ea := vq p + BitVec.ofNat 64 oo
  have hw1 := fun b => rwN_vq hW hstk hlo b oo (by omega)
  have hw2 : ∀ b, RwN (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).mem (ea + 8#64) 8 :=
    fun b => by rw [q_add8]; exact rwN_vq hW hstk hlo b (oo + 8) (by omega)
  refine tstep _ o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] (fun b _ =>
      vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (vq p + BitVec.ofNat 64 oo) 0#64).write64 (vq p + BitVec.ofNat 64 (oo + 8)) 0#64))
    hdec rfl ho h4 (by simp) (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 hnl.1 hnl.2)
    (fun b => by
      rw [exec_stpz _ _ ea (hea b) (hw1 b) (hw2 b), q_add8]
      show vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o) + 4#64) (ps b) _ = _
      rw [pc_add4 _ o rfl]; rfl)
    (fun b => eff_stpz _ _ _ _ (wInv_good hW b).2.2 (hea b) (hw1 b) (hw2 b))
    (clean_write2 _ _ _ _) ?_
  have ni : ∀ (j i : Nat), j + i < 0xf0 → ¬ InImage (vq p + BitVec.ofNat 64 j + BitVec.ofNat 64 i) :=
    fun j i hji => (hstk false _ (scr_vq hlo j i hji)).2
  have hW1 := wInv_store hW ea (fun _ => 0#64) (fun _ => 0#64) hw1
    (fun i hi => Or.inr (scr_vq hlo oo i (by omega))) (fun i hi => scr_vq hlo oo i (by omega))
    (fun i hi => ni oo i (by omega))
  have hW2 := wInv_store hW1 (vq p + BitVec.ofNat 64 (oo + 8)) (fun _ => 0#64)
    (fun _ => BitVec.ofNat 64 (0x1001000 + (o + 4)))
    (fun b => by
      have := hw2 b; rw [q_add8] at this
      exact fun i hi => isRw_of_pv (write64_pv _ (hw1 b) _).1 (write64_pv _ (hw1 b) _).2 (this i hi))
    (fun i hi => Or.inr (scr_vq hlo (oo + 8) i (by omega))) (fun i hi => scr_vq hlo (oo + 8) i (by omega))
    (fun i hi => ni (oo + 8) i (by omega))
  exact h (winv_congr (fun b => rfl) hW2)

/-- A load of a value known in both runs into `x0`-`x18`, on flat states. -/
theorem vldr {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (w : Width)
    (sz : MemWidth) (d : BitVec 5) (addr : AddrMode) (ea v : BitVec 64)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd31 : (d == 31#5) = false) (hd18 : d.toNat ≤ 18) (hnl : NLo o)
    (hal : ∀ b, checkAddrSPAligned (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = true)
    (hea : ∀ b, evalAddrMode (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = (ea, none))
    (hrd : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((m b).readSized sz false ea) = v)
    (hW : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (h : WInv p s₀ R (fun b => vst p (U b) ((Ra b).write d v) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) →
      TReach k St (fun b => vst p (U b) ((Ra b).write d v) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + o)) o w sz d addr ea (fun _ => v) hdec rfl ho h4 hd31
    (wInv_good hW) (fun _ => rfl) (fun b => not_stop htl (wInv_good hW b).2.1 hnl.1 hnl.2) hal hea hrd hv ?_
  have e : ∀ b, ({ vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b) with
      regs := (vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).regs.write d v,
      pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 } : State) =
      vst p (U b) ((Ra b).write d v) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b) :=
    fun b => by rw [pc_add4 _ o rfl]; rfl
  refine Q804.New.treach_congr e (h ?_)
  exact winv_congr (fun b => rfl) (wInv_set hW (fun b => (Ra b).write d v) (fun _ => vq p)
    (fun _ => BitVec.ofNat 64 (0x1001000 + (o + 4))) ps (fun i hi => by
      have hid : i ≠ d := fun e => hi (e ▸ hd18)
      rw [rwn _ _ hid, rwn _ _ hid]; exact wInv_low hW i (by omega)))

theorem x29_off (a : Nat) (off : BitVec 64) (h : (0x90#64 : BitVec 64) + off = BitVec.ofNat 64 a) :
    vq p + 0x90#64 + off = vq p + BitVec.ofNat 64 a := by
  rw [BitVec.add_assoc, h]

/-- The driver's globals and the slot table under `WInv`. -/
theorem vglob_facts {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    (he : TokEntry H E C env p s) {Y : Bool → State} (hW : WInv p s (slotS p) Y) (b : Bool) :
    (Y b).mem.read64 (0x1011000#64 + 0x10#64) = BitVec.ofNat 64 p.slots.length ∧
    (Y b).mem.canRead (0x1011000#64 + 0x10#64) 8 = true ∧
    (Y b).mem.read64 (0x1011000#64 + 8#64) = p.tab ∧
    (Y b).mem.canRead (0x1011000#64 + 8#64) 8 = true ∧
    p.slots.length < 2 ^ 64 ∧
    ∀ v, v < p.slots.length →
      (Y b).mem.read8 (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) = entB p v ∧
      (Y b).mem.canRead (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) 1 = true := by
  have hd := tokEntry_drvMem he b
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → (Y b).mem.read8 a = (s b).mem.read8 a :=
    fun a ha => (hW.fr b a (fun h => ha (by
      rcases h with h | h | h
      · exact Or.inr h
      · exact Or.inl (slot_mainFrame h48 h)
      · exact Or.inr h))).2.2
  have hdY := drvMem_of_frame hH hE hd (hW.good b).2.1 ((hW.sp b).trans hd.2.1.symm) (hW.pv b) hby
    (hW.os b) (hW.tp b)
  have hP : ∀ i, i < 8 → MainFrame p (p.sp + 0x70#64 + BitVec.ofNat 64 i) := fun i hi => by
    apply slot_mainFrame h48
    have h48' := h48
    simp only [mainFrameSize] at h48'
    have hean : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    unfold slot InRange
    rw [toNat_add_ofNat (p.sp + 0x70#64) i (by omega), hean]
    omega
  obtain ⟨a1, a2, -, a4, a5, -, a7, a8⟩ := sf_facts hH hdY (p.sp + 0x70#64) hP
  exact ⟨a1, a2, a4, a5, a7, fun v hv => (a8 v hv).2⟩

theorem addr_add (x : BitVec 64) (a c : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 c = x + BitVec.ofNat 64 (a + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem addr_sub (x : BitVec 64) (a c : Nat) (h : c ≤ a) :
    x + BitVec.ofNat 64 a - BitVec.ofNat 64 c = x + BitVec.ofNat 64 (a - c) := by
  have : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - c) + BitVec.ofNat 64 c := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [this, ← BitVec.add_assoc, BitVec.add_sub_cancel]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF1a
/-!
# q850 Task B: the slot field's checks (`0x1002ee4`-`0x1002f34`)

```
1ee4 cmp  w10, #0x3a     1f04 b.eq 0x1e78          1f20 adrp x19, 0x1011000
1ee8 b.hi 0x1e78         1f08 adrp x11, 0x1011000  1f24 ldr  x11, [x19, #8]
1eec mov  w8, #1         1f0c sub  x12, x9, #2     1f28 add  x11, x11, x20, lsl #4
1ef0 lsl  x11, x8, x10   1f10 ldr  x11, [x11, #16] 1f2c ldrb w11, [x11, #9]
1ef4 mov  x8, #1         1f14 stur x12, [x29, #-16] 1f30 cmp w11, #1
1ef8 movk x8, #0x1000, lsl #32  1f18 cmp x20, x11   1f34 b.ne 0x1e78
1efc movk x8, #0x400, lsl #48   1f1c b.cs 0x1e78
1f00 tst  x11, x8
```
`VS1`: the pair at `0x1002f38` after the slot field. `vf1a`: from the end of the slot's digits.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem cs7 (i : BitVec 5) (h : i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5) :
    19 ≤ i.toNat ∧ i.toNat ≤ 28 ∧ i ≠ 27#5 ∧ i ≠ 8#5 ∧ i ≠ 9#5 ∧ i ≠ 10#5 ∧ i ≠ 11#5 ∧ i ≠ 12#5 ∧
      i ≠ 13#5 ∧ i ≠ 19#5 ∧ i ≠ 20#5 ∧ i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 14#5 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The slot's checks**: from the end of the slot's digits (`0x1002ee4`) to `VS1` or `return 0`. -/
theorem vf1a {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    (he : TokEntry H E C env p s) (htl : TokLike St) {kind : Nat} {Y : Bool → State}
    (hP : VPro p s Y kind) {x' j : Nat} (Rn : Bool → RegFile) (psn : Bool → PState)
    (hd1 : isDig (tb p (kwLen kind + 1)))
    (hdj : digits maxLen 0 true ((tokStr p).drop (kwLen kind + 1)) = some (x', true, (tokStr p).drop j))
    (hjl : j ≤ (tokStr p).length) (hx' : x' ≤ maxLen)
    (a20 : ∀ b, (Rn b).read 20#5 = BitVec.ofNat 64 x')
    (a9 : ∀ b, (Rn b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 2))
    (a10 : ∀ b, (Rn b).read 10#5 = zb8 (tb p j))
    (a1 : ∀ b, (Rn b).read 1#5 = BitVec.ofNat 64 kind)
    (a29 : ∀ b, (Rn b).read 29#5 = vq p + 0x90#64)
    (acs : ∀ b (i : BitVec 5), i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5 →
      (Rn b).read i = (s b).regs.read i)
    (pRn : Pub Rn)
    (hWn : WInv p s (slotS p) (fun b => vst p (Y b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x1ee4)) (psn b) (Y b).mem))
    (hret : ∀ W : Bool → State, VRet H E C env p s W p → TReach k St W Q)
    (h : ∀ j x R ps m, VS1 p s Y kind j x R ps m →
      TReach k St (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x1f38)) (ps b) (m b)) Q) :
    TReach k St (fun b => vst p (Y b) (Rn b) (BitVec.ofNat 64 (0x1001000 + 0x1ee4)) (psn b) (Y b).mem) Q := by
  have hkp := vpre_tok hP.kle hP.pre
  let m : Bool → Memory := fun b => (Y b).mem
  have F : ∀ (Rf : Bool → RegFile) (psf : Bool → PState) (m' : Bool → Memory),
      (∀ b c, 0x90 ≤ c → c + 8 ≤ 0xf0 →
        (m' b).read64 (vq p + BitVec.ofNat 64 c) = (m b).read64 (vq p + BitVec.ofNat 64 c)) →
      (∀ b, (m' b).read64 (p.sp + 0x70#64) = (m b).read64 (p.sp + 0x70#64)) →
      WInv p s (slotS p) (fun b => vst p (Y b) (Rf b) 0x1002e78#64 (psf b) (m' b)) →
      TReach k St (fun b => vst p (Y b) (Rf b) 0x1002e78#64 (psf b) (m' b)) Q :=
    fun Rf psf m' hm hs hw => vec_fail hH hE he htl hw (fun _ => rfl) (fun _ => rfl)
      (vsaved_frame hP.sv hm) (fun b => (hs b).trans (hP.slotv b)) hret
  let c := tb p j
  -- cmp w10, #0x3a
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 c) 0x03a#12
  refine vstepR htl 0x1ee4 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x03a#12 false) Rn Rn psn psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hWn
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1ee4 rfl, a10 b])
    pRn fun hW1 => ?_
  -- b.hi 0x1002e78
  have hhi : ∀ b, ConditionHolds .HI (psA b) = decide (58 < c.toNat) := fun b => b_hi3a c
  by_cases h58 : 58 < c.toNat
  · have hT : ∀ b, ConditionHolds .HI (psA b) = true := fun b => by rw [hhi b]; exact decide_eq_true h58
    exact vstepP htl 0x1ee8 (.bCond .HI 0xffffffffffffff90#64) Rn Rn psA psA m 0x1002e78#64 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW1
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rfl)
      pRn (F Rn psA m (fun _ _ _ _ => rfl) (fun _ => rfl))
  have hT : ∀ b, ConditionHolds .HI (psA b) = false := fun b => by rw [hhi b]; exact decide_eq_false h58
  refine vstepR htl 0x1ee8 (.bCond .HI 0xffffffffffffff90#64) Rn Rn psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW1
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1ee8 rfl])
    pRn fun hW2 => ?_
  -- mov w8, #1 ; lsl x11, x8, x10 ; mov x8, #1 ; movk ; movk
  let R2 : Bool → RegFile := fun b => (Rn b).write 8#5 1#64
  have pR2 : Pub R2 := vpub_write pRn _ _
  refine vstepR htl 0x1eec (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0001#16 0) Rn R2 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW2
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1eec rfl]; rfl)
    pR2 fun hW3 => ?_
  have e10 : ∀ b, (R2 b).read 10#5 = zb8 c := fun b => by rw [rwn _ _ (by decide)]; exact a10 b
  let sh : BitVec 64 := shift64 1#64 .LSL (zb8 c).toNat
  let R3 : Bool → RegFile := fun b => (R2 b).write 11#5 sh
  have pR3 : Pub R3 := vpub_write pR2 _ _
  refine vstepR htl 0x1ef0 (.dataProc2 .W64 .LSLV (.gpr 11#5) (.gpr 8#5) (.gpr 10#5)) R2 R3 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
    (fun b => by
      rw [exec_lslv _ _ _ _ rfl rfl rfl]; simp only [vst]
      rw [pc_add4 _ 0x1ef0 rfl, e10 b, show (R2 b).read 8#5 = 1#64 from rws _ _ _])
    pR3 fun hW4 => ?_
  let R4 : Bool → RegFile := fun b => (R3 b).write 8#5 1#64
  have pR4 : Pub R4 := vpub_write pR3 _ _
  refine vstepR htl 0x1ef4 (.moveWide .W64 .MOVZ (.gpr 8#5) 0x0001#16 0) R3 R4 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW4
    (fun b => by rw [exec_movz64 _ _ _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1ef4 rfl]; rfl)
    pR4 fun hW5 => ?_
  let v1 : BitVec 64 := (1#64 &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32
  let R5 : Bool → RegFile := fun b => (R4 b).write 8#5 v1
  have pR5 : Pub R5 := vpub_write pR4 _ _
  refine vstepR htl 0x1ef8 (.moveWide .W64 .MOVK (.gpr 8#5) 0x1000#16 32) R4 R5 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [vst]
      rw [pc_add4 _ 0x1ef8 rfl, show (R4 b).read 8#5 = 1#64 from rws _ _ _])
    pR5 fun hW6 => ?_
  let R6 : Bool → RegFile := fun b => (R5 b).write 8#5 0x0400100000000001#64
  have pR6 : Pub R6 := vpub_write pR5 _ _
  refine vstepR htl 0x1efc (.moveWide .W64 .MOVK (.gpr 8#5) 0x0400#16 48) R5 R6 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW6
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [vst]
      rw [pc_add4 _ 0x1efc rfl, show (R5 b).read 8#5 = v1 from rws _ _ _, Q850.Seal.mask_val])
    pR6 fun hW7 => ?_
  -- tst x11, x8
  let am : BitVec 64 := sh &&& 0x0400100000000001#64
  let psB : Bool → PState := fun _ => { n := am.msb, z := am == 0#64, c := false, v := false }
  refine vstepR htl 0x1f00 (.logicalShift .W64 .ANDS .xzr (.gpr 11#5) (.gpr 8#5) .LSL 0) R6 R6 psA psB m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW7
    (fun b => by
      rw [exec_tstr _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ 0x1f00 rfl, show (R6 b).read 11#5 = sh by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _,
        show (R6 b).read 8#5 = 0x0400100000000001#64 from rws _ _ _])
    pR6 fun hW8 => ?_
  -- b.eq 0x1002e78 (not a delimiter)
  have hz : ∀ b, ConditionHolds .EQ (psB b) = decide (¬ Dl c) := fun b => by
    rw [cond_eq_z]; exact b_delim c (by omega)
  by_cases hdl' : ¬ Dl c
  · have hT : ∀ b, ConditionHolds .EQ (psB b) = true := fun b => by rw [hz b]; exact decide_eq_true hdl'
    exact vstepP htl 0x1f04 (.bCond .EQ 0xffffffffffffff74#64) R6 R6 psB psB m 0x1002e78#64 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW8
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rfl)
      pR6 (F R6 psB m (fun _ _ _ _ => rfl) (fun _ => rfl))
  have hDl : Dl c := Classical.byContradiction hdl'
  have hT : ∀ b, ConditionHolds .EQ (psB b) = false := fun b => by rw [hz b]; exact decide_eq_false hdl'
  refine vstepR htl 0x1f04 (.bCond .EQ 0xffffffffffffff74#64) R6 R6 psB psB m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW8
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1f04 rfl])
    pR6 fun hW9 => ?_
  -- adrp x11, 0x1011000
  let R7 : Bool → RegFile := fun b => (R6 b).write 11#5 0x1011000#64
  have pR7 : Pub R7 := vpub_write pR6 _ _
  refine vstepR htl 0x1f08 (.adr true (.gpr 11#5) 0x000000000000f000#64) R6 R7 psB psB m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW9
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by simp only [vst]; rfl)]; simp only [vst]
      rw [pc_add4 _ 0x1f08 rfl])
    pR7 fun hW10 => ?_
  -- sub x12, x9, #2
  have e9 : ∀ b, (R7 b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 2) := fun b => by
    repeat rw [rwn _ _ (by decide)]
    exact a9 b
  let R8 : Bool → RegFile := fun b => (R7 b).write 12#5 (tokAddr p + BitVec.ofNat 64 j)
  have pR8 : Pub R8 := vpub_write pR7 _ _
  refine vstepR htl 0x1f0c (.addSubImm .W64 .SUB (.gpr 12#5) (.gpr 9#5) 0x002#12 false) R7 R8 psB psB m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW10
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ 0x1f0c rfl, e9 b, show (0x002#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 2 by decide,
        addr_sub _ _ _ (by omega), show j + 2 - 2 = j by omega])
    pR8 fun hW11 => ?_
  -- ldr x11, [x11, #16]
  have hg := fun b => vglob_facts hH hE he hW11 b
  let R9 : Bool → RegFile := fun b => (R8 b).write 11#5 (BitVec.ofNat 64 p.slots.length)
  have pR9 : Pub R9 := vpub_write pR8 _ _
  refine vldr htl 0x1f10 .W64 .X64 11#5 (.Offset (.gpr 11#5) 0x10#64) (0x1011000#64 + 0x10#64)
    (BitVec.ofNat 64 p.slots.length) R8 psB m rfl (by decide) (by decide) rfl (by decide)
    (nlo_ok (by decide) (by decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, vst]
      rw [show ((11#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R8 b).read 11#5 = 0x1011000#64 by rw [rwn _ _ (by decide)]; exact rws _ _ _])
    (fun b => (hg b).2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hg b).1) hW11 fun hW12 => ?_
  -- stur x12, [x29, #-16]
  have e29 : ∀ b, (R9 b).read 29#5 = vq p + 0x90#64 := fun b => by
    repeat rw [rwn _ _ (by decide)]
    exact a29 b
  let m1 : Bool → Memory := fun b => (m b).writeSized .X64 (vq p + BitVec.ofNat 64 0x80) (tokAddr p + BitVec.ofNat 64 j)
  refine vstr he htl 0x1f14 .X64 (.gpr 12#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) 0x80
    (tokAddr p + BitVec.ofNat 64 j) R9 psB m rfl (by decide) (by decide) (nlo_ok (by decide) (by decide))
    (Or.inl rfl) (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, vst]
      rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [e29 b, x29_off 0x80 _ (by decide)])
    (fun b => by
      simp only [CpuState.readReg64, vst]
      rw [show ((12#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide)]; exact rws _ _ _)
    hW12 fun hW13 => ?_
  have hm1 : ∀ b c, 0x90 ≤ c → c + 8 ≤ 0xf0 →
      (m1 b).read64 (vq p + BitVec.ofNat 64 c) = (m b).read64 (vq p + BitVec.ofNat 64 c) :=
    fun b c h1 h2 => rd_w64 _ 0x80 c _ (by omega) (by omega) (by omega)
  have hs1 : ∀ b, (m1 b).read64 (p.sp + 0x70#64) = (m b).read64 (p.sp + 0x70#64) :=
    fun b => slot_w64 he _ 0x80 _ (by omega)
  -- cmp x20, x11 ; b.cs 0x1002e78
  have e20 : ∀ b, (R9 b).read 20#5 = BitVec.ofNat 64 x' := fun b => by
    repeat rw [rwn _ _ (by decide)]
    exact a20 b
  let psC : Bool → PState := fun _ => cmp64 (BitVec.ofNat 64 x') (BitVec.ofNat 64 p.slots.length)
  refine vstepR htl 0x1f18 (.addSubShift .W64 .SUBS .xzr (.gpr 20#5) (.gpr 11#5) .LSL 0) R9 R9 psB psC m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW13
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ 0x1f18 rfl, e20 b, show (R9 b).read 11#5 = BitVec.ofNat 64 p.slots.length from rws _ _ _])
    pR9 fun hW14 => ?_
  have hxm : x' < 2 ^ 64 := by rw [maxLen_eq] at hx'; omega
  have hcs : ∀ b, ConditionHolds .CS (psC b) = decide (p.slots.length ≤ x') := fun b => by
    show ConditionHolds .CS (cmp64 _ _) = _
    rw [cond_cs', ofNat_toNat_lt hxm, ofNat_toNat_lt (hg false).2.2.2.2.1]
  by_cases hns : p.slots.length ≤ x'
  · have hT : ∀ b, ConditionHolds .CS (psC b) = true := fun b => by rw [hcs b]; exact decide_eq_true hns
    exact vstepP htl 0x1f1c (.bCond .CS 0xffffffffffffff5c#64) R9 R9 psC psC m1 0x1002e78#64 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW14
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rfl)
      pR9 (F R9 psC m1 hm1 hs1)
  have hT2 : ∀ b, ConditionHolds .CS (psC b) = false := fun b => by rw [hcs b]; exact decide_eq_false hns
  refine vstepR htl 0x1f1c (.bCond .CS 0xffffffffffffff5c#64) R9 R9 psC psC m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW14
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT2 b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1f1c rfl])
    pR9 fun hW15 => ?_
  -- adrp x19, 0x1011000 ; ldr x11, [x19, #8] ; add x11, x11, x20, lsl #4 ; ldrb w11, [x11, #9]
  let R10 : Bool → RegFile := fun b => (R9 b).write 19#5 0x1011000#64
  have pR10 : Pub R10 := vpub_write pR9 _ _
  refine vstepR htl 0x1f20 (.adr true (.gpr 19#5) 0x000000000000f000#64) R9 R10 psC psC m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW15
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by simp only [vst]; rfl)]; simp only [vst]
      rw [pc_add4 _ 0x1f20 rfl])
    pR10 fun hW16 => ?_
  have hg' := fun b => vglob_facts hH hE he hW16 b
  let R11 : Bool → RegFile := fun b => (R10 b).write 11#5 p.tab
  have pR11 : Pub R11 := vpub_write pR10 _ _
  refine vldr htl 0x1f24 .W64 .X64 11#5 (.Offset (.gpr 19#5) 0x8#64) (0x1011000#64 + 8#64) p.tab R10 psC m1
    rfl (by decide) (by decide) rfl (by decide) (nlo_ok (by decide) (by decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, vst]
      rw [show ((19#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R10 b).read 19#5 = 0x1011000#64 from rws _ _ _])
    (fun b => (hg' b).2.2.2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hg' b).2.2.1) hW16
    fun hW17 => ?_
  have hxm59 : x' < 2 ^ 59 := by rw [maxLen_eq] at hx'; omega
  let R12 : Bool → RegFile := fun b => (R11 b).write 11#5 (p.tab + BitVec.ofNat 64 (16 * x'))
  have pR12 : Pub R12 := vpub_write pR11 _ _
  refine vstepR htl 0x1f28 (.addSubShift .W64 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 20#5) .LSL 4) R11 R12 psC psC m1
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW17
    (fun b => by
      rw [exec_addlsl' _ _ _ _ _ rfl rfl rfl]; simp only [vst]
      rw [pc_add4 _ 0x1f28 rfl, show (R11 b).read 11#5 = p.tab from rws _ _ _,
        show (R11 b).read 20#5 = BitVec.ofNat 64 x' by
          rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact e20 b,
        shl4 x' hxm59])
    pR12 fun hW18 => ?_
  have hv : x' < p.slots.length := by omega
  let e := entB p x'
  let R13 : Bool → RegFile := fun b => (R12 b).write 11#5 (zb8 e)
  have pR13 : Pub R13 := vpub_write pR12 _ _
  have hg'' := fun b => vglob_facts hH hE he hW18 b
  refine vldr htl 0x1f2c .W32 .B8 11#5 (.Offset (.gpr 11#5) 0x9#64)
    (p.tab + BitVec.ofNat 64 (16 * x') + 9#64) (zb8 e) R12 psC m1
    rfl (by decide) (by decide) rfl (by decide) (nlo_ok (by decide) (by decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, vst]
      rw [show ((11#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R12 b).read 11#5 = p.tab + BitVec.ofNat 64 (16 * x') from rws _ _ _])
    (fun b => ((hg'' b).2.2.2.2.2 x' hv).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show (m1 b).read8 (p.tab + BitVec.ofNat 64 (16 * x') + 9#64) = e from ((hg'' b).2.2.2.2.2 x' hv).1]
      exact zx_ldb _) hW18 fun hW19 => ?_
  -- cmp w11, #1 ; b.ne 0x1002e78
  let psD : Bool → PState := fun _ => flagsWI .SUBS (zb8 e) 0x001#12
  refine vstepR htl 0x1f30 (.addSubImm .W32 .SUBS .xzr (.gpr 11#5) 0x001#12 false) R13 R13 psC psD m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW19
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ 0x1f30 rfl, show (R13 b).read 11#5 = zb8 e from rws _ _ _])
    pR13 fun hW20 => ?_
  have hne1 : ∀ b, ConditionHolds .NE (psD b) = decide (e ≠ 1#8) := fun b => Q850.Seal.b_ne1 e
  by_cases he1 : e ≠ 1#8
  · have hT : ∀ b, ConditionHolds .NE (psD b) = true := fun b => by rw [hne1 b]; exact decide_eq_true he1
    exact vstepP htl 0x1f34 (.bCond .NE 0xffffffffffffff44#64) R13 R13 psD psD m1 0x1002e78#64 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW20
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rfl)
      pR13 (F R13 psD m1 hm1 hs1)
  have hT3 : ∀ b, ConditionHolds .NE (psD b) = false := fun b => by rw [hne1 b]; exact decide_eq_false he1
  refine vstepR htl 0x1f34 (.bCond .NE 0xffffffffffffff44#64) R13 R13 psD psD m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW20
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT3 b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1f34 rfl])
    pR13 fun hW21 => ?_
  have he1' : entB p x' = 1#8 := Classical.byContradiction he1
  have hjl' : kwLen kind < (tokStr p).length := hkp.1
  have hf : field maxLen ((tokStr p).drop (kwLen kind)) = some (x', (tokStr p).drop j) := by
    rw [field_some_loop maxLen_ge9 hjl' hkp.2 hd1 hdj, List.length_drop,
      show (tokStr p).length - ((tokStr p).length - j) = j by omega, if_pos hDl]
  have rN : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 19#5 → (R13 b).read i = (Rn b).read i :=
    fun b i h8 h11 h12 h19 => by
      rw [rwn _ _ h11, rwn _ _ h11, rwn _ _ h11, rwn _ _ h19, rwn _ _ h11, rwn _ _ h12, rwn _ _ h11,
        rwn _ _ h8, rwn _ _ h8, rwn _ _ h8, rwn _ _ h11, rwn _ _ h8]
  refine h j x' R13 psD m1 ⟨hW21, pR13, vsaved_frame hP.sv (fun b c h1 h2 => hm1 b c h1 h2),
    fun b => (hs1 b).trans (hP.slotv b), fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b i hi => ?_, hf, hjl, ⟨hv, he1'⟩, hP.kle, hP.pre⟩
  · rw [rN b 1#5 (by decide) (by decide) (by decide) (by decide)]; exact a1 b
  · rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  · rw [rN b 9#5 (by decide) (by decide) (by decide) (by decide)]; exact a9 b
  · rw [rN b 10#5 (by decide) (by decide) (by decide) (by decide)]; exact a10 b
  · rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  · rw [rN b 20#5 (by decide) (by decide) (by decide) (by decide)]; exact a20 b
  · rw [rN b 29#5 (by decide) (by decide) (by decide) (by decide)]; exact a29 b
  · obtain ⟨-, -, -, h8, -, -, h11, h12, -, h19, -⟩ := cs7 i hi
    rw [rN b i h8 h11 h12 h19]; exact acs b i hi

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF1
/-!
# q850 Task B: the slot field (`0x1002e68`-`0x1002f34`)

```
1e68 ldrb w10, [x9, #1]      1e9c add  x8, x8, x0          1eac mov  x8, #0x10000000000
1e6c sub  w9, w10, #0x3a     1ea0 mov  x11, #0x9999..      1eb0 eor  x11, x11, #0x8000000000000003
1e70 cmn  w9, #0xa           1ea4 mov  x20, xzr            1eb4 mov  w12, #10
1e74 b.hs 0x1e9c             1ea8 add  x9, x8, #3          1eb8 slot_loop
1e78 (return 0)
```
`vf1`: from `VPro` to `VS1` (or `return 0`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- **The slot field**: from `VPro` to `VS1` or `return 0`. -/
theorem vf1 {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    (he : TokEntry H E C env p s) (htl : TokLike St) {kind : Nat} {Y : Bool → State}
    (hP : VPro p s Y kind)
    (hret : ∀ W : Bool → State, VRet H E C env p s W p → TReach k St W Q)
    (h : ∀ j x R ps m, VS1 p s Y kind j x R ps m →
      TReach k St (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x1f38)) (ps b) (m b)) Q) :
    TReach k St Y Q := by
  have hkp := vpre_tok hP.kle hP.pre
  refine Q804.New.treach_congr (fun b => (vst_self (Y b) _ (hP.sp b) (hP.pc b)).symm) ?_
  let R0 : Bool → RegFile := fun b => (Y b).regs
  let ps0 : Bool → PState := fun b => (Y b).pstate
  let m : Bool → Memory := fun b => (Y b).mem
  have hW0 : WInv p s (slotS p)
      (fun b => vst p (Y b) (R0 b) (BitVec.ofNat 64 (0x1001000 + 0x1e68)) (ps0 b) (m b)) :=
    winv_congr (fun b => (vst_self (Y b) _ (hP.sp b) (hP.pc b)).symm) hP.w
  have pR0 : Pub R0 := fun j hj => wInv_low hP.w j (by omega)
  have hmem : ∀ b j, j ≤ (tokStr p).length →
      (m b).read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
      (m b).canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true := fun b j hj => tok_memW he hP.w b j hj
  have F : ∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s (slotS p) (fun b => vst p (Y b) (Rf b) 0x1002e78#64 (psf b) (m b)) →
      TReach k St (fun b => vst p (Y b) (Rf b) 0x1002e78#64 (psf b) (m b)) Q :=
    fun Rf psf hw => vec_fail hH hE he htl hw (fun _ => rfl) (fun _ => rfl)
      (vsaved_frame hP.sv (fun _ _ _ _ => rfl)) (fun b => hP.slotv b) hret
  have hk1 : kwLen kind + 1 ≤ (tokStr p).length := hkp.1
  let c1 := tb p (kwLen kind + 1)
  -- ldrb w10, [x9, #1]
  refine vldb htl 0x1e68 10#5 (.Offset (.gpr 9#5) 0x0000000000000001#64)
    (tokAddr p + BitVec.ofNat 64 (kwLen kind + 1)) c1 R0 ps0 m rfl (by decide) (by decide) rfl (by decide)
    (nlo_ok (by decide) (by decide)) hW0 pR0
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false, vst]
      show ((Y b).regs.read 9#5 + 1#64, none) = _
      rw [hP.x9 b, addr_succ])
    (fun b => (hmem b _ hk1).1) (fun b => (hmem b _ hk1).2) fun hW1 => ?_
  let R1 : Bool → RegFile := fun b => (R0 b).write 10#5 (zb8 c1)
  have pR1 : Pub R1 := vpub_write pR0 _ _
  -- sub w9, w10, #0x3a
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (subwI (zb8 c1) 0x03a#12)
  have pR2 : Pub R2 := vpub_write pR1 _ _
  refine vstepR htl 0x1e6c (.addSubImm .W32 .SUB (.gpr 9#5) (.gpr 10#5) 0x03a#12 false) R1 R2 ps0 ps0 m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW1
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ 0x1e6c rfl, show (R1 b).read 10#5 = zb8 c1 from rws _ _ _])
    pR2 fun hW2 => ?_
  -- cmn w9, #0xa
  let psA : Bool → PState := fun _ => flagsWI .ADDS (subwI (zb8 c1) 0x03a#12) 0x00a#12
  refine vstepR htl 0x1e70 (.addSubImm .W32 .ADDS .xzr (.gpr 9#5) 0x00a#12 false) R2 R2 ps0 psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW2
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ 0x1e70 rfl, show (R2 b).read 9#5 = subwI (zb8 c1) 0x03a#12 from rws _ _ _])
    pR2 fun hW3 => ?_
  -- b.hs 0x1e9c
  have hcs : ∀ b, ConditionHolds .CS (psA b) = decide (isDig c1) := fun b => b_cs c1
  by_cases hd1 : ¬ isDig c1
  · have hT : ∀ b, ConditionHolds .CS (psA b) = false := fun b => by rw [hcs b]; exact decide_eq_false hd1
    exact vstepP htl 0x1e74 (.bCond .CS 0x0000000000000028#64) R2 R2 psA psA m 0x1002e78#64 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, Bool.false_eq_true, if_false]; rfl)
      pR2 (F R2 psA)
  have hdig : isDig c1 := Classical.byContradiction hd1
  have hT : ∀ b, ConditionHolds .CS (psA b) = true := fun b => by rw [hcs b]; exact decide_eq_true hdig
  refine vstepP htl 0x1e74 (.bCond .CS 0x0000000000000028#64) R2 R2 psA psA m
    (BitVec.ofNat 64 (0x1001000 + 0x1e9c)) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
    (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rfl)
    pR2 fun hW4 => ?_
  -- add x8, x8, x0
  let R3 : Bool → RegFile := fun b => (R2 b).write 8#5 (tokAddr p + BitVec.ofNat 64 (kwLen kind))
  have pR3 : Pub R3 := vpub_write pR2 _ _
  refine vstepR htl 0x1e9c (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 0#5) .LSL 0) R2 R3 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW4
    (fun b => by
      rw [exec_addr _ _ _ _ rfl rfl rfl]; simp only [vst]; rw [pc_add4 _ 0x1e9c rfl]
      have e8 : (R2 b).read 8#5 = BitVec.ofNat 64 (kwLen kind) := by
        rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hP.x8 b
      have e0 : (R2 b).read 0#5 = tokAddr p := by
        rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hP.x0 b
      rw [e8, e0, BitVec.add_comm])
    pR3 fun hW5 => ?_
  -- mov x11, #0x9999999999999999
  let R4 : Bool → RegFile := fun b => (R3 b).write 11#5 0x9999999999999999#64
  have pR4 : Pub R4 := vpub_write pR3 _ _
  refine vstepR htl 0x1ea0 (.logicalImm .W64 .ORR (.gpr 11#5) .xzr 0x9999999999999999#64) R3 R4 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
    (fun b => by rw [exec_orrI _ _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1ea0 rfl])
    pR4 fun hW6 => ?_
  -- mov x20, xzr
  let R5 : Bool → RegFile := fun b => (R4 b).write 20#5 0#64
  have pR5 : Pub R5 := vpub_write pR4 _ _
  refine vstepR htl 0x1ea4 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr .xzr .LSL 0) R4 R5 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW6
    (fun b => by rw [exec_movxzr _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1ea4 rfl])
    pR5 fun hW7 => ?_
  -- add x9, x8, #3
  let i0 := kwLen kind + 1
  let R6 : Bool → RegFile := fun b => (R5 b).write 9#5 (tokAddr p + BitVec.ofNat 64 (i0 + 2))
  have pR6 : Pub R6 := vpub_write pR5 _ _
  refine vstepR htl 0x1ea8 (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 8#5) 0x003#12 false) R5 R6 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW7
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [vst]; rw [pc_add4 _ 0x1ea8 rfl]
      have e8 : (R5 b).read 8#5 = tokAddr p + BitVec.ofNat 64 (kwLen kind) := by
        rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
      rw [e8, show (0x003#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 3 by decide, addr_add])
    pR6 fun hW8 => ?_
  -- mov x8, #0x10000000000
  let R7 : Bool → RegFile := fun b => (R6 b).write 8#5 0x10000000000#64
  have pR7 : Pub R7 := vpub_write pR6 _ _
  refine vstepR htl 0x1eac (.moveWide .W64 .MOVZ (.gpr 8#5) 0x0100#16 32) R6 R7 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW8
    (fun b => by rw [exec_movz64 _ _ _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1eac rfl, Q850.Seal.kval])
    pR7 fun hW9 => ?_
  -- eor x11, x11, #0x8000000000000003
  let R8 : Bool → RegFile := fun b => (R7 b).write 11#5 0x199999999999999a#64
  have pR8 : Pub R8 := vpub_write pR7 _ _
  refine vstepR htl 0x1eb0 (.logicalImm .W64 .EOR (.gpr 11#5) (.gpr 11#5) 0x8000000000000003#64) R7 R8 psA psA m
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW9
    (fun b => by
      rw [exec_eorI _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ 0x1eb0 rfl, show (R7 b).read 11#5 = 0x9999999999999999#64 by
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _, Q850.Seal.mval])
    pR8 fun hW10 => ?_
  -- mov w12, #10
  let R9 : Bool → RegFile := fun b => (R8 b).write 12#5 10#64
  have pR9 : Pub R9 := vpub_write pR8 _ _
  refine vstepR htl 0x1eb4 (.moveWide .W32 .MOVZ (.gpr 12#5) 0x000a#16 0) R8 R9 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW10
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1eb4 rfl, Q850.Seal.tval])
    pR9 fun hW11 => ?_
  -- the slot's digits
  have hlt : i0 < (tokStr p).length := tb_lt_of_nz hk1 (isDig_nz hdig)
  have r9 : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 20#5 →
      (R9 b).read i = (Y b).regs.read i := fun b i h8 h9 h10 h11 h12 h20 => by
    rw [rwn _ _ h12, rwn _ _ h11, rwn _ _ h8, rwn _ _ h9, rwn _ _ h20, rwn _ _ h11, rwn _ _ h8,
      rwn _ _ h9, rwn _ _ h10]
  refine slot_loop htl m hmem (tokStr p).length i0 0 R9 psA (by omega) hdig hlt (Nat.zero_le _)
    (fun b => by
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      repeat rw [rwn _ _ (by decide)]
      exact rws _ _ _)
    (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by rw [rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => rws _ _ _) pR9 hW11 F ?_
  intro x' j hdj hij hjl hnd hx' Rn psn a20 a9 a10 afr pRn hWn
  have csY : ∀ b (i : BitVec 5), i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5 →
      (Rn b).read i = (s b).regs.read i := fun b i hi => by
    obtain ⟨h1, h2, h27, h8, h9, h10, h11, h12, h13, -, h20, -⟩ := cs7 i hi
    rw [afr b i h9 h10 h13 h20, r9 b i h8 h9 h10 h11 h12 h20]; exact hP.cs b i h1 h2 h27
  exact vf1a hH hE he htl hP Rn psn hdig (by simpa using hdj) hjl hx' a20 a9 a10
    (fun b => by
      rw [afr b 1#5 (by decide) (by decide) (by decide) (by decide),
        r9 b 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hP.x1 b)
    (fun b => by
      rw [afr b 29#5 (by decide) (by decide) (by decide) (by decide),
        r9 b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hP.x29 b)
    csY pRn hWn hret h

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF2a
/-!
# q850 Task B: two generic blocks of `do_vec`'s fields `nl`, `tl`, `mt`

`vdelim` (at `0x1002f94`, `0x1003020`, `0x10030a0`; byte register `c`):
```
o      cmp  wc, #0x3a
o+4    mov  w0, wzr
o+8    b.hi 0x1002e7c
o+12   mov  w11, #1
o+16   lsl  xc, x11, xc
o+20   tst  xc, x8               ; x8 = the delimiter mask
o+24   b.eq 0x1002e7c
```
`vdig0` (at `0x1002f4c`, `0x1002fd8`, `0x1003058`; byte register `c`, accumulator `A`):
```
o      sub  w11, wc, #0x3a
o+4    cmn  w11, #0xa
o+8    b.lo 0x1002e78
o+12   mov  x12, #0x9999999999999999
o+16   mov  xA, xzr
o+20   mov  x11, #0x10000000000
o+24   eor  x12, x12, #0x8000000000000003
o+28   mov  w13, #10
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- **The delimiter test** of a last field. -/
theorem vdelim {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (c : BitVec 5)
    (offh offe : BitVec 64) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory) (ch : BitVec 8)
    (d0 : decode (word o) = some (.addSubImm .W32 .SUBS .xzr (.gpr c) 0x03a#12 false))
    (d1 : decode (word (o + 4)) = some (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0))
    (d2 : decode (word (o + 4 + 4)) = some (.bCond .HI offh))
    (d3 : decode (word (o + 4 + 4 + 4)) = some (.moveWide .W32 .MOVZ (.gpr 11#5) 0x0001#16 0))
    (d4 : decode (word (o + 4 + 4 + 4 + 4)) = some (.dataProc2 .W64 .LSLV (.gpr c) (.gpr 11#5) (.gpr c)))
    (d5 : decode (word (o + 4 + 4 + 4 + 4 + 4)) =
      some (.logicalShift .W64 .ANDS .xzr (.gpr c) (.gpr 8#5) .LSL 0))
    (d6 : decode (word (o + 4 + 4 + 4 + 4 + 4 + 4)) = some (.bCond .EQ offe))
    (ho : o + 28 ≤ 0xe000) (h4 : o % 4 = 0)
    (n0 : NLo o) (n1 : NLo (o + 4)) (n2 : NLo (o + 4 + 4)) (n3 : NLo (o + 4 + 4 + 4))
    (n4 : NLo (o + 4 + 4 + 4 + 4)) (n5 : NLo (o + 4 + 4 + 4 + 4 + 4)) (n6 : NLo (o + 4 + 4 + 4 + 4 + 4 + 4))
    (hth : BitVec.ofNat 64 (0x1001000 + (o + 4 + 4)) + offh = 0x1002e7c#64)
    (hte : BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4)) + offe = 0x1002e7c#64)
    (hc31 : (c == 31#5) = false) (hc11 : c ≠ 11#5) (hc0 : c ≠ 0#5) (hc8 : c ≠ 8#5)
    (hcv : ∀ b, (Ra b).read c = zb8 ch) (h8v : ∀ b, (Ra b).read 8#5 = 0x0400100000000001#64)
    (hpub : Pub Ra)
    (hW : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), (∀ b, (Rf b).read 0#5 = 0#64) →
      WInv p s₀ R (fun b => vst p (U b) (Rf b) 0x1002e7c#64 (psf b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rf b) 0x1002e7c#64 (psf b) (m b)) Q)
    (hN : Dl ch → ∀ psn : Bool → PState,
      WInv p s₀ R (fun b => vst p (U b) (dlRegs (Ra b) c ch)
        (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4 + 4))) (psn b) (m b)) →
      TReach k St (fun b => vst p (U b) (dlRegs (Ra b) c ch)
        (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4 + 4))) (psn b) (m b)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  -- cmp wc, #0x3a
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 ch) 0x03a#12
  refine vstepR htl o _ Ra Ra ps psA m d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl) n0 hW
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ hc31]; simp only [vst]; rw [pc_add4 _ o rfl, hcv b])
    hpub fun hW1 => ?_
  -- mov w0, wzr
  let R1 : Bool → RegFile := fun b => (Ra b).write 0#5 0#64
  have pR1 : Pub R1 := vpub_write hpub _ _
  refine vstepR htl (o + 4) _ Ra R1 psA psA m d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) n1 hW1
    (fun b => by rw [Q796.exec_movwzr _ _ rfl]; simp only [vst]; rw [pc_add4 _ (o + 4) rfl])
    pR1 fun hW2 => ?_
  have e0 : ∀ b, (R1 b).read 0#5 = 0#64 := fun b => rws _ _ _
  -- b.hi 0x1002e7c
  have hhi : ∀ b, ConditionHolds .HI (psA b) = decide (58 < ch.toNat) := fun b => b_hi3a ch
  by_cases h58 : 58 < ch.toNat
  · have hT : ∀ b, ConditionHolds .HI (psA b) = true := fun b => by rw [hhi b]; exact decide_eq_true h58
    exact vstepP htl (o + 4 + 4) _ R1 R1 psA psA m 0x1002e7c#64 d2 (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) n2 hW2
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rw [hth])
      pR1 (hF R1 psA e0)
  have hT : ∀ b, ConditionHolds .HI (psA b) = false := fun b => by rw [hhi b]; exact decide_eq_false h58
  refine vstepR htl (o + 4 + 4) _ R1 R1 psA psA m d2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) n2 hW2
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ (o + 4 + 4) rfl])
    pR1 fun hW3 => ?_
  -- mov w11, #1
  let R2 : Bool → RegFile := fun b => (R1 b).write 11#5 1#64
  have pR2 : Pub R2 := vpub_write pR1 _ _
  refine vstepR htl (o + 4 + 4 + 4) _ R1 R2 psA psA m d3 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    n3 hW3
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [vst]; rw [pc_add4 _ (o + 4 + 4 + 4) rfl]; rfl)
    pR2 fun hW4 => ?_
  -- lsl xc, x11, xc
  let sh : BitVec 64 := shift64 1#64 .LSL (zb8 ch).toNat
  let R3 : Bool → RegFile := fun b => (R2 b).write c sh
  have pR3 : Pub R3 := vpub_write pR2 _ _
  refine vstepR htl (o + 4 + 4 + 4 + 4) _ R2 R3 psA psA m d4 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) n4 hW4
    (fun b => by
      rw [exec_lslv _ _ _ _ hc31 rfl hc31]; simp only [vst]
      rw [pc_add4 _ (o + 4 + 4 + 4 + 4) rfl, show (R2 b).read 11#5 = 1#64 from rws _ _ _,
        show (R2 b).read c = zb8 ch by rw [rwn _ _ hc11, rwn _ _ hc0]; exact hcv b])
    pR3 fun hW5 => ?_
  -- tst xc, x8
  let am : BitVec 64 := sh &&& 0x0400100000000001#64
  let psB : Bool → PState := fun _ => { n := am.msb, z := am == 0#64, c := false, v := false }
  refine vstepR htl (o + 4 + 4 + 4 + 4 + 4) _ R3 R3 psA psB m d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) n5 hW5
    (fun b => by
      rw [exec_tstr _ _ _ hc31 rfl]; simp only [vst]
      rw [pc_add4 _ (o + 4 + 4 + 4 + 4 + 4) rfl, show (R3 b).read c = sh from rws _ _ _,
        show (R3 b).read 8#5 = 0x0400100000000001#64 by
          rw [rwn _ _ (Ne.symm hc8), rwn _ _ (by decide), rwn _ _ (by decide)]; exact h8v b])
    pR3 fun hW6 => ?_
  -- b.eq 0x1002e7c
  have hz : ∀ b, ConditionHolds .EQ (psB b) = decide (¬ Dl ch) := fun b => by
    rw [cond_eq_z]; exact b_delim ch (by omega)
  by_cases hdl' : ¬ Dl ch
  · have hT : ∀ b, ConditionHolds .EQ (psB b) = true := fun b => by rw [hz b]; exact decide_eq_true hdl'
    exact vstepP htl (o + 4 + 4 + 4 + 4 + 4 + 4) _ R3 R3 psB psB m 0x1002e7c#64 d6 (by omega) (by omega)
      (by simp) rfl (fun _ _ => rfl) n6 hW6
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rw [hte])
      pR3 (hF R3 psB (fun b => by rw [rwn _ _ (Ne.symm hc0), rwn _ _ (by decide)]; exact e0 b))
  have hT2 : ∀ b, ConditionHolds .EQ (psB b) = false := fun b => by rw [hz b]; exact decide_eq_false hdl'
  exact vstepR htl (o + 4 + 4 + 4 + 4 + 4 + 4) _ R3 R3 psB psB m d6 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) n6 hW6
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT2 b, Bool.false_eq_true, if_false]
      rw [pc_add4 _ (o + 4 + 4 + 4 + 4 + 4 + 4) rfl])
    pR3 (hN (Classical.byContradiction hdl') psB)

theorem d0Regs_read (R : RegFile) (c A i : BitVec 5) (hA : i ≠ A) (h11 : i ≠ 11#5) (h12 : i ≠ 12#5)
    (h13 : i ≠ 13#5) : (d0Regs R c A).read i = R.read i := by
  unfold d0Regs; rw [rwn _ _ h13, rwn _ _ h12, rwn _ _ h11, rwn _ _ hA, rwn _ _ h12]

/-- **The first digit test and the constants** of a field's digit loop. -/
theorem vdig0 {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (c A : BitVec 5)
    (offc : BitVec 64) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory) (ch : BitVec 8)
    (d0 : decode (word o) = some (.addSubImm .W32 .SUB (.gpr 11#5) (.gpr c) 0x03a#12 false))
    (d1 : decode (word (o + 4)) = some (.addSubImm .W32 .ADDS .xzr (.gpr 11#5) 0x00a#12 false))
    (d2 : decode (word (o + 4 + 4)) = some (.bCond .CC offc))
    (d3 : decode (word (o + 4 + 4 + 4)) = some (.logicalImm .W64 .ORR (.gpr 12#5) .xzr 0x9999999999999999#64))
    (d4 : decode (word (o + 4 + 4 + 4 + 4)) = some (.logicalShift .W64 .ORR (.gpr A) .xzr .xzr .LSL 0))
    (d5 : decode (word (o + 4 + 4 + 4 + 4 + 4)) = some (.moveWide .W64 .MOVZ (.gpr 11#5) 0x0100#16 32))
    (d6 : decode (word (o + 4 + 4 + 4 + 4 + 4 + 4)) =
      some (.logicalImm .W64 .EOR (.gpr 12#5) (.gpr 12#5) 0x8000000000000003#64))
    (d7 : decode (word (o + 4 + 4 + 4 + 4 + 4 + 4 + 4)) = some (.moveWide .W32 .MOVZ (.gpr 13#5) 0x000a#16 0))
    (ho : o + 32 ≤ 0xe000) (h4 : o % 4 = 0)
    (n0 : NLo o) (n1 : NLo (o + 4)) (n2 : NLo (o + 4 + 4)) (n3 : NLo (o + 4 + 4 + 4))
    (n4 : NLo (o + 4 + 4 + 4 + 4)) (n5 : NLo (o + 4 + 4 + 4 + 4 + 4)) (n6 : NLo (o + 4 + 4 + 4 + 4 + 4 + 4))
    (n7 : NLo (o + 4 + 4 + 4 + 4 + 4 + 4 + 4))
    (htc : BitVec.ofNat 64 (0x1001000 + (o + 4 + 4)) + offc = 0x1002e78#64)
    (hc31 : (c == 31#5) = false) (hA31 : (A == 31#5) = false) (hA11 : A ≠ 11#5) (hA12 : A ≠ 12#5)
    (hcv : ∀ b, (Ra b).read c = zb8 ch) (hpub : Pub Ra)
    (hW : WInv p s₀ R (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s₀ R (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) →
      TReach k St (fun b => vst p (U b) (Rf b) 0x1002e78#64 (psf b) (m b)) Q)
    (hN : isDig ch → ∀ psn : Bool → PState,
      WInv p s₀ R (fun b => vst p (U b) (d0Regs ((Ra b).write 11#5 (subwI (zb8 ch) 0x03a#12)) c A)
        (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4))) (psn b) (m b)) →
      TReach k St (fun b => vst p (U b) (d0Regs ((Ra b).write 11#5 (subwI (zb8 ch) 0x03a#12)) c A)
        (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4))) (psn b) (m b)) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  -- sub w11, wc, #0x3a
  let R1 : Bool → RegFile := fun b => (Ra b).write 11#5 (subwI (zb8 ch) 0x03a#12)
  have pR1 : Pub R1 := vpub_write hpub _ _
  refine vstepR htl o _ Ra R1 ps ps m d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl) n0 hW
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl hc31]; simp only [vst]; rw [pc_add4 _ o rfl, hcv b])
    pR1 fun hW1 => ?_
  -- cmn w11, #0xa
  let psA : Bool → PState := fun _ => flagsWI .ADDS (subwI (zb8 ch) 0x03a#12) 0x00a#12
  refine vstepR htl (o + 4) _ R1 R1 ps psA m d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) n1 hW1
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ (o + 4) rfl, show (R1 b).read 11#5 = subwI (zb8 ch) 0x03a#12 from rws _ _ _])
    pR1 fun hW2 => ?_
  -- b.lo 0x1002e78
  have hcc : ∀ b, ConditionHolds .CC (psA b) = decide (¬ isDig ch) := fun b => Q850.Seal.b_ccA ch
  by_cases hnd : ¬ isDig ch
  · have hT : ∀ b, ConditionHolds .CC (psA b) = true := fun b => by rw [hcc b]; exact decide_eq_true hnd
    exact vstepP htl (o + 4 + 4) _ R1 R1 psA psA m 0x1002e78#64 d2 (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) n2 hW2
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rw [htc])
      pR1 (hF R1 psA)
  have hT : ∀ b, ConditionHolds .CC (psA b) = false := fun b => by rw [hcc b]; exact decide_eq_false hnd
  refine vstepR htl (o + 4 + 4) _ R1 R1 psA psA m d2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) n2 hW2
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ (o + 4 + 4) rfl])
    pR1 fun hW3 => ?_
  -- the constants
  let R2 : Bool → RegFile := fun b => (R1 b).write 12#5 0x9999999999999999#64
  have pR2 : Pub R2 := vpub_write pR1 _ _
  refine vstepR htl (o + 4 + 4 + 4) _ R1 R2 psA psA m d3 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    n3 hW3 (fun b => by rw [exec_orrI _ _ _ rfl]; simp only [vst]; rw [pc_add4 _ (o + 4 + 4 + 4) rfl])
    pR2 fun hW4 => ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write A 0#64
  have pR3 : Pub R3 := vpub_write pR2 _ _
  refine vstepR htl (o + 4 + 4 + 4 + 4) _ R2 R3 psA psA m d4 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) n4 hW4
    (fun b => by rw [exec_movxzr _ _ hA31]; simp only [vst]; rw [pc_add4 _ (o + 4 + 4 + 4 + 4) rfl])
    pR3 fun hW5 => ?_
  let R4 : Bool → RegFile := fun b => (R3 b).write 11#5 0x10000000000#64
  have pR4 : Pub R4 := vpub_write pR3 _ _
  refine vstepR htl (o + 4 + 4 + 4 + 4 + 4) _ R3 R4 psA psA m d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) n5 hW5
    (fun b => by
      rw [exec_movz64 _ _ _ _ rfl]; simp only [vst]
      rw [pc_add4 _ (o + 4 + 4 + 4 + 4 + 4) rfl, Q850.Seal.kval])
    pR4 fun hW6 => ?_
  let R5 : Bool → RegFile := fun b => (R4 b).write 12#5 0x199999999999999a#64
  have pR5 : Pub R5 := vpub_write pR4 _ _
  refine vstepR htl (o + 4 + 4 + 4 + 4 + 4 + 4) _ R4 R5 psA psA m d6 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) n6 hW6
    (fun b => by
      rw [exec_eorI _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ (o + 4 + 4 + 4 + 4 + 4 + 4) rfl, show (R4 b).read 12#5 = 0x9999999999999999#64 by
        rw [rwn _ _ (by decide), rwn _ _ (fun e => hA12 e.symm)]; exact rws _ _ _, Q850.Seal.mval])
    pR5 fun hW7 => ?_
  let R6 : Bool → RegFile := fun b => (R5 b).write 13#5 10#64
  have pR6 : Pub R6 := vpub_write pR5 _ _
  exact vstepR htl (o + 4 + 4 + 4 + 4 + 4 + 4 + 4) _ R5 R6 psA psA m d7 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) n7 hW7
    (fun b => by
      rw [exec_movz32 _ _ _ rfl]; simp only [vst]
      rw [pc_add4 _ (o + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl, Q850.Seal.tval])
    pR6 (hN (Classical.byContradiction hnd) psA)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF2
/-!
# q850 Task B: the field `nl` (`0x1002f38`-`0x1002fb4`)

```
1f38 cmp  w10, #0x3a              1f48 ldurb w10, [x9, #-1]
1f3c stp  xzr, xzr, [x29, #-32]   1f4c vdig0 (c = x10, A = x21)
1f40 stp  xzr, xzr, [x29, #-48]   1f6c nl_loop
1f44 b.ne 0x1e78                  1f94 vdelim (c = x10)
                                  1fb0 sub  x10, x9, #1
                                  1fb4 stur x10, [x29, #-16]
```
`VS2`: the pair at `0x1002fb8` (`cbz w1`) after the fields slot and `nl`. `vf2`: from `VS1`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `return 0` from `0x1002e78` / `0x1002e7c` with any memory `m'` that agrees with `m` on the
saved registers and the slot. -/
theorem vfailM {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    (he : TokEntry H E C env p s) (htl : TokLike St) {Y : Bool → State} {m : Bool → Memory}
    {R0 : Bool → RegFile} {pc0 : BitVec 64} {ps0 : Bool → PState}
    (hsv : VSaved p s (fun b => vst p (Y b) (R0 b) pc0 (ps0 b) (m b)))
    (hsl : ∀ b, (m b).read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hret : ∀ W : Bool → State, VRet H E C env p s W p → TReach k St W Q)
    (m' : Bool → Memory)
    (hm : ∀ b c, 0x90 ≤ c → c + 8 ≤ 0xf0 →
      (m' b).read64 (vq p + BitVec.ofNat 64 c) = (m b).read64 (vq p + BitVec.ofNat 64 c))
    (hs : ∀ b, (m' b).read64 (p.sp + 0x70#64) = (m b).read64 (p.sp + 0x70#64)) :
    (∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s (slotS p) (fun b => vst p (Y b) (Rf b) 0x1002e78#64 (psf b) (m' b)) →
      TReach k St (fun b => vst p (Y b) (Rf b) 0x1002e78#64 (psf b) (m' b)) Q) ∧
    (∀ (Rf : Bool → RegFile) (psf : Bool → PState), (∀ b, (Rf b).read 0#5 = 0#64) →
      WInv p s (slotS p) (fun b => vst p (Y b) (Rf b) 0x1002e7c#64 (psf b) (m' b)) →
      TReach k St (fun b => vst p (Y b) (Rf b) 0x1002e7c#64 (psf b) (m' b)) Q) :=
  ⟨fun Rf psf hw => vec_fail hH hE he htl hw (fun _ => rfl) (fun _ => rfl)
      (vsaved_frame hsv hm) (fun b => (hs b).trans (hsl b)) hret,
    fun Rf psf h0 hw => vec_fail0 hH hE he htl hw (fun _ => rfl) (fun _ => rfl)
      (vsaved_frame hsv hm) h0 (fun b => (hs b).trans (hsl b)) hret⟩

theorem cs6 (i : BitVec 5) (h : i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5) :
    i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5 := by
  rcases h with h | h | h | h | h | h <;> simp [h]

theorem cs6n (i : BitVec 5) (h : i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5) :
    i ≠ 0#5 ∧ i ≠ 9#5 ∧ i ≠ 10#5 ∧ i ≠ 11#5 ∧ i ≠ 12#5 ∧ i ≠ 13#5 ∧ i ≠ 14#5 ∧ i ≠ 21#5 ∧ i ≠ 24#5 ∨
      i = 24#5 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The field `nl`**: from `VS1` to `VS2` or `return 0`. -/
theorem vf2 {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    (he : TokEntry H E C env p s) (htl : TokLike St) {kind j x : Nat} {Y : Bool → State}
    {R : Bool → RegFile} {ps : Bool → PState} {m : Bool → Memory} (hS : VS1 p s Y kind j x R ps m)
    (hret : ∀ W : Bool → State, VRet H E C env p s W p → TReach k St W Q)
    (h : ∀ j vs R ps m, VS2 p s Y kind j vs R ps m →
      TReach k St (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x1fb8)) (ps b) (m b)) Q) :
    TReach k St (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x1f38)) (ps b) (m b)) Q := by
  let c := tb p j
  -- cmp w10, #0x3a
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 c) 0x03a#12
  refine vstepR htl 0x1f38 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x03a#12 false) R R ps psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hS.w
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1f38 rfl, hS.x10 b])
    hS.pub fun hW1 => ?_
  -- stp xzr, xzr, [x29, #-32] ; stp xzr, xzr, [x29, #-48]
  refine vstpz he htl 0x1f3c 0xffffffffffffffe0#64 0x70 R psA m rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (by decide) (fun b => by rw [hS.x29 b]; exact x29_off 0x70 _ (by decide))
    hW1 fun hW2 => ?_
  let m1 : Bool → Memory := fun b =>
    ((m b).write64 (vq p + BitVec.ofNat 64 0x70) 0#64).write64 (vq p + BitVec.ofNat 64 (0x70 + 8)) 0#64
  refine vstpz he htl (0x1f3c + 4) 0xffffffffffffffd0#64 0x60 R psA m1 rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (by decide) (fun b => by rw [hS.x29 b]; exact x29_off 0x60 _ (by decide))
    hW2 fun hW3 => ?_
  let m2 : Bool → Memory := fun b =>
    ((m1 b).write64 (vq p + BitVec.ofNat 64 0x60) 0#64).write64 (vq p + BitVec.ofNat 64 (0x60 + 8)) 0#64
  have hm2 : ∀ b c, 0x90 ≤ c → c + 8 ≤ 0xf0 →
      (m2 b).read64 (vq p + BitVec.ofNat 64 c) = (m b).read64 (vq p + BitVec.ofNat 64 c) :=
    fun b c h1 h2 => by
      show (m2 b).read64 _ = _
      simp only [m2, m1]
      rw [rd_w64 _ (0x60 + 8) c _ (by omega) (by omega) (by omega), rd_w64 _ 0x60 c _ (by omega) (by omega) (by omega),
        rd_w64 _ (0x70 + 8) c _ (by omega) (by omega) (by omega), rd_w64 _ 0x70 c _ (by omega) (by omega) (by omega)]
  have hs2 : ∀ b, (m2 b).read64 (p.sp + 0x70#64) = (m b).read64 (p.sp + 0x70#64) := fun b => by
    simp only [m2, m1]
    rw [slot_w64 he _ (0x60 + 8) _ (by omega), slot_w64 he _ 0x60 _ (by omega),
      slot_w64 he _ (0x70 + 8) _ (by omega), slot_w64 he _ 0x70 _ (by omega)]
  obtain ⟨F, F0⟩ := vfailM hH hE he htl hS.sv hS.slotv hret m2 hm2 hs2
  -- b.ne 0x1002e78
  have hne : ∀ b, ConditionHolds .NE (psA b) = decide (c ≠ 0x3a#8) := fun b => b_ne3a c
  by_cases hc' : c ≠ 0x3a#8
  · have hT : ∀ b, ConditionHolds .NE (psA b) = true := fun b => by rw [hne b]; exact decide_eq_true hc'
    exact vstepP htl (0x1f3c + 4 + 4) (.bCond .NE 0xffffffffffffff34#64) R R psA psA m2 0x1002e78#64 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rfl)
      hS.pub (F R psA)
  have hcj : tb p j = 0x3a#8 := Classical.byContradiction hc'
  have hT : ∀ b, ConditionHolds .NE (psA b) = false := fun b => by rw [hne b]; exact decide_eq_false hc'
  refine vstepR htl (0x1f3c + 4 + 4) (.bCond .NE 0xffffffffffffff34#64) R R psA psA m2 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT b, Bool.false_eq_true, if_false]
      rw [pc_add4 _ (0x1f3c + 4 + 4) rfl])
    hS.pub fun hW4 => ?_
  have hjlt : j < (tokStr p).length := tb_lt_of_nz hS.jle (by rw [hcj]; decide)
  have hj1 : j + 1 ≤ (tokStr p).length := hjlt
  have hmem : ∀ b i, i ≤ (tokStr p).length →
      (m2 b).read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
      (m2 b).canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := fun b i hi => tok_memW he hW4 b i hi
  -- ldurb w10, [x9, #-1]
  let c2 := tb p (j + 1)
  refine vldb htl (0x1f3c + 4 + 4 + 4) 10#5 (.UnscaledOffset (.gpr 9#5) 0xffffffffffffffff#64)
    (tokAddr p + BitVec.ofNat 64 (j + 1)) c2 R psA m2 rfl (by decide) (by decide) rfl (by decide)
    (nlo_ok (by decide) (by decide)) hW4 hS.pub
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false, vst]
      show ((R b).read 9#5 + 0xffffffffffffffff#64, none) = _
      rw [hS.x9 b, show j + 2 = (j + 1) + 1 by omega, Q804.New.addr_pred])
    (fun b => (hmem b _ hj1).1) (fun b => (hmem b _ hj1).2) fun hW5 => ?_
  let R1 : Bool → RegFile := fun b => (R b).write 10#5 (zb8 c2)
  have pR1 : Pub R1 := vpub_write hS.pub _ _
  refine vdig0 htl 0x1f4c 10#5 21#5 0xffffffffffffff24#64 R1 psA m2 c2 rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (by decide)
    rfl rfl (by decide) (by decide) (fun b => rws _ _ _) pR1 hW5 F ?_
  intro hd2 ps2 hW6
  let R2 : Bool → RegFile := fun b => d0Regs ((R1 b).write 11#5 (subwI (zb8 c2) 0x03a#12)) 10#5 21#5
  have pR2 : Pub R2 := fun j' hj => wInv_low hW6 j' (by omega)
  have r2 : ∀ b (i : BitVec 5), i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 21#5 →
      (R2 b).read i = (R b).read i := fun b i h10 h11 h12 h13 h21 => by
    show (d0Regs _ 10#5 21#5).read i = _
    rw [d0Regs_read _ _ _ _ h21 h11 h12 h13, rwn _ _ h11, rwn _ _ h10]
  have hlt2 : j + 1 < (tokStr p).length := tb_lt_of_nz hj1 (isDig_nz hd2)
  -- the digits of `nl`
  refine nl_loop htl m2 hmem (tokStr p).length (j + 1) 0 R2 ps2 (by omega) hd2 hlt2 (Nat.zero_le _)
    (fun b => by
      show (d0Regs _ 10#5 21#5).read 21#5 = _
      unfold d0Regs; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      rw [r2 b 9#5 (by decide) (by decide) (by decide) (by decide) (by decide), hS.x9 b])
    (fun b => by
      show (d0Regs _ 10#5 21#5).read 10#5 = _
      rw [d0Regs_read _ _ _ _ (by decide) (by decide) (by decide) (by decide), rwn _ _ (by decide)]
      exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 10#5 21#5).read 11#5 = _
      unfold d0Regs; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 10#5 21#5).read 12#5 = _
      unfold d0Regs; rw [rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 10#5 21#5).read 13#5 = _
      unfold d0Regs; exact rws _ _ _)
    pR2 hW6 F ?_
  intro nl j2 hdj2 hij2 hjl2 hnd2 hnl Rn psn a21 a9 a10 afr pRn hWn
  have rn : ∀ b (i : BitVec 5), i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 14#5 →
      i ≠ 21#5 → (Rn b).read i = (R b).read i := fun b i h9 h10 h11 h12 h13 h14 h21 => by
    rw [afr b i h9 h10 h14 h21, r2 b i h10 h11 h12 h13 h21]
  -- the delimiter after `nl`
  refine vdelim htl 0x1f94 10#5 0xfffffffffffffee0#64 0xfffffffffffffed0#64 Rn psn m2 (tb p j2)
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (by decide) (by decide) rfl (by decide) (by decide) (by decide) a10
    (fun b => by
      rw [rn b 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hS.x8 b)
    pRn hWn F0 ?_
  intro hDl ps3 hW7
  let R3 : Bool → RegFile := fun b => dlRegs (Rn b) 10#5 (tb p j2)
  have pR3 : Pub R3 := fun j' hj => wInv_low hW7 j' (by omega)
  have r3 : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 10#5 → i ≠ 11#5 → (R3 b).read i = (Rn b).read i :=
    fun b i h0 h10 h11 => by
      show (dlRegs _ 10#5 _).read i = _
      unfold dlRegs; rw [rwn _ _ h10, rwn _ _ h11, rwn _ _ h0]
  -- sub x10, x9, #1
  let R4 : Bool → RegFile := fun b => (R3 b).write 10#5 (tokAddr p + BitVec.ofNat 64 j2)
  have pR4 : Pub R4 := vpub_write pR3 _ _
  refine vstepR htl 0x1fb0 (.addSubImm .W64 .SUB (.gpr 10#5) (.gpr 9#5) 0x001#12 false) R3 R4 ps3 ps3 m2 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW7
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl]; simp only [vst]
      rw [pc_add4 _ 0x1fb0 rfl, r3 b 9#5 (by decide) (by decide) (by decide), a9 b,
        show (0x001#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 1 by decide,
        addr_sub _ _ _ (by omega), show j2 + 1 - 1 = j2 by omega])
    pR4 fun hW8 => ?_
  -- stur x10, [x29, #-16]
  have e29 : ∀ b, (R4 b).read 29#5 = vq p + 0x90#64 := fun b => by
    rw [rwn _ _ (by decide), r3 b 29#5 (by decide) (by decide) (by decide),
      rn b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hS.x29 b
  refine vstr he htl 0x1fb4 .X64 (.gpr 10#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) 0x80
    (tokAddr p + BitVec.ofNat 64 j2) R4 ps3 m2 rfl (by decide) (by decide) (nlo_ok (by decide) (by decide))
    (Or.inl rfl) (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, vst]
      rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [e29 b, x29_off 0x80 _ (by decide)])
    (fun b => by
      simp only [CpuState.readReg64, vst]
      rw [show ((10#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      exact rws _ _ _)
    hW8 fun hW9 => ?_
  -- `VS2`
  let m3 : Bool → Memory := fun b => (m2 b).writeSized .X64 (vq p + BitVec.ofNat 64 0x80) (tokAddr p + BitVec.ofNat 64 j2)
  have hf1 : fields 1 ((tokStr p).drop (kwLen kind)) = some ([x], (tokStr p).drop j) :=
    Q850.Seal.fields_snoc 0 _ [] _ x _ rfl hS.spec
  have hf2 : field maxLen ((tokStr p).drop j) = some (nl, (tokStr p).drop j2) := by
    rw [field_some_loop maxLen_ge9 hjlt hcj hd2 hdj2, List.length_drop,
      show (tokStr p).length - ((tokStr p).length - j2) = j2 by omega, if_pos hDl]
  have hf : fields 2 ((tokStr p).drop (kwLen kind)) = some ([x, nl], (tokStr p).drop j2) :=
    Q850.Seal.fields_snoc 1 _ [x] _ nl _ hf1 hf2
  have rE : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 14#5 →
      i ≠ 21#5 → (R4 b).read i = (R b).read i := fun b i h0 h9 h10 h11 h12 h13 h14 h21 => by
    rw [rwn _ _ h10, r3 b i h0 h10 h11, rn b i h9 h10 h11 h12 h13 h14 h21]
  have rd3 : ∀ b c', c' < 0x100 → c' + 8 ≤ 0x80 →
      (m3 b).read64 (vq p + BitVec.ofNat 64 c') = (m2 b).read64 (vq p + BitVec.ofNat 64 c') :=
    fun b c' h1 h2 => rd_w64 _ 0x80 c' _ (by omega) h1 (by omega)
  refine h j2 [x, nl] R4 ps3 m3 ⟨hW9, pR4,
    vsaved_frame hS.sv (fun b c' h1 h2 => (rd_w64 _ 0x80 c' _ (by omega) (by omega) (by omega)).trans
      (hm2 b c' h1 h2)),
    fun b => (slot_w64 he _ 0x80 _ (by omega)).trans ((hs2 b).trans (hS.slotv b)),
    fun b => read64_write64_same _ _ _, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => rws _ _ _, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b i hi => ?_, hf, hDl, hjl2, hS.sok, hS.kle, hS.pre⟩
  · rw [rd3 b 0x78 (by omega) (by omega)]
    simp only [m2]
    rw [rd_w64 _ (0x60 + 8) 0x78 _ (by omega) (by omega) (by omega),
      rd_w64 _ 0x60 0x78 _ (by omega) (by omega) (by omega)]
    exact read64_write64_same _ _ _
  · rw [rd3 b 0x70 (by omega) (by omega)]
    simp only [m2, m1]
    rw [rd_w64 _ (0x60 + 8) 0x70 _ (by omega) (by omega) (by omega),
      rd_w64 _ 0x60 0x70 _ (by omega) (by omega) (by omega),
      rd_w64 _ (0x70 + 8) 0x70 _ (by omega) (by omega) (by omega)]
    exact read64_write64_same _ _ _
  · rw [rd3 b 0x68 (by omega) (by omega)]
    exact read64_write64_same _ _ _
  · rw [rd3 b 0x60 (by omega) (by omega)]
    simp only [m2]
    rw [rd_w64 _ (0x60 + 8) 0x60 _ (by omega) (by omega) (by omega)]
    exact read64_write64_same _ _ _
  · rw [rE b 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hS.x1 b
  · rw [rE b 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hS.x8 b
  · rw [rwn _ _ (by decide), r3 b 9#5 (by decide) (by decide) (by decide)]; exact a9 b
  · rw [rE b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hS.x19 b
  · rw [rE b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hS.x20 b
  · rw [rwn _ _ (by decide), r3 b 21#5 (by decide) (by decide) (by decide)]; exact a21 b
  · exact e29 b
  · rcases cs6n i hi with ⟨h0, h9, h10, h11, h12, h13, h14, h21, -⟩ | rfl
    · rw [rE b i h0 h9 h10 h11 h12 h13 h14 h21]; exact hS.cs b i (cs6 i hi)
    · rw [rE b 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact hS.cs b 24#5 (by simp)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF3
/-!
# q850 Task B: the kind dispatch, `openv`'s end and `openvd`'s field `tl`

```
1fb8 cbz  w1, 0x2048          ; sealv: the field mt (VecF4)
1fbc mov  x22, xzr
1fc0 cmp  w1, #2
1fc4 b.ne 0x20cc              ; openv
1fc8 ldrb w9, [x10]           ; openvd: the field tl
1fcc cmp  w9, #0x3a
1fd0 b.ne 0x1e78
1fd4 ldrb w9, [x10, #1]!
1fd8 vdig0 (c = x9, A = x24); 1ff8 tl_loop; 2020 vdelim (c = x9)
203c str  w1, [sp, #68]
2040 stur x10, [x29, #-16]
2044 b    0x20d4
20cc str  w1, [sp, #68]       ; sealv, openv
20d0 mov  x24, xzr
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem cbz_kind (kind : Nat) (hk : kind ≤ 2) :
    (((BitVec.ofNat 64 kind).truncate 32).zeroExtend 64 == (0#64 : BitVec 64)) = decide (kind = 0) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide

theorem ne_kind (kind : Nat) (hk : kind ≤ 2) :
    ConditionHolds .NE (flagsWI .SUBS (BitVec.ofNat 64 kind) 0x002#12) = decide (kind ≠ 2) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide

theorem eq_kind (kind : Nat) (hk : kind ≤ 2) :
    ConditionHolds .EQ (flagsWI .SUBS (BitVec.ofNat 64 kind) 0x002#12) = decide (kind = 2) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide

theorem trunc_kind (kind : Nat) (hk : kind ≤ 2) :
    (BitVec.ofNat 64 kind).truncate 32 = BitVec.ofNat 32 kind := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> decide

theorem rdW32v (U : State) (R : RegFile) (pc : BitVec 64) (ps : PState) (m : Memory)
    (d : BitVec 5) (hd : (d == 31#5) = false) :
    (vst p U R pc ps m).readReg .W32 (.gpr d) = ((R.read d).truncate 32).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd, vst]

theorem fields_len : ∀ (n : Nat) (s : Bytes) (vs : List Nat) (r : Bytes),
    fields n s = some (vs, r) → vs.length = n
  | 0, s, vs, r, h => by
    simp only [fields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, s, vs, r, h => by
    rw [fields] at h
    rcases hf : field maxLen s with _ | ⟨v, r1⟩
    · simp only [hf, Option.bind_eq_bind, Option.bind_none] at h; cases h
    · simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
      rcases hk : fields n r1 with _ | ⟨vs1, r2⟩
      · simp only [hk, Option.bind_none] at h; cases h
      · simp only [hk, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [fields_len n r1 vs1 r2 hk]

theorem vsp_al (he : TokEntry H E C env p s) (U : State) (R : RegFile) (pc : BitVec 64) (ps : PState)
    (m : Memory) (off : BitVec 64) : checkAddrSPAligned (vst p U R pc ps m) (.Offset .sp off) = true := by
  obtain ⟨-, hlo, -, hal⟩ := stack_facts (tokEntry_drvMem he false)
  have hqal : (vq p).toNat % 16 = 0 := vq_al hal (by simp only [drvStackNeed] at hlo; omega)
  simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
  show (((vq p) &&& 0b1111#64) == 0#64) = true
  exact spAligned_of hqal

/-- `str w1, [sp, #68]` with `w1 = kind`. -/
theorem vstrK (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat) {kind : Nat}
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.str .W32 (.gpr 1#5) (.Offset .sp 0x0000000000000044#64)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (h1 : ∀ b, (Ra b).read 1#5 = BitVec.ofNat 64 kind)
    (hW : WInv p s (slotS p) (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (h : WInv p s (slotS p) (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        ((m b).writeSized .W32 (vq p + BitVec.ofNat 64 0x44) (BitVec.ofNat 64 kind))) →
      TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        ((m b).writeSized .W32 (vq p + BitVec.ofNat 64 0x44) (BitVec.ofNat 64 kind))) Q) :
    TReach k St (fun b => vst p (U b) (Ra b) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q :=
  vstr he htl o .W32 (.gpr 1#5) (.Offset .sp 0x0000000000000044#64) 0x44 (BitVec.ofNat 64 kind) Ra ps m hdec ho h4
    hnl (Or.inr rfl) (by decide) (fun b => vsp_al he _ _ _ _ _ _)
    (fun b => by simp [evalAddrMode, CpuState.readReg64, vst])
    (fun b => by
      simp only [CpuState.readReg64, vst]
      rw [show ((1#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      exact h1 b) hW h

/-- **`sealv`'s and `openv`'s end** (`0x10030cc`-`0x10030d0`): to `VF`. -/
theorem vtail01 (he : TokEntry H E C env p s) (htl : TokLike St) {kind j : Nat} {vs : List Nat}
    (hk2 : kind ≠ 2) {Y : Bool → State} {R : Bool → RegFile} {ps : Bool → PState} {m : Bool → Memory}
    (hW : WInv p s (slotS p) (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x20cc)) (ps b) (m b)))
    (hpub : Pub R)
    (hsv : VSaved p s (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x20cc)) (ps b) (m b)))
    (hsl : ∀ b, (m b).read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hcur : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x80) = tokAddr p + BitVec.ofNat 64 j)
    (z78 : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x78) = 0#64)
    (z70 : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x70) = 0#64)
    (z68 : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x68) = 0#64)
    (z60 : ∀ b, (m b).read64 (vq p + BitVec.ofNat 64 0x60) = 0#64)
    (x1 : ∀ b, (R b).read 1#5 = BitVec.ofNat 64 kind)
    (x19 : ∀ b, (R b).read 19#5 = 0x1011000#64)
    (x20 : ∀ b, (R b).read 20#5 = BitVec.ofNat 64 (vs.getD 0 0))
    (x21 : ∀ b, (R b).read 21#5 = BitVec.ofNat 64 (vs.getD 1 0))
    (x22 : ∀ b, (R b).read 22#5 = if kind = 0 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64)
    (x29 : ∀ b, (R b).read 29#5 = vq p + 0x90#64)
    (cs : ∀ b (i : BitVec 5), i = 23#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5 → (R b).read i = (s b).regs.read i)
    (spec : fields (nFields kind) ((tokStr p).drop (kwLen kind)) = some (vs, (tokStr p).drop j))
    (jle : j ≤ (tokStr p).length) (sok : vs.getD 0 0 < p.slots.length ∧ entB p (vs.getD 0 0) = 1#8)
    (kle : kind ≤ 2) (pre : VPre p kind)
    (h : ∀ (W : Bool → State) (vs : List Nat) (j : Nat), VF p s W kind vs j → TReach k St W Q) :
    TReach k St (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x20cc)) (ps b) (m b)) Q := by
  refine vstrK he htl 0x20cc R ps m rfl (by decide) (by decide) (nlo_ok (by decide) (by decide)) x1 hW
    fun hW1 => ?_
  let m1 : Bool → Memory := fun b => (m b).writeSized .W32 (vq p + BitVec.ofNat 64 0x44) (BitVec.ofNat 64 kind)
  have rd1 : ∀ b c, c < 0x100 → 0x48 ≤ c →
      (m1 b).read64 (vq p + BitVec.ofNat 64 c) = (m b).read64 (vq p + BitVec.ofNat 64 c) :=
    fun b c h1 h2 => rd_w32 _ 0x44 c _ (by omega) h1 (by omega)
  -- mov x24, xzr
  let R1 : Bool → RegFile := fun b => (R b).write 24#5 0#64
  have pR1 : Pub R1 := vpub_write hpub _ _
  refine vstepR htl (0x20cc + 4) (.logicalShift .W64 .ORR (.gpr 24#5) .xzr .xzr .LSL 0) R R1 ps ps m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW1
    (fun b => by rw [exec_movxzr _ _ rfl]; simp only [vst]; rw [pc_add4 _ (0x20cc + 4) rfl])
    pR1 fun hW2 => ?_
  refine h _ vs j ⟨hW2, fun b => rfl, fun b => rfl,
    vsaved_frame hsv (fun b c h1 h2 => rd1 b c (by omega) (by omega)),
    fun b => (slot_w32 he _ 0x44 _ (by omega)).trans (hsl b),
    fun b => (rd1 b 0x80 (by omega) (by omega)).trans (hcur b),
    fun b => (rd1 b 0x78 (by omega) (by omega)).trans (z78 b),
    fun b => (rd1 b 0x70 (by omega) (by omega)).trans (z70 b),
    fun b => (rd1 b 0x68 (by omega) (by omega)).trans (z68 b),
    fun b => (rd1 b 0x60 (by omega) (by omega)).trans (z60 b),
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b i hi => ?_, spec, jle, sok, kle, pre⟩
  · show ((m b).write32 _ ((BitVec.ofNat 64 kind).truncate 32)).read32 _ = _
    rw [read32_write32_same, trunc_kind kind kle]
  · show (R1 b).read _ = _; rw [rwn _ _ (by decide)]; exact x29 b
  · show (R1 b).read _ = _; rw [rwn _ _ (by decide)]; exact x20 b
  · show (R1 b).read _ = _; rw [rwn _ _ (by decide)]; exact x21 b
  · show (R1 b).read _ = _; rw [rwn _ _ (by decide)]; exact x22 b
  · show (R1 b).read _ = _; rw [if_neg hk2]; exact rws _ _ _
  · show (R1 b).read _ = _; rw [rwn _ _ (by decide)]; exact x19 b
  · have : i ≠ 24#5 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
    show (R1 b).read _ = _; rw [rwn _ _ this]; exact cs b i hi

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF3b
/-!
# q850 Task B: from `VS2` (`0x1002fb8`): the kind dispatch, `openv` (to `vtail01`) and `openvd`'s
field `tl` (`0x1002fc8`-`0x1003044`) to `VF`; `sealv` is handed to `0x1003048` (`VecF4`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem vgetD_snoc_lt {vs : List Nat} {x q : Nat} (h : q < vs.length) : (vs ++ [x]).getD q 0 = vs.getD q 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem vgetD_snoc_eq {vs : List Nat} {x : Nat} : (vs ++ [x]).getD vs.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

/-- **The kind dispatch** and the ends of `openv` and `openvd`. -/
theorem vf3 {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    (he : TokEntry H E C env p s) (htl : TokLike St) {kind j : Nat} {vs : List Nat} {Y : Bool → State}
    {R : Bool → RegFile} {ps : Bool → PState} {m : Bool → Memory} (hS : VS2 p s Y kind j vs R ps m)
    (hret : ∀ W : Bool → State, VRet H E C env p s W p → TReach k St W Q)
    (h : ∀ (W : Bool → State) (vs : List Nat) (j : Nat), VF p s W kind vs j → TReach k St W Q)
    (hK0 : kind = 0 →
      TReach k St (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x2048)) (ps b) (m b)) Q) :
    TReach k St (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x1fb8)) (ps b) (m b)) Q := by
  obtain ⟨F, F0⟩ := vfailM hH hE he htl hS.sv hS.slotv hret m (fun _ _ _ _ => rfl) (fun _ => rfl)
  have hvl : vs.length = 2 := fields_len 2 _ _ _ hS.spec
  -- cbz w1, 0x1003048
  by_cases hk0 : kind = 0
  · have hz : ∀ b, ((((R b).read 1#5).truncate 32).zeroExtend 64 == (0#64 : BitVec 64)) = true := fun b => by
      rw [hS.x1 b, cbz_kind kind hS.kle]; exact decide_eq_true hk0
    exact vstepP htl 0x1fb8 (.cbz .W32 false (.gpr 1#5) 0x0000000000000090#64) R R ps ps m
      (BitVec.ofNat 64 (0x1001000 + 0x2048)) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (nlo_ok (by decide) (by decide)) hS.w
      (fun b => by
        rw [Q786.exec_cbz32]
        simp only [rdW32v _ _ _ _ _ 1#5 rfl, hz b, if_true]; simp only [vst]; rfl)
      hS.pub (fun _ => hK0 hk0)
  have hz : ∀ b, ((((R b).read 1#5).truncate 32).zeroExtend 64 == (0#64 : BitVec 64)) = false := fun b => by
    rw [hS.x1 b, cbz_kind kind hS.kle]; exact decide_eq_false hk0
  refine vstepR htl 0x1fb8 (.cbz .W32 false (.gpr 1#5) 0x0000000000000090#64) R R ps ps m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hS.w
    (fun b => by
      rw [Q786.exec_cbz32]
      simp only [rdW32v _ _ _ _ _ 1#5 rfl, hz b, Bool.false_eq_true, if_false]; simp only [vst]
      rw [pc_add4 _ 0x1fb8 rfl])
    hS.pub fun hW1 => ?_
  -- mov x22, xzr
  let R1 : Bool → RegFile := fun b => (R b).write 22#5 0#64
  have pR1 : Pub R1 := vpub_write hS.pub _ _
  refine vstepR htl 0x1fbc (.logicalShift .W64 .ORR (.gpr 22#5) .xzr .xzr .LSL 0) R R1 ps ps m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW1
    (fun b => by rw [exec_movxzr _ _ rfl]; simp only [vst]; rw [pc_add4 _ 0x1fbc rfl])
    pR1 fun hW2 => ?_
  have r1 : ∀ b (i : BitVec 5), i ≠ 22#5 → (R1 b).read i = (R b).read i := fun b i hi => rwn _ _ hi
  -- cmp w1, #2
  let psK : Bool → PState := fun _ => flagsWI .SUBS (BitVec.ofNat 64 kind) 0x002#12
  refine vstepR htl 0x1fc0 (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0x002#12 false) R1 R1 ps psK m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW2
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ 0x1fc0 rfl, r1 b 1#5 (by decide), hS.x1 b])
    pR1 fun hW3 => ?_
  -- b.ne 0x10030cc (openv)
  by_cases hk2 : kind ≠ 2
  · have hT : ∀ b, ConditionHolds .NE (psK b) = true := fun b => by
      rw [ne_kind kind hS.kle]; exact decide_eq_true hk2
    have hk1 : kind = 1 := by have := hS.kle; omega
    exact vstepP htl 0x1fc4 (.bCond .NE 0x0000000000000108#64) R1 R1 psK psK m
      (BitVec.ofNat 64 (0x1001000 + 0x20cc)) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (nlo_ok (by decide) (by decide)) hW3
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rfl)
      pR1 fun hW4 => vtail01 he htl hk2 hW4 pR1 (vsaved_frame hS.sv fun _ _ _ _ => rfl) hS.slotv hS.cur
        hS.z78 hS.z70 hS.z68 hS.z60 (fun b => by rw [r1 b 1#5 (by decide)]; exact hS.x1 b)
        (fun b => by rw [r1 b 19#5 (by decide)]; exact hS.x19 b)
        (fun b => by rw [r1 b 20#5 (by decide)]; exact hS.x20 b)
        (fun b => by rw [r1 b 21#5 (by decide)]; exact hS.x21 b)
        (fun b => by rw [if_neg hk0]; exact rws _ _ _)
        (fun b => by rw [r1 b 29#5 (by decide)]; exact hS.x29 b)
        (fun b i hi => by
          have : i ≠ 22#5 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
          rw [r1 b i this]; exact hS.cs b i (by rcases hi with h' | h' | h' | h' <;> simp [h']))
        (by rw [show nFields kind = 2 from if_pos hk1]; exact hS.spec) hS.jle hS.sok hS.kle hS.pre h
  have hk2' : kind = 2 := Classical.byContradiction hk2
  have hT : ∀ b, ConditionHolds .NE (psK b) = false := fun b => by
    rw [ne_kind kind hS.kle]; exact decide_eq_false hk2
  refine vstepR htl 0x1fc4 (.bCond .NE 0x0000000000000108#64) R1 R1 psK psK m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW3
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1fc4 rfl])
    pR1 fun hW4 => ?_
  -- openvd: ldrb w9, [x10]
  have hmem : ∀ b i, i ≤ (tokStr p).length →
      (m b).read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
      (m b).canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := fun b i hi => tok_memW he hW4 b i hi
  let c := tb p j
  have e10 : ∀ b, (R1 b).read 10#5 = tokAddr p + BitVec.ofNat 64 j := fun b => by
    rw [r1 b 10#5 (by decide)]; exact hS.x10 b
  refine vldb htl 0x1fc8 9#5 (.Offset (.gpr 10#5) 0x0000000000000000#64) (tokAddr p + BitVec.ofNat 64 j) c
    R1 psK m rfl (by decide) (by decide) rfl (by decide) (nlo_ok (by decide) (by decide)) hW4 pR1
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((10 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false, vst]
      show ((R1 b).read 10#5 + 0#64, none) = _
      rw [e10 b, BitVec.add_zero])
    (fun b => (hmem b _ hS.jle).1) (fun b => (hmem b _ hS.jle).2) fun hW5 => ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (zb8 c)
  have pR2 : Pub R2 := vpub_write pR1 _ _
  -- cmp w9, #0x3a ; b.ne 0x1002e78
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 c) 0x03a#12
  refine vstepR htl 0x1fcc (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x03a#12 false) R2 R2 psK psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW5
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ 0x1fcc rfl, show (R2 b).read 9#5 = zb8 c from rws _ _ _])
    pR2 fun hW6 => ?_
  have hne : ∀ b, ConditionHolds .NE (psA b) = decide (c ≠ 0x3a#8) := fun b => b_ne3a c
  by_cases hc' : c ≠ 0x3a#8
  · have hT : ∀ b, ConditionHolds .NE (psA b) = true := fun b => by rw [hne b]; exact decide_eq_true hc'
    exact vstepP htl 0x1fd0 (.bCond .NE 0xfffffffffffffea8#64) R2 R2 psA psA m 0x1002e78#64 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW6
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rfl)
      pR2 (F R2 psA)
  have hcj : tb p j = 0x3a#8 := Classical.byContradiction hc'
  have hT2 : ∀ b, ConditionHolds .NE (psA b) = false := fun b => by rw [hne b]; exact decide_eq_false hc'
  refine vstepR htl 0x1fd0 (.bCond .NE 0xfffffffffffffea8#64) R2 R2 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW6
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT2 b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1fd0 rfl])
    pR2 fun hW7 => ?_
  have hjlt : j < (tokStr p).length := tb_lt_of_nz hS.jle (by rw [hcj]; decide)
  have hj1 : j + 1 ≤ (tokStr p).length := hjlt
  -- ldrb w9, [x10, #1]!
  let c2 := tb p (j + 1)
  have e10' : ∀ b, (R2 b).read 10#5 = tokAddr p + BitVec.ofNat 64 j := fun b => by
    rw [rwn _ _ (by decide)]; exact e10 b
  let R3 : Bool → RegFile := fun b => ((R2 b).write 10#5 (tokAddr p + BitVec.ofNat 64 (j + 1))).write 9#5 (zb8 c2)
  have pR3 : Pub R3 := vpub_write (R := fun b => (R2 b).write 10#5 (tokAddr p + BitVec.ofNat 64 (j + 1)))
    (vpub_write pR2 _ _) 9#5 _
  refine vldbW htl 0x1fd4 9#5 10#5 (.PreIndex (.gpr 10#5) 0x0000000000000001#64)
    (tokAddr p + BitVec.ofNat 64 (j + 1)) (tokAddr p + BitVec.ofNat 64 (j + 1)) c2 R2 psA m rfl
    (by decide) (by decide) (by decide) (by decide) (nlo_ok (by decide) (by decide)) hW7 pR2
    (fun b => by
      rw [Q796.exec_ldrbPre _ _ _ _ rfl rfl (by simp only [vst]; rw [e10' b, addr_succ]; exact (hmem b (j + 1) hj1).2)]
      simp only [vst]
      rw [e10' b, addr_succ, (hmem b (j + 1) hj1).1, pc_add4 _ 0x1fd4 rfl])
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp only [evalAddrMode, CpuState.readReg64, vst]; rw [if_neg (by decide), e10' b, addr_succ])
    (fun b => (hmem b (j + 1) hj1).2) fun hW8 => ?_
  -- the first digit and the constants
  refine vdig0 htl 0x1fd8 9#5 24#5 0xfffffffffffffe98#64 R3 psA m c2 rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (by decide)
    rfl rfl (by decide) (by decide) (fun b => rws _ _ _) pR3 hW8 F ?_
  intro hd2 ps2 hW9
  let R4 : Bool → RegFile := fun b => d0Regs ((R3 b).write 11#5 (subwI (zb8 c2) 0x03a#12)) 9#5 24#5
  have pR4 : Pub R4 := fun j' hj => wInv_low hW9 j' (by omega)
  have r4 : ∀ b (i : BitVec 5), i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 22#5 →
      i ≠ 24#5 → (R4 b).read i = (R b).read i := fun b i h9 h10 h11 h12 h13 h22 h24 => by
    show (d0Regs _ 9#5 24#5).read i = _
    rw [d0Regs_read _ _ _ _ h24 h11 h12 h13, rwn _ _ h11, rwn _ _ h9, rwn _ _ h10, rwn _ _ h9, r1 b i h22]
  have hlt2 : j + 1 < (tokStr p).length := tb_lt_of_nz hj1 (isDig_nz hd2)
  -- the digits of `tl`
  refine tl_loop htl m hmem (tokStr p).length (j + 1) 0 R4 ps2 (by omega) hd2 hlt2 (Nat.zero_le _)
    (fun b => by
      show (d0Regs _ 9#5 24#5).read 24#5 = _
      unfold d0Regs; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 9#5 24#5).read 10#5 = _
      rw [d0Regs_read _ _ _ _ (by decide) (by decide) (by decide) (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide)]
      exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 9#5 24#5).read 9#5 = _
      rw [d0Regs_read _ _ _ _ (by decide) (by decide) (by decide) (by decide), rwn _ _ (by decide)]
      exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 9#5 24#5).read 11#5 = _
      unfold d0Regs; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 9#5 24#5).read 12#5 = _
      unfold d0Regs; rw [rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 9#5 24#5).read 13#5 = _
      unfold d0Regs; exact rws _ _ _)
    pR4 hW9 F ?_
  intro tl j3 hdj3 hij3 hjl3 hnd3 htl3 Rn psn a24 a10 a9 afr pRn hWn
  have rn : ∀ b (i : BitVec 5), i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 14#5 →
      i ≠ 22#5 → i ≠ 24#5 → (Rn b).read i = (R b).read i := fun b i h9 h10 h11 h12 h13 h14 h22 h24 => by
    rw [afr b i h10 h9 h14 h24, r4 b i h9 h10 h11 h12 h13 h22 h24]
  -- the delimiter after `tl`
  refine vdelim htl 0x2020 9#5 0xfffffffffffffe54#64 0xfffffffffffffe44#64 Rn psn m (tb p j3)
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (by decide) (by decide) rfl (by decide) (by decide) (by decide) a9
    (fun b => by
      rw [rn b 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact hS.x8 b)
    pRn hWn F0 ?_
  intro hDl ps3 hW10
  let R5 : Bool → RegFile := fun b => dlRegs (Rn b) 9#5 (tb p j3)
  have pR5 : Pub R5 := fun j' hj => wInv_low hW10 j' (by omega)
  have r5 : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 9#5 → i ≠ 11#5 → (R5 b).read i = (Rn b).read i :=
    fun b i h0 h9 h11 => by
      show (dlRegs _ 9#5 _).read i = _
      unfold dlRegs; rw [rwn _ _ h9, rwn _ _ h11, rwn _ _ h0]
  -- str w1, [sp, #68]
  refine vstrK he htl 0x203c R5 ps3 m rfl (by decide) (by decide) (nlo_ok (by decide) (by decide))
    (fun b => by
      rw [r5 b 1#5 (by decide) (by decide) (by decide),
        rn b 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hS.x1 b) hW10 fun hW11 => ?_
  let m1 : Bool → Memory := fun b => (m b).writeSized .W32 (vq p + BitVec.ofNat 64 0x44) (BitVec.ofNat 64 kind)
  -- stur x10, [x29, #-16]
  have e29 : ∀ b, (R5 b).read 29#5 = vq p + 0x90#64 := fun b => by
    rw [r5 b 29#5 (by decide) (by decide) (by decide),
      rn b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hS.x29 b
  refine vstr he htl (0x203c + 4) .X64 (.gpr 10#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) 0x80
    (tokAddr p + BitVec.ofNat 64 j3) R5 ps3 m1 rfl (by decide) (by decide) (nlo_ok (by decide) (by decide))
    (Or.inl rfl) (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, vst]
      rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [e29 b, x29_off 0x80 _ (by decide)])
    (fun b => by
      simp only [CpuState.readReg64, vst]
      rw [show ((10#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [r5 b 10#5 (by decide) (by decide) (by decide)]; exact a10 b)
    hW11 fun hW12 => ?_
  let m2 : Bool → Memory := fun b => (m1 b).writeSized .X64 (vq p + BitVec.ofNat 64 0x80) (tokAddr p + BitVec.ofNat 64 j3)
  -- b 0x10030d4
  refine vstepP htl (0x203c + 4 + 4) (.b 0x0000000000000090#64) R5 R5 ps3 ps3 m2
    (BitVec.ofNat 64 (0x1001000 + 0x20d4)) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nlo_ok (by decide) (by decide)) hW12
    (fun b => by rw [Q786.exec_b]; simp only [vst]; rfl)
    pR5 fun hW13 => ?_
  -- `VF`
  have hf3 : field maxLen ((tokStr p).drop j) = some (tl, (tokStr p).drop j3) := by
    rw [field_some_loop maxLen_ge9 hjlt hcj hd2 hdj3, List.length_drop,
      show (tokStr p).length - ((tokStr p).length - j3) = j3 by omega, if_pos hDl]
  have hf : fields 3 ((tokStr p).drop (kwLen kind)) = some (vs ++ [tl], (tokStr p).drop j3) :=
    Q850.Seal.fields_snoc 2 _ vs _ tl _ hS.spec hf3
  have rd2 : ∀ b c', c' < 0x100 → 0x48 ≤ c' → c' + 8 ≤ 0x80 ∨ 0x88 ≤ c' →
      (m2 b).read64 (vq p + BitVec.ofNat 64 c') = (m b).read64 (vq p + BitVec.ofNat 64 c') :=
    fun b c' h1 h2 h3 => by
      show ((m1 b).write64 _ _).read64 _ = _
      rw [rd_w64 _ 0x80 c' _ (by omega) h1 (by omega)]
      exact rd_w32 _ 0x44 c' _ (by omega) h1 (by omega)
  have rE : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 14#5 →
      i ≠ 22#5 → i ≠ 24#5 → (R5 b).read i = (R b).read i := fun b i h0 h9 h10 h11 h12 h13 h14 h22 h24 => by
    rw [r5 b i h0 h9 h11, rn b i h9 h10 h11 h12 h13 h14 h22 h24]
  refine h _ (vs ++ [tl]) j3 ⟨hW13, fun b => rfl, fun b => rfl,
    vsaved_frame hS.sv (fun b c' h1 h2 => rd2 b c' (by omega) (by omega) (by omega)),
    fun b => (slot_w64 he _ 0x80 _ (by omega)).trans ((slot_w32 he _ 0x44 _ (by omega)).trans (hS.slotv b)),
    fun b => read64_write64_same _ _ _,
    fun b => (rd2 b 0x78 (by omega) (by omega) (by omega)).trans (hS.z78 b),
    fun b => (rd2 b 0x70 (by omega) (by omega) (by omega)).trans (hS.z70 b),
    fun b => (rd2 b 0x68 (by omega) (by omega) (by omega)).trans (hS.z68 b),
    fun b => (rd2 b 0x60 (by omega) (by omega) (by omega)).trans (hS.z60 b),
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b i hi => ?_, ?_, hjl3, ?_, hS.kle, hS.pre⟩
  · show ((m1 b).write64 _ _).read32 _ = _
    rw [read32_write64_apart _ _ _ _ (vq_apn 68 0x80 4 8 (by omega) (by omega) (by omega) (by omega) (by omega))]
    show ((m b).write32 _ ((BitVec.ofNat 64 kind).truncate 32)).read32 _ = _
    rw [read32_write32_same, trunc_kind kind hS.kle]
  · exact e29 b
  · show (R5 b).read 20#5 = _
    rw [rE b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hS.x20 b, vgetD_snoc_lt (by omega)]
  · show (R5 b).read 21#5 = _
    rw [rE b 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hS.x21 b, vgetD_snoc_lt (by omega)]
  · show (R5 b).read 22#5 = _
    rw [if_neg hk0, r5 b 22#5 (by decide) (by decide) (by decide), afr b 22#5 (by decide) (by decide)
      (by decide) (by decide)]
    show (d0Regs _ 9#5 24#5).read 22#5 = _
    rw [d0Regs_read _ _ _ _ (by decide) (by decide) (by decide) (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact rws _ _ _
  · show (R5 b).read 24#5 = _
    rw [if_pos hk2', r5 b 24#5 (by decide) (by decide) (by decide), a24 b, ← hvl, vgetD_snoc_eq]
  · show (R5 b).read 19#5 = _
    rw [rE b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hS.x19 b
  · show (R5 b).read i = _
    have hn : i ≠ 0#5 ∧ i ≠ 9#5 ∧ i ≠ 10#5 ∧ i ≠ 11#5 ∧ i ≠ 12#5 ∧ i ≠ 13#5 ∧ i ≠ 14#5 ∧ i ≠ 22#5 ∧
        i ≠ 24#5 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨h0, h9, h10, h11, h12, h13, h14, h22, h24⟩ := hn
    rw [rE b i h0 h9 h10 h11 h12 h13 h14 h22 h24]
    exact hS.cs b i (by rcases hi with h' | h' | h' | h' <;> simp [h'])
  · rw [show nFields kind = 3 from if_neg (by omega)]; exact hf
  · rw [vgetD_snoc_lt (by omega)]; exact hS.sok

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF4
/-!
# q850 Task B: `sealv`'s field `mt` (`0x1003048`-`0x10030c8`) to `vtail01`

```
2048 ldrb w10, [x10]          2078 mt_loop
204c cmp  w10, #0x3a          20a0 vdelim (c = x10)
2050 b.ne 0x1e78              20bc mov  x10, x9
2054 ldrb w10, [x9]           20c0 stur x9, [x29, #-16]
2058 vdig0 (c = x10, A = x22) 20c4 cmp  w1, #2
                              20c8 b.eq 0x1fc8        ; not taken (kind 0)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- **`sealv`'s field `mt`**: from `0x1003048` (the registers and memory of `VS2`) to `VF`. -/
theorem vf4 {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    (he : TokEntry H E C env p s) (htl : TokLike St) {kind j : Nat} {vs : List Nat} {Y : Bool → State}
    {R : Bool → RegFile} {ps : Bool → PState} {m : Bool → Memory} (hS : VS2 p s Y kind j vs R ps m)
    (hk0 : kind = 0)
    (hret : ∀ W : Bool → State, VRet H E C env p s W p → TReach k St W Q)
    (h : ∀ (W : Bool → State) (vs : List Nat) (j : Nat), VF p s W kind vs j → TReach k St W Q)
    (hW0 : WInv p s (slotS p)
      (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x2048)) (ps b) (m b))) :
    TReach k St (fun b => vst p (Y b) (R b) (BitVec.ofNat 64 (0x1001000 + 0x2048)) (ps b) (m b)) Q := by
  obtain ⟨F, F0⟩ := vfailM hH hE he htl hS.sv hS.slotv hret m (fun _ _ _ _ => rfl) (fun _ => rfl)
  have hvl : vs.length = 2 := fields_len 2 _ _ _ hS.spec
  have hmem : ∀ b i, i ≤ (tokStr p).length →
      (m b).read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
      (m b).canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := fun b i hi => tok_memW he hW0 b i hi
  -- ldrb w10, [x10]
  let c := tb p j
  refine vldb htl 0x2048 10#5 (.Offset (.gpr 10#5) 0x0000000000000000#64) (tokAddr p + BitVec.ofNat 64 j) c
    R ps m rfl (by decide) (by decide) rfl (by decide) (nlo_ok (by decide) (by decide)) hW0 hS.pub
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((10 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false, vst]
      show ((R b).read 10#5 + 0#64, none) = _
      rw [hS.x10 b, BitVec.add_zero])
    (fun b => (hmem b _ hS.jle).1) (fun b => (hmem b _ hS.jle).2) fun hW1 => ?_
  let R1 : Bool → RegFile := fun b => (R b).write 10#5 (zb8 c)
  have pR1 : Pub R1 := vpub_write hS.pub _ _
  -- cmp w10, #0x3a ; b.ne 0x1002e78
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 c) 0x03a#12
  refine vstepR htl 0x204c (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x03a#12 false) R1 R1 ps psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW1
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ 0x204c rfl, show (R1 b).read 10#5 = zb8 c from rws _ _ _])
    pR1 fun hW2 => ?_
  have hne : ∀ b, ConditionHolds .NE (psA b) = decide (c ≠ 0x3a#8) := fun b => b_ne3a c
  by_cases hc' : c ≠ 0x3a#8
  · have hT : ∀ b, ConditionHolds .NE (psA b) = true := fun b => by rw [hne b]; exact decide_eq_true hc'
    exact vstepP htl 0x2050 (.bCond .NE 0xfffffffffffffe28#64) R1 R1 psA psA m 0x1002e78#64 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW2
      (fun b => by rw [exec_bcond]; simp only [vst, hT b, if_true]; rfl)
      pR1 (F R1 psA)
  have hcj : tb p j = 0x3a#8 := Classical.byContradiction hc'
  have hT2 : ∀ b, ConditionHolds .NE (psA b) = false := fun b => by rw [hne b]; exact decide_eq_false hc'
  refine vstepR htl 0x2050 (.bCond .NE 0xfffffffffffffe28#64) R1 R1 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW2
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT2 b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x2050 rfl])
    pR1 fun hW3 => ?_
  have hjlt : j < (tokStr p).length := tb_lt_of_nz hS.jle (by rw [hcj]; decide)
  have hj1 : j + 1 ≤ (tokStr p).length := hjlt
  -- ldrb w10, [x9]
  let c2 := tb p (j + 1)
  have e9 : ∀ b, (R1 b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 1) := fun b => by
    rw [rwn _ _ (by decide)]; exact hS.x9 b
  refine vldb htl 0x2054 10#5 (.Offset (.gpr 9#5) 0x0000000000000000#64) (tokAddr p + BitVec.ofNat 64 (j + 1))
    c2 R1 psA m rfl (by decide) (by decide) rfl (by decide) (nlo_ok (by decide) (by decide)) hW3 pR1
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false, vst]
      show ((R1 b).read 9#5 + 0#64, none) = _
      rw [e9 b, BitVec.add_zero])
    (fun b => (hmem b _ hj1).1) (fun b => (hmem b _ hj1).2) fun hW4 => ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 10#5 (zb8 c2)
  have pR2 : Pub R2 := vpub_write pR1 _ _
  -- the first digit and the constants
  refine vdig0 htl 0x2058 10#5 22#5 0xfffffffffffffe18#64 R2 psA m c2 rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (by decide)
    rfl rfl (by decide) (by decide) (fun b => rws _ _ _) pR2 hW4 F ?_
  intro hd2 ps2 hW5
  let R3 : Bool → RegFile := fun b => d0Regs ((R2 b).write 11#5 (subwI (zb8 c2) 0x03a#12)) 10#5 22#5
  have pR3 : Pub R3 := fun j' hj => wInv_low hW5 j' (by omega)
  have r3 : ∀ b (i : BitVec 5), i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 22#5 →
      (R3 b).read i = (R b).read i := fun b i h10 h11 h12 h13 h22 => by
    show (d0Regs _ 10#5 22#5).read i = _
    rw [d0Regs_read _ _ _ _ h22 h11 h12 h13, rwn _ _ h11, rwn _ _ h10, rwn _ _ h10]
  have hlt2 : j + 1 < (tokStr p).length := tb_lt_of_nz hj1 (isDig_nz hd2)
  -- the digits of `mt`
  refine mt_loop htl m hmem (tokStr p).length (j + 1) 0 R3 ps2 (by omega) hd2 hlt2 (Nat.zero_le _)
    (fun b => by
      show (d0Regs _ 10#5 22#5).read 22#5 = _
      unfold d0Regs; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      rw [r3 b 9#5 (by decide) (by decide) (by decide) (by decide) (by decide), hS.x9 b])
    (fun b => by
      show (d0Regs _ 10#5 22#5).read 10#5 = _
      rw [d0Regs_read _ _ _ _ (by decide) (by decide) (by decide) (by decide), rwn _ _ (by decide)]
      exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 10#5 22#5).read 11#5 = _
      unfold d0Regs; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 10#5 22#5).read 12#5 = _
      unfold d0Regs; rw [rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      show (d0Regs _ 10#5 22#5).read 13#5 = _
      unfold d0Regs; exact rws _ _ _)
    pR3 hW5 F ?_
  intro mt j3 hdj3 hij3 hjl3 hnd3 hmt Rn psn a22 a9 a10 afr pRn hWn
  have rn : ∀ b (i : BitVec 5), i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 14#5 →
      i ≠ 22#5 → (Rn b).read i = (R b).read i := fun b i h9 h10 h11 h12 h13 h14 h22 => by
    rw [afr b i h9 h10 h14 h22, r3 b i h10 h11 h12 h13 h22]
  -- the delimiter after `mt`
  refine vdelim htl 0x20a0 10#5 0xfffffffffffffdd4#64 0xfffffffffffffdc4#64 Rn psn m (tb p j3)
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (by decide) (by decide) rfl (by decide) (by decide) (by decide) a10
    (fun b => by
      rw [rn b 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hS.x8 b)
    pRn hWn F0 ?_
  intro hDl ps3 hW6
  let R4 : Bool → RegFile := fun b => dlRegs (Rn b) 10#5 (tb p j3)
  have pR4 : Pub R4 := fun j' hj => wInv_low hW6 j' (by omega)
  have r4 : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 10#5 → i ≠ 11#5 → (R4 b).read i = (Rn b).read i :=
    fun b i h0 h10 h11 => by
      show (dlRegs _ 10#5 _).read i = _
      unfold dlRegs; rw [rwn _ _ h10, rwn _ _ h11, rwn _ _ h0]
  -- mov x10, x9
  have e9' : ∀ b, (R4 b).read 9#5 = tokAddr p + BitVec.ofNat 64 j3 := fun b => by
    rw [r4 b 9#5 (by decide) (by decide) (by decide)]; exact a9 b
  let R5 : Bool → RegFile := fun b => (R4 b).write 10#5 (tokAddr p + BitVec.ofNat 64 j3)
  have pR5 : Pub R5 := vpub_write pR4 _ _
  refine vstepR htl 0x20bc (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 9#5) .LSL 0) R4 R5 ps3 ps3 m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW6
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; simp only [vst]; rw [pc_add4 _ 0x20bc rfl, e9' b])
    pR5 fun hW7 => ?_
  -- stur x9, [x29, #-16]
  have rE : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 14#5 →
      i ≠ 22#5 → (R5 b).read i = (R b).read i := fun b i h0 h9 h10 h11 h12 h13 h14 h22 => by
    rw [rwn _ _ h10, r4 b i h0 h10 h11, rn b i h9 h10 h11 h12 h13 h14 h22]
  have e29 : ∀ b, (R5 b).read 29#5 = vq p + 0x90#64 := fun b => by
    rw [rE b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact hS.x29 b
  refine vstr he htl (0x20bc + 4) .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) 0x80
    (tokAddr p + BitVec.ofNat 64 j3) R5 ps3 m rfl (by decide) (by decide) (nlo_ok (by decide) (by decide))
    (Or.inl rfl) (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, vst]
      rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [e29 b, x29_off 0x80 _ (by decide)])
    (fun b => by
      simp only [CpuState.readReg64, vst]
      rw [show ((9#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide)]; exact e9' b)
    hW7 fun hW8 => ?_
  let m1 : Bool → Memory := fun b => (m b).writeSized .X64 (vq p + BitVec.ofNat 64 0x80) (tokAddr p + BitVec.ofNat 64 j3)
  -- cmp w1, #2 ; b.eq 0x1002fc8 (not taken)
  have e1 : ∀ b, (R5 b).read 1#5 = BitVec.ofNat 64 kind := fun b => by
    rw [rE b 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact hS.x1 b
  let psK : Bool → PState := fun _ => flagsWI .SUBS (BitVec.ofNat 64 kind) 0x002#12
  refine vstepR htl (0x20bc + 4 + 4) (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0x002#12 false) R5 R5 ps3 psK m1
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW8
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [vst]
      rw [pc_add4 _ (0x20bc + 4 + 4) rfl, e1 b])
    pR5 fun hW9 => ?_
  have hT : ∀ b, ConditionHolds .EQ (psK b) = false := fun b => by
    rw [eq_kind kind hS.kle]; exact decide_eq_false (by omega)
  refine vstepR htl (0x20bc + 4 + 4 + 4) (.bCond .EQ 0xffffffffffffff00#64) R5 R5 psK psK m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hW9
    (fun b => by
      rw [exec_bcond]; simp only [vst, hT b, Bool.false_eq_true, if_false]
      rw [pc_add4 _ (0x20bc + 4 + 4 + 4) rfl])
    pR5 fun hW10 => ?_
  -- `vtail01`
  have hf3 : field maxLen ((tokStr p).drop j) = some (mt, (tokStr p).drop j3) := by
    rw [field_some_loop maxLen_ge9 hjlt hcj hd2 hdj3, List.length_drop,
      show (tokStr p).length - ((tokStr p).length - j3) = j3 by omega, if_pos hDl]
  have hf : fields 3 ((tokStr p).drop (kwLen kind)) = some (vs ++ [mt], (tokStr p).drop j3) :=
    Q850.Seal.fields_snoc 2 _ vs _ mt _ hS.spec hf3
  have rd1 : ∀ b c', c' < 0x100 → c' + 8 ≤ 0x80 ∨ 0x88 ≤ c' →
      (m1 b).read64 (vq p + BitVec.ofNat 64 c') = (m b).read64 (vq p + BitVec.ofNat 64 c') :=
    fun b c' h1 h2 => rd_w64 _ 0x80 c' _ (by omega) h1 (by omega)
  have hcs : ∀ (i : BitVec 5), i = 23#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 28#5 →
      i ≠ 0#5 ∧ i ≠ 9#5 ∧ i ≠ 10#5 ∧ i ≠ 11#5 ∧ i ≠ 12#5 ∧ i ≠ 13#5 ∧ i ≠ 14#5 ∧ i ≠ 22#5 := by
    intro i hi; rcases hi with rfl | rfl | rfl | rfl <;> decide
  refine vtail01 he htl (by omega) (vs := vs ++ [mt]) (j := j3) hW10 pR5
    (vsaved_frame hS.sv fun b c' h1 h2 => rd1 b c' (by omega) (by omega))
    (fun b => (slot_w64 he _ 0x80 _ (by omega)).trans (hS.slotv b))
    (fun b => read64_write64_same _ _ _)
    (fun b => (rd1 b 0x78 (by omega) (by omega)).trans (hS.z78 b))
    (fun b => (rd1 b 0x70 (by omega) (by omega)).trans (hS.z70 b))
    (fun b => (rd1 b 0x68 (by omega) (by omega)).trans (hS.z68 b))
    (fun b => (rd1 b 0x60 (by omega) (by omega)).trans (hS.z60 b))
    e1
    (fun b => by
      rw [rE b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact hS.x19 b)
    (fun b => by
      rw [rE b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hS.x20 b, vgetD_snoc_lt (by omega)])
    (fun b => by
      rw [rE b 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hS.x21 b, vgetD_snoc_lt (by omega)])
    (fun b => by
      rw [if_pos hk0, rwn _ _ (by decide), r4 b 22#5 (by decide) (by decide) (by decide), a22 b, ← hvl,
        vgetD_snoc_eq])
    e29
    (fun b i hi => by
      obtain ⟨h0, h9, h10, h11, h12, h13, h14, h22⟩ := hcs i hi
      rw [rE b i h0 h9 h10 h11 h12 h13 h14 h22]
      exact hS.cs b i (by rcases hi with h' | h' | h' | h' <;> simp [h']))
    (by rw [show nFields kind = 3 from if_neg (by omega)]; exact hf) hjl3
    (by rw [vgetD_snoc_lt (by omega)]; exact hS.sok) hS.kle hS.pre h

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecFields
/-!
# q850 Task B: `do_vec`'s fields (`0x1002e68`-`0x10030d4`)

From `VPro` (the keyword's `:` checked) through the inlined `slot_field` (digit loop at
`0x1002eb8`, delimiter mask, `slot < nslots`, state byte `= 1`, `:` after it), `field nl` (loop at
`0x1002f6c`), and `field mt` (kind 0, loop at `0x1003078`) or `field tl` (kind 2, loop at
`0x1002ff8`), the four list locals zeroed (`stp xzr, xzr` at `x29-32`, `x29-48`), `[sp+68] = kind`,
to the first `bl list` setup at `0x10030d4` (`VF`); every failure goes to `0x1002e78`/`0x1002e7c`
with `w0 = 0` (`vec_fail`, `vec_fail0`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- **The fields**: from `VPro` either `return 0` (to `VRet` with `p' = p`) or `VF`. -/
theorem vec_fields {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St) {kind : Nat}
    {Y : Bool → State} (hP : VPro p s Y kind)
    (hret : ∀ W : Bool → State, VRet H E C env p s W p → TReach k St W Q)
    (h : ∀ (W : Bool → State) (vs : List Nat) (j : Nat), VF p s W kind vs j → TReach k St W Q) :
    TReach k St Y Q :=
  vf1 hH hE he htl hP hret fun _ _ _ _ _ hS1 =>
    vf2 hH hE he htl hS1 hret fun _ _ _ _ _ hS2 =>
      vf3 hH hE he htl hS2 hret h fun hk0 => vf4 hH hE he htl hS2 hk0 hret h hS2.w

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecBody
/-!
# q850 Task B: `do_vec` (`0x1002e2c`-`0x10035e4`), from its entry to its return

Blueprint (C source `driver/script.c` `do_vec`, disassembly `checks/retsites/script-full.dis`):
the prologue and `slot_field` (inlined), `field nl`, `field mt` (kind 0) / `field tl` (kind 2), two
`bl list` (`0x10038d0`, a separate function calling `realloc`/`free`), `inplace_tail`, the
`secret`s (inlined: `OPENSSL_malloc` and a `read` loop; short read `exit(2)`), the `xalloc`s
(`exit(3)` on NULL, excluded by the credits), the AEAD call (`EVP_AEAD_CTX_sealv` / `_openv` /
`_openv_detached` through `CtxOk`), `status`, the writes, the frees, the epilogue.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

/-- **`do_vec`**: from its entry, every pair runs in lockstep either to the token's goal (the
process exits inside: short standard input, a failed write) or back to `main` (`VRet`). -/
theorem do_vec_body {k : State → State} (hk : KernelOk k)
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry H E C env p s)
    (hsp : ∀ b, StdinPos p (s b)) {kind : Nat} {U : Bool → State} (hU : VEntry p s U kind)
    (hret : ∀ (W : Bool → State) (p' : DrvArgs), VRet H E C env p s W p' →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) :=
  vec_pro he (tokLike_tokStop s) hU fun _ hP =>
    vec_fields hH hE he (tokLike_tokStop s) hP (fun W hW => hret W p hW) fun _ _ _ hF =>
      vec_rest_q850v hk hH hE hO hC he hsp hF hret

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecCall
/-!
# q850 Task B: from the command's first instruction in `main` to `do_vec`'s entry

```
sealv:  1002130 stur x24, [x29, #-0x30]; mov x0, x27; mov w1, wzr; b 0x1002260
openv:  1002140 stur x24, [x29, #-0x30]; mov x0, x27; mov w1, #1;  b 0x1002260
openvd: 1002254 mov x0, x27; mov w1, #2; stur x24, [x29, #-0x30]
        1002260 bl do_vec (0x1002e2c)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `stur x24, [x29, #-0x30]` under the dispatch's invariant: the loop index in its slot, the
registers unchanged. -/
theorem stur_slot {prog : Program} (hH : HeapOk_v2 prog H) {s : Bool → State}
    (he : TokEntry H E C env p s) (htl : TokLike St) (o : Nat)
    (hdec : decode (word o) = some (.str .X64 (.gpr 24#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    {U : Bool → State} (hU : DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + o)) U)
    (h : ∀ V : Bool → State, DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + (o + 4))) V →
      (∀ b, (V b).regs = (U b).regs) → (∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i) →
      TReach k St V Q) :
    TReach k St U Q := by
  have hR := rOk_slot (tokEntry_drvMem he false)
  let ea := p.sp + 0x70#64
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have hean : ea.toNat = p.sp.toNat + 0x70 := by
    simp only [ea, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [mainFrameSize] at h48
    omega
  have hea : ∀ i, i < 8 → slot p (ea + BitVec.ofNat 64 i) := fun i hi => by
    have e1 : (ea + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x70 + i := by
      rw [toNat_add_ofNat ea i (by rw [hean]; simp only [mainFrameSize] at h48; omega), hean]
    have hb : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := hean
    unfold slot InRange
    rw [e1, hb]
    omega
  have hw : ∀ b, RwN (U b).mem ea 8 := fun b i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he b
    have := (hreg _ (Or.inl (slot_mainFrame h48 (hea i hi)))).2
    exact isRw_of_pv (hU.inv.pv b _).1 (hU.inv.pv b _).2 this
  have hW := callInv_store hU.inv ea (BitVec.ofNat 64 p.i)
    (BitVec.ofNat 64 (0x1001000 + o) + 4#64) hw hea (fun i hi => (hR _ (hea i hi)).2)
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + o)) o .X64 (.gpr 24#5)
    (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64) ea (fun _ => BitVec.ofNat 64 p.i)
    hdec rfl ho h4 hU.inv.good hU.pc
    (fun b => not_stop htl (hU.inv.good b).2.1 (by rw [hU.pc b]; exact hnl.1) (by rw [hU.pc b]; exact hnl.2))
    (fun _ => rfl) (fun b => ?_) hw (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64,
      show ((29#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    rw [dAt_x29 he hU b, BitVec.add_assoc]; rfl
  · simp only [CpuState.readReg64, show ((24#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    exact dAt_x24 he hU b
  have epc : BitVec.ofNat 64 (0x1001000 + o) + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]
  have hdW : DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + (o + 4)))
      (fun b => stS ea (BitVec.ofNat 64 p.i) (BitVec.ofNat 64 (0x1001000 + o) + 4#64) (U b)) :=
    ⟨hW, fun b => epc, fun b i h1 h2 h27 => hU.cs b i h1 h2 h27, fun b => hU.x27 b⟩
  exact h _ hdW (fun b => rfl) (fun b => read64_write64_same _ _ _)

/-- An unconditional branch under the dispatch's invariant. -/
theorem dbr {s : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (off tgt : BitVec 64)
    (hdec : decode (word o) = some (.b off)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    {U : Bool → State} (hU : DAt p s R (BitVec.ofNat 64 (0x1001000 + o)) U)
    (htgt : BitVec.ofNat 64 (0x1001000 + o) + off = tgt)
    (h : DAt p s R tgt (fun b => pcS tgt (U b)) → TReach k St (fun b => pcS tgt (U b)) Q) :
    TReach k St U Q :=
  cstep htl o (.b off) (fun b => (U b).regs) tgt (fun b => (U b).pstate) hdec ho h4 (by simp) rfl
    (fun _ _ => rfl) hnl hU.inv hU.pc (fun b => by rw [Q788.exec_b, hU.pc b, htgt])
    (fun i hi => hU.inv.low.1 i (by simpa [drvSec] using hi))
    (fun hC => h (dAt_of hU hC (fun _ => rfl) (fun _ _ _ _ => rfl)))

/-- `bl do_vec` at `0x1002260`. -/
theorem bl_vec {s : Bool → State} (htl : TokLike St) {kind : Nat} (hk : kind ≤ 2) (hpre : VPre p kind)
    {U : Bool → State} (hU : DAt p s (slot p) 0x1002260#64 U)
    (h0 : ∀ b, (U b).regs.read 0#5 = tokAddr p) (h1 : ∀ b, (U b).regs.read 1#5 = BitVec.ofNat 64 kind)
    (hsl : ∀ b, (U b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (h : ∀ W : Bool → State, VEntry p s W kind → TReach k St W Q) :
    TReach k St U Q := by
  refine bl_step htl 0x1260 0xbcc#64 0x1002e2c#64 rfl (by decide) (by decide) (by decide) (by decide)
    hU.inv.good (fun b => hU.pc b) ?_
  have hinv := callInv_regs hU.inv (fun b => (U b).regs.write 30#5 (BitVec.ofNat 64 (0x1001000 + 0x1260 + 4)))
    0x1002e2c#64 (fun i hi => by
      rw [rd_write, rd_write]; split
      · rfl
      · exact hU.inv.low.1 i (by simpa [drvSec] using hi))
  refine h _ ⟨⟨hinv, fun _ => rfl, fun b i a1 a2 a27 => ?_, fun b => ?_⟩, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => hsl b, hk, hpre⟩
  · have n30 : i ≠ 30#5 := fun e => by rw [e] at a2; simp at a2
    show ((U b).regs.write 30#5 _).read i = _
    rw [rwn _ _ n30]; exact hU.cs b i a1 a2 a27
  · show ((U b).regs.write 30#5 _).read 27#5 = _
    rw [rwn _ _ (by decide)]; exact hU.x27 b
  · show ((U b).regs.write 30#5 _).read 0#5 = _
    rw [rwn _ _ (by decide)]; exact h0 b
  · show ((U b).regs.write 30#5 _).read 1#5 = _
    rw [rwn _ _ (by decide)]; exact h1 b
  · show ((U b).regs.write 30#5 _).read 30#5 = _
    rw [rws]; rfl

/-- From the command's first instruction to `do_vec`'s entry. -/
theorem vec_call {prog : Program} (hH : HeapOk_v2 prog H) {s : Bool → State}
    (he : TokEntry H E C env p s) (htl : TokLike St) (kind : Nat) (hk : kind ≤ 2)
    {V : Bool → State} (hV : DAt p s (slot p) (vEntryPc kind) V) (hpre : VPre p kind)
    (h : ∀ W : Bool → State, VEntry p s W kind → TReach k St W Q) :
    TReach k St V Q := by
  -- `mov x0, x27`
  have movx0 : ∀ (o : Nat) (hdec : decode (word o) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0))
      (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
      (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
      {U : Bool → State} (hU : DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + o)) U)
      (h' : DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + (o + 4)))
          (fun b => wrS 0#5 (tokAddr p) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) →
        TReach k St (fun b => wrS 0#5 (tokAddr p) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) Q),
      TReach k St U Q :=
    fun o hdec ho h4 hnl U hU h' =>
      dstep htl o _ 0#5 (by decide) (fun _ => tokAddr p) hdec ho h4 (by simp) rfl (fun _ _ => rfl) hnl hU
        (fun b => by rw [exec_movx _ _ _ rfl rfl, hU.x27 b]; rfl) h'
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · -- sealv
    refine stur_slot hH he htl 0x1130 rfl (by decide) (by decide) (by decide) (dAt_pc hV (by decide)) ?_
    intro V1 hV1 hr1 hs1
    refine movx0 0x1134 rfl (by decide) (by decide) (by decide) hV1 ?_
    intro hV2
    refine dstep htl 0x1138 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0) 1#5 (by decide)
      (fun _ => 0#64) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hV2
      (fun b => by rw [Q796.exec_movwzr _ _ rfl]; rfl) ?_
    intro hV3
    refine dbr htl 0x113c 0x124#64 0x1002260#64 rfl (by decide) (by decide) (by decide) hV3 (by decide) ?_
    intro hV4
    refine bl_vec htl (by decide) hpre (dAt_pc hV4 (by decide)) (fun b => ?_) (fun b => ?_) (fun b => ?_) h
    · simp [pcS, wrS, rd_write]
    · simp [pcS, wrS, rd_write]
    · exact hs1 b
  · -- openv
    refine stur_slot hH he htl 0x1140 rfl (by decide) (by decide) (by decide) (dAt_pc hV (by decide)) ?_
    intro V1 hV1 hr1 hs1
    refine movx0 0x1144 rfl (by decide) (by decide) (by decide) hV1 ?_
    intro hV2
    refine dstep htl 0x1148 (.moveWide .W32 .MOVZ (.gpr 1#5) 1#16 0) 1#5 (by decide)
      (fun _ => 1#64) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hV2
      (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
    intro hV3
    refine dbr htl 0x114c 0x114#64 0x1002260#64 rfl (by decide) (by decide) (by decide) hV3 (by decide) ?_
    intro hV4
    refine bl_vec htl (by decide) hpre (dAt_pc hV4 (by decide)) (fun b => ?_) (fun b => ?_) (fun b => ?_) h
    · simp [pcS, wrS, rd_write]
    · simp [pcS, wrS, rd_write]
    · exact hs1 b
  · -- openvd
    refine movx0 0x1254 rfl (by decide) (by decide) (by decide) (dAt_pc hV (by decide)) ?_
    intro hV2
    refine dstep htl 0x1258 (.moveWide .W32 .MOVZ (.gpr 1#5) 2#16 0) 1#5 (by decide)
      (fun _ => 2#64) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hV2
      (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
    intro hV3
    refine stur_slot hH he htl 0x125c rfl (by decide) (by decide) (by decide) hV3 ?_
    intro V1 hV1 hr1 hs1
    refine bl_vec htl (by decide) hpre (dAt_pc hV1 (by decide)) (fun b => ?_) (fun b => ?_) hs1 h
    · rw [hr1 b]; simp [wrS, rd_write]
    · rw [hr1 b]; simp [wrS, rd_write]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecRet
/-!
# q850 Task B: from `do_vec`'s return (`0x1002264`) to the token's goal

```
1002264 b    0x1001bb0
1001bb0 cbnz w0, 0x1001c24     ; next-token tail (`next_tail'`)
1001bb4 b    0x1002948
1002948 mov  w0, #2            ; malformed: main's epilogue with 2
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `TokPostM` and a stop away from the loop head give `TokPost`. -/
theorem tokPost_of_M {p' : DrvArgs} {s₀ w : State} (h : TokPostM H E env p p' s₀ w)
    (hpc : w.pc ≠ loopHead) : TokPost H E C env p p' s₀ w := by
  intro _
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun e => absurd e hpc⟩

/-- `cbnz w0` with `w0 = 0`. -/
theorem cbnz0_nt (s : State) (off tgt : BitVec 64) (h : s.regs.read 0#5 = 0#64) (hp : s.pc + 4#64 = tgt) :
    execInstPure (.cbz .W32 true (.gpr 0#5) off) s = { s with pc := tgt } := by
  rw [Q788.exec_cbnz32, w32_zero _ _ _ h rfl, ← hp]
  simp only [show ((0#64 : BitVec 64).setWidth 32 == 0#32) = true by decide, if_true]

/-- `cbnz w0` with `w0 = 1`. -/
theorem cbnz1_tk (s : State) (off tgt : BitVec 64) (h : s.regs.read 0#5 = 1#64) (hp : s.pc + off = tgt) :
    execInstPure (.cbz .W32 true (.gpr 0#5) off) s = { s with pc := tgt } := by
  rw [Q788.exec_cbnz32, w32_zero _ _ _ h rfl, ← hp]
  simp only [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide, Bool.false_eq_true, if_false]

/-- **The return**: `do_vec` back in `main`, to the token's goal. -/
theorem vec_ret {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) {W : Bool → State} {p' : DrvArgs}
    (hW : VRet H E C env p s W p') :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hdW : ∀ b, DrvMem H E env p' (W b) := fun b => (hW.post b).2.2.2.2.2.2.2.2.2.2.2.2
  have hsp' : p'.sp = p.sp := (hW.post false).2.2.2.2.1
  have hX : Q804.New.XI (drvSec p' false) W :=
    ⟨hW.good, hW.il, fun b => (hdW b).2.2.2.2.2.2.2.1, hW.low⟩
  have pub : ∀ i : BitVec 5, ¬ (drvSec p' false).regs i → (W false).regs.read i = (W true).regs.read i :=
    hW.low.1
  -- b 0x1001bb0
  refine Q804.New.xstepR' htl 0x1264 (.b 0xfffffffffffff94c#64) (fun b => (W b).regs) 0x1001bb0#64 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hX (fun b => hW.pc b)
    (fun b => by rw [Q788.exec_b, hW.pc b]; rfl) pub ?_
  intro hX1
  rcases hW.out with ⟨h0, hpos⟩ | ⟨h0, hi', hrep⟩
  · -- `w0 = 0`: cbnz falls through
    refine Q804.New.xstepR' htl 0xbb0 (.cbz .W32 true (.gpr 0#5) 0x74#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0xbb4)) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (by decide) hX1 (fun _ => rfl)
      (fun b => cbnz0_nt _ _ _ (h0 b) (by show (0x1001bb0#64 : BitVec 64) + 4#64 = _; decide)) pub ?_
    intro hX2
    refine Q804.New.xstepR' htl 0xbb4 (.b 0xd94#64) (fun b => (W b).regs) 0x1002948#64 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hX2 (fun _ => rfl)
      (fun b => by rw [Q788.exec_b]; rfl) pub ?_
    intro hX3
    let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 2#64
    have pR1 : ∀ i : BitVec 5, ¬ (drvSec p' false).regs i → (R1 false).read i = (R1 true).read i := by
      intro i hi
      simp only [R1, rd_write]
      split
      · rfl
      · exact pub i hi
    refine Q804.New.xstepR' htl 0x1948 (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) R1 mainEpilogue rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hX3 (fun _ => rfl)
      (fun b => by
        rw [exec_movz32 _ _ _ rfl]
        show _ = { W b with regs := R1 b, pc := mainEpilogue }
        rfl) pR1 ?_
    intro hX4
    refine Q804.New.treach_congr (U' := fun b => { W b with regs := R1 b, pc := mainEpilogue }) (fun b => rfl) ?_
    replace hX4 := Q804.New.xi_congr (U' := fun b => { W b with regs := R1 b, pc := mainEpilogue }) (fun b => rfl) hX4
    have hpm : ∀ b, TokPostM H E env p p' (s b)
        { W b with regs := R1 b, pstate := (W b).pstate, pc := mainEpilogue } :=
      fun b => tokPostM_regs hH hE (hW.post b) (R1 b) (W b).pstate mainEpilogue
    refine TReach.done (fun b => Or.inl ⟨(hW.good b).2.1, ?_, Or.inr rfl⟩) ⟨hW.il false, hW.il true, p', ?_,
      tokPost_of_M (hpm false) (by show mainEpilogue ≠ loopHead; decide),
      tokPost_of_M (hpm true) (by show mainEpilogue ≠ loopHead; decide),
      fun _ _ => Or.inr (Or.inl hpos)⟩
    · show (W b).sp = (s b).sp
      rw [(hdW b).2.1, hsp', (tokEntry_drvMem he b).2.1]
    · unfold drvSecOut
      rw [if_pos (hW.good false).2.1]
      show LowEq (drvSec p' (decide (mainEpilogue = mainEpilogue))) _ _
      rw [decide_eq_true rfl]
      exact lowEq_exit hX4.low (by show (R1 false).read 0#5 = (R1 true).read 0#5; rw [rws, rws])
  · -- `w0 = 1`: to the next token
    refine Q804.New.xstepR' htl 0xbb0 (.cbz .W32 true (.gpr 0#5) 0x74#64) (fun b => (W b).regs)
      0x1001c24#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (by decide) hX1 (fun _ => rfl)
      (fun b => cbnz1_tk _ _ _ (h0 b) (by show (0x1001bb0#64 : BitVec 64) + 0x74#64 = _; decide)) pub ?_
    intro hX2
    refine Q804.New.treach_congr (U' := fun b => { W b with pc := 0x1001c24#64 }) (fun b => rfl) ?_
    replace hX2 := Q804.New.xi_congr (U' := fun b => { W b with pc := 0x1001c24#64 }) (fun b => rfl) hX2
    refine next_tail' hH hE hC he p' hi' hX2.good hX2.il (fun _ => rfl) hX2.low
      (fun b i a1 a2 _ a27 _ _ _ => hW.cs b i a1 a2 a27) (fun b => hW.slotv b) (fun b => hW.argc b)
      (fun b => tokPostM_regs hH hE (hW.post b) (W b).regs (W b).pstate 0x1001c24#64)
      (fun b st hst => ?_)
    obtain ⟨st', v, h1, h2⟩ := hrep b st hst
    exact ⟨st', v, h1, drvRep_frame (s := { W b with pc := 0x1001c24#64 }) hH hC (hdW b) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) h2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecMain
/-!
# q850 Task B: the command lemma for `sealv:`, `openv:`, `openvd:` (assembly point)

`vec_call` (dispatch to `do_vec`), `do_vec_body`, `vec_ret` (back in `main`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

theorem cmd_vec_main {k : State → State} (hk : KernelOk k)
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry H E C env p s)
    (hsp : ∀ b, StdinPos p (s b)) (kind : Nat) (hk2 : kind ≤ 2) :
    Q810D.CmdX k H E C env p s (vEntryPc kind) (VPre p kind) :=
  fun _ hV hpre => vec_call hH he (tokLike_tokStop s) kind hk2 hV hpre
    (fun _ hU => do_vec_body hk hH hE hO hC he hsp hU (fun _ _ hW => vec_ret hH hE hC he hW))

end Q850.Vec
end

section
-- module Solutions.Q850V3.Vec
/-!
# q850 Task B: `cmd_sealv_v3`, `cmd_openv_v3`, `cmd_openvd_v3` from the `do_vec` development
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

theorem ChachaPolyCt.DrvTok.cmd_openvd_v3_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          Cmd_v2 k HInv EInv CInv env p s 0x1002254#64 (Pre p 7 litOpenvd) :=
  fun _ hk _ _ _ hH hE hO hC _ _ _ he =>
    Q810D.cmd_v2_of_X he (Q850.Vec.cmd_vec_main hk hH hE hO hC (Q810D.toV1 he)
      (fun b => (he.2.2.2.2.1 b).2) 2 (by decide))
end

theorem solution : type_of% @ChachaPolyCt.DrvTok.cmd_openvd_v3_dev := @ChachaPolyCt.DrvTok.cmd_openvd_v3_dev
