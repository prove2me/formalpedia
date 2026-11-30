-- Prove2me | solution 1 for QECDecodingHardness.AllThree.colorCodeZ_threeDM_answer_decoder
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:10:01.622204+00:00
-- url     : https://prove2.me/submissions/906b5387-47cb-4032-9f39-708203b0bd21

import Definitions.hex_32.hex_fc.Def_PricingWithTips_ThreeDM
import Definitions.hex_93.hex_fc.Def_QECDecodingHardness_AllThree_check_system
import Definitions.hex_55.hex_7f.Def_QECDecodingHardness_AllThree_code_capacity_models
import Definitions.hex_66.hex_a2.Def_QECDecodingHardness_AllThree_search_hardness
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

section S_Solutions_CC_Chk

namespace QECDecodingHardness.AllThree.CC

/-! Key space: a point `(x,y)` is encoded as `(x+4)*64 + (y+40)`. -/

def ALL : ℕ := 2 ^ 4096 - 1

def nb (d : ℕ) : Fin 6 → ℕ
  | 0 => d + 64 | 1 => d + 1 | 2 => d + 1 - 64 | 3 => d - 64 | 4 => d - 1 | 5 => d + 63

def mk (d : ℕ) (o : Fin 6) : ℕ := 2 ^ nb d o ||| 2 ^ nb d (o + 1)

def masks6 (d : ℕ) : List ℕ :=
  [2 ^ (d + 64) ||| 2 ^ (d + 1), 2 ^ (d + 1) ||| 2 ^ (d + 1 - 64), 2 ^ (d + 1 - 64) ||| 2 ^ (d - 64),
   2 ^ (d - 64) ||| 2 ^ (d - 1), 2 ^ (d - 1) ||| 2 ^ (d + 63), 2 ^ (d + 63) ||| 2 ^ (d + 64)]

def nbs (d : ℕ) : List ℕ := [d + 64, d + 1, d + 1 - 64, d - 64, d - 1, d + 63]

def inEK (u d : ℕ) (o : Fin 6) : Bool := u == nb d o || u == nb d (o + 1)

def cntK (ds : List ℕ) (ch : ℕ → Fin 6) (u : ℕ) : ℕ := ds.countP (fun d => inEK u d (ch d))

def LOK (ds ports : List ℕ) (ch : ℕ → Fin 6) (s : ℕ → Bool) : Prop :=
  ∀ u, (cntK ds ch u % 2 == 1) = (ports.contains u && s u)

structure Tm where
  defs : List ℕ
  ports : List ℕ
  ach : List (List Bool)

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => a ||| orL l

def futOf : List ℕ → ℕ
  | [] => 0
  | d :: ds => orL (masks6 d) ||| futOf ds

def tab (PM : ℕ) : List ℕ → List (List ℕ × ℕ)
  | [] => []
  | d :: ds => (masks6 d, (futOf ds ||| PM) ^^^ ALL) :: tab PM ds

def dfs : List (List ℕ × ℕ) → ℕ → List ℕ
  | [], m => [m]
  | (os, p) :: rest, m =>
      os.flatMap (fun o => match (m ^^^ o) &&& p == 0 with
        | true => dfs rest (m ^^^ o)
        | false => [])

def pmask : List ℕ → ℕ
  | [] => 0
  | u :: l => 2 ^ u ||| pmask l

def eqBL : List Bool → List Bool → Bool
  | [], [] => true
  | a :: l, b :: l' => (a == b) && eqBL l l'
  | _, _ => false

def memBL (a : List Bool) : List (List Bool) → Bool
  | [] => false
  | b :: l => eqBL a b || memBL a l

def ndAux : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, m => !(m.testBit d) && ndAux ds (m ||| 2 ^ d)

def validB (d : ℕ) : Bool :=
  Nat.blt 64 d && Nat.blt d 4000 && Nat.blt 0 (d % 64) && Nat.blt (d % 64) 63

def achOf (T : Tm) : List (List Bool) :=
  ((dfs (tab (pmask T.ports) T.defs) 0).filter
    (fun m => m &&& (ALL ^^^ pmask T.ports) == 0)).map (fun m => T.ports.map (fun u => m.testBit u))

def checkT (T : Tm) : Bool :=
  T.defs.all validB && T.ports.all (fun u => Nat.blt u 4096) && ndAux T.defs 0 &&
  (let A := achOf T; A.all (fun a => memBL a T.ach) && T.ach.all (fun a => memBL a A))

/-! ### Bit lemmas -/

theorem beq_eq_decide' (a b : ℕ) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

set_option exponentiation.threshold 5000 in
theorem testBit_ALL (i : ℕ) : ALL.testBit i = decide (i < 4096) := by
  rw [ALL]; exact Nat.testBit_two_pow_sub_one 4096 i

theorem testBit_pmask (l : List ℕ) (u : ℕ) : (pmask l).testBit u = l.contains u := by
  induction l with
  | nil => simp [pmask]
  | cons a l ih =>
    simp only [pmask, Nat.testBit_or, Nat.testBit_two_pow, ih, List.contains_cons, beq_eq_decide']
    by_cases h : u = a
    · subst h; simp
    · have h' : ¬ a = u := fun e => h e.symm
      simp [h, h']

def Valid (d : ℕ) : Prop := 64 < d ∧ d < 4000 ∧ 0 < d % 64 ∧ d % 64 < 63

theorem validB_iff (d : ℕ) : validB d = true ↔ Valid d := by
  simp [validB, Valid, Nat.blt_eq, and_assoc]

theorem nb_inj {d : ℕ} (hd : Valid d) {o o' : Fin 6} (h : nb d o = nb d o') : o = o' := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  fin_cases o <;> fin_cases o' <;> simp [nb] at h ⊢ <;> omega

theorem nb_lt {d : ℕ} (hd : Valid d) (o : Fin 6) : nb d o < 4096 := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  fin_cases o <;> simp [nb] <;> omega

theorem testBit_mk (d u : ℕ) (o : Fin 6) : (mk d o).testBit u = inEK u d o := by
  simp only [mk, inEK, Nat.testBit_or, Nat.testBit_two_pow, beq_eq_decide']
  congr 1 <;> simp [eq_comm]

theorem masks6_eq (d : ℕ) : masks6 d = [mk d 0, mk d 1, mk d 2, mk d 3, mk d 4, mk d 5] := rfl

theorem mem_masks6 (d m : ℕ) : m ∈ masks6 d ↔ ∃ o, m = mk d o := by
  rw [masks6_eq]
  constructor
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨o, rfl⟩
    fin_cases o <;> simp

theorem testBit_orL (l : List ℕ) (i : ℕ) : (orL l).testBit i = l.any (fun m => m.testBit i) := by
  induction l with
  | nil => simp [orL]
  | cons a l ih => simp [orL, Nat.testBit_or, ih]

def xorL : List ℕ → ℕ
  | [] => 0
  | a :: l => a ^^^ xorL l

def Fch (ds : List ℕ) (ch : ℕ → Fin 6) : ℕ := xorL (ds.map (fun d => mk d (ch d)))

theorem parity_succ (c : ℕ) : ((c + 1) % 2 == 1) = !(c % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h, Nat.add_mod]

theorem testBit_Fch (ds : List ℕ) (ch : ℕ → Fin 6) (u : ℕ) :
    (Fch ds ch).testBit u = (cntK ds ch u % 2 == 1) := by
  induction ds with
  | nil => simp [Fch, xorL, cntK]
  | cons d ds ih =>
    simp only [Fch, List.map_cons, xorL] at ih ⊢
    rw [Nat.testBit_xor, ih, testBit_mk]
    simp only [cntK, List.countP_cons]
    cases inEK u d (ch d)
    · simp
    · simp only [if_true, Bool.true_xor, parity_succ]

theorem testBit_orL_masks6 (d i : ℕ) :
    (orL (masks6 d)).testBit i = true ↔ ∃ o, (mk d o).testBit i = true := by
  rw [testBit_orL, List.any_eq_true]
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨o, rfl⟩ := (mem_masks6 d m).1 hm
    exact ⟨o, h⟩
  · rintro ⟨o, h⟩
    exact ⟨_, (mem_masks6 d _).2 ⟨o, rfl⟩, h⟩

theorem testBit_futOf (ds : List ℕ) (i : ℕ) :
    (futOf ds).testBit i = true ↔ ∃ d ∈ ds, ∃ o, (mk d o).testBit i = true := by
  induction ds with
  | nil => simp [futOf]
  | cons d ds ih =>
    simp only [futOf, Nat.testBit_or, Bool.or_eq_true, ih, testBit_orL_masks6,
      List.mem_cons, exists_eq_or_imp]

theorem Fch_sub_fut (ds : List ℕ) (ch : ℕ → Fin 6) (i : ℕ) (h : (Fch ds ch).testBit i = true) :
    (futOf ds).testBit i = true := by
  induction ds with
  | nil => simp [Fch, xorL] at h
  | cons d ds ih =>
    simp only [Fch, List.map_cons, xorL, Nat.testBit_xor] at h
    rw [testBit_futOf]
    rcases Bool.eq_false_or_eq_true ((mk d (ch d)).testBit i) with h1 | h1
    · exact ⟨d, List.mem_cons_self, ch d, h1⟩
    · rw [h1, Bool.false_xor] at h
      obtain ⟨d', hd', o, ho⟩ := (testBit_futOf ds i).1 (ih h)
      exact ⟨d', List.mem_cons_of_mem _ hd', o, ho⟩


def Low (n : ℕ) : Prop := ∀ i, n.testBit i = true → i < 4096

theorem low_mk {d : ℕ} (hd : Valid d) (o : Fin 6) : Low (mk d o) := by
  intro i h
  rw [testBit_mk] at h
  simp only [inEK, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact nb_lt hd o
  · exact nb_lt hd (o + 1)

theorem low_futOf {ds : List ℕ} (hd : ∀ d ∈ ds, Valid d) : Low (futOf ds) := by
  intro i h
  obtain ⟨d, hdm, o, ho⟩ := (testBit_futOf ds i).1 h
  exact low_mk (hd d hdm) o i ho

theorem low_Fch {ds : List ℕ} (hd : ∀ d ∈ ds, Valid d) (ch : ℕ → Fin 6) : Low (Fch ds ch) :=
  fun i h => low_futOf hd i (Fch_sub_fut ds ch i h)

theorem mem_dfs_cons (os : List ℕ) (p : ℕ) (rest : List (List ℕ × ℕ)) (m x : ℕ) :
    x ∈ dfs ((os, p) :: rest) m ↔ ∃ o ∈ os, (m ^^^ o) &&& p = 0 ∧ x ∈ dfs rest (m ^^^ o) := by
  simp only [dfs, List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, h⟩
    split at h
    · rename_i hb
      exact ⟨o, ho, by simpa using hb, h⟩
    · simp at h
  · rintro ⟨o, ho, h1, h2⟩
    refine ⟨o, ho, ?_⟩
    split
    · exact h2
    · rename_i hb; simp [h1] at hb

theorem Fch_cons (d : ℕ) (ds : List ℕ) (ch : ℕ → Fin 6) :
    Fch (d :: ds) ch = mk d (ch d) ^^^ Fch ds ch := rfl

theorem Fch_congr (ds : List ℕ) (ch ch' : ℕ → Fin 6) (h : ∀ d ∈ ds, ch d = ch' d) :
    Fch ds ch = Fch ds ch' := by
  unfold Fch; rw [List.map_congr_left (fun d hd => by rw [h d hd])]

theorem dfs_spec (PM : ℕ) (hPM : Low PM) : ∀ (ds : List ℕ), ds.Nodup → (∀ d ∈ ds, Valid d) →
    ∀ m x : ℕ, (x ∈ dfs (tab PM ds) m ∧ x &&& (ALL ^^^ PM) = 0) ↔
      ((∃ ch, x = m ^^^ Fch ds ch) ∧ x &&& (ALL ^^^ PM) = 0) := by
  intro ds
  induction ds with
  | nil =>
    intro _ _ m x
    simp only [tab, dfs, List.mem_singleton, Fch, List.map_nil, xorL, Nat.xor_zero]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun _ => 0, h1⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  | cons d ds ih =>
    intro hnd hval m x
    have hd : d ∉ ds := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    have hval' : ∀ d' ∈ ds, Valid d' := fun d' h => hval d' (List.mem_cons_of_mem _ h)
    simp only [tab, mem_dfs_cons]
    constructor
    · rintro ⟨⟨o, ho, -, hx⟩, hN⟩
      obtain ⟨⟨ch', hx'⟩, -⟩ := (ih hnd' hval' (m ^^^ o) x).1 ⟨hx, hN⟩
      obtain ⟨j, rfl⟩ := (mem_masks6 d o).1 ho
      refine ⟨⟨Function.update ch' d j, ?_⟩, hN⟩
      rw [Fch_cons, Function.update_self,
        Fch_congr ds _ ch' (fun d' hd' => Function.update_of_ne (by rintro rfl; exact hd hd') _ _), hx',
        Nat.xor_assoc]
    · rintro ⟨⟨ch, hx⟩, hN⟩
      refine ⟨⟨mk d (ch d), (mem_masks6 d _).2 ⟨ch d, rfl⟩, ?_, ?_⟩, hN⟩
      · -- pruning is sound
        apply Nat.eq_of_testBit_eq
        intro i
        have hxi := congrArg (fun n => n.testBit i) hx
        have hNi := congrArg (fun n => n.testBit i) hN
        simp only [Nat.testBit_and, Nat.testBit_xor, Fch_cons, Nat.zero_testBit] at hxi hNi ⊢
        simp only [Nat.testBit_or, testBit_ALL]
        have hF := Fch_sub_fut ds ch i
        have hfl := low_futOf hval' i
        have hpl := hPM i
        rw [testBit_ALL] at hNi
        cases hfut : (futOf ds).testBit i <;> cases hpm : PM.testBit i <;>
          cases hF' : (Fch ds ch).testBit i <;> simp_all
      · exact ((ih hnd' hval' (m ^^^ mk d (ch d)) x).2
          ⟨⟨ch, by rw [hx, Fch_cons, Nat.xor_assoc]⟩, hN⟩).1

theorem eqBL_iff (a b : List Bool) : eqBL a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [eqBL]
  | cons x a ih => cases b <;> simp [eqBL, ih]

theorem memBL_iff (a : List Bool) (L : List (List Bool)) : memBL a L = true ↔ a ∈ L := by
  induction L with
  | nil => simp [memBL]
  | cons b L ih => simp [memBL, eqBL_iff, ih]

theorem ndAux_spec : ∀ (ds : List ℕ) (m : ℕ), ndAux ds m = true →
    ds.Nodup ∧ ∀ d ∈ ds, m.testBit d = false := by
  intro ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro m h
    simp only [ndAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    have hd : ∀ d' ∈ ds, d' ≠ d := by
      intro d' hd' e
      have := h2 d' hd'
      rw [Nat.testBit_or, e, Nat.testBit_two_pow_self, Bool.or_true] at this
      exact absurd this (by decide)
    refine ⟨List.nodup_cons.2 ⟨fun hm => hd d hm rfl, h1⟩, ?_⟩
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact h.1
    · have := h2 d' hd'
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      exact this.1

theorem lok_iff (ds ports : List ℕ) (ch : ℕ → Fin 6) (s : ℕ → Bool) (hF : Low (Fch ds ch))
    (hp : ∀ u ∈ ports, u < 4096) :
    LOK ds ports ch s ↔ (Fch ds ch &&& (ALL ^^^ pmask ports) = 0 ∧
      ports.map (fun u => (Fch ds ch).testBit u) = ports.map s) := by
  constructor
  · intro h
    refine ⟨?_, List.map_congr_left (fun u hu => ?_)⟩
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := h i
      rw [← testBit_Fch] at hi
      simp only [Nat.testBit_and, Nat.testBit_xor, testBit_ALL, testBit_pmask, Nat.zero_testBit]
      by_cases hc : ports.contains i = true
      · have : i < 4096 := hp i (by simpa using hc)
        rw [hc, decide_eq_true this]
        simp
      · simp only [Bool.not_eq_true] at hc
        rw [hc, Bool.false_and] at hi
        rw [hi, Bool.false_and]
    · have hu' := h u
      rw [← testBit_Fch] at hu'
      rw [hu']
      have : ports.contains u = true := by simpa using hu
      rw [this, Bool.true_and]
  · rintro ⟨h1, h2⟩ u
    rw [← testBit_Fch]
    by_cases hc : ports.contains u = true
    · have hu : u ∈ ports := by simpa using hc
      have := (List.map_inj_left.1 h2) u hu
      rw [this, hc, Bool.true_and]
    · simp only [Bool.not_eq_true] at hc
      rw [hc, Bool.false_and]
      by_cases hl : u < 4096
      · have := congrArg (fun n => n.testBit u) h1
        simp only [Nat.testBit_and, Nat.testBit_xor, testBit_ALL, testBit_pmask, hc,
          Nat.zero_testBit] at this
        simpa [hl] using this
      · rcases Bool.eq_false_or_eq_true ((Fch ds ch).testBit u) with h | h
        · exact absurd (hF u h) hl
        · exact h

theorem checkT_iff (T : Tm) (h : checkT T = true) (s : ℕ → Bool) :
    (∃ ch, LOK T.defs T.ports ch s) ↔ T.ports.map s ∈ T.ach := by
  simp only [checkT, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hv, hp⟩, hnd⟩, hA1, hA2⟩ := h
  have hv' : ∀ d ∈ T.defs, Valid d := fun d hd => (validB_iff d).1 (hv d hd)
  have hp' : ∀ u ∈ T.ports, u < 4096 := fun u hu => by simpa [Nat.blt_eq] using hp u hu
  have hnd' := (ndAux_spec _ _ hnd).1
  have hPM : Low (pmask T.ports) := by
    intro i hi
    rw [testBit_pmask] at hi
    exact hp' i (by simpa using hi)
  constructor
  · rintro ⟨ch, hch⟩
    obtain ⟨h1, h2⟩ := (lok_iff _ _ ch s (low_Fch hv' ch) hp').1 hch
    have hmem := ((dfs_spec _ hPM T.defs hnd' hv' 0 (Fch T.defs ch)).2
      ⟨⟨ch, by rw [Nat.zero_xor]⟩, h1⟩).1
    have : T.ports.map (fun u => (Fch T.defs ch).testBit u) ∈ achOf T := by
      unfold achOf
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hmem, by simpa using h1⟩, rfl⟩
    rw [← h2]
    exact (memBL_iff _ _).1 (hA1 _ this)
  · intro ha
    have ha' := (memBL_iff _ _).1 (hA2 _ ha)
    unfold achOf at ha'
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 ha'
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    have hx2' : x &&& (ALL ^^^ pmask T.ports) = 0 := by simpa using hx2
    obtain ⟨⟨ch, rfl⟩, -⟩ := (dfs_spec _ hPM T.defs hnd' hv' 0 x).1 ⟨hx1, hx2'⟩
    rw [Nat.zero_xor] at hxe hx2'
    exact ⟨ch, (lok_iff _ _ ch s (low_Fch hv' ch) hp').2 ⟨hx2', hxe⟩⟩

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Chk

section S_Solutions_CC_Tmpl

namespace QECDecodingHardness.AllThree.CC

def T_row0 : Tm where
  defs := [792, 857, 922, 987, 1052, 1117, 1182, 1247, 1312, 1377, 1442, 1507, 1572, 1637, 1702, 1767]
  ports := [728, 791, 1831, 1768]
  ach := [[false, false, false, false], [true, true, true, true]]

def T_tap0 : Tm where
  defs := [792, 857, 922, 987, 1052, 1117, 1182, 1247, 816, 878, 940, 1002, 1064, 1126, 1188, 1250,
    1312, 1439, 1442, 1504, 1507, 1634, 1637, 1699, 1702, 1767]
  ports := [728, 791, 1831, 1768, 753, 817]
  ach := [[false, false, false, false, false, false], [false, false, true, true, true, true], [true, true, true, true, false, false]]

def T_start0 : Tm where
  defs := [922, 987, 1052, 1117, 1182, 1247, 1312, 1377, 1442, 1507, 1572, 1637, 1702, 1767]
  ports := [1831, 1768]
  ach := [[false, false]]

def T_end0 : Tm where
  defs := [792, 857, 922, 987, 1052, 1117, 1182, 1247, 1312, 1377, 1442, 1507, 1572]
  ports := [728, 791]
  ach := [[true, true]]

def T_same0 : Tm where
  defs := [792, 857, 922, 987, 864, 926, 1052, 929, 1054, 870, 932, 994, 1056, 1180, 1242, 1304,
    1182, 935, 1431, 1185, 1247, 1000, 1496, 816, 878, 940, 1002, 1312, 1622, 1684, 1746, 1128,
    1624, 1377, 1193, 1689, 1442, 1504, 1320, 1382, 1444, 1630, 1692, 1754, 1570, 1632, 1509, 1635,
    1697, 1637, 1702, 1767]
  ports := [728, 791, 1831, 1768, 753, 817, 1809, 1745]
  ach := [[false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, true]]

def T_cross01 : Tm where
  defs := [792, 857, 984, 987, 1049, 1052, 1117, 1182, 1247, 1312, 1374, 880, 942, 1066, 1128, 1190,
    1252, 1314, 1500, 1562, 1624, 1686, 1748, 1810, 1440, 1502, 1069, 1131, 1379, 1505, 1567, 1507,
    1572, 1637, 1702, 1767]
  ports := [728, 791, 1831, 1768, 817, 881, 1873, 1809]
  ach := [[false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, true]]

def T_cross02 : Tm where
  defs := [792, 857, 984, 987, 1049, 1052, 1117, 1182, 1059, 1121, 1247, 1124, 1249, 879, 941, 1065,
    1127, 1189, 1251, 1375, 1437, 1499, 1561, 1623, 1685, 1747, 1809, 1377, 1068, 1130, 1380, 1442,
    1507, 1572, 1637, 1702, 1767]
  ports := [728, 791, 1831, 1768, 816, 880, 1872, 1808]
  ach := [[false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, true]]

def T_row1 : Tm where
  defs := [856, 921, 986, 1051, 1116, 1181, 1246, 1311, 1376, 1441, 1506, 1571, 1636, 1701, 1766, 1831]
  ports := [792, 855, 1895, 1832]
  ach := [[false, false, false, false], [true, true, true, true]]

def T_tap1 : Tm where
  defs := [856, 921, 986, 1051, 1116, 1181, 1246, 1311, 880, 942, 1004, 1066, 1128, 1190, 1252, 1314,
    1376, 1503, 1506, 1568, 1571, 1698, 1701, 1763, 1766, 1831]
  ports := [792, 855, 1895, 1832, 817, 881]
  ach := [[false, false, false, false, false, false], [false, false, true, true, true, true], [true, true, true, true, false, false]]

def T_start1 : Tm where
  defs := [986, 1051, 1116, 1181, 1246, 1311, 1376, 1441, 1506, 1571, 1636, 1701, 1766, 1831]
  ports := [1895, 1832]
  ach := [[false, false]]

def T_end1 : Tm where
  defs := [856, 921, 986, 1051, 1116, 1181, 1246, 1311, 1376, 1441, 1506, 1571, 1636]
  ports := [792, 855]
  ach := [[true, true]]

def T_same1 : Tm where
  defs := [856, 921, 986, 1051, 928, 990, 1116, 993, 1118, 934, 996, 1058, 1120, 1244, 1306, 1368,
    1246, 999, 1495, 1249, 1311, 1064, 1560, 880, 942, 1004, 1066, 1376, 1686, 1748, 1810, 1192,
    1688, 1441, 1257, 1753, 1506, 1568, 1384, 1446, 1508, 1694, 1756, 1818, 1634, 1696, 1573, 1699,
    1761, 1701, 1766, 1831]
  ports := [792, 855, 1895, 1832, 817, 881, 1873, 1809]
  ach := [[false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, true]]

def T_cross10 : Tm where
  defs := [856, 921, 1048, 1051, 1113, 1116, 1181, 1058, 1120, 1246, 1123, 1248, 816, 878, 1002, 1064,
    1126, 1188, 1250, 1374, 1436, 1498, 1560, 1622, 1684, 1746, 1376, 1005, 1067, 1379, 1441, 1506,
    1571, 1636, 1701, 1766, 1831]
  ports := [792, 855, 1895, 1832, 753, 817, 1809, 1745]
  ach := [[false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, true]]

def T_cross12 : Tm where
  defs := [856, 921, 1048, 1051, 1113, 1116, 1181, 1246, 1311, 1373, 879, 941, 1065, 1127, 1189, 1251,
    1313, 1499, 1561, 1623, 1685, 1747, 1809, 1439, 1501, 1068, 1130, 1378, 1504, 1566, 1506, 1571,
    1636, 1701, 1766, 1831]
  ports := [792, 855, 1895, 1832, 816, 880, 1872, 1808]
  ach := [[false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, true]]

def T_row2 : Tm where
  defs := [855, 920, 985, 1050, 1115, 1180, 1245, 1310, 1375, 1440, 1505, 1570, 1635, 1700, 1765, 1830]
  ports := [791, 854, 1894, 1831]
  ach := [[false, false, false, false], [true, true, true, true]]

def T_tap2 : Tm where
  defs := [855, 920, 985, 1050, 1115, 1180, 1245, 1310, 879, 941, 1003, 1065, 1127, 1189, 1251, 1313,
    1375, 1502, 1505, 1567, 1570, 1697, 1700, 1762, 1765, 1830]
  ports := [791, 854, 1894, 1831, 816, 880]
  ach := [[false, false, false, false, false, false], [false, false, true, true, true, true], [true, true, true, true, false, false]]

def T_start2 : Tm where
  defs := [985, 1050, 1115, 1180, 1245, 1310, 1375, 1440, 1505, 1570, 1635, 1700, 1765, 1830]
  ports := [1894, 1831]
  ach := [[false, false]]

def T_end2 : Tm where
  defs := [855, 920, 985, 1050, 1115, 1180, 1245, 1310, 1375, 1440, 1505, 1570, 1635]
  ports := [791, 854]
  ach := [[true, true]]

def T_same2 : Tm where
  defs := [855, 920, 985, 1050, 927, 989, 1115, 992, 1117, 933, 995, 1057, 1119, 1243, 1305, 1367,
    1245, 998, 1494, 1248, 1310, 1063, 1559, 879, 941, 1003, 1065, 1375, 1685, 1747, 1809, 1191,
    1687, 1440, 1256, 1752, 1505, 1567, 1383, 1445, 1507, 1693, 1755, 1817, 1633, 1695, 1572, 1698,
    1760, 1700, 1765, 1830]
  ports := [791, 854, 1894, 1831, 816, 880, 1872, 1808]
  ach := [[false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, true]]

def T_cross20 : Tm where
  defs := [855, 920, 1047, 1050, 1112, 1115, 1180, 1245, 1310, 1372, 816, 878, 1002, 1064, 1126, 1188,
    1250, 1312, 1498, 1560, 1622, 1684, 1746, 1438, 1500, 1005, 1067, 1377, 1503, 1565, 1505, 1570,
    1635, 1700, 1765, 1830]
  ports := [791, 854, 1894, 1831, 753, 817, 1809, 1745]
  ach := [[false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, true]]

def T_cross21 : Tm where
  defs := [855, 920, 1047, 1050, 1112, 1115, 1180, 1245, 1122, 1184, 1310, 1187, 1312, 880, 942, 1066,
    1128, 1190, 1252, 1314, 1438, 1500, 1562, 1624, 1686, 1748, 1810, 1440, 1069, 1131, 1443, 1505,
    1570, 1635, 1700, 1765, 1830]
  ports := [791, 854, 1894, 1831, 817, 881, 1873, 1809]
  ach := [[false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, true, true, true, true]]

def T_splitA : Tm where
  defs := [1312, 1374, 1436, 1498, 1560, 1622, 1684, 1746, 1377, 1504, 1507, 1569, 1572, 1637, 1702, 1767]
  ports := [1831, 1768, 1809, 1745]
  ach := [[false, false, false, false], [true, true, true, true]]

def T_splitCore : Tm where
  defs := [792, 857, 922, 987, 1052, 1117, 1182, 1247, 1249, 1375, 1437, 1499, 1561, 1623, 1685, 1747,
    1809, 1314, 1379, 1506, 1571, 1698, 1701, 1763, 1766, 1831]
  ports := [728, 791, 1895, 1832, 1872, 1808]
  ach := [[false, false, false, false, false, false], [true, true, true, true, true, true]]

def T_splitB : Tm where
  defs := [856, 921, 1048, 1051, 1113, 1116, 1181, 1246, 1311, 1438, 1500, 1562, 1624, 1686, 1748, 1810]
  ports := [792, 855, 1873, 1809]
  ach := [[false, false, false, false], [true, true, true, true]]

theorem chk_row0 : checkT T_row0 = true := by decide +kernel
theorem chk_tap0 : checkT T_tap0 = true := by decide +kernel
theorem chk_start0 : checkT T_start0 = true := by decide +kernel
theorem chk_end0 : checkT T_end0 = true := by decide +kernel
theorem chk_same0 : checkT T_same0 = true := by decide +kernel
theorem chk_cross01 : checkT T_cross01 = true := by decide +kernel
theorem chk_cross02 : checkT T_cross02 = true := by decide +kernel
theorem chk_row1 : checkT T_row1 = true := by decide +kernel
theorem chk_tap1 : checkT T_tap1 = true := by decide +kernel
theorem chk_start1 : checkT T_start1 = true := by decide +kernel
theorem chk_end1 : checkT T_end1 = true := by decide +kernel
theorem chk_same1 : checkT T_same1 = true := by decide +kernel
theorem chk_cross10 : checkT T_cross10 = true := by decide +kernel
theorem chk_cross12 : checkT T_cross12 = true := by decide +kernel
theorem chk_row2 : checkT T_row2 = true := by decide +kernel
theorem chk_tap2 : checkT T_tap2 = true := by decide +kernel
theorem chk_start2 : checkT T_start2 = true := by decide +kernel
theorem chk_end2 : checkT T_end2 = true := by decide +kernel
theorem chk_same2 : checkT T_same2 = true := by decide +kernel
theorem chk_cross20 : checkT T_cross20 = true := by decide +kernel
theorem chk_cross21 : checkT T_cross21 = true := by decide +kernel
theorem chk_splitA : checkT T_splitA = true := by decide +kernel
theorem chk_splitCore : checkT T_splitCore = true := by decide +kernel
theorem chk_splitB : checkT T_splitB = true := by decide +kernel

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Tmpl

section S_Solutions_CC_Geo

namespace QECDecodingHardness.AllThree.CC

open Finset

/-- ring offsets around a vertex, cyclic order -/
def rA : Fin 6 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (1, -1)

def nbP (d : Point) (o : Fin 6) : Point := (d.1 + (rA o).1, d.2 + (rA o).2)

/-- the triangle formed by `d` and its ring edge `o` -/
def triOf (d : Point) : Fin 6 → Triangle
  | 0 => (false, d) | 1 => (true, (d.1 - 1, d.2)) | 2 => (false, (d.1 - 1, d.2))
  | 3 => (true, (d.1 - 1, d.2 - 1)) | 4 => (false, (d.1, d.2 - 1)) | 5 => (true, (d.1, d.2 - 1))

def inE (u d : Point) (o : Fin 6) : Prop := u = nbP d o ∨ u = nbP d (o + 1)

instance (u d : Point) (o : Fin 6) : Decidable (inE u d o) := by unfold inE; infer_instance

theorem mem_triOf (d p : Point) (o : Fin 6) :
    p ∈ triangleVertices (triOf d o) ↔ p = d ∨ inE p d o := by
  obtain ⟨x, y⟩ := d; obtain ⟨a, b⟩ := p
  fin_cases o <;>
    simp [triOf, triangleVertices, inE, nbP, rA, Prod.ext_iff] <;> omega

theorem triOf_of_mem (d : Point) (t : Triangle) (h : d ∈ triangleVertices t) :
    ∃ o, t = triOf d o := by
  obtain ⟨b, u, v⟩ := t; obtain ⟨x, y⟩ := d
  cases b <;> simp [triangleVertices, Prod.ext_iff] at h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, by simp [triOf]⟩
    · exact ⟨4, by simp [triOf]⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by simp [triOf]⟩
    · exact ⟨5, by simp [triOf]⟩
    · exact ⟨3, by simp [triOf]⟩

theorem inE_nb (u d : Point) (o : Fin 6) (h : inE u d o) : ∃ o', u = nbP d o' := by
  rcases h with h | h
  · exact ⟨o, h⟩
  · exact ⟨o + 1, h⟩

theorem nbP_ne (d : Point) (o : Fin 6) : nbP d o ≠ d := by
  obtain ⟨x, y⟩ := d
  fin_cases o <;> simp [nbP, rA]

/-- isolation of a defect set -/
def Iso (D : Finset Point) : Prop := ∀ d ∈ D, ∀ o, nbP d o ∉ D

theorem bind_cast (l : List ℕ) :
    (do let a ← l; pure (a : ℤ) : List ℤ) = l.map (fun a : ℕ => (a : ℤ)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons] at ih ⊢; rw [← ih]; rfl

theorem integerBox_eq (lo hi : ℤ) : integerBox lo hi =
    ((List.range (hi - lo).toNat).map (fun i : ℕ => (i : ℤ))).flatMap (fun i =>
      ((List.range (hi - lo).toNat).map (fun i : ℕ => (i : ℤ))).map (fun j => (lo + i, lo + j))) := by
  unfold integerBox; rw [bind_cast]

theorem mem_integerBox (lo hi : ℤ) (p : Point) :
    p ∈ integerBox lo hi ↔ lo ≤ p.1 ∧ p.1 < hi ∧ lo ≤ p.2 ∧ p.2 < hi := by
  obtain ⟨x, y⟩ := p
  rw [integerBox_eq]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨_, ⟨(x - lo).toNat, by omega, rfl⟩, _, ⟨(y - lo).toNat, by omega, rfl⟩, by omega, by omega⟩

theorem integerBox_nodup (lo hi : ℤ) : (integerBox lo hi).Nodup := by
  rw [integerBox_eq]
  have hR : ((List.range (hi - lo).toNat).map (fun i : ℕ => (i : ℤ))).Nodup :=
    List.nodup_range.map (fun a b h => by simpa using h)
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => hR.map (fun a b h => by simp at h; omega), ?_⟩
  refine List.Nodup.pairwise_of_forall_ne hR ?_
  intro i _ j _ hij
  simp only [List.disjoint_left, List.mem_map]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
  simp [Prod.ext_iff] at h; omega

theorem inColorChecks_bounds {k : ℕ} {p : Point} (h : inColorChecks k p) :
    -(k : ℤ) ≤ p.1 ∧ p.1 ≤ k ∧ -(k : ℤ) ≤ p.2 ∧ p.2 ≤ k := by
  unfold inColorChecks at h; omega

theorem mem_colorChecks (k : ℕ) (p : Point) : p ∈ colorChecks k ↔ inColorChecks k p := by
  unfold colorChecks
  rw [List.mem_filter, mem_integerBox, decide_eq_true_iff]
  constructor
  · exact fun h => h.2
  · intro h; have := inColorChecks_bounds h; exact ⟨by omega, h⟩

theorem colorChecks_nodup (k : ℕ) : (colorChecks k).Nodup := (integerBox_nodup _ _).filter _

theorem colorQubits_nodup (k : ℕ) : (colorQubits k).Nodup := by
  unfold colorQubits
  rw [List.nodup_flatMap]
  refine ⟨fun b _ => ((integerBox_nodup _ _).map (fun p q h => by simpa using h)).filter _, ?_⟩
  refine List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩
  intro b' hb'
  simp only [List.mem_singleton] at hb'
  subst hb'
  show List.Disjoint _ _
  rw [List.disjoint_left]
  intro t h1 h2
  simp only [List.mem_filter, List.mem_map] at h1 h2
  obtain ⟨⟨p, -, rfl⟩, -⟩ := h1
  obtain ⟨⟨q, -, h⟩, -⟩ := h2
  simp at h

theorem triOf_mem_colorQubits {k : ℕ} (hk : k ≠ 0) (d : Point) (o : Fin 6)
    (hd : inColorChecks k d) (hn : ∀ o, inColorChecks k (nbP d o)) :
    triOf d o ∈ colorQubits k := by
  have hb := inColorChecks_bounds hd
  have hq : inColorQubits k (triOf d o) := by
    unfold inColorQubits
    rw [if_neg hk]
    left
    have h3 : (triangleVertices (triOf d o)).filter (inColorChecks k) = triangleVertices (triOf d o) := by
      apply Finset.filter_true_of_mem
      intro p hp
      rcases (mem_triOf d p o).1 hp with rfl | h
      · exact hd
      · rcases h with rfl | rfl
        · exact hn o
        · exact hn (o + 1)
    rw [h3]
    obtain ⟨x, y⟩ := d
    fin_cases o <;> simp [triOf, triangleVertices]
  unfold colorQubits
  rw [List.mem_flatMap]
  refine ⟨(triOf d o).1, by cases (triOf d o).1 <;> simp, ?_⟩
  rw [List.mem_filter, decide_eq_true_iff]
  refine ⟨?_, hq⟩
  rw [List.mem_map]
  refine ⟨(triOf d o).2, ?_, rfl⟩
  rw [mem_integerBox]
  obtain ⟨x, y⟩ := d
  simp only at hb
  fin_cases o <;> simp [triOf] <;> omega

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Geo

section S_Solutions_QEC_ZBridge

namespace QECDecodingHardness.AllThree

open Finset

theorem bit_ne_one {b : Bit} (h : b ≠ 1) : b = 0 := by
  revert b h; decide

/-- error supported on a set `F` of `Q`-labels (Z part only). -/
noncomputable def zErrorOf {Q C : Type} [DecidableEq Q] (qs : List Q) (cs : List C)
    (hz : C → Q → Bit) (F : Finset Q) :
    Error (systemOfLists qs cs false (fun _ _ => 0) hz) :=
  fun q => (0, if qs.get q ∈ F then 1 else 0)

theorem sum_image_get {Q : Type} [DecidableEq Q] {M : Type} [AddCommMonoid M]
    (qs : List Q) (hq : qs.Nodup) (G : Finset (Fin qs.length)) (φ : Q → M) :
    ∑ f ∈ G.image (fun q => qs.get q), φ f = ∑ q ∈ G, φ (qs.get q) :=
  sum_image (fun _ _ _ _ h => (List.Nodup.get_inj_iff hq).1 h)

theorem errorWeight_sol {Q C : Type} (qs : List Q) (cs : List C) (ax : Bool)
    (hx hz : C → Q → Bit) (e : Fin qs.length → LocalFault) :
    errorWeight (S := systemOfLists qs cs ax hx hz) e =
      (univ.filter (fun q : Fin qs.length => e q ≠ 0)).card := rfl

theorem zonly_exists_iff {Q C : Type} [DecidableEq Q] (qs : List Q) (cs : List C)
    (hq : qs.Nodup) (hz : C → Q → Bit) (σ : Fin cs.length → Bit) (w : ℕ) :
    (∃ e : Error (systemOfLists qs cs false (fun _ _ => 0) hz),
        Allowed _ e ∧ syndrome _ e = σ ∧ errorWeight e ≤ w) ↔
    (∃ F : Finset Q, (∀ f ∈ F, f ∈ qs) ∧ F.card ≤ w ∧
        ∀ c : Fin cs.length, (∑ f ∈ F, hz (cs.get c) f) = σ c) := by
  have hinj : Function.Injective (fun q : Fin qs.length => qs.get q) := by
    intro a b h; exact (List.Nodup.get_inj_iff hq).1 h
  constructor
  · rintro ⟨e, he, hs, hw⟩
    have hx : ∀ q : Fin qs.length, (e q).1 = 0 := by
      rcases he with h | h
      · simp [systemOfLists] at h
      · exact h
    let G : Finset (Fin qs.length) := univ.filter (fun q => (e q).2 = 1)
    refine ⟨G.image (fun q => qs.get q), ?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨q, -, rfl⟩ := mem_image.1 hf
      exact List.get_mem _ _
    · rw [card_image_of_injective _ hinj]
      let e' : Fin qs.length → LocalFault := e
      have hw2 : (univ.filter (fun q : Fin qs.length => e' q ≠ 0)).card ≤ w := hw
      refine le_trans (card_le_card ?_) hw2
      intro q hq'
      simp only [G, mem_filter, mem_univ, true_and] at hq'
      have : e q ≠ 0 := by intro h0; rw [h0] at hq'; simp at hq'
      exact mem_filter.2 ⟨mem_univ _, this⟩
    · intro c
      rw [← hs, sum_image_get qs hq]
      have key : ∀ q : Fin qs.length,
          (0 * (e q).1 + hz (cs.get c) (qs.get q) * (e q).2) =
            if q ∈ G then hz (cs.get c) (qs.get q) else 0 := by
        intro q
        simp only [G, mem_filter, mem_univ, true_and, zero_mul, zero_add]
        split_ifs with h
        · rw [h, mul_one]
        · rw [bit_ne_one h, mul_zero]
      change _ = ∑ q : Fin qs.length, (0 * (e q).1 + hz (cs.get c) (qs.get q) * (e q).2)
      simp_rw [key]
      rw [sum_ite_mem, univ_inter]
  · rintro ⟨F, hF, hw, hs⟩
    let G : Finset (Fin qs.length) := univ.filter (fun q => qs.get q ∈ F)
    have hGF : G.image (fun q => qs.get q) = F := by
      ext f; constructor
      · intro h; obtain ⟨q, hq', rfl⟩ := mem_image.1 h; simpa [G] using hq'
      · intro h
        obtain ⟨q, hq'⟩ := List.get_of_mem (hF f h)
        exact mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, hq' ▸ h⟩, hq'⟩
    refine ⟨zErrorOf qs cs hz F, Or.inr (fun q => rfl), ?_, ?_⟩
    · funext c
      rw [← hs c, show (∑ f ∈ F, hz (cs.get c) f) = ∑ q ∈ G, hz (cs.get c) (qs.get q) by
        rw [← sum_image_get qs hq, hGF]]
      change ∑ q : Fin qs.length, (0 * (0 : Bit) +
        hz (cs.get c) (qs.get q) * (if qs.get q ∈ F then 1 else 0)) = _
      simp only [mul_zero, zero_add, mul_ite, mul_one]
      rw [← sum_filter]
    · refine le_trans ?_ hw
      have h1 : errorWeight (zErrorOf qs cs hz F) ≤ G.card := by
        let e' : Fin qs.length → LocalFault := zErrorOf qs cs hz F
        show (univ.filter (fun q : Fin qs.length => e' q ≠ 0)).card ≤ G.card
        apply card_le_card
        intro q hq'
        have hq'' : zErrorOf qs cs hz F q ≠ 0 := (mem_filter.1 hq').2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        by_contra h; apply hq''
        show ((0 : Bit), if qs.get q ∈ F then (1 : Bit) else 0) = 0
        rw [if_neg h]; rfl
      refine le_trans h1 ?_
      rw [← card_image_of_injective G hinj, hGF]

end QECDecodingHardness.AllThree

end S_Solutions_QEC_ZBridge

section S_Solutions_CC_Bridge

namespace QECDecodingHardness.AllThree.CC

open Finset

def synOf (k : ℕ) (D : Finset Point) : Fin (colorChecks k).length → Bit :=
  fun c => if (colorChecks k).get c ∈ D then 1 else 0

theorem inE_self (d : Point) (o : Fin 6) : ¬ inE d d o := by
  rintro (h | h)
  · exact nbP_ne d o h.symm
  · exact nbP_ne d (o + 1) h.symm

theorem inE_iso {D : Finset Point} (hiso : Iso D) {u d : Point} (hu : u ∈ D) (hd : d ∈ D)
    (o : Fin 6) : ¬ inE u d o := by
  intro h
  obtain ⟨o', rfl⟩ := inE_nb _ _ _ h
  exact hiso d hd o' hu

theorem triOf_inj {D : Finset Point} (hiso : Iso D) {d d' : Point} (hd : d ∈ D) (hd' : d' ∈ D)
    {o o' : Fin 6} (h : triOf d o = triOf d' o') : d = d' := by
  have : d' ∈ triangleVertices (triOf d o) := by rw [h, mem_triOf]; exact Or.inl rfl
  rcases (mem_triOf d d' o).1 this with h1 | h1
  · exact h1.symm
  · exact absurd h1 (inE_iso hiso hd' hd o)

theorem count_split {D : Finset Point} (hiso : Iso D) (ch : Point → Fin 6) (u : Point) :
    (D.filter (fun d => u ∈ triangleVertices (triOf d (ch d)))).card =
      (if u ∈ D then 1 else 0) + (D.filter (fun d => inE u d (ch d))).card := by
  have e : D.filter (fun d => u ∈ triangleVertices (triOf d (ch d))) =
      D.filter (fun d => u = d) ∪ D.filter (fun d => inE u d (ch d)) := by
    rw [← filter_or]; exact filter_congr (fun d _ => mem_triOf d u (ch d))
  rw [e, card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [card_eq_one]; refine ⟨u, ?_⟩; ext d; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, rfl⟩; rfl
      · rintro rfl; exact ⟨h, rfl⟩
    · rw [card_eq_zero, filter_eq_empty_iff]; rintro d hd rfl; exact h hd
  · rw [disjoint_filter]; rintro d - rfl; exact inE_self _ _

theorem count_iso {D : Finset Point} (hiso : Iso D) (ch : Point → Fin 6) {u : Point} (hu : u ∈ D) :
    (D.filter (fun d => inE u d (ch d))).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro d hd; exact inE_iso hiso hu hd _

theorem sum_ite_card {F : Finset Triangle} (u : Point) :
    (∑ f ∈ F, (if u ∈ triangleVertices f then (1 : Bit) else 0)) =
      ((F.filter (fun f => u ∈ triangleVertices f)).card : Bit) := by
  rw [Finset.sum_boole]

theorem cc_bridge (k : ℕ) (hk : k ≠ 0) (D : Finset Point) (hiso : Iso D)
    (hD : ∀ d ∈ D, inColorChecks k d ∧ ∀ o, inColorChecks k (nbP d o)) :
    (∃ e : Error (colorCodeZ k), Allowed _ e ∧ syndrome _ e = synOf k D ∧ errorWeight e ≤ D.card) ↔
    ∃ ch : Point → Fin 6, ∀ u, Even (D.filter (fun d => inE u d (ch d))).card := by
  classical
  unfold colorCodeZ
  rw [zonly_exists_iff _ _ (colorQubits_nodup k)]
  -- outside checks, the inE-count vanishes
  have hout : ∀ (ch : Point → Fin 6) u, ¬ inColorChecks k u →
      (D.filter (fun d => inE u d (ch d))).card = 0 := by
    intro ch u hu
    rw [card_eq_zero, filter_eq_empty_iff]
    intro d hd h
    obtain ⟨o', rfl⟩ := inE_nb _ _ _ h
    exact hu ((hD d hd).2 o')
  constructor
  · rintro ⟨F, hF, hcard, hsum⟩
    have hpar : ∀ u, inColorChecks k u →
        ((F.filter (fun f => u ∈ triangleVertices f)).card : Bit) = if u ∈ D then 1 else 0 := by
      intro u hu
      obtain ⟨c, rfl⟩ := List.mem_iff_get.1 ((mem_colorChecks k u).2 hu)
      rw [← sum_ite_card]; exact hsum c
    have hex : ∀ d ∈ D, ∃ f ∈ F, d ∈ triangleVertices f := by
      intro d hd
      have := hpar d (hD d hd).1
      rw [if_pos hd, ZMod.natCast_eq_one_iff_odd] at this
      obtain ⟨f, hf⟩ := card_pos.1 (this.pos)
      rw [mem_filter] at hf
      exact ⟨f, hf⟩
    choose! τ hτF hτ using hex
    have hch : ∀ d ∈ D, ∃ o, τ d = triOf d o := fun d hd => triOf_of_mem d _ (hτ d hd)
    choose! ch hch using hch
    refine ⟨ch, fun u => ?_⟩
    by_cases hu : inColorChecks k u
    swap
    · rw [hout ch u hu]; exact ⟨0, rfl⟩
    by_cases huD : u ∈ D
    · rw [count_iso hiso ch huD]; exact ⟨0, rfl⟩
    -- F = image
    have himg : D.image τ = F := by
      apply eq_of_subset_of_card_le
      · intro f hf; obtain ⟨d, hd, rfl⟩ := mem_image.1 hf; exact hτF d hd
      · rw [card_image_of_injOn]
        · exact hcard
        · intro d hd d' hd' h
          rw [hch d hd, hch d' hd'] at h
          exact triOf_inj hiso hd hd' h
    have := hpar u hu
    rw [if_neg huD, ZMod.natCast_eq_zero_iff_even, ← himg, filter_image, card_image_of_injOn] at this
    · have e2 : D.filter (fun d => u ∈ triangleVertices (τ d)) =
          D.filter (fun d => u ∈ triangleVertices (triOf d (ch d))) :=
        filter_congr (fun d hd => by rw [hch d hd])
      rw [e2, count_split hiso, if_neg huD, zero_add] at this
      exact this
    · intro d hd d' hd' h
      simp only [coe_filter] at hd hd'
      rw [hch d hd.1, hch d' hd'.1] at h
      exact triOf_inj hiso hd.1 hd'.1 h
  · rintro ⟨ch, hev⟩
    refine ⟨D.image (fun d => triOf d (ch d)), ?_, card_image_le, ?_⟩
    · intro f hf
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hf
      exact triOf_mem_colorQubits hk d _ (hD d hd).1 (hD d hd).2
    · intro c
      rw [sum_ite_card, filter_image, card_image_of_injOn, count_split hiso]
      · simp only [synOf]
        set u := (colorChecks k).get c
        by_cases huD : u ∈ D
        · rw [if_pos huD, if_pos huD, count_iso hiso ch huD]; simp
        · rw [if_neg huD, if_neg huD, zero_add, ZMod.natCast_eq_zero_iff_even]
          exact hev u
      · intro d hd d' hd' h
        simp only [coe_filter] at hd hd'
        exact triOf_inj hiso hd.1 hd'.1 h

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Bridge

section S_Solutions_CC_Glue

namespace QECDecodingHardness.AllThree.CC

open Finset

section Glue
variable {J : Type} [DecidableEq J] (cells : Finset J) (Dc Pc : J → Finset Point)

def Seen (j : J) (u : Point) : Prop := u ∈ Dc j ∨ ∃ d ∈ Dc j, ∃ o, u = nbP d o

def cntj (ch : Point → Fin 6) (j : J) (u : Point) : ℕ := ((Dc j).filter (fun d => inE u d (ch d))).card

def LOKj (ch : Point → Fin 6) (j : J) (s : Point → Bool) : Prop :=
  ∀ u, Odd (cntj Dc ch j u) ↔ (u ∈ Pc j ∧ s u = true)

structure GlueHyp : Prop where
  overlap : ∀ j ∈ cells, ∀ j' ∈ cells, j ≠ j' → ∀ u, Seen Dc j u → Seen Dc j' u → u ∈ Pc j ∧ u ∈ Pc j'
  pnd : ∀ j ∈ cells, ∀ u ∈ Pc j, u ∉ Dc j
  pair : ∀ j ∈ cells, ∀ u ∈ Pc j, ∃ j' ∈ cells, j' ≠ j ∧ u ∈ Pc j' ∧
    ∀ i ∈ cells, u ∈ Pc i → i = j ∨ i = j'

variable {cells Dc Pc}

theorem GlueHyp.disj (G : GlueHyp cells Dc Pc) {j j' : J} (hj : j ∈ cells) (hj' : j' ∈ cells)
    (hne : j ≠ j') {d : Point} (h : d ∈ Dc j) (h' : d ∈ Dc j') : False :=
  G.pnd j hj d (G.overlap j hj j' hj' hne d (Or.inl h) (Or.inl h')).1 h

theorem cnt_ne_seen {ch : Point → Fin 6} {j : J} {u : Point} (h : cntj Dc ch j u ≠ 0) :
    Seen Dc j u := by
  obtain ⟨d, hd⟩ := card_ne_zero.1 h
  rw [mem_filter] at hd
  obtain ⟨o', ho⟩ := inE_nb _ _ _ hd.2
  exact Or.inr ⟨d, hd.1, o', ho⟩

theorem cnt_sum (G : GlueHyp cells Dc Pc) (ch : Point → Fin 6) (u : Point) :
    ((cells.biUnion Dc).filter (fun d => inE u d (ch d))).card = ∑ j ∈ cells, cntj Dc ch j u := by
  rw [filter_biUnion, card_biUnion]
  · rfl
  · intro j hj j' hj' hne
    rw [Function.onFun, disjoint_left]
    intro d h h'
    rw [mem_filter] at h h'
    exact G.disj hj hj' hne h.1 h'.1

theorem GlueHyp.iso (G : GlueHyp cells Dc Pc) (hloc : ∀ j ∈ cells, Iso (Dc j)) :
    Iso (cells.biUnion Dc) := by
  intro d hd o hn
  rw [mem_biUnion] at hd hn
  obtain ⟨j, hj, hdj⟩ := hd
  obtain ⟨j', hj', hdj'⟩ := hn
  by_cases hjj : j = j'
  · subst hjj; exact hloc j hj d hdj o hdj'
  · have := (G.overlap j hj j' hj' hjj _ (Or.inr ⟨d, hdj, o, rfl⟩) (Or.inl hdj')).2
    exact G.pnd j' hj' _ this hdj'

theorem odd_iff_zmod (a : ℕ) : Odd a ↔ (a : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).symm

theorem glue (G : GlueHyp cells Dc Pc) :
    (∃ ch : Point → Fin 6, ∀ u, Even ((cells.biUnion Dc).filter (fun d => inE u d (ch d))).card) ↔
    ∃ s : J → Point → Bool, (∀ j ∈ cells, ∃ ch, LOKj Dc Pc ch j (s j)) ∧
      (∀ j ∈ cells, ∀ j' ∈ cells, ∀ u ∈ Pc j, u ∈ Pc j' → s j u = s j' u) := by
  classical
  constructor
  · rintro ⟨ch, hev⟩
    -- the only cell seeing a non-port point
    have hsingle : ∀ j ∈ cells, ∀ u, u ∉ Pc j → Seen Dc j u →
        ((cells.biUnion Dc).filter (fun d => inE u d (ch d))).card = cntj Dc ch j u := by
      intro j hj u hu hs
      rw [cnt_sum G]
      refine sum_eq_single j (fun i hi hij => ?_) (fun h => absurd hj h)
      by_contra hc
      exact hu (G.overlap j hj i hi (Ne.symm hij) u hs (cnt_ne_seen hc)).1
    refine ⟨fun j u => decide (Odd (cntj Dc ch j u)), fun j hj => ⟨ch, fun u => ?_⟩, ?_⟩
    · by_cases hu : u ∈ Pc j
      · simp [hu]
      · simp only [hu, false_and, iff_false]
        intro hodd
        have hs : Seen Dc j u := cnt_ne_seen (by intro h; rw [h] at hodd; exact absurd hodd (by decide))
        rw [← hsingle j hj u hu hs] at hodd
        exact (Nat.not_odd_iff_even.2 (hev u)) hodd
    · intro j hj j' hj' u hu hu'
      by_cases hjj : j = j'
      · rw [hjj]
      obtain ⟨j₂, hj₂, -, -, huniq⟩ := G.pair j hj u hu
      -- cells with nonzero count
      by_cases hone : ∃ i ∈ cells, i ≠ j ∧ i ≠ j' ∧ cntj Dc ch i u ≠ 0
      · obtain ⟨i, hi, hij, hij', hc⟩ := hone
        have hsi := cnt_ne_seen hc
        -- no other cell sees u
        have hz : ∀ i' ∈ cells, i' ≠ i → cntj Dc ch i' u = 0 := by
          intro i' hi' hne
          by_contra hc'
          have := (G.overlap i hi i' hi' (Ne.symm hne) u hsi (cnt_ne_seen hc')).1
          rcases huniq i hi this with h | h
          · exact hij h
          · -- i = j₂; then j' ∈ {j, j₂} so j' = j₂ = i
            rcases huniq j' hj' hu' with h' | h'
            · exact hjj h'.symm
            · exact hij' (h.trans h'.symm)
        simp only [hz j hj (Ne.symm hij), hz j' hj' (Ne.symm hij')]
      · push_neg at hone
        have hsum : ((cells.biUnion Dc).filter (fun d => inE u d (ch d))).card =
            cntj Dc ch j u + cntj Dc ch j' u := by
          rw [cnt_sum G, ← sum_pair (f := fun i => cntj Dc ch i u) hjj]
          refine (sum_subset (by
            intro x hx; rw [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption) ?_).symm
          intro i hi hni
          rw [mem_insert, mem_singleton, not_or] at hni
          exact hone i hi hni.1 hni.2
        have := hev u
        rw [hsum] at this
        simp only [decide_eq_decide]
        rw [Nat.even_add] at this
        rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, this]
  · rintro ⟨s, hloc, hcons⟩
    choose! chj hchj using hloc
    let ch : Point → Fin 6 := fun d =>
      if h : ∃ j ∈ cells, d ∈ Dc j then chj h.choose d else 0
    have hch : ∀ j ∈ cells, ∀ d ∈ Dc j, ch d = chj j d := by
      intro j hj d hd
      have h : ∃ j ∈ cells, d ∈ Dc j := ⟨j, hj, hd⟩
      simp only [ch, dif_pos h]
      have := h.choose_spec
      by_cases e : h.choose = j
      · rw [e]
      · exact (G.disj this.1 hj e this.2 hd).elim
    refine ⟨ch, fun u => ?_⟩
    rw [cnt_sum G, ← Nat.not_odd_iff_even, odd_iff_zmod]
    push_cast
    have e1 : ∀ j ∈ cells, ((cntj Dc ch j u : ℕ) : ZMod 2) =
        if (u ∈ Pc j ∧ s j u = true) then 1 else 0 := by
      intro j hj
      have hc : cntj Dc ch j u = cntj Dc (chj j) j u := by
        unfold cntj; congr 1
        exact filter_congr (fun d hd => by rw [hch j hj d hd])
      rw [hc]
      have := hchj j hj u
      split_ifs with h
      · exact (odd_iff_zmod _).1 (this.2 h)
      · have : ¬ Odd (cntj Dc (chj j) j u) := fun h' => h (this.1 h')
        rw [Nat.not_odd_iff_even] at this
        exact (ZMod.natCast_eq_zero_iff_even).2 this
    rw [sum_congr rfl e1, sum_boole]
    intro h1
    have hne : (cells.filter (fun j => u ∈ Pc j ∧ s j u = true)).Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      rw [h0] at h1; simp at h1
    obtain ⟨j, hj⟩ := hne
    rw [mem_filter] at hj
    obtain ⟨j', hj', hne', hu', huniq⟩ := G.pair j hj.1 u hj.2.1
    have : cells.filter (fun j => u ∈ Pc j ∧ s j u = true) = {j, j'} := by
      ext i
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hi, hui, -⟩; exact huniq i hi hui
      · rintro (rfl | rfl)
        · exact hj
        · exact ⟨hj', hu', (hcons j hj.1 i hj' u hj.2.1 hu').symm.trans hj.2.2⟩
    rw [this, card_pair (Ne.symm hne')] at h1
    exact absurd h1 (by decide)

end Glue

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Glue

section S_Solutions_CC_BandData

namespace QECDecodingHardness.AllThree.CC

structure Kd where
  kL : Option ℕ
  kR : Option ℕ
  kB : Option ℕ
  kT : Option ℕ

def lportsK : ℕ → List ℕ
  | 0 => [728, 791]
  | 1 => [792, 855]
  | 2 => [791, 854]
  | _ => []

def rportsK : ℕ → List ℕ
  | 0 => [1831, 1768]
  | 1 => [1895, 1832]
  | 2 => [1894, 1831]
  | _ => []

def bportsK : ℕ → List ℕ
  | 0 => [753, 817]
  | 1 => [817, 881]
  | 2 => [816, 880]
  | _ => []

def tportsK : ℕ → List ℕ
  | 0 => [1809, 1745]
  | 1 => [1873, 1809]
  | 2 => [1872, 1808]
  | _ => []

def SRK : ℕ → List ℕ
  | 0 => [1768, 1830, 1831]
  | 1 => [1768, 1830, 1831, 1832, 1894, 1895]
  | 2 => [1830, 1831, 1893, 1894]
  | _ => []

def SLK : ℕ → List ℕ
  | 0 => [728, 729, 791, 792, 793, 855]
  | 1 => [792, 793, 855]
  | 2 => [791, 792, 854, 855]
  | _ => []

def STK : ℕ → List ℕ
  | 0 => [1745, 1809, 1810]
  | 1 => [1809, 1810, 1873, 1874]
  | 2 => [1745, 1808, 1809, 1810, 1872, 1873]
  | _ => []

def SBK : ℕ → List ℕ
  | 0 => [752, 753, 815, 816, 817, 880]
  | 1 => [816, 817, 880, 881]
  | 2 => [815, 816, 880]
  | _ => []

def tmOf : ℕ → Tm
  | 0 => T_row0
  | 1 => T_row1
  | 2 => T_row2
  | 3 => T_tap0
  | 4 => T_tap1
  | 5 => T_tap2
  | 6 => T_start0
  | 7 => T_start1
  | 8 => T_start2
  | 9 => T_end0
  | 10 => T_end1
  | 11 => T_end2
  | 12 => T_same0
  | 13 => T_same1
  | 14 => T_same2
  | 16 => T_cross01
  | 17 => T_cross02
  | 18 => T_cross10
  | 20 => T_cross12
  | 21 => T_cross20
  | 22 => T_cross21
  | 24 => T_splitA
  | 25 => T_splitCore
  | 26 => T_splitB
  | _ => ⟨[], [], [[]]⟩

def kdOf : ℕ → Kd
  | 0 => ⟨some 0, some 0, none, none⟩
  | 1 => ⟨some 1, some 1, none, none⟩
  | 2 => ⟨some 2, some 2, none, none⟩
  | 3 => ⟨some 0, some 0, some 0, none⟩
  | 4 => ⟨some 1, some 1, some 1, none⟩
  | 5 => ⟨some 2, some 2, some 2, none⟩
  | 6 => ⟨none, some 0, none, none⟩
  | 7 => ⟨none, some 1, none, none⟩
  | 8 => ⟨none, some 2, none, none⟩
  | 9 => ⟨some 0, none, none, none⟩
  | 10 => ⟨some 1, none, none, none⟩
  | 11 => ⟨some 2, none, none, none⟩
  | 12 => ⟨some 0, some 0, some 0, some 0⟩
  | 13 => ⟨some 1, some 1, some 1, some 1⟩
  | 14 => ⟨some 2, some 2, some 2, some 2⟩
  | 16 => ⟨some 0, some 0, some 1, some 1⟩
  | 17 => ⟨some 0, some 0, some 2, some 2⟩
  | 18 => ⟨some 1, some 1, some 0, some 0⟩
  | 20 => ⟨some 1, some 1, some 2, some 2⟩
  | 21 => ⟨some 2, some 2, some 0, some 0⟩
  | 22 => ⟨some 2, some 2, some 1, some 1⟩
  | 24 => ⟨none, some 0, none, some 0⟩
  | 25 => ⟨some 0, some 1, none, some 2⟩
  | 26 => ⟨some 1, none, none, some 1⟩
  | _ => ⟨none, none, none, none⟩

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_BandData

section S_Solutions_CC_Band

namespace QECDecodingHardness.AllThree.CC

def memN (u : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => Nat.beq u a || memN u l

theorem memN_iff (u : ℕ) (l : List ℕ) : memN u l = true ↔ u ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons a l ih => simp [memN, ih, Nat.beq_eq]

def eqNL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: l' => Nat.beq a b && eqNL l l'
  | _, _ => false

theorem eqNL_iff (a b : List ℕ) : eqNL a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [eqNL]
  | cons x a ih => cases b <;> simp [eqNL, ih, Nat.beq_eq]

def hN (k : ℕ) : ℕ := 2 * (k / 64) + k % 64
def vN (k : ℕ) : ℕ := k / 64 + 100 - k % 64

def optMem (o : Option ℕ) (S : ℕ → List ℕ) (k : ℕ) : Bool :=
  match o with
  | none => false
  | some κ => memN k (S κ)

def NK (T : Tm) : List ℕ := T.defs ++ T.defs.flatMap nbs

def bandPt (kd : Kd) (k : ℕ) : Bool :=
  Nat.ble 46 (hN k) && Nat.ble (hN k) 97 && Nat.ble 62 (vN k) && Nat.ble (vN k) 113 &&
  (!(Nat.ble 94 (hN k)) || optMem kd.kR SRK k) && (!(Nat.ble (hN k) 49) || optMem kd.kL SLK k) &&
  (!(Nat.ble 110 (vN k)) || optMem kd.kT STK k) && (!(Nat.ble (vN k) 65) || optMem kd.kB SBK k)

def defIn (k : ℕ) : Bool :=
  Nat.ble 48 (hN k) && Nat.blt (hN k) 96 && Nat.ble 64 (vN k) && Nat.blt (vN k) 112

def portsOf (kd : Kd) : List ℕ :=
  (kd.kL.map lportsK).getD [] ++ (kd.kR.map rportsK).getD [] ++
    (kd.kB.map bportsK).getD [] ++ (kd.kT.map tportsK).getD []

def isoB (T : Tm) : Bool :=
  T.defs.all (fun d => (nbs d).all (fun u => !(pmask T.defs).testBit u)) &&
    T.ports.all (fun u => !(pmask T.defs).testBit u)

def bandT (T : Tm) (kd : Kd) : Bool :=
  T.defs.all defIn && (NK T).all (bandPt kd) && eqNL T.ports (portsOf kd) && isoB T &&
    T.ports.all (fun u => memN u (NK T))

def kindB (κ : ℕ) : Bool :=
  (SRK κ ++ SLK κ).all (fun k => Nat.ble 66 (vN k) && Nat.ble (vN k) 109) &&
  (STK κ ++ SBK κ).all (fun k => Nat.ble 50 (hN k) && Nat.ble (hN k) 93) &&
  (SRK κ).all (fun k => !(Nat.ble 1040 k && memN (k - 1040) (SLK κ)) || memN k (rportsK κ)) &&
  eqNL ((lportsK κ).map (· + 1040)) (rportsK κ).reverse &&
  (STK κ).all (fun k => !(Nat.ble 992 k && memN (k - 992) (SBK κ)) || memN k (tportsK κ)) &&
  eqNL ((bportsK κ).map (· + 992)) (tportsK κ).reverse &&
  (lportsK κ).all (fun k => Nat.ble (hN k) 49) && (rportsK κ).all (fun k => Nat.ble 94 (hN k)) &&
  (bportsK κ).all (fun k => Nat.ble (vN k) 65) && (tportsK κ).all (fun k => Nat.ble 110 (vN k)) &&
  (lportsK κ ++ rportsK κ).all (fun k => Nat.ble 66 (vN k) && Nat.ble (vN k) 109) &&
  (bportsK κ ++ tportsK κ).all (fun k => Nat.ble 50 (hN k) && Nat.ble (hN k) 93) &&
  (lportsK κ).all (fun k => Nat.blt (k % 64) 48) && (bportsK κ).all (fun k => Nat.ble 32 (k % 64))

theorem kind_0 : kindB 0 = true := by decide +kernel
theorem kind_1 : kindB 1 = true := by decide +kernel
theorem kind_2 : kindB 2 = true := by decide +kernel
theorem kind_big (i : ℕ) : kindB (i + 3) = true := rfl
theorem kind_all : ∀ i, kindB i = true
  | 0 => kind_0 | 1 => kind_1 | 2 => kind_2 | i + 3 => kind_big i

theorem band_0 : bandT (tmOf 0) (kdOf 0) = true := by decide +kernel
theorem band_1 : bandT (tmOf 1) (kdOf 1) = true := by decide +kernel
theorem band_2 : bandT (tmOf 2) (kdOf 2) = true := by decide +kernel
theorem band_3 : bandT (tmOf 3) (kdOf 3) = true := by decide +kernel
theorem band_4 : bandT (tmOf 4) (kdOf 4) = true := by decide +kernel
theorem band_5 : bandT (tmOf 5) (kdOf 5) = true := by decide +kernel
theorem band_6 : bandT (tmOf 6) (kdOf 6) = true := by decide +kernel
theorem band_7 : bandT (tmOf 7) (kdOf 7) = true := by decide +kernel
theorem band_8 : bandT (tmOf 8) (kdOf 8) = true := by decide +kernel
theorem band_9 : bandT (tmOf 9) (kdOf 9) = true := by decide +kernel
theorem band_10 : bandT (tmOf 10) (kdOf 10) = true := by decide +kernel
theorem band_11 : bandT (tmOf 11) (kdOf 11) = true := by decide +kernel
theorem band_12 : bandT (tmOf 12) (kdOf 12) = true := by decide +kernel
theorem band_13 : bandT (tmOf 13) (kdOf 13) = true := by decide +kernel
theorem band_14 : bandT (tmOf 14) (kdOf 14) = true := by decide +kernel
theorem band_15 : bandT (tmOf 15) (kdOf 15) = true := by decide +kernel
theorem band_16 : bandT (tmOf 16) (kdOf 16) = true := by decide +kernel
theorem band_17 : bandT (tmOf 17) (kdOf 17) = true := by decide +kernel
theorem band_18 : bandT (tmOf 18) (kdOf 18) = true := by decide +kernel
theorem band_19 : bandT (tmOf 19) (kdOf 19) = true := by decide +kernel
theorem band_20 : bandT (tmOf 20) (kdOf 20) = true := by decide +kernel
theorem band_21 : bandT (tmOf 21) (kdOf 21) = true := by decide +kernel
theorem band_22 : bandT (tmOf 22) (kdOf 22) = true := by decide +kernel
theorem band_23 : bandT (tmOf 23) (kdOf 23) = true := by decide +kernel
theorem band_24 : bandT (tmOf 24) (kdOf 24) = true := by decide +kernel
theorem band_25 : bandT (tmOf 25) (kdOf 25) = true := by decide +kernel
theorem band_26 : bandT (tmOf 26) (kdOf 26) = true := by decide +kernel

theorem band_big (i : ℕ) : bandT (tmOf (i + 27)) (kdOf (i + 27)) = true := by
  rfl

theorem band_all : ∀ i, bandT (tmOf i) (kdOf i) = true
  | 0 => band_0
  | 1 => band_1
  | 2 => band_2
  | 3 => band_3
  | 4 => band_4
  | 5 => band_5
  | 6 => band_6
  | 7 => band_7
  | 8 => band_8
  | 9 => band_9
  | 10 => band_10
  | 11 => band_11
  | 12 => band_12
  | 13 => band_13
  | 14 => band_14
  | 15 => band_15
  | 16 => band_16
  | 17 => band_17
  | 18 => band_18
  | 19 => band_19
  | 20 => band_20
  | 21 => band_21
  | 22 => band_22
  | 23 => band_23
  | 24 => band_24
  | 25 => band_25
  | 26 => band_26
  | i + 27 => band_big i
theorem chk_empty : checkT ⟨[], [], [[]]⟩ = true := by decide +kernel
theorem chk_big (i : ℕ) : checkT (tmOf (i + 27)) = true := by
  have : tmOf (i + 27) = ⟨[], [], [[]]⟩ := rfl
  rw [this]; exact chk_empty
theorem chk_emptyAt (i : ℕ) (h : tmOf i = ⟨[], [], [[]]⟩) : checkT (tmOf i) = true := by
  rw [h]; exact chk_empty
theorem chk_all : ∀ i, checkT (tmOf i) = true
  | 0 => chk_row0
  | 1 => chk_row1
  | 2 => chk_row2
  | 3 => chk_tap0
  | 4 => chk_tap1
  | 5 => chk_tap2
  | 6 => chk_start0
  | 7 => chk_start1
  | 8 => chk_start2
  | 9 => chk_end0
  | 10 => chk_end1
  | 11 => chk_end2
  | 12 => chk_same0
  | 13 => chk_same1
  | 14 => chk_same2
  | 15 => chk_emptyAt 15 rfl
  | 16 => chk_cross01
  | 17 => chk_cross02
  | 18 => chk_cross10
  | 19 => chk_emptyAt 19 rfl
  | 20 => chk_cross12
  | 21 => chk_cross20
  | 22 => chk_cross21
  | 23 => chk_emptyAt 23 rfl
  | 24 => chk_splitA
  | 25 => chk_splitCore
  | 26 => chk_splitB
  | i + 27 => chk_big i

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Band

section S_Solutions_CC_Grid

namespace QECDecodingHardness.AllThree.CC

open Finset

def emb (r c k : ℕ) : Point :=
  (((k / 64 : ℕ) : ℤ) - 4 + 16 * (c : ℤ) + 16 * (r : ℤ),
   ((k % 64 : ℕ) : ℤ) - 40 + 16 * (c : ℤ) - 32 * (r : ℤ))

theorem emb_eq {r c k r' c' k' : ℕ} (h : emb r c k = emb r' c' k') :
    ((k / 64 : ℕ) : ℤ) + 16 * c + 16 * r = ((k' / 64 : ℕ) : ℤ) + 16 * c' + 16 * r' ∧
    ((k % 64 : ℕ) : ℤ) + 16 * c - 32 * r = ((k' % 64 : ℕ) : ℤ) + 16 * c' - 32 * r' := by
  simp only [emb, Prod.mk.injEq] at h; omega

theorem emb_inj {r c k k' : ℕ} (h : emb r c k = emb r c k') : k = k' := by
  have := emb_eq h
  have h1 := Nat.div_add_mod k 64; have h2 := Nat.div_add_mod k' 64
  omega

theorem emb_hv {r c k r' c' k' : ℕ} (h : emb r c k = emb r' c' k') :
    hN k + 48 * c = hN k' + 48 * c' ∧ vN k + 48 * r = vN k' + 48 * r' := by
  have := emb_eq h
  have h1 := Nat.mod_lt k (show 64 > 0 by norm_num)
  have h2 := Nat.mod_lt k' (show 64 > 0 by norm_num)
  unfold hN vN
  omega

theorem emb_nb {d : ℕ} (hd : Valid d) (r c : ℕ) (o : Fin 6) : emb r c (nb d o) = nbP (emb r c d) o := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  fin_cases o <;> simp only [nb, nbP, rA, emb, Prod.mk.injEq] <;> constructor <;> omega

theorem mem_nbs (d k : ℕ) : k ∈ nbs d ↔ ∃ o, k = nb d o := by
  constructor
  · intro h
    simp only [nbs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩]
  · rintro ⟨o, rfl⟩
    fin_cases o <;> simp [nbs, nb]

theorem chk_facts {T : Tm} (h : checkT T = true) : (∀ d ∈ T.defs, Valid d) ∧ T.defs.Nodup := by
  simp only [checkT, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hv, -⟩, hnd⟩, -, -⟩ := h
  exact ⟨fun d hd => (validB_iff d).1 (hv d hd), (ndAux_spec _ _ hnd).1⟩

theorem optMem_iff (o : Option ℕ) (S : ℕ → List ℕ) (k : ℕ) :
    optMem o S k = true ↔ ∃ κ, o = some κ ∧ k ∈ S κ := by
  cases o <;> simp [optMem, memN_iff]

structure BandF (T : Tm) (kd : Kd) : Prop where
  defIn : ∀ d ∈ T.defs, 48 ≤ hN d ∧ hN d < 96 ∧ 64 ≤ vN d ∧ vN d < 112
  pt : ∀ k ∈ NK T, 46 ≤ hN k ∧ hN k ≤ 97 ∧ 62 ≤ vN k ∧ vN k ≤ 113 ∧
     (94 ≤ hN k → ∃ κ, kd.kR = some κ ∧ k ∈ SRK κ) ∧ (hN k ≤ 49 → ∃ κ, kd.kL = some κ ∧ k ∈ SLK κ) ∧
     (110 ≤ vN k → ∃ κ, kd.kT = some κ ∧ k ∈ STK κ) ∧ (vN k ≤ 65 → ∃ κ, kd.kB = some κ ∧ k ∈ SBK κ)
  ports : T.ports = portsOf kd
  iso : ∀ d ∈ T.defs, ∀ u ∈ nbs d, u ∉ T.defs
  pnd : ∀ u ∈ T.ports, u ∉ T.defs
  pseen : ∀ u ∈ T.ports, u ∈ NK T

theorem bandF_of {T : Tm} {kd : Kd} (h : bandT T kd = true) : BandF T kd := by
  simp only [bandT, isoB, Bool.and_eq_true, List.all_eq_true, eqNL_iff, memN_iff,
    Bool.not_eq_true', testBit_pmask, List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩ := h
  refine ⟨fun d hd => ?_, fun k hk => ?_, h3, h4, h5, h6⟩
  · have := h1 d hd
    simp only [defIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
    omega
  · have := h2 k hk
    simp only [bandPt, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true',
      optMem_iff] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := this
    refine ⟨a1, a2, a3, a4, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases a5 with a | a
      · exact absurd (Nat.ble_eq ▸ h : _ = true) (by rw [a]; decide)
      · exact a
    · rcases a6 with a | a
      · exact absurd (Nat.ble_eq ▸ h : _ = true) (by rw [a]; decide)
      · exact a
    · rcases a7 with a | a
      · exact absurd (Nat.ble_eq ▸ h : _ = true) (by rw [a]; decide)
      · exact a
    · rcases a8 with a | a
      · exact absurd (Nat.ble_eq ▸ h : _ = true) (by rw [a]; decide)
      · exact a

structure KindF (κ : ℕ) : Prop where
  srl : ∀ k ∈ SRK κ ++ SLK κ, 66 ≤ vN k ∧ vN k ≤ 109
  stb : ∀ k ∈ STK κ ++ SBK κ, 50 ≤ hN k ∧ hN k ≤ 93
  sr : ∀ k ∈ SRK κ, 1040 ≤ k → k - 1040 ∈ SLK κ → k ∈ rportsK κ
  lr : (lportsK κ).map (· + 1040) = (rportsK κ).reverse
  st : ∀ k ∈ STK κ, 992 ≤ k → k - 992 ∈ SBK κ → k ∈ tportsK κ
  bt : (bportsK κ).map (· + 992) = (tportsK κ).reverse
  lh : ∀ k ∈ lportsK κ, hN k ≤ 49
  rh : ∀ k ∈ rportsK κ, 94 ≤ hN k
  bv : ∀ k ∈ bportsK κ, vN k ≤ 65
  tv : ∀ k ∈ tportsK κ, 110 ≤ vN k
  lrv : ∀ k ∈ lportsK κ ++ rportsK κ, 66 ≤ vN k ∧ vN k ≤ 109
  bth : ∀ k ∈ bportsK κ ++ tportsK κ, 50 ≤ hN k ∧ hN k ≤ 93
  lmod : ∀ k ∈ lportsK κ, k % 64 < 48
  bmod : ∀ k ∈ bportsK κ, 32 ≤ k % 64

theorem kindF (κ : ℕ) : KindF κ := by
  have h := kind_all κ
  simp only [kindB, Bool.and_eq_true, List.all_eq_true, eqNL_iff, memN_iff, Bool.or_eq_true,
    Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq, Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  refine ⟨h1, h2, fun k hk a b => ?_, h4, fun k hk a b => ?_, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · rcases h3 k hk with c | c
    · rcases c with c | c
      · exact absurd (Nat.ble_eq ▸ a : _ = true) (by rw [c]; decide)
      · exact absurd ((memN_iff _ _).2 b) (by rw [c]; decide)
    · exact c
  · rcases h5 k hk with c | c
    · rcases c with c | c
      · exact absurd (Nat.ble_eq ▸ a : _ = true) (by rw [c]; decide)
      · exact absurd ((memN_iff _ _).2 b) (by rw [c]; decide)
    · exact c

theorem mem_portsOf (kd : Kd) (k : ℕ) : k ∈ portsOf kd ↔
    (∃ κ, kd.kL = some κ ∧ k ∈ lportsK κ) ∨ (∃ κ, kd.kR = some κ ∧ k ∈ rportsK κ) ∨
    (∃ κ, kd.kB = some κ ∧ k ∈ bportsK κ) ∨ (∃ κ, kd.kT = some κ ∧ k ∈ tportsK κ) := by
  obtain ⟨a, b, c, d⟩ := kd
  cases a <;> cases b <;> cases c <;> cases d <;> simp [portsOf, or_assoc]

section GridSec
variable {R C : ℕ} {τ : ℕ → ℕ → ℕ}

structure GridHyp (R C : ℕ) (τ : ℕ → ℕ → ℕ) : Prop where
  cH : ∀ r c, r < R → c + 1 < C → (kdOf (τ r c)).kR = (kdOf (τ r (c + 1))).kL
  cV : ∀ r c, r + 1 < R → c < C → (kdOf (τ r c)).kT = (kdOf (τ (r + 1) c)).kB
  bL : ∀ r < R, (kdOf (τ r 0)).kL = none
  bR : ∀ r < R, (kdOf (τ r (C - 1))).kR = none
  bB : ∀ c < C, (kdOf (τ 0 c)).kB = none
  bT : ∀ c < C, (kdOf (τ (R - 1) c)).kT = none

abbrev TT (τ : ℕ → ℕ → ℕ) (r c : ℕ) : Tm := tmOf (τ r c)
abbrev KK (τ : ℕ → ℕ → ℕ) (r c : ℕ) : Kd := kdOf (τ r c)

theorem bandF' (τ : ℕ → ℕ → ℕ) (r c : ℕ) : BandF (TT τ r c) (KK τ r c) := bandF_of (band_all _)

/-- horizontal overlap: `c < c'` -/
theorem overlapR (G : GridHyp R C τ) {r c r' c' k k' : ℕ} (hr : r < R) (hc' : c' < C)
    (hk : k ∈ NK (TT τ r c)) (hk' : k' ∈ NK (TT τ r' c')) (he : emb r c k = emb r' c' k')
    (hlt : c < c') :
    c' = c + 1 ∧ r' = r ∧ k = k' + 1040 ∧ ∃ κ, (KK τ r c).kR = some κ ∧ (KK τ r' c').kL = some κ ∧
      k ∈ rportsK κ ∧ k' ∈ lportsK κ := by
  obtain ⟨e1, e2⟩ := emb_hv he
  obtain ⟨a1, a2, a3, a4, aR, -, -, -⟩ := (bandF' τ r c).pt k hk
  obtain ⟨b1, b2, b3, b4, -, bL, -, -⟩ := (bandF' τ r' c').pt k' hk'
  have hc1 : c' = c + 1 := by omega
  obtain ⟨κ, hκ, hkS⟩ := aR (by omega)
  obtain ⟨κ', hκ', hkS'⟩ := bL (by omega)
  have KF := kindF κ
  have hv := KF.srl k (List.mem_append_left _ hkS)
  have hrr : r' = r := by omega
  subst hc1 hrr
  have : κ' = κ := by
    have := G.cH r' c hr hc'
    simp only [KK] at hκ hκ'
    rw [hκ, hκ'] at this; exact (Option.some.inj this).symm
  subst this
  have ee := emb_eq he
  have hkk : k = k' + 1040 := by
    have h1 := Nat.div_add_mod k 64; have h2 := Nat.div_add_mod k' 64
    push_cast at ee; omega
  refine ⟨rfl, rfl, hkk, κ', hκ, hκ', ?_⟩
  have hrp : k ∈ rportsK κ' := KF.sr k hkS (by omega) (by rw [hkk, Nat.add_sub_cancel]; exact hkS')
  refine ⟨hrp, ?_⟩
  have : k ∈ (lportsK κ').map (· + 1040) := by rw [KF.lr]; exact List.mem_reverse.2 hrp
  obtain ⟨l, hl, hle⟩ := List.mem_map.1 this
  have : l = k' := by omega
  rwa [← this]

/-- vertical overlap: `c = c'`, `r < r'` -/
theorem overlapT (G : GridHyp R C τ) {r c r' c' k k' : ℕ} (hr' : r' < R) (hc : c < C)
    (hk : k ∈ NK (TT τ r c)) (hk' : k' ∈ NK (TT τ r' c')) (he : emb r c k = emb r' c' k')
    (hcc : c = c') (hlt : r < r') :
    r' = r + 1 ∧ k = k' + 992 ∧ ∃ κ, (KK τ r c).kT = some κ ∧ (KK τ r' c').kB = some κ ∧
      k ∈ tportsK κ ∧ k' ∈ bportsK κ := by
  subst hcc
  obtain ⟨e1, e2⟩ := emb_hv he
  obtain ⟨a1, a2, a3, a4, -, -, aT, -⟩ := (bandF' τ r c).pt k hk
  obtain ⟨b1, b2, b3, b4, -, -, -, bB⟩ := (bandF' τ r' c).pt k' hk'
  have hr1 : r' = r + 1 := by omega
  obtain ⟨κ, hκ, hkS⟩ := aT (by omega)
  obtain ⟨κ', hκ', hkS'⟩ := bB (by omega)
  have KF := kindF κ
  subst hr1
  have : κ' = κ := by
    have := G.cV r c hr' hc
    simp only [KK] at hκ hκ'
    rw [hκ, hκ'] at this; exact (Option.some.inj this).symm
  subst this
  have ee := emb_eq he
  have hkk : k = k' + 992 := by
    have h1 := Nat.div_add_mod k 64; have h2 := Nat.div_add_mod k' 64
    push_cast at ee; omega
  refine ⟨rfl, hkk, κ', hκ, hκ', ?_⟩
  have htp : k ∈ tportsK κ' := KF.st k hkS (by omega) (by rw [hkk, Nat.add_sub_cancel]; exact hkS')
  refine ⟨htp, ?_⟩
  have : k ∈ (bportsK κ').map (· + 992) := by rw [KF.bt]; exact List.mem_reverse.2 htp
  obtain ⟨l, hl, hle⟩ := List.mem_map.1 this
  have : l = k' := by omega
  rwa [← this]

end GridSec

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Grid

section S_Solutions_CC_Grid2

namespace QECDecodingHardness.AllThree.CC

open Finset

theorem card_filter_map_toFinset {α β : Type} [DecidableEq β] (l : List α) (f : α → β)
    (hf : Function.Injective f) (hl : l.Nodup) (P : β → Prop) [DecidablePred P] :
    ((l.map f).toFinset.filter P).card = l.countP (fun a => decide (P (f a))) := by
  rw [List.filter_toFinset, List.toFinset_card_of_nodup ((hl.map hf).filter _),
    ← List.countP_eq_length_filter, List.countP_map]
  rfl

theorem inE_emb {d : ℕ} (hd : Valid d) (r c u : ℕ) (o : Fin 6) :
    inE (emb r c u) (emb r c d) o ↔ inEK u d o = true := by
  simp only [inE, inEK, ← emb_nb hd, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (emb_inj h)
    · exact Or.inr (emb_inj h)
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

section GridSec2
variable {R C : ℕ} {τ : ℕ → ℕ → ℕ}

def cellsG (R C : ℕ) : Finset (ℕ × ℕ) := range R ×ˢ range C
def DcG (τ : ℕ → ℕ → ℕ) (j : ℕ × ℕ) : Finset Point := ((TT τ j.1 j.2).defs.map (emb j.1 j.2)).toFinset
def PcG (τ : ℕ → ℕ → ℕ) (j : ℕ × ℕ) : Finset Point := ((TT τ j.1 j.2).ports.map (emb j.1 j.2)).toFinset

theorem chkF (τ : ℕ → ℕ → ℕ) (r c : ℕ) : (∀ d ∈ (TT τ r c).defs, Valid d) ∧ (TT τ r c).defs.Nodup :=
  chk_facts (chk_all _)

theorem seenG (τ : ℕ → ℕ → ℕ) (r c : ℕ) (u : Point) :
    Seen (DcG τ) (r, c) u ↔ ∃ k ∈ NK (TT τ r c), u = emb r c k := by
  have hv := (chkF τ r c).1
  simp only [Seen, DcG, List.mem_toFinset, List.mem_map, NK, List.mem_append, List.mem_flatMap,
    mem_nbs]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, o, rfl⟩)
    · exact ⟨k, Or.inl hk, rfl⟩
    · exact ⟨nb d o, Or.inr ⟨d, hd, o, rfl⟩, (emb_nb (hv d hd) r c o).symm⟩
  · rintro ⟨k, hk | ⟨d, hd, o, rfl⟩, rfl⟩
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨_, ⟨d, hd, rfl⟩, o, emb_nb (hv d hd) r c o⟩

theorem memPcG (τ : ℕ → ℕ → ℕ) (r c : ℕ) (u : Point) :
    u ∈ PcG τ (r, c) ↔ ∃ k ∈ (TT τ r c).ports, u = emb r c k := by
  simp only [PcG, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

theorem port_of (τ : ℕ → ℕ → ℕ) (r c k : ℕ)
    (h : (∃ κ, (KK τ r c).kL = some κ ∧ k ∈ lportsK κ) ∨ (∃ κ, (KK τ r c).kR = some κ ∧ k ∈ rportsK κ) ∨
      (∃ κ, (KK τ r c).kB = some κ ∧ k ∈ bportsK κ) ∨ (∃ κ, (KK τ r c).kT = some κ ∧ k ∈ tportsK κ)) :
    emb r c k ∈ PcG τ (r, c) := by
  rw [memPcG]
  refine ⟨k, ?_, rfl⟩
  rw [(bandF' τ r c).ports, mem_portsOf]
  exact h

theorem glueHyp (G : GridHyp R C τ) : GlueHyp (cellsG R C) (DcG τ) (PcG τ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, c⟩ hj ⟨r', c'⟩ hj' hne u hs hs'
    simp only [cellsG, mem_product, mem_range] at hj hj'
    obtain ⟨k, hk, rfl⟩ := (seenG τ r c u).1 hs
    obtain ⟨k', hk', he⟩ := (seenG τ r' c' _).1 hs'
    rcases lt_trichotomy c c' with hlt | heq | hgt
    · obtain ⟨-, rfl, -, κ, h1, h2, h3, h4⟩ := overlapR G hj.1 hj'.2 hk hk' he hlt
      refine ⟨port_of τ _ _ _ (Or.inr (Or.inl ⟨κ, h1, h3⟩)), ?_⟩
      rw [he]; exact port_of τ _ _ _ (Or.inl ⟨κ, h2, h4⟩)
    · rcases lt_trichotomy r r' with hr | hr | hr
      · obtain ⟨-, -, κ, h1, h2, h3, h4⟩ := overlapT G hj'.1 hj.2 hk hk' he heq hr
        refine ⟨port_of τ _ _ _ (Or.inr (Or.inr (Or.inr ⟨κ, h1, h3⟩))), ?_⟩
        rw [he]; exact port_of τ _ _ _ (Or.inr (Or.inr (Or.inl ⟨κ, h2, h4⟩)))
      · exact absurd (by rw [hr, heq]) hne
      · obtain ⟨-, -, κ, h1, h2, h3, h4⟩ := overlapT G hj.1 hj'.2 hk' hk he.symm heq.symm hr
        refine ⟨port_of τ _ _ _ (Or.inr (Or.inr (Or.inl ⟨κ, h2, h4⟩))), ?_⟩
        rw [he]; exact port_of τ _ _ _ (Or.inr (Or.inr (Or.inr ⟨κ, h1, h3⟩)))
    · obtain ⟨-, rfl, -, κ, h1, h2, h3, h4⟩ := overlapR G hj'.1 hj.2 hk' hk he.symm hgt
      refine ⟨port_of τ _ _ _ (Or.inl ⟨κ, h2, h4⟩), ?_⟩
      rw [he]; exact port_of τ _ _ _ (Or.inr (Or.inl ⟨κ, h1, h3⟩))
  · rintro ⟨r, c⟩ - u hu hd
    obtain ⟨k, hk, rfl⟩ := (memPcG τ r c u).1 hu
    simp only [DcG, List.mem_toFinset, List.mem_map] at hd
    obtain ⟨d, hd, he⟩ := hd
    rw [emb_inj he] at hd
    exact (bandF' τ r c).pnd k hk hd
  · rintro ⟨r, c⟩ hj u hu
    simp only [cellsG, mem_product, mem_range] at hj
    obtain ⟨k, hk, rfl⟩ := (memPcG τ r c u).1 hu
    have BF := bandF' τ r c
    obtain ⟨a1, a2, a3, a4, -⟩ := BF.pt k (BF.pseen k hk)
    -- uniqueness helper: any cell having this port is within distance one
    have huq : ∀ i ∈ cellsG R C, emb r c k ∈ PcG τ i →
        ∃ k'', hN k + 48 * c = hN k'' + 48 * i.2 ∧ vN k + 48 * r = vN k'' + 48 * i.1 ∧
          46 ≤ hN k'' ∧ hN k'' ≤ 97 ∧ 62 ≤ vN k'' ∧ vN k'' ≤ 113 := by
      rintro ⟨ri, ci⟩ - hi
      obtain ⟨k'', hk'', he⟩ := (memPcG τ ri ci _).1 hi
      obtain ⟨b1, b2, b3, b4, -⟩ := (bandF' τ ri ci).pt k'' ((bandF' τ ri ci).pseen k'' hk'')
      obtain ⟨e1, e2⟩ := emb_hv he
      exact ⟨k'', e1, e2, b1, b2, b3, b4⟩
    rw [BF.ports, mem_portsOf] at hk
    rcases hk with ⟨κ, hκ, hkp⟩ | ⟨κ, hκ, hkp⟩ | ⟨κ, hκ, hkp⟩ | ⟨κ, hκ, hkp⟩
    · -- left port
      have KF := kindF κ
      obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := by
        rcases c with _ | c0
        · rw [G.bL r hj.1] at hκ; exact absurd hκ (by simp)
        · exact ⟨c0, rfl⟩
      have hR : (KK τ r c0).kR = some κ := by rw [G.cH r c0 hj.1 hj.2]; exact hκ
      have hmem : k + 1040 ∈ rportsK κ := by
        rw [← List.mem_reverse, ← KF.lr]; exact List.mem_map.2 ⟨k, hkp, rfl⟩
      have hlm := KF.lmod k hkp
      have hlh := KF.lh k hkp
      have hlv := KF.lrv k (List.mem_append_left _ hkp)
      have heq : emb r (c0 + 1) k = emb r c0 (k + 1040) := by
        simp only [emb, Prod.mk.injEq]; constructor <;> omega
      refine ⟨(r, c0), by simp [cellsG]; omega, by simp, ?_, ?_⟩
      · rw [heq]; exact port_of τ _ _ _ (Or.inr (Or.inl ⟨κ, hR, hmem⟩))
      · intro i hi hpi
        obtain ⟨k'', e1, e2, b1, b2, b3, b4⟩ := huq i hi hpi
        obtain ⟨ri, ci⟩ := i
        simp only [Prod.mk.injEq] at e1 e2 ⊢
        omega
    · -- right port
      have KF := kindF κ
      have hc1 : c + 1 < C := by
        by_contra hcon
        have : c = C - 1 := by omega
        rw [this, G.bR r hj.1] at hκ; exact absurd hκ (by simp)
      have hL : (KK τ r (c + 1)).kL = some κ := by rw [← G.cH r c hj.1 hc1]; exact hκ
      have : k ∈ (lportsK κ).map (· + 1040) := by rw [KF.lr]; exact List.mem_reverse.2 hkp
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 this
      have hlm := KF.lmod l hl
      have hlh := KF.rh _ hkp
      have hlv := KF.lrv _ (List.mem_append_right _ hkp)
      have heq : emb r c (l + 1040) = emb r (c + 1) l := by
        simp only [emb, Prod.mk.injEq]; push_cast; constructor <;> omega
      refine ⟨(r, c + 1), by simp [cellsG]; omega, by simp, ?_, ?_⟩
      · rw [heq]; exact port_of τ _ _ _ (Or.inl ⟨κ, hL, hl⟩)
      · intro i hi hpi
        obtain ⟨k'', e1, e2, b1, b2, b3, b4⟩ := huq i hi hpi
        obtain ⟨ri, ci⟩ := i
        simp only [Prod.mk.injEq] at e1 e2 ⊢
        omega
    · -- bottom port
      have KF := kindF κ
      obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := by
        rcases r with _ | r0
        · rw [G.bB c hj.2] at hκ; exact absurd hκ (by simp)
        · exact ⟨r0, rfl⟩
      have hT : (KK τ r0 c).kT = some κ := by rw [G.cV r0 c hj.1 hj.2]; exact hκ
      have hmem : k + 992 ∈ tportsK κ := by
        rw [← List.mem_reverse, ← KF.bt]; exact List.mem_map.2 ⟨k, hkp, rfl⟩
      have hlm := KF.bmod k hkp
      have hlh := KF.bv k hkp
      have hlv := KF.bth k (List.mem_append_left _ hkp)
      have heq : emb (r0 + 1) c k = emb r0 c (k + 992) := by
        simp only [emb, Prod.mk.injEq]; push_cast; constructor <;> omega
      refine ⟨(r0, c), by simp [cellsG]; omega, by simp, ?_, ?_⟩
      · rw [heq]; exact port_of τ _ _ _ (Or.inr (Or.inr (Or.inr ⟨κ, hT, hmem⟩)))
      · intro i hi hpi
        obtain ⟨k'', e1, e2, b1, b2, b3, b4⟩ := huq i hi hpi
        obtain ⟨ri, ci⟩ := i
        simp only [Prod.mk.injEq] at e1 e2 ⊢
        omega
    · -- top port
      have KF := kindF κ
      have hr1 : r + 1 < R := by
        by_contra hcon
        have : r = R - 1 := by omega
        rw [this, G.bT c hj.2] at hκ; exact absurd hκ (by simp)
      have hB : (KK τ (r + 1) c).kB = some κ := by rw [← G.cV r c hr1 hj.2]; exact hκ
      have : k ∈ (bportsK κ).map (· + 992) := by rw [KF.bt]; exact List.mem_reverse.2 hkp
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 this
      have hlm := KF.bmod l hl
      have hlh := KF.tv _ hkp
      have hlv := KF.bth _ (List.mem_append_right _ hkp)
      have heq : emb r c (l + 992) = emb (r + 1) c l := by
        simp only [emb, Prod.mk.injEq]; push_cast; constructor <;> omega
      refine ⟨(r + 1, c), by simp [cellsG]; omega, by simp, ?_, ?_⟩
      · rw [heq]; exact port_of τ _ _ _ (Or.inr (Or.inr (Or.inl ⟨κ, hB, hl⟩)))
      · intro i hi hpi
        obtain ⟨k'', e1, e2, b1, b2, b3, b4⟩ := huq i hi hpi
        obtain ⟨ri, ci⟩ := i
        simp only [Prod.mk.injEq] at e1 e2 ⊢
        omega

end GridSec2

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Grid2

section S_Solutions_CC_Sem

namespace QECDecodingHardness.AllThree.CC

/-- semantic relation of each template on (left, right, bottom, top) bits -/
def semB (i : ℕ) (l r b t : Bool) : Bool :=
  if i < 3 then l == r
  else if i < 6 then (b && !l && r) || (!b && l == r)
  else if i < 9 then !r
  else if i < 12 then l
  else if i = 15 ∨ i = 19 ∨ i = 23 then true
  else if i < 24 then (l == r) && (b == t)
  else if i = 24 then r == t
  else if i = 25 then (l == r) && (r == t)
  else if i = 26 then l == t
  else true

def nS (o : Option ℕ) : ℕ := if o.isSome then 2 else 0

def lkey (kd : Kd) : ℕ := match kd.kL with | some κ => (lportsK κ).getD 1 0 | none => 0
def rkey (kd : Kd) : ℕ := match kd.kR with | some κ => (rportsK κ).getD 0 0 | none => 0
def bkey (kd : Kd) : ℕ := match kd.kB with | some κ => (bportsK κ).getD 1 0 | none => 0
def tkey (kd : Kd) : ℕ := match kd.kT with | some κ => (tportsK κ).getD 0 0 | none => 0

def pR (kd : Kd) : ℕ := nS kd.kL
def pB (kd : Kd) : ℕ := nS kd.kL + nS kd.kR + 1
def pT (kd : Kd) : ℕ := nS kd.kL + nS kd.kR + nS kd.kB

def posOK (i : ℕ) : Bool :=
  let kd := kdOf i
  let P := (tmOf i).ports
  (kd.kL.isNone || (Nat.blt 1 P.length && Nat.beq (P.getD 1 0) (lkey kd))) &&
  (kd.kR.isNone || (Nat.blt (pR kd) P.length && Nat.beq (P.getD (pR kd) 0) (rkey kd))) &&
  (kd.kB.isNone || (Nat.blt (pB kd) P.length && Nat.beq (P.getD (pB kd) 0) (bkey kd))) &&
  (kd.kT.isNone || (Nat.blt (pT kd) P.length && Nat.beq (P.getD (pT kd) 0) (tkey kd)))

def fwdOK (i : ℕ) : Bool :=
  (tmOf i).ach.all (fun v => semB i (v.getD 1 false) (v.getD (pR (kdOf i)) false)
    (v.getD (pB (kdOf i)) false) (v.getD (pT (kdOf i)) false)) && posOK i

def sideBit (x y z w : Bool) (k : ℕ) : Bool :=
  if hN k ≤ 49 then x else if 94 ≤ hN k then y else if vN k ≤ 65 then z else w

def allB4 (p : Bool → Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun x => [false, true].all fun y => [false, true].all fun z =>
    [false, true].all fun w => p x y z w

theorem allB4_spec {p : Bool → Bool → Bool → Bool → Bool} (h : allB4 p = true) (x y z w : Bool) :
    p x y z w = true := by
  simp only [allB4, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h x (by cases x <;> simp) y (by cases y <;> simp) z (by cases z <;> simp) w (by cases w <;> simp)

def bwdOK (i : ℕ) : Bool :=
  allB4 fun x y z w => !semB i x y z w || memBL ((tmOf i).ports.map (sideBit x y z w)) (tmOf i).ach

def okK : Option ℕ → Bool
  | none => true
  | some κ => Nat.blt κ 3

def kdOK (i : ℕ) : Bool :=
  okK (kdOf i).kL && okK (kdOf i).kR && okK (kdOf i).kB && okK (kdOf i).kT

def kind2B (κ : ℕ) : Bool :=
  Nat.beq ((lportsK κ).getD 1 0 + 1040) ((rportsK κ).getD 0 0) &&
  Nat.beq ((bportsK κ).getD 1 0 + 992) ((tportsK κ).getD 0 0) &&
  memN ((lportsK κ).getD 1 0) (lportsK κ) && memN ((rportsK κ).getD 0 0) (rportsK κ) &&
  memN ((bportsK κ).getD 1 0) (bportsK κ) && memN ((tportsK κ).getD 0 0) (tportsK κ)

theorem kind2_0 : kind2B 0 = true := by decide +kernel
theorem kind2_1 : kind2B 1 = true := by decide +kernel
theorem kind2_2 : kind2B 2 = true := by decide +kernel

theorem semB_big (i : ℕ) (l r b t : Bool) : semB (i + 27) l r b t = true := by
  unfold semB; split_ifs <;> first | omega | rfl

theorem fwdOK_0 : fwdOK 0 = true := by decide +kernel
theorem fwdOK_1 : fwdOK 1 = true := by decide +kernel
theorem fwdOK_2 : fwdOK 2 = true := by decide +kernel
theorem fwdOK_3 : fwdOK 3 = true := by decide +kernel
theorem fwdOK_4 : fwdOK 4 = true := by decide +kernel
theorem fwdOK_5 : fwdOK 5 = true := by decide +kernel
theorem fwdOK_6 : fwdOK 6 = true := by decide +kernel
theorem fwdOK_7 : fwdOK 7 = true := by decide +kernel
theorem fwdOK_8 : fwdOK 8 = true := by decide +kernel
theorem fwdOK_9 : fwdOK 9 = true := by decide +kernel
theorem fwdOK_10 : fwdOK 10 = true := by decide +kernel
theorem fwdOK_11 : fwdOK 11 = true := by decide +kernel
theorem fwdOK_12 : fwdOK 12 = true := by decide +kernel
theorem fwdOK_13 : fwdOK 13 = true := by decide +kernel
theorem fwdOK_14 : fwdOK 14 = true := by decide +kernel
theorem fwdOK_15 : fwdOK 15 = true := by decide +kernel
theorem fwdOK_16 : fwdOK 16 = true := by decide +kernel
theorem fwdOK_17 : fwdOK 17 = true := by decide +kernel
theorem fwdOK_18 : fwdOK 18 = true := by decide +kernel
theorem fwdOK_19 : fwdOK 19 = true := by decide +kernel
theorem fwdOK_20 : fwdOK 20 = true := by decide +kernel
theorem fwdOK_21 : fwdOK 21 = true := by decide +kernel
theorem fwdOK_22 : fwdOK 22 = true := by decide +kernel
theorem fwdOK_23 : fwdOK 23 = true := by decide +kernel
theorem fwdOK_24 : fwdOK 24 = true := by decide +kernel
theorem fwdOK_25 : fwdOK 25 = true := by decide +kernel
theorem fwdOK_26 : fwdOK 26 = true := by decide +kernel
theorem fwdOK_all : ∀ i, fwdOK i = true
  | 0 => fwdOK_0
  | 1 => fwdOK_1
  | 2 => fwdOK_2
  | 3 => fwdOK_3
  | 4 => fwdOK_4
  | 5 => fwdOK_5
  | 6 => fwdOK_6
  | 7 => fwdOK_7
  | 8 => fwdOK_8
  | 9 => fwdOK_9
  | 10 => fwdOK_10
  | 11 => fwdOK_11
  | 12 => fwdOK_12
  | 13 => fwdOK_13
  | 14 => fwdOK_14
  | 15 => fwdOK_15
  | 16 => fwdOK_16
  | 17 => fwdOK_17
  | 18 => fwdOK_18
  | 19 => fwdOK_19
  | 20 => fwdOK_20
  | 21 => fwdOK_21
  | 22 => fwdOK_22
  | 23 => fwdOK_23
  | 24 => fwdOK_24
  | 25 => fwdOK_25
  | 26 => fwdOK_26
  | i + 27 => by
    have e1 : tmOf (i + 27) = ⟨[], [], [[]]⟩ := rfl
    have e2 : kdOf (i + 27) = ⟨none, none, none, none⟩ := rfl
    unfold fwdOK posOK; rw [e1, e2]; simp [semB_big]
theorem bwdOK_0 : bwdOK 0 = true := by decide +kernel
theorem bwdOK_1 : bwdOK 1 = true := by decide +kernel
theorem bwdOK_2 : bwdOK 2 = true := by decide +kernel
theorem bwdOK_3 : bwdOK 3 = true := by decide +kernel
theorem bwdOK_4 : bwdOK 4 = true := by decide +kernel
theorem bwdOK_5 : bwdOK 5 = true := by decide +kernel
theorem bwdOK_6 : bwdOK 6 = true := by decide +kernel
theorem bwdOK_7 : bwdOK 7 = true := by decide +kernel
theorem bwdOK_8 : bwdOK 8 = true := by decide +kernel
theorem bwdOK_9 : bwdOK 9 = true := by decide +kernel
theorem bwdOK_10 : bwdOK 10 = true := by decide +kernel
theorem bwdOK_11 : bwdOK 11 = true := by decide +kernel
theorem bwdOK_12 : bwdOK 12 = true := by decide +kernel
theorem bwdOK_13 : bwdOK 13 = true := by decide +kernel
theorem bwdOK_14 : bwdOK 14 = true := by decide +kernel
theorem bwdOK_15 : bwdOK 15 = true := by decide +kernel
theorem bwdOK_16 : bwdOK 16 = true := by decide +kernel
theorem bwdOK_17 : bwdOK 17 = true := by decide +kernel
theorem bwdOK_18 : bwdOK 18 = true := by decide +kernel
theorem bwdOK_19 : bwdOK 19 = true := by decide +kernel
theorem bwdOK_20 : bwdOK 20 = true := by decide +kernel
theorem bwdOK_21 : bwdOK 21 = true := by decide +kernel
theorem bwdOK_22 : bwdOK 22 = true := by decide +kernel
theorem bwdOK_23 : bwdOK 23 = true := by decide +kernel
theorem bwdOK_24 : bwdOK 24 = true := by decide +kernel
theorem bwdOK_25 : bwdOK 25 = true := by decide +kernel
theorem bwdOK_26 : bwdOK 26 = true := by decide +kernel
theorem bwdOK_all : ∀ i, bwdOK i = true
  | 0 => bwdOK_0
  | 1 => bwdOK_1
  | 2 => bwdOK_2
  | 3 => bwdOK_3
  | 4 => bwdOK_4
  | 5 => bwdOK_5
  | 6 => bwdOK_6
  | 7 => bwdOK_7
  | 8 => bwdOK_8
  | 9 => bwdOK_9
  | 10 => bwdOK_10
  | 11 => bwdOK_11
  | 12 => bwdOK_12
  | 13 => bwdOK_13
  | 14 => bwdOK_14
  | 15 => bwdOK_15
  | 16 => bwdOK_16
  | 17 => bwdOK_17
  | 18 => bwdOK_18
  | 19 => bwdOK_19
  | 20 => bwdOK_20
  | 21 => bwdOK_21
  | 22 => bwdOK_22
  | 23 => bwdOK_23
  | 24 => bwdOK_24
  | 25 => bwdOK_25
  | 26 => bwdOK_26
  | i + 27 => by
    have e1 : tmOf (i + 27) = ⟨[], [], [[]]⟩ := rfl
    have e2 : kdOf (i + 27) = ⟨none, none, none, none⟩ := rfl
    unfold bwdOK; rw [e1]; simp [allB4, semB_big, memBL, eqBL]
theorem kdOK_0 : kdOK 0 = true := by decide +kernel
theorem kdOK_1 : kdOK 1 = true := by decide +kernel
theorem kdOK_2 : kdOK 2 = true := by decide +kernel
theorem kdOK_3 : kdOK 3 = true := by decide +kernel
theorem kdOK_4 : kdOK 4 = true := by decide +kernel
theorem kdOK_5 : kdOK 5 = true := by decide +kernel
theorem kdOK_6 : kdOK 6 = true := by decide +kernel
theorem kdOK_7 : kdOK 7 = true := by decide +kernel
theorem kdOK_8 : kdOK 8 = true := by decide +kernel
theorem kdOK_9 : kdOK 9 = true := by decide +kernel
theorem kdOK_10 : kdOK 10 = true := by decide +kernel
theorem kdOK_11 : kdOK 11 = true := by decide +kernel
theorem kdOK_12 : kdOK 12 = true := by decide +kernel
theorem kdOK_13 : kdOK 13 = true := by decide +kernel
theorem kdOK_14 : kdOK 14 = true := by decide +kernel
theorem kdOK_15 : kdOK 15 = true := by decide +kernel
theorem kdOK_16 : kdOK 16 = true := by decide +kernel
theorem kdOK_17 : kdOK 17 = true := by decide +kernel
theorem kdOK_18 : kdOK 18 = true := by decide +kernel
theorem kdOK_19 : kdOK 19 = true := by decide +kernel
theorem kdOK_20 : kdOK 20 = true := by decide +kernel
theorem kdOK_21 : kdOK 21 = true := by decide +kernel
theorem kdOK_22 : kdOK 22 = true := by decide +kernel
theorem kdOK_23 : kdOK 23 = true := by decide +kernel
theorem kdOK_24 : kdOK 24 = true := by decide +kernel
theorem kdOK_25 : kdOK 25 = true := by decide +kernel
theorem kdOK_26 : kdOK 26 = true := by decide +kernel
theorem kdOK_all : ∀ i, kdOK i = true
  | 0 => kdOK_0
  | 1 => kdOK_1
  | 2 => kdOK_2
  | 3 => kdOK_3
  | 4 => kdOK_4
  | 5 => kdOK_5
  | 6 => kdOK_6
  | 7 => kdOK_7
  | 8 => kdOK_8
  | 9 => kdOK_9
  | 10 => kdOK_10
  | 11 => kdOK_11
  | 12 => kdOK_12
  | 13 => kdOK_13
  | 14 => kdOK_14
  | 15 => kdOK_15
  | 16 => kdOK_16
  | 17 => kdOK_17
  | 18 => kdOK_18
  | 19 => kdOK_19
  | 20 => kdOK_20
  | 21 => kdOK_21
  | 22 => kdOK_22
  | 23 => kdOK_23
  | 24 => kdOK_24
  | 25 => kdOK_25
  | 26 => kdOK_26
  | i + 27 => by
    have e1 : tmOf (i + 27) = ⟨[], [], [[]]⟩ := rfl
    have e2 : kdOf (i + 27) = ⟨none, none, none, none⟩ := rfl
    unfold kdOK; rw [e2]; rfl

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Sem

section S_Solutions_CC_Edge

namespace QECDecodingHardness.AllThree.CC

open Finset

def SemCell (i : ℕ) (l r b t : Bool) : Prop :=
  ∃ l' r' b' t', semB i l' r' b' t' = true ∧ ((kdOf i).kL.isSome → l' = l) ∧
    ((kdOf i).kR.isSome → r' = r) ∧ ((kdOf i).kB.isSome → b' = b) ∧ ((kdOf i).kT.isSome → t' = t)

theorem SemCell.congr {i : ℕ} {l r b t l2 r2 b2 t2 : Bool} (h : SemCell i l r b t)
    (hl : (kdOf i).kL.isSome → l = l2) (hr : (kdOf i).kR.isSome → r = r2)
    (hb : (kdOf i).kB.isSome → b = b2) (ht : (kdOf i).kT.isSome → t = t2) :
    SemCell i l2 r2 b2 t2 := by
  obtain ⟨l', r', b', t', hs, h1, h2, h3, h4⟩ := h
  exact ⟨l', r', b', t', hs, fun x => (h1 x).trans (hl x), fun x => (h2 x).trans (hr x),
    fun x => (h3 x).trans (hb x), fun x => (h4 x).trans (ht x)⟩

theorem semCell_of {i : ℕ} {l r b t : Bool} (h : semB i l r b t = true) : SemCell i l r b t :=
  ⟨l, r, b, t, h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem getD_map_lt {l : List ℕ} {n : ℕ} (f : ℕ → Bool) (h : n < l.length) :
    (l.map f).getD n false = f (l.getD n 0) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem cell_fwd (i : ℕ) (f : ℕ → Bool) (h : (tmOf i).ports.map f ∈ (tmOf i).ach) :
    SemCell i (f (lkey (kdOf i))) (f (rkey (kdOf i))) (f (bkey (kdOf i))) (f (tkey (kdOf i))) := by
  have h1 := fwdOK_all i
  simp only [fwdOK, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨hA, hP⟩ := h1
  have hs := hA _ h
  unfold posOK at hP
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at hP
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := hP
  refine ⟨_, _, _, _, hs, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · rcases p1 with p | ⟨p, q⟩
    · simp [Option.isNone_iff_eq_none] at p; simp [p] at hk
    · rw [getD_map_lt f p, q]
  · rcases p2 with p | ⟨p, q⟩
    · simp [Option.isNone_iff_eq_none] at p; simp [p] at hk
    · rw [getD_map_lt f p, q]
  · rcases p3 with p | ⟨p, q⟩
    · simp [Option.isNone_iff_eq_none] at p; simp [p] at hk
    · rw [getD_map_lt f p, q]
  · rcases p4 with p | ⟨p, q⟩
    · simp [Option.isNone_iff_eq_none] at p; simp [p] at hk
    · rw [getD_map_lt f p, q]

theorem cell_bwd (i : ℕ) (x y z w : Bool) (h : semB i x y z w = true) :
    (tmOf i).ports.map (sideBit x y z w) ∈ (tmOf i).ach := by
  have := allB4_spec (bwdOK_all i) x y z w
  simp only [h, Bool.not_true, Bool.false_or] at this
  exact (memBL_iff _ _).1 this

def encK (r c : ℕ) (p : Point) : ℕ :=
  ((p.1 - 16 * (c : ℤ) - 16 * (r : ℤ) + 4) * 64 + (p.2 - 16 * (c : ℤ) + 32 * (r : ℤ) + 40)).toNat

theorem encK_emb (r c k : ℕ) : encK r c (emb r c k) = k := by
  unfold encK emb
  have := Nat.div_add_mod k 64
  omega

section Cell
variable (τ : ℕ → ℕ → ℕ)

theorem cntj_emb (r c u : ℕ) (ch : Point → Fin 6) :
    cntj (DcG τ) ch (r, c) (emb r c u) = cntK (TT τ r c).defs (ch ∘ emb r c) u := by
  obtain ⟨hv, hnd⟩ := chkF τ r c
  unfold cntj DcG
  rw [card_filter_map_toFinset _ _ (fun a b h => emb_inj h) hnd]
  unfold cntK
  apply List.countP_congr
  intro d hd
  simp only [decide_eq_true_eq, Function.comp, inE_emb (hv d hd)]

theorem cntj_out (r c : ℕ) (ch : Point → Fin 6) (u : Point) (hu : ∀ k, u ≠ emb r c k) :
    cntj (DcG τ) ch (r, c) u = 0 := by
  obtain ⟨hv, -⟩ := chkF τ r c
  unfold cntj DcG
  rw [card_eq_zero, filter_eq_empty_iff]
  intro d hd h
  simp only [List.mem_toFinset, List.mem_map] at hd
  obtain ⟨d', hd', rfl⟩ := hd
  obtain ⟨o, ho⟩ := inE_nb _ _ _ h
  rw [← emb_nb (hv d' hd')] at ho
  exact hu _ ho

theorem modbeq (x : ℕ) : (x % 2 == 1) = true ↔ Odd x := by
  rw [beq_iff_eq, Nat.odd_iff]

theorem cell_iff (r c : ℕ) (s : Point → Bool) :
    (∃ ch, LOKj (DcG τ) (PcG τ) ch (r, c) s) ↔
      (TT τ r c).ports.map (s ∘ emb r c) ∈ (TT τ r c).ach := by
  rw [← checkT_iff _ (chk_all _)]
  have hP : ∀ u, emb r c u ∈ PcG τ (r, c) ↔ u ∈ (TT τ r c).ports := by
    intro u; rw [memPcG]
    constructor
    · rintro ⟨k, hk, he⟩; rw [emb_inj he]; exact hk
    · intro h; exact ⟨u, h, rfl⟩
  constructor
  · rintro ⟨ch, hch⟩
    refine ⟨ch ∘ emb r c, fun u => ?_⟩
    have := hch (emb r c u)
    rw [cntj_emb, hP] at this
    rw [Bool.eq_iff_iff, modbeq, this, Bool.and_eq_true, List.contains_iff_mem]
    rfl
  · rintro ⟨chK, hch⟩
    refine ⟨fun p => chK (encK r c p), fun u => ?_⟩
    have hcomp : (fun p => chK (encK r c p)) ∘ emb r c = chK := by
      funext k; simp [encK_emb]
    by_cases hu : ∃ k, u = emb r c k
    · obtain ⟨k, rfl⟩ := hu
      rw [cntj_emb, hcomp, hP]
      have := hch k
      rw [Bool.eq_iff_iff, modbeq, Bool.and_eq_true, List.contains_iff_mem] at this
      exact this
    · push_neg at hu
      rw [cntj_out τ r c _ u hu]
      simp only [Nat.not_odd_zero, false_iff, not_and]
      intro hp
      obtain ⟨k, -, rfl⟩ := (memPcG τ r c u).1 hp
      exact absurd rfl (hu k)

end Cell

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Edge

section S_Solutions_CC_Edge2

namespace QECDecodingHardness.AllThree.CC

open Finset

section G
variable {R C : ℕ} {τ : ℕ → ℕ → ℕ}

theorem kd_lt {i : ℕ} :
    (∀ κ, (kdOf i).kL = some κ → κ < 3) ∧ (∀ κ, (kdOf i).kR = some κ → κ < 3) ∧
    (∀ κ, (kdOf i).kB = some κ → κ < 3) ∧ (∀ κ, (kdOf i).kT = some κ → κ < 3) := by
  have h := kdOK_all i
  simp only [kdOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun κ e => ?_, fun κ e => ?_, fun κ e => ?_, fun κ e => ?_⟩
  · rw [e] at h1; simpa [okK] using h1
  · rw [e] at h2; simpa [okK] using h2
  · rw [e] at h3; simpa [okK] using h3
  · rw [e] at h4; simpa [okK] using h4

theorem kind2 {κ : ℕ} (h : κ < 3) : kind2B κ = true := by
  interval_cases κ
  exacts [kind2_0, kind2_1, kind2_2]

theorem kind2F {κ : ℕ} (h : κ < 3) :
    (lportsK κ).getD 1 0 + 1040 = (rportsK κ).getD 0 0 ∧
    (bportsK κ).getD 1 0 + 992 = (tportsK κ).getD 0 0 ∧
    (lportsK κ).getD 1 0 ∈ lportsK κ ∧ (rportsK κ).getD 0 0 ∈ rportsK κ ∧
    (bportsK κ).getD 1 0 ∈ bportsK κ ∧ (tportsK κ).getD 0 0 ∈ tportsK κ := by
  have := kind2 h
  simp only [kind2B, Bool.and_eq_true, Nat.beq_eq, memN_iff] at this
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := this
  exact ⟨a, b, c, d, e, f⟩

theorem grid_fwd (G : GridHyp R C τ)
    (h : ∃ ch : Point → Fin 6, ∀ u, Even (((cellsG R C).biUnion (DcG τ)).filter
      (fun d => inE u d (ch d))).card) :
    ∃ hb vb : ℕ → ℕ → Bool, ∀ r < R, ∀ c < C,
      SemCell (τ r c) (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c) := by
  obtain ⟨s, hloc, hcons⟩ := (glue (glueHyp G)).1 h
  refine ⟨fun r c => s (r, c) (emb r c (rkey (KK τ r c))),
    fun r c => s (r, c) (emb r c (tkey (KK τ r c))), fun r hr c hc => ?_⟩
  have hj : (r, c) ∈ cellsG R C := by simp [cellsG]; omega
  obtain ⟨ch, hch⟩ := hloc (r, c) hj
  have hm := (cell_iff τ r c (s (r, c))).1 ⟨ch, hch⟩
  refine (cell_fwd (τ r c) _ hm).congr ?_ (fun _ => rfl) ?_ (fun _ => rfl)
  · intro hk
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := by
      rcases c with _ | c0
      · rw [G.bL r hr] at hκ; exact absurd hκ (by simp)
      · exact ⟨c0, rfl⟩
    have hR : (KK τ r c0).kR = some κ := by rw [G.cH r c0 hr hc]; exact hκ
    have hlt := kd_lt.1 κ hκ
    obtain ⟨e1, -, m1, m2, -, -⟩ := kind2F hlt
    have KF := kindF κ
    have hlm := KF.lmod _ m1
    have hpt : emb r (c0 + 1) ((lportsK κ).getD 1 0) = emb r c0 ((rportsK κ).getD 0 0) := by
      rw [← e1]; simp only [emb, Prod.mk.injEq]; push_cast; constructor <;> omega
    have hp1 : emb r (c0 + 1) ((lportsK κ).getD 1 0) ∈ PcG τ (r, c0 + 1) :=
      port_of τ _ _ _ (Or.inl ⟨κ, hκ, m1⟩)
    have hp2 : emb r c0 ((rportsK κ).getD 0 0) ∈ PcG τ (r, c0) :=
      port_of τ _ _ _ (Or.inr (Or.inl ⟨κ, hR, m2⟩))
    have hj0 : (r, c0) ∈ cellsG R C := by simp [cellsG]; omega
    simp only [Function.comp, lkey, rkey, Nat.add_sub_cancel]
    simp only [KK] at hκ hR
    rw [hκ, hR]
    simp only
    rw [hpt] at hp1 ⊢
    exact hcons _ hj _ hj0 _ hp1 hp2
  · intro hk
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := by
      rcases r with _ | r0
      · rw [G.bB c hc] at hκ; exact absurd hκ (by simp)
      · exact ⟨r0, rfl⟩
    have hT : (KK τ r0 c).kT = some κ := by rw [G.cV r0 c hr hc]; exact hκ
    have hlt := kd_lt.2.2.1 κ hκ
    obtain ⟨-, e1, -, -, m1, m2⟩ := kind2F hlt
    have KF := kindF κ
    have hlm := KF.bmod _ m1
    have hpt : emb (r0 + 1) c ((bportsK κ).getD 1 0) = emb r0 c ((tportsK κ).getD 0 0) := by
      rw [← e1]; simp only [emb, Prod.mk.injEq]; push_cast; constructor <;> omega
    have hp1 : emb (r0 + 1) c ((bportsK κ).getD 1 0) ∈ PcG τ (r0 + 1, c) :=
      port_of τ _ _ _ (Or.inr (Or.inr (Or.inl ⟨κ, hκ, m1⟩)))
    have hp2 : emb r0 c ((tportsK κ).getD 0 0) ∈ PcG τ (r0, c) :=
      port_of τ _ _ _ (Or.inr (Or.inr (Or.inr ⟨κ, hT, m2⟩)))
    have hj0 : (r0, c) ∈ cellsG R C := by simp [cellsG]; omega
    simp only [Function.comp, bkey, tkey, Nat.add_sub_cancel]
    simp only [KK] at hκ hT
    rw [hκ, hT]
    simp only
    rw [hpt] at hp1 ⊢
    exact hcons _ hj _ hj0 _ hp1 hp2

theorem grid_bwd (G : GridHyp R C τ) (hb vb : ℕ → ℕ → Bool)
    (h : ∀ r < R, ∀ c < C, semB (τ r c) (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c) = true) :
    ∃ ch : Point → Fin 6, ∀ u, Even (((cellsG R C).biUnion (DcG τ)).filter
      (fun d => inE u d (ch d))).card := by
  refine (glue (glueHyp G)).2 ⟨fun j u => sideBit (hb j.1 (j.2 - 1)) (hb j.1 j.2) (vb (j.1 - 1) j.2)
    (vb j.1 j.2) (encK j.1 j.2 u), ?_, ?_⟩
  · rintro ⟨r, c⟩ hj
    simp only [cellsG, mem_product, mem_range] at hj
    rw [cell_iff]
    have : ((fun u => sideBit (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c) (encK r c u)) ∘ emb r c) =
        sideBit (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c) := by
      funext k; simp [encK_emb]
    simp only
    rw [this]
    exact cell_bwd _ _ _ _ _ (h r hj.1 c hj.2)
  · rintro ⟨r, c⟩ hj ⟨r', c'⟩ hj' u hu hu'
    simp only [cellsG, mem_product, mem_range] at hj hj'
    obtain ⟨k, hk, rfl⟩ := (memPcG τ r c u).1 hu
    obtain ⟨k', hk', he⟩ := (memPcG τ r' c' _).1 hu'
    have hkN := (bandF' τ r c).pseen k hk
    have hkN' := (bandF' τ r' c').pseen k' hk'
    simp only
    rw [encK_emb, he, encK_emb]
    rcases lt_trichotomy c c' with hlt | heq | hgt
    · obtain ⟨rfl, rfl, -, κ, -, -, h3, h4⟩ := overlapR G hj.1 hj'.2 hkN hkN' he hlt
      have KF := kindF κ
      have a1 := KF.rh k h3
      have a2 := KF.lh k' h4
      unfold sideBit
      rw [if_neg (by omega), if_pos a1, if_pos a2, Nat.add_sub_cancel]
    · subst heq
      rcases lt_trichotomy r r' with hr | hr | hr
      · obtain ⟨rfl, -, κ, -, -, h3, h4⟩ := overlapT G hj'.1 hj.2 hkN hkN' he rfl hr
        have KF := kindF κ
        have a1 := KF.tv k h3
        have a2 := KF.bv k' h4
        have a3 := KF.bth k (List.mem_append_right _ h3)
        have a4 := KF.bth k' (List.mem_append_left _ h4)
        unfold sideBit
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos a2, Nat.add_sub_cancel]
      · subst hr; rw [emb_inj he]
      · obtain ⟨rfl, -, κ, -, -, h3, h4⟩ := overlapT G hj.1 hj'.2 hkN' hkN he.symm rfl hr
        have KF := kindF κ
        have a1 := KF.tv k' h3
        have a2 := KF.bv k h4
        have a3 := KF.bth k' (List.mem_append_right _ h3)
        have a4 := KF.bth k (List.mem_append_left _ h4)
        unfold sideBit
        rw [if_neg (by omega), if_neg (by omega), if_pos a2, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), Nat.add_sub_cancel]
    · obtain ⟨rfl, rfl, -, κ, -, -, h3, h4⟩ := overlapR G hj'.1 hj.2 hkN' hkN he.symm hgt
      have KF := kindF κ
      have a1 := KF.rh k' h3
      have a2 := KF.lh k h4
      unfold sideBit
      rw [if_pos a2, if_neg (by omega), if_pos a1, Nat.add_sub_cancel]

end G

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Edge2

section S_Solutions_CC_Layout

namespace QECDecodingHardness.AllThree.CC

def pcol (p : ℕ) : ℕ := if p = 0 then 0 else if p = 1 then 2 else 1

section L
variable (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ)

def colP (c : ℕ) : Prop := 1 ≤ c ∧ c ≤ 3 * N ∧ pres ((c - 1) / 3) = true

instance (c : ℕ) : Decidable (colP N pres c) := by unfold colP; infer_instance

def Fc (c : ℕ) : ℕ := pcol ((c - 1) % 3)
def rho (c : ℕ) : ℕ := 1 + Fc c * n + X (Fc c) ((c - 1) / 3)
def kap (r : ℕ) : ℕ := (r - 1) / n

def tau (r c : ℕ) : ℕ :=
  if r = 0 then (if colP N pres c then 24 + (c - 1) % 3 else 27)
  else if c = 0 then 6 + kap n r
  else if c = 3 * N + 1 then 9 + kap n r
  else if ¬ colP N pres c then kap n r
  else if r < rho n X c then (if kap n r = Fc c then 12 + kap n r else 15 + 3 * kap n r + Fc c)
  else if r = rho n X c then 3 + kap n r
  else kap n r

end L

theorem kd_row {κ : ℕ} (h : κ < 3) : kdOf κ = ⟨some κ, some κ, none, none⟩ := by
  interval_cases κ <;> rfl
theorem kd_tap {κ : ℕ} (h : κ < 3) : kdOf (3 + κ) = ⟨some κ, some κ, some κ, none⟩ := by
  interval_cases κ <;> rfl
theorem kd_start {κ : ℕ} (h : κ < 3) : kdOf (6 + κ) = ⟨none, some κ, none, none⟩ := by
  interval_cases κ <;> rfl
theorem kd_end {κ : ℕ} (h : κ < 3) : kdOf (9 + κ) = ⟨some κ, none, none, none⟩ := by
  interval_cases κ <;> rfl
theorem kd_same {κ : ℕ} (h : κ < 3) : kdOf (12 + κ) = ⟨some κ, some κ, some κ, some κ⟩ := by
  interval_cases κ <;> rfl
theorem kd_cross {κ F : ℕ} (h : κ < 3) (hF : F < 3) (hne : κ ≠ F) :
    kdOf (15 + 3 * κ + F) = ⟨some κ, some κ, some F, some F⟩ := by
  interval_cases κ <;> interval_cases F <;> first | rfl | omega
theorem kd_split {p : ℕ} (h : p < 3) : kdOf (24 + p) =
    ⟨if p = 0 then none else some (p - 1), if p = 2 then none else some p, none, some (pcol p)⟩ := by
  interval_cases p <;> rfl
theorem kd_empty : kdOf 27 = ⟨none, none, none, none⟩ := rfl

theorem pcol_lt (p : ℕ) : pcol p < 3 := by unfold pcol; split_ifs <;> omega

section L2
variable {n N : ℕ} {pres : ℕ → Bool} {X : ℕ → ℕ → ℕ}

/-- closed formulas for the kinds of the layout -/
def kLf (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ) : Option ℕ :=
  if r = 0 then (if colP N pres c ∧ (c - 1) % 3 ≠ 0 then some ((c - 1) % 3 - 1) else none)
  else if c = 0 then none else some (kap n r)
def kRf (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ) : Option ℕ :=
  if r = 0 then (if colP N pres c ∧ (c - 1) % 3 ≠ 2 then some ((c - 1) % 3) else none)
  else if c = 3 * N + 1 then none else some (kap n r)
def kBf (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ) (r c : ℕ) : Option ℕ :=
  if r = 0 then none
  else if c = 0 ∨ c = 3 * N + 1 ∨ ¬ colP N pres c then none
  else if r ≤ rho n X c then some (Fc c) else none
def kTf (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ) (r c : ℕ) : Option ℕ :=
  if r = 0 then (if colP N pres c then some (Fc c) else none)
  else if c = 0 ∨ c = 3 * N + 1 ∨ ¬ colP N pres c then none
  else if r < rho n X c then some (Fc c) else none

theorem kap_lt (hn : 1 ≤ n) {r : ℕ} (hr : r < 3 * n + 1) : kap n r < 3 := by
  unfold kap
  rw [Nat.div_lt_iff_lt_mul (by omega)]; omega

theorem kap_rho (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) (c : ℕ) : kap n (rho n X c) = Fc c := by
  unfold kap rho
  have := hX (Fc c) ((c - 1) / 3)
  rw [show 1 + Fc c * n + X (Fc c) ((c - 1) / 3) - 1 = X (Fc c) ((c - 1) / 3) + n * Fc c by
    rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this, zero_add]

theorem kd_tau (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) {r c : ℕ} (hr : r < 3 * n + 1) (hc : c < 3 * N + 2) :
    kdOf (tau n N pres X r c) = ⟨kLf n N pres r c, kRf n N pres r c, kBf n N pres X r c,
      kTf n N pres X r c⟩ := by
  have hk := kap_lt hn hr
  have hF := pcol_lt ((c - 1) % 3)
  have hkr := kap_rho hn hX c
  unfold tau kLf kRf kBf kTf
  by_cases h0 : r = 0
  · subst h0
    simp only [if_true]
    by_cases hp : colP N pres c
    · have hc1 : 1 ≤ c := hp.1
      have hcN : c ≤ 3 * N := hp.2.1
      rw [if_pos hp, kd_split (Nat.mod_lt _ (by norm_num))]
      simp only [hp, true_and, Fc]
      congr 1 <;> split_ifs <;> first | rfl | omega
    · rw [if_neg hp, kd_empty]; simp [hp]
  · simp only [h0, if_false]
    by_cases hc0 : c = 0
    · subst hc0; rw [if_pos rfl, kd_start hk]; simp
    rw [if_neg hc0]
    by_cases hcE : c = 3 * N + 1
    · rw [if_pos hcE, kd_end hk]; simp [hc0, hcE]
    rw [if_neg hcE]
    by_cases hp : colP N pres c
    · rw [if_neg (not_not.2 hp)]
      simp only [hc0, hcE, hp, not_true, or_false, if_false, if_true]
      by_cases hlt : r < rho n X c
      · rw [if_pos hlt, if_pos hlt, if_pos (le_of_lt hlt)]
        by_cases he : kap n r = Fc c
        · rw [if_pos he, kd_same hk, he]
        · rw [if_neg he, kd_cross hk (by unfold Fc; exact hF) he]
      · rw [if_neg hlt, if_neg hlt]
        by_cases he : r = rho n X c
        · rw [if_pos he, if_pos (le_of_eq he), kd_tap hk]
          subst he; rw [hkr]
        · rw [if_neg he, if_neg (by omega), kd_row hk]
    · rw [if_pos hp, kd_row hk]; simp [hc0, hcE, hp]

theorem gridHyp_tau (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) :
    GridHyp (3 * n + 1) (3 * N + 2) (tau n N pres X) := by
  have hFl : ∀ c, Fc c < 3 := fun c => pcol_lt _
  refine ⟨fun r c hr hc => ?_, fun r c hr hc => ?_, fun r hr => ?_, fun r hr => ?_,
    fun c hc => ?_, fun c hc => ?_⟩
  · rw [kd_tau hn hX hr (by omega), kd_tau hn hX hr hc]
    simp only [kLf, kRf]
    by_cases h0 : r = 0
    · simp only [h0, if_true]
      by_cases hc0 : c = 0
      · subst hc0; simp [colP]
      have e1 : c / 3 = (c - 1) / 3 ∨ c % 3 = 0 := by omega
      by_cases hm : (c - 1) % 3 = 2
      · have : c % 3 = 0 := by omega
        simp [hm, this]
      · have hd : (c + 1 - 1) / 3 = (c - 1) / 3 := by omega
        have hm' : (c + 1 - 1) % 3 ≠ 0 := by omega
        simp only [colP, hd, hm, hm', ne_eq, not_false_eq_true, and_true]
        by_cases hpr : pres ((c - 1) / 3) = true
        · simp only [hpr, and_true]
          by_cases hcN : c ≤ 3 * N
          · rw [if_pos ⟨by omega, hcN⟩, if_pos ⟨by omega, by omega⟩]; congr 1; omega
          · rw [if_neg (by omega), if_neg (by omega)]
        · simp [hpr]
    · simp only [h0, if_false, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [if_neg (by omega)]
  · rw [kd_tau hn hX (by omega) hc, kd_tau hn hX hr hc]
    simp only [kTf, kBf, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    by_cases h0 : r = 0
    · subst h0
      simp only [if_true]
      by_cases hp : colP N pres c
      · have := hp.2.1; have := hp.1
        rw [if_pos hp, if_neg (by rintro (h | h | h) <;> [omega; omega; exact h hp]), if_pos (by unfold rho; omega)]
      · rw [if_neg hp, if_pos (Or.inr (Or.inr hp))]
    · simp only [h0, if_false]
      split_ifs <;> first | rfl | omega
  · rw [kd_tau hn hX hr (by omega)]
    simp [kLf, colP]
  · rw [kd_tau hn hX hr (by omega)]
    simp only [kRf, Nat.add_sub_cancel]
    split_ifs <;> simp_all [colP]
  · rw [kd_tau hn hX (by omega) hc]
    simp [kBf]
  · rw [kd_tau hn hX (by omega) hc]
    simp only [kTf, Nat.add_sub_cancel]
    have := hX (Fc c) ((c - 1) / 3)
    have := hFl c
    have hle : rho n X c ≤ 3 * n := by
      unfold rho; nlinarith
    split_ifs <;> first | rfl | omega

end L2

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Layout

section S_Solutions_CC_Comb

namespace QECDecodingHardness.AllThree.CC

theorem semB_row {κ : ℕ} (h : κ < 3) (l r b t : Bool) : semB κ l r b t = (l == r) := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_tap {κ : ℕ} (h : κ < 3) (l r b t : Bool) :
    semB (3 + κ) l r b t = ((b && !l && r) || (!b && l == r)) := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_start {κ : ℕ} (h : κ < 3) (l r b t : Bool) : semB (6 + κ) l r b t = !r := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_end {κ : ℕ} (h : κ < 3) (l r b t : Bool) : semB (9 + κ) l r b t = l := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_same {κ : ℕ} (h : κ < 3) (l r b t : Bool) :
    semB (12 + κ) l r b t = ((l == r) && (b == t)) := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_cross {κ F : ℕ} (h : κ < 3) (hF : F < 3) (hne : κ ≠ F) (l r b t : Bool) :
    semB (15 + 3 * κ + F) l r b t = ((l == r) && (b == t)) := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_24 (l r b t : Bool) : semB 24 l r b t = (r == t) := rfl
theorem semB_25 (l r b t : Bool) : semB 25 l r b t = ((l == r) && (r == t)) := rfl
theorem semB_26 (l r b t : Bool) : semB 26 l r b t = (l == t) := rfl
theorem semB_27 (l r b t : Bool) : semB 27 l r b t = true := rfl

theorem pcol_pcol {F : ℕ} (h : F < 3) : pcol (pcol F) = F := by
  interval_cases F <;> rfl

theorem pcol_inj {p q : ℕ} (hp : p < 3) (hq : q < 3) (h : pcol p = pcol q) : p = q := by
  interval_cases p <;> interval_cases q <;> first | rfl | (simp [pcol] at h)

section T
variable {n N : ℕ} {pres : ℕ → Bool} {X : ℕ → ℕ → ℕ}

theorem tau_r0_col {c : ℕ} (h : colP N pres c) : tau n N pres X 0 c = 24 + (c - 1) % 3 := by
  simp [tau, h]
theorem tau_r0_nocol {c : ℕ} (h : ¬ colP N pres c) : tau n N pres X 0 c = 27 := by
  simp [tau, h]
theorem tau_start {r : ℕ} (hr : r ≠ 0) : tau n N pres X r 0 = 6 + kap n r := by
  simp [tau, hr]
theorem tau_end {r : ℕ} (hr : r ≠ 0) : tau n N pres X r (3 * N + 1) = 9 + kap n r := by
  simp [tau, hr]
theorem tau_nocol {r c : ℕ} (hr : r ≠ 0) (hc0 : c ≠ 0) (hcE : c ≠ 3 * N + 1) (h : ¬ colP N pres c) :
    tau n N pres X r c = kap n r := by
  simp [tau, hr, hc0, hcE, h]
theorem colP_ne {c : ℕ} (h : colP N pres c) : c ≠ 0 ∧ c ≠ 3 * N + 1 := by
  obtain ⟨h1, h2, -⟩ := h; omega
theorem tau_lt {r c : ℕ} (hr : r ≠ 0) (h : colP N pres c) (hlt : r < rho n X c) :
    tau n N pres X r c =
      if kap n r = Fc c then 12 + kap n r else 15 + 3 * kap n r + Fc c := by
  have := colP_ne h
  simp [tau, hr, this.1, this.2, h, hlt]
theorem tau_eq {r c : ℕ} (hr : r ≠ 0) (h : colP N pres c) (he : r = rho n X c) :
    tau n N pres X r c = 3 + kap n r := by
  have := colP_ne h
  unfold tau
  rw [if_neg hr, if_neg this.1, if_neg this.2, if_neg (not_not.2 h), if_neg (by omega), if_pos he]
theorem tau_gt {r c : ℕ} (hr : r ≠ 0) (h : colP N pres c) (hgt : rho n X c < r) :
    tau n N pres X r c = kap n r := by
  have := colP_ne h
  simp [tau, hr, this.1, this.2, h, Nat.not_lt.2 (le_of_lt hgt), Nat.ne_of_gt hgt]

/-- `rho` determines family and element -/
theorem rho_inj (hX : ∀ F s, X F s < n) {c : ℕ} {F e : ℕ} (he : e < n)
    (h : rho n X c = 1 + F * n + e) : Fc c = F ∧ X (Fc c) ((c - 1) / 3) = e := by
  unfold rho at h
  have hx := hX (Fc c) ((c - 1) / 3)
  have h1 : Fc c * n + X (Fc c) ((c - 1) / 3) = F * n + e := by omega
  have h2 := congrArg (· / n) h1
  have h3 := congrArg (· % n) h1
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.mul_comm F,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt he] at h2
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_comm F, Nat.mul_add_mod,
    Nat.mod_eq_of_lt he] at h3
  omega

/-- monotone 0→1 sequence with taps -/
theorem seq_tap (m : ℕ) (b : ℕ → Bool) (T : ℕ → Bool) (h0 : b 0 = false) (hm : b m = true)
    (step : ∀ c, 1 ≤ c → c ≤ m →
      (T c = true → b (c - 1) = false ∧ b c = true) ∧ (T c = false → b c = b (c - 1))) :
    (∃ c, 1 ≤ c ∧ c ≤ m ∧ T c = true) ∧
      ∀ c c', 1 ≤ c → c ≤ m → 1 ≤ c' → c' ≤ m → T c = true → T c' = true → c = c' := by
  have mono : ∀ c c', c ≤ c' → c' ≤ m → b c = true → b c' = true := by
    intro c c' hle hm' hb
    induction c', hle using Nat.le_induction with
    | base => exact hb
    | succ k hk ih =>
      have ih' := ih (by omega)
      have := step (k + 1) (by omega) hm'
      cases hT : T (k + 1)
      · rw [this.2 hT]; simpa using ih'
      · exact (this.1 hT).2
  refine ⟨?_, ?_⟩
  · by_contra hno
    push_neg at hno
    have : ∀ c, c ≤ m → b c = false := by
      intro c hc
      induction c with
      | zero => exact h0
      | succ k ih =>
        have := step (k + 1) (by omega) hc
        have hT : T (k + 1) = false := by
          cases h : T (k + 1)
          · rfl
          · exact absurd h (hno (k + 1) (by omega) hc)
        rw [this.2 hT]; simpa using ih (by omega)
    rw [this m le_rfl] at hm; exact absurd hm (by decide)
  · intro c c' h1 h2 h1' h2' hT hT'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hb := (step c h1 h2).1 hT
      have := mono c (c' - 1) (by omega) (by omega) hb.2
      rw [(step c' h1' h2').1 hT' |>.1] at this; exact absurd this (by decide)
    · have hb := (step c' h1' h2').1 hT'
      have := mono c' (c - 1) (by omega) (by omega) hb.2
      rw [(step c h1 h2).1 hT |>.1] at this; exact absurd this (by decide)

end T

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Comb

section S_Solutions_CC_Comb2

namespace QECDecodingHardness.AllThree.CC

section SC
variable {l r b t : Bool}

theorem sc_row {κ : ℕ} (hk : κ < 3) (h : SemCell κ l r b t) : l = r := by
  obtain ⟨l', r', b', t', hs, h1, h2, -, -⟩ := h
  rw [kd_row hk] at h1 h2
  obtain rfl := h1 rfl; obtain rfl := h2 rfl
  rw [semB_row hk] at hs; simpa using hs

theorem sc_tap {κ : ℕ} (hk : κ < 3) (h : SemCell (3 + κ) l r b t) :
    ((b && !l && r) || (!b && l == r)) = true := by
  obtain ⟨l', r', b', t', hs, h1, h2, h3, -⟩ := h
  rw [kd_tap hk] at h1 h2 h3
  obtain rfl := h1 rfl; obtain rfl := h2 rfl; obtain rfl := h3 rfl
  rwa [semB_tap hk] at hs

theorem sc_start {κ : ℕ} (hk : κ < 3) (h : SemCell (6 + κ) l r b t) : r = false := by
  obtain ⟨l', r', b', t', hs, -, h2, -, -⟩ := h
  rw [kd_start hk] at h2
  obtain rfl := h2 rfl
  rw [semB_start hk] at hs; simpa using hs

theorem sc_end {κ : ℕ} (hk : κ < 3) (h : SemCell (9 + κ) l r b t) : l = true := by
  obtain ⟨l', r', b', t', hs, h1, -, -, -⟩ := h
  rw [kd_end hk] at h1
  obtain rfl := h1 rfl
  rwa [semB_end hk] at hs

theorem sc_lt {κ F : ℕ} (hk : κ < 3) (hF : F < 3)
    (h : SemCell (if κ = F then 12 + κ else 15 + 3 * κ + F) l r b t) : l = r ∧ b = t := by
  obtain ⟨l', r', b', t', hs, h1, h2, h3, h4⟩ := h
  split_ifs at h1 h2 h3 h4 hs with he
  · rw [kd_same hk] at h1 h2 h3 h4
    obtain rfl := h1 rfl; obtain rfl := h2 rfl; obtain rfl := h3 rfl; obtain rfl := h4 rfl
    rw [semB_same hk] at hs; simpa using hs
  · rw [kd_cross hk hF he] at h1 h2 h3 h4
    obtain rfl := h1 rfl; obtain rfl := h2 rfl; obtain rfl := h3 rfl; obtain rfl := h4 rfl
    rw [semB_cross hk hF he] at hs; simpa using hs

theorem sc_24 (h : SemCell 24 l r b t) : r = t := by
  obtain ⟨l', r', b', t', hs, -, h2, -, h4⟩ := h
  obtain rfl := h2 rfl; obtain rfl := h4 rfl
  rw [semB_24] at hs; simpa using hs

theorem sc_25 (h : SemCell 25 l r b t) : l = r ∧ r = t := by
  obtain ⟨l', r', b', t', hs, h1, h2, -, h4⟩ := h
  obtain rfl := h1 rfl; obtain rfl := h2 rfl; obtain rfl := h4 rfl
  rw [semB_25] at hs; simpa using hs

theorem sc_26 (h : SemCell 26 l r b t) : l = t := by
  obtain ⟨l', r', b', t', hs, h1, -, -, h4⟩ := h
  obtain rfl := h1 rfl; obtain rfl := h4 rfl
  rw [semB_26] at hs; simpa using hs

end SC

section F
variable {n N : ℕ} {pres : ℕ → Bool} {X : ℕ → ℕ → ℕ}

theorem rho_le (hX : ∀ F s, X F s < n) (c : ℕ) : rho n X c ≤ 3 * n := by
  have := hX (Fc c) ((c - 1) / 3)
  have := pcol_lt ((c - 1) % 3)
  unfold rho Fc at *; nlinarith

theorem colP_slot {s p : ℕ} (hs : s < N) (hp : p < 3) (hpr : pres s = true) :
    colP N pres (3 * s + 1 + p) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [show (3 * s + 1 + p - 1) / 3 = s by omega]; exact hpr

theorem comb_fwd (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) (hb vb : ℕ → ℕ → Bool)
    (H : ∀ r < 3 * n + 1, ∀ c < 3 * N + 2,
      SemCell (tau n N pres X r c) (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c)) :
    (∀ F < 3, ∀ e < n, ∃ s, s < N ∧ pres s = true ∧ vb 0 (3 * s + 1) = true ∧ X F s = e) ∧
    (∀ F < 3, ∀ s s', s < N → pres s = true → vb 0 (3 * s + 1) = true →
      s' < N → pres s' = true → vb 0 (3 * s' + 1) = true → X F s = X F s' → s = s') := by
  -- Fact A
  have hA : ∀ s p, s < N → p < 3 → pres s = true → vb 0 (3 * s + 1 + p) = vb 0 (3 * s + 1) := by
    intro s p hs hp hpr
    have c1 := H 0 (by omega) (3 * s + 1) (by omega)
    rw [tau_r0_col (by simpa using colP_slot (p := 0) hs (by norm_num) hpr),
      show (3 * s + 1 - 1) % 3 = 0 by omega] at c1
    have c2 := H 0 (by omega) (3 * s + 1 + 1) (by omega)
    rw [tau_r0_col (colP_slot hs (by norm_num) hpr), show (3 * s + 1 + 1 - 1) % 3 = 1 by omega,
      show 3 * s + 1 + 1 - 1 = 3 * s + 1 by omega] at c2
    have c3 := H 0 (by omega) (3 * s + 1 + 2) (by omega)
    rw [tau_r0_col (colP_slot hs (by norm_num) hpr), show (3 * s + 1 + 2 - 1) % 3 = 2 by omega,
      show 3 * s + 1 + 2 - 1 = 3 * s + 1 + 1 by omega] at c3
    have e1 := sc_24 c1
    have e2 := sc_25 c2
    have e3 := sc_26 c3
    interval_cases p
    · rfl
    · rw [← e2.2, ← e2.1, e1]
    · rw [← e3, ← e2.1, e1]
  -- Fact B
  have hB : ∀ c, colP N pres c → ∀ r, r < rho n X c → vb r c = vb 0 c := by
    intro c hc r hr
    induction r with
    | zero => rfl
    | succ k ih =>
      have hle := rho_le hX c
      have hcl := hc.2.1
      have := H (k + 1) (by omega) c (by omega)
      rw [tau_lt (by omega) hc hr] at this
      have := sc_lt (kap_lt hn (by omega)) (pcol_lt _) this
      rw [← this.2, Nat.add_sub_cancel]; exact ih (by omega)
  -- Fact C
  have hC : ∀ r, 1 ≤ r → r ≤ 3 * n →
      (∃ c, 1 ≤ c ∧ c ≤ 3 * N ∧ (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = true) ∧
      ∀ c c', 1 ≤ c → c ≤ 3 * N → 1 ≤ c' → c' ≤ 3 * N →
        (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = true →
        (decide (colP N pres c' ∧ rho n X c' = r) && vb 0 c') = true → c = c' := by
    intro r hr1 hr2
    have hk := kap_lt hn (show r < 3 * n + 1 by omega)
    apply seq_tap (3 * N) (hb r)
    · have := H r (by omega) 0 (by omega)
      rw [tau_start (by omega)] at this
      exact sc_start hk this
    · have := H r (by omega) (3 * N + 1) (by omega)
      rw [tau_end (by omega)] at this
      exact sc_end hk this
    · intro c hc1 hc2
      have Hc := H r (by omega) c (by omega)
      by_cases hp : colP N pres c
      · rcases lt_trichotomy r (rho n X c) with hlt | heq | hgt
        · rw [tau_lt (by omega) hp hlt] at Hc
          have := (sc_lt hk (pcol_lt _) Hc).1
          have hT : (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; rintro ⟨-, h⟩; omega
          beta_reduce
          exact ⟨fun h => absurd (h.symm.trans hT) (by decide), fun _ => this.symm⟩
        · rw [tau_eq (by omega) hp heq] at Hc
          have hb' : vb (r - 1) c = vb 0 c := hB c hp (r - 1) (by omega)
          have := sc_tap hk Hc
          rw [hb'] at this
          beta_reduce
          simp only [hp, heq, and_self, decide_true, Bool.true_and]
          cases hv : vb 0 c <;> cases h1 : hb r (c - 1) <;> cases h2 : hb r c <;>
            simp_all
        · rw [tau_gt (by omega) hp hgt] at Hc
          have := sc_row hk Hc
          have hT : (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; rintro ⟨-, h⟩; omega
          beta_reduce
          exact ⟨fun h => absurd (h.symm.trans hT) (by decide), fun _ => this.symm⟩
      · rw [tau_nocol (by omega) (by omega) (by omega) hp] at Hc
        have := sc_row hk Hc
        have hT : (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; rintro ⟨h, -⟩; exact hp h
        beta_reduce
        exact ⟨fun h => absurd (h.symm.trans hT) (by decide), fun _ => this.symm⟩
  -- slot columns
  have hcol : ∀ F < 3, ∀ s, s < N → pres s = true →
      colP N pres (3 * s + 1 + pcol F) ∧ (3 * s + 1 + pcol F - 1) / 3 = s ∧ Fc (3 * s + 1 + pcol F) = F := by
    intro F hF s hs hpr
    have hp := pcol_lt F
    refine ⟨colP_slot hs hp hpr, by omega, ?_⟩
    unfold Fc; rw [show (3 * s + 1 + pcol F - 1) % 3 = pcol F by omega, pcol_pcol hF]
  refine ⟨fun F hF e he => ?_, fun F hF s s' hs hps hvs hs' hps' hvs' hX' => ?_⟩
  · obtain ⟨⟨c, hc1, hc2, hT⟩, -⟩ := hC (1 + F * n + e) (by omega) (by nlinarith)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨hp, hrho⟩, hv⟩ := hT
    obtain ⟨hFc, hXe⟩ := rho_inj hX he hrho
    refine ⟨(c - 1) / 3, by omega, hp.2.2, ?_, by rw [← hFc]; exact hXe⟩
    have := hA ((c - 1) / 3) ((c - 1) % 3) (by omega) (Nat.mod_lt _ (by norm_num)) hp.2.2
    rw [show 3 * ((c - 1) / 3) + 1 + (c - 1) % 3 = c by omega] at this
    rw [← this]; exact hv
  · have he := hX F s
    obtain ⟨-, huniq⟩ := hC (1 + F * n + X F s) (by omega) (by nlinarith)
    obtain ⟨p1, p2, p3⟩ := hcol F hF s hs hps
    obtain ⟨q1, q2, q3⟩ := hcol F hF s' hs' hps'
    have hp := pcol_lt F
    have := huniq (3 * s + 1 + pcol F) (3 * s' + 1 + pcol F) (by omega) (by omega) (by omega) (by omega)
      (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨p1, by unfold rho; rw [p2, p3]⟩, ?_⟩
        rw [hA s _ hs hp hps]; exact hvs)
      (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨q1, by unfold rho; rw [q2, q3, hX']⟩, ?_⟩
        rw [hA s' _ hs' hp hps']; exact hvs')
    omega

def Tp (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ) (Y : ℕ → Bool) (r c : ℕ) : Bool :=
  decide (colP N pres c ∧ rho n X c = r) && Y ((c - 1) / 3)

def hbB (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ) (Y : ℕ → Bool) (r c : ℕ) : Bool :=
  if r = 0 then Y ((c - 1) / 3) else (List.range (c + 1)).any (fun c' => Tp n N pres X Y r c')

theorem hbB_succ (Y : ℕ → Bool) {r c : ℕ} (hr : r ≠ 0) (hc : 1 ≤ c) :
    hbB n N pres X Y r c = (hbB n N pres X Y r (c - 1) || Tp n N pres X Y r c) := by
  unfold hbB
  rw [if_neg hr, if_neg hr, Nat.sub_add_cancel hc, List.range_succ, List.any_append]
  simp

theorem comb_bwd (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) (Y : ℕ → Bool)
    (hY : ∀ s, Y s = true → s < N ∧ pres s = true)
    (cov : ∀ F < 3, ∀ e < n, ∃ s, Y s = true ∧ X F s = e)
    (uniq : ∀ F < 3, ∀ s s', Y s = true → Y s' = true → X F s = X F s' → s = s') :
    ∀ r < 3 * n + 1, ∀ c < 3 * N + 2,
      semB (tau n N pres X r c) (hbB n N pres X Y r (c - 1)) (hbB n N pres X Y r c)
        (Y ((c - 1) / 3)) (Y ((c - 1) / 3)) = true := by
  intro r hr c hc
  have hcol : ∀ F < 3, ∀ s, s < N → pres s = true →
      colP N pres (3 * s + 1 + pcol F) ∧ (3 * s + 1 + pcol F - 1) / 3 = s ∧ Fc (3 * s + 1 + pcol F) = F := by
    intro F hF s hs hpr
    have hp := pcol_lt F
    refine ⟨colP_slot hs hp hpr, by omega, ?_⟩
    unfold Fc; rw [show (3 * s + 1 + pcol F - 1) % 3 = pcol F by omega, pcol_pcol hF]
  by_cases h0 : r = 0
  · subst h0
    by_cases hp : colP N pres c
    · rw [tau_r0_col hp]
      have h1 := hp.1
      unfold hbB; simp only [if_true]
      have hm : (c - 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases hm' : (c - 1) % 3
      · simp [semB_24]
      · rw [semB_25, show (c - 1 - 1) / 3 = (c - 1) / 3 by omega]; simp
      · rw [semB_26, show (c - 1 - 1) / 3 = (c - 1) / 3 by omega]; simp
    · rw [tau_r0_nocol hp]; rfl
  have hk := kap_lt hn hr
  have hTfalse : ∀ c, ¬ (colP N pres c ∧ rho n X c = r) → Tp n N pres X Y r c = false := by
    intro c h; unfold Tp; simp [h]
  by_cases hc0 : c = 0
  · subst hc0
    rw [tau_start h0, semB_start hk]
    unfold hbB; rw [if_neg h0]
    simp only [zero_add, List.range_one, List.any_cons, List.any_nil, Bool.or_false]
    rw [hTfalse 0 (fun h => by have := h.1.1; omega)]; simp
  by_cases hcE : c = 3 * N + 1
  · subst hcE
    rw [tau_end h0, semB_end hk]
    obtain ⟨s, hYs, hXs⟩ := cov (kap n r) hk ((r - 1) % n) (Nat.mod_lt _ (by omega))
    obtain ⟨hs, hps⟩ := hY s hYs
    obtain ⟨p1, p2, p3⟩ := hcol _ hk s hs hps
    unfold hbB; rw [if_neg h0]
    simp only [Nat.add_sub_cancel, List.any_eq_true, List.mem_range]
    refine ⟨3 * s + 1 + pcol (kap n r), by have := pcol_lt (kap n r); omega, ?_⟩
    unfold Tp
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    refine ⟨⟨p1, ?_⟩, by rw [p2]; exact hYs⟩
    unfold rho; rw [p3, p2, hXs]
    unfold kap
    have := Nat.div_add_mod (r - 1) n
    rw [Nat.mul_comm] at this; omega
  have hsucc := hbB_succ (n := n) (N := N) (pres := pres) (X := X) Y h0 (show 1 ≤ c by omega)
  by_cases hp : colP N pres c
  · rcases lt_trichotomy r (rho n X c) with hlt | heq | hgt
    · rw [tau_lt h0 hp hlt, hsucc, hTfalse c (fun h => by omega)]
      split_ifs with he
      · rw [semB_same hk]; simp
      · rw [semB_cross (F := Fc c) hk (pcol_lt _) he]; simp
    · rw [tau_eq h0 hp heq, semB_tap hk, hsucc]
      unfold Tp
      simp only [hp, heq.symm, and_self, decide_true, Bool.true_and]
      cases hYc : Y ((c - 1) / 3)
      · simp
      · -- no earlier tap in this row
        have hl : hbB n N pres X Y r (c - 1) = false := by
          unfold hbB; rw [if_neg h0]
          simp only [List.any_eq_false, List.mem_range, Bool.not_eq_true]
          intro c' hc'
          by_contra hT'
          have hT : Tp n N pres X Y r c' = true := by simpa using hT'
          unfold Tp at hT
          simp only [Bool.and_eq_true, decide_eq_true_iff] at hT
          obtain ⟨⟨hp', hr'⟩, hY'⟩ := hT
          obtain ⟨hF', hX'⟩ := rho_inj (c := c') hX (F := Fc c) (e := X (Fc c) ((c - 1) / 3))
            (hX _ _) (by rw [hr', heq]; rfl)
          have hss := uniq (Fc c) (pcol_lt _) _ _ hY' hYc (by rw [hF'] at hX'; exact hX')
          have hpp := pcol_inj (Nat.mod_lt (c' - 1) (by norm_num)) (Nat.mod_lt (c - 1) (by norm_num)) hF'
          have := hp'.1
          omega
        rw [hl]; simp
    · rw [tau_gt h0 hp hgt, semB_row hk, hsucc, hTfalse c (fun h => by omega)]; simp
  · rw [tau_nocol h0 hc0 hcE hp, semB_row hk, hsucc, hTfalse c (fun h => hp h.1)]; simp

end F

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Comb2

section S_Solutions_CC_Inst3

namespace QECDecodingHardness.AllThree.CC

open Finset PricingWithTips

inductive Fam | A | B | C
  deriving DecidableEq

abbrev Slot := ℕ × ℕ × ℕ × ℕ

def elem : Fam → Slot → ℕ
  | .A, p => p.2.1
  | .B, p => p.2.2.1
  | .C, p => p.2.2.2

structure ExactCover (n : ℕ) (P U : Finset Slot) : Prop where
  sub : U ⊆ P
  cov : ∀ F, ∀ e < n, ∃ p ∈ U, elem F p = e
  uniq : ∀ F, ∀ p ∈ U, ∀ p' ∈ U, elem F p = elem F p' → p = p'

def slotIdx (n a s d : ℕ) : ℕ := a * n ^ 2 + s * n + d

theorem slotIdx_digits (n a s d : ℕ) (hs : s < n) (hd : d < n) :
    slotIdx n a s d % n = d ∧ slotIdx n a s d / n % n = s ∧ slotIdx n a s d / n / n = a := by
  have hn : 0 < n := by omega
  have e1 : slotIdx n a s d = d + n * (s + n * a) := by simp only [slotIdx]; ring
  have h1 : slotIdx n a s d % n = d := by
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have h2 : slotIdx n a s d / n = s + n * a := by
    rw [e1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hd, zero_add]
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  · rw [h2, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hs, zero_add]

theorem slotIdx_lt (n a s d : ℕ) (ha : a < n) (hs : s < n) (hd : d < n) :
    slotIdx n a s d < n ^ 3 := by
  have e1 : slotIdx n a s d = (a * n + s) * n + d := by simp only [slotIdx]; ring
  have h1 : a * n + s + 1 ≤ n * n := by nlinarith
  have h2 : (a * n + s) * n + d + 1 ≤ n * n * n := by nlinarith
  rw [e1]; nlinarith

def slotsOf (I : ThreeDMInstance) : Finset Slot :=
  (univ.filter (fun t : Fin I.1 × Fin I.1 × Fin I.1 => I.2 t.1 t.2.1 t.2.2 = true)).image
    (fun t => (slotIdx I.1 t.1 t.2.1 t.2.2, t.1.val, t.2.1.val, t.2.2.val))

theorem mem_slotsOf (I : ThreeDMInstance) (p : Slot) :
    p ∈ slotsOf I ↔ ∃ (a s d : Fin I.1), I.2 a s d = true ∧
      p = (slotIdx I.1 a s d, a.val, s.val, d.val) := by
  simp only [slotsOf, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, s, d, h, rfl⟩; exact ⟨a, s, d, h, rfl⟩
  · rintro ⟨a, s, d, h, rfl⟩; exact ⟨a, s, d, h, rfl⟩

theorem ec_iff_3dm (I : ThreeDMInstance) :
    (∃ U, ExactCover I.1 (slotsOf I) U) ↔ ThreeDMYes I := by
  classical
  obtain ⟨n, E⟩ := I
  simp only [ThreeDMYes, HasPerfect3DMatching]
  constructor
  · rintro ⟨U, EC⟩
    -- the unique slot of each buyer
    have hA : ∀ b : Fin n, ∃ p ∈ U, elem .A p = b := fun b => EC.cov .A b b.2
    choose pA hpA hpAe using hA
    have hbnd : ∀ b, (pA b).2.2.1 < n ∧ (pA b).2.2.2 < n := by
      intro b
      obtain ⟨a, s, d, -, h⟩ := (mem_slotsOf ⟨n, E⟩ _).1 (EC.sub (hpA b))
      rw [h]; exact ⟨s.2, d.2⟩
    refine ⟨⟨fun b => some (⟨(pA b).2.2.1, (hbnd b).1⟩, ⟨(pA b).2.2.2, (hbnd b).2⟩), ?_, ?_⟩, ?_, ?_⟩
    · intro b₁ b₂ s d₁ d₂ h₁ h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      have : pA b₁ = pA b₂ := EC.uniq .B _ (hpA b₁) _ (hpA b₂)
        (by simp only [elem]; have := congrArg Fin.val h₁.1; have := congrArg Fin.val h₂.1; simp_all)
      ext; rw [← hpAe b₁, ← hpAe b₂, this]
    · intro b₁ b₂ s₁ s₂ d h₁ h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      have : pA b₁ = pA b₂ := EC.uniq .C _ (hpA b₁) _ (hpA b₂)
        (by simp only [elem]; have := congrArg Fin.val h₁.2; have := congrArg Fin.val h₂.2; simp_all)
      ext; rw [← hpAe b₁, ← hpAe b₂, this]
    · intro b; exact ⟨_, _, rfl⟩
    · intro b s d h
      simp only [Allocation.Trades, Option.some.injEq, Prod.mk.injEq] at h
      have hs := congrArg Fin.val h.1
      have hd := congrArg Fin.val h.2
      simp only at hs hd
      obtain ⟨a', s', d', he, hp⟩ := (mem_slotsOf ⟨n, E⟩ _).1 (EC.sub (hpA b))
      have hb := hpAe b
      have c1 := congrArg (fun p : Slot => p.2.1) hp
      have c2 := congrArg (fun p : Slot => p.2.2.1) hp
      have c3 := congrArg (fun p : Slot => p.2.2.2) hp
      simp only [elem] at hb c1 c2 c3
      have e1 : a' = b := Fin.ext (by omega)
      have e2 : s' = s := Fin.ext (by omega)
      have e3 : d' = d := Fin.ext (by omega)
      subst e1 e2 e3; exact he
  · rintro ⟨A, hperf, hedge⟩
    choose sOf dOf hsd using hperf
    let U : Finset Slot := univ.image (fun b : Fin n =>
      (slotIdx n b (sOf b) (dOf b), b.val, (sOf b).val, (dOf b).val))
    have hsinj : Function.Injective sOf := by
      intro b₁ b₂ h
      exact A.store_unique (hsd b₁) (h ▸ hsd b₂)
    have hdinj : Function.Injective dOf := by
      intro b₁ b₂ h
      exact A.courier_unique (hsd b₁) (h ▸ hsd b₂)
    have hssurj := (Finite.injective_iff_surjective.1 hsinj)
    have hdsurj := (Finite.injective_iff_surjective.1 hdinj)
    refine ⟨U, ⟨?_, ?_, ?_⟩⟩
    · intro p hp
      obtain ⟨b, -, rfl⟩ := mem_image.1 hp
      exact (mem_slotsOf ⟨n, E⟩ _).2 ⟨b, sOf b, dOf b, hedge _ _ _ (hsd b), rfl⟩
    · intro F e he
      cases F
      · exact ⟨_, mem_image.2 ⟨⟨e, he⟩, mem_univ _, rfl⟩, rfl⟩
      · obtain ⟨b, hb⟩ := hssurj ⟨e, he⟩
        exact ⟨_, mem_image.2 ⟨b, mem_univ _, rfl⟩, by simp [elem, hb]⟩
      · obtain ⟨b, hb⟩ := hdsurj ⟨e, he⟩
        exact ⟨_, mem_image.2 ⟨b, mem_univ _, rfl⟩, by simp [elem, hb]⟩
    · intro F p hp p' hp' h
      obtain ⟨b, -, rfl⟩ := mem_image.1 hp
      obtain ⟨b', -, rfl⟩ := mem_image.1 hp'
      have : b = b' := by
        cases F
        · exact Fin.ext h
        · exact hsinj (Fin.ext h)
        · exact hdinj (Fin.ext h)
      rw [this]

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Inst3

section S_Solutions_CC_Core

namespace QECDecodingHardness.AllThree.CC

open Finset PricingWithTips

theorem pos_of_lt_pow {s n : ℕ} (h : s < n ^ 3) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0] at h; simp at h
  · exact h0

def presI (I : ThreeDMInstance) (s : ℕ) : Bool :=
  if h : s < I.1 ^ 3 then
    I.2 ⟨s / I.1 / I.1 % I.1, Nat.mod_lt _ (pos_of_lt_pow h)⟩ ⟨s / I.1 % I.1, Nat.mod_lt _ (pos_of_lt_pow h)⟩
      ⟨s % I.1, Nat.mod_lt _ (pos_of_lt_pow h)⟩
  else false

theorem E_congr (I : ThreeDMInstance) {x y z a b d : Fin I.1} (h1 : x.val = a.val) (h2 : y.val = b.val)
    (h3 : z.val = d.val) : I.2 x y z = I.2 a b d := by
  rw [Fin.ext h1, Fin.ext h2, Fin.ext h3]

def XI (n F s : ℕ) : ℕ := if F = 0 then s / n / n % n else if F = 1 then s / n % n else s % n

theorem XI_lt {n : ℕ} (hn : 1 ≤ n) (F s : ℕ) : XI n F s < n := by
  unfold XI; split_ifs <;> exact Nat.mod_lt _ (by omega)

def famOf (F : ℕ) : Fam := if F = 0 then .A else if F = 1 then .B else .C

theorem famOf_surj (G : Fam) : ∃ F < 3, famOf F = G := by
  cases G
  · exact ⟨0, by norm_num, rfl⟩
  · exact ⟨1, by norm_num, rfl⟩
  · exact ⟨2, by norm_num, rfl⟩

theorem slot_facts (I : ThreeDMInstance) {p : Slot} (hp : p ∈ slotsOf I) :
    p.1 < I.1 ^ 3 ∧ presI I p.1 = true ∧ ∀ F, XI I.1 F p.1 = elem (famOf F) p := by
  obtain ⟨a, s, d, he, rfl⟩ := (mem_slotsOf I p).1 hp
  have hlt := slotIdx_lt I.1 a s d a.2 s.2 d.2
  obtain ⟨h1, h2, h3⟩ := slotIdx_digits I.1 a s d s.2 d.2
  refine ⟨hlt, ?_, fun F => ?_⟩
  · simp only [presI, dif_pos hlt]
    rw [E_congr I (a := a) (b := s) (d := d) (by simp only; rw [h3, Nat.mod_eq_of_lt a.2]) h2 h1]
    exact he
  · unfold XI famOf
    split_ifs
    · simp only [elem]; rw [h3, Nat.mod_eq_of_lt a.2]
    · exact h2
    · exact h1

theorem slot_of (I : ThreeDMInstance) {s : ℕ} (hs : s < I.1 ^ 3) (hp : presI I s = true) :
    (s, s / I.1 / I.1 % I.1, s / I.1 % I.1, s % I.1) ∈ slotsOf I := by
  have hn : 0 < I.1 := by
    rcases Nat.eq_zero_or_pos I.1 with h0 | h0
    · rw [h0] at hs; simp at hs
    · exact h0
  rw [mem_slotsOf]
  refine ⟨⟨s / I.1 / I.1 % I.1, Nat.mod_lt _ hn⟩, ⟨s / I.1 % I.1, Nat.mod_lt _ hn⟩,
    ⟨s % I.1, Nat.mod_lt _ hn⟩, ?_, ?_⟩
  · simp only [presI, dif_pos hs] at hp; exact hp
  · simp only [Prod.mk.injEq, and_true]
    have hq : s / I.1 / I.1 < I.1 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
      calc s < I.1 ^ 3 := hs
        _ = I.1 * (I.1 * I.1) := by ring
    rw [Nat.mod_eq_of_lt hq]
    have e1 := Nat.div_add_mod s I.1
    have e2 := Nat.div_add_mod (s / I.1) I.1
    unfold slotIdx
    nlinarith

theorem ecy_iff (I : ThreeDMInstance) (hn : 1 ≤ I.1) :
    ThreeDMYes I ↔ ∃ Y : ℕ → Prop,
      (∀ F < 3, ∀ e < I.1, ∃ s, Y s ∧ s < I.1 ^ 3 ∧ presI I s = true ∧ XI I.1 F s = e) ∧
      (∀ F < 3, ∀ s s', Y s → s < I.1 ^ 3 → presI I s = true → Y s' → s' < I.1 ^ 3 →
        presI I s' = true → XI I.1 F s = XI I.1 F s' → s = s') := by
  classical
  rw [← ec_iff_3dm]
  constructor
  · rintro ⟨U, EC⟩
    refine ⟨fun s => ∃ p ∈ U, p.1 = s, fun F hF e he => ?_, fun F hF s s' hY hs hps hY' hs' hps' hX => ?_⟩
    · obtain ⟨p, hp, hpe⟩ := EC.cov (famOf F) e he
      obtain ⟨f1, f2, f3⟩ := slot_facts I (EC.sub hp)
      exact ⟨p.1, ⟨p, hp, rfl⟩, f1, f2, by rw [f3]; exact hpe⟩
    · obtain ⟨p, hp, rfl⟩ := hY
      obtain ⟨p', hp', rfl⟩ := hY'
      have := (slot_facts I (EC.sub hp)).2.2 F
      have := (slot_facts I (EC.sub hp')).2.2 F
      rw [EC.uniq (famOf F) p hp p' hp' (by simp_all)]
  · rintro ⟨Y, hcov, huniq⟩
    refine ⟨(slotsOf I).filter (fun p => Y p.1), filter_subset _ _, fun G e he => ?_,
      fun G p hp p' hp' h => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := famOf_surj G
      obtain ⟨s, hY, hs, hps, hX⟩ := hcov F hF e he
      have hm := slot_of I hs hps
      refine ⟨_, mem_filter.2 ⟨hm, hY⟩, ?_⟩
      rw [← (slot_facts I hm).2.2 F]; exact hX
    · obtain ⟨F, hF, rfl⟩ := famOf_surj G
      rw [mem_filter] at hp hp'
      obtain ⟨f1, f2, f3⟩ := slot_facts I hp.1
      obtain ⟨g1, g2, g3⟩ := slot_facts I hp'.1
      have hs := huniq F hF _ _ hp.2 f1 f2 hp'.2 g1 g2 (by rw [f3, g3]; exact h)
      obtain ⟨a, b, d, -, rfl⟩ := (mem_slotsOf I p).1 hp.1
      obtain ⟨a', b', d', -, rfl⟩ := (mem_slotsOf I p').1 hp'.1
      simp only at hs
      obtain ⟨h1, h2, h3⟩ := slotIdx_digits I.1 a b d b.2 d.2
      obtain ⟨h1', h2', h3'⟩ := slotIdx_digits I.1 a' b' d' b'.2 d'.2
      rw [hs] at h1 h2 h3
      rw [hs, ← h1, ← h2, ← h3, h1', h2', h3']

def tauI (I : ThreeDMInstance) : ℕ → ℕ → ℕ := tau I.1 (I.1 ^ 3) (presI I) (XI I.1)

def DI (I : ThreeDMInstance) : Finset Point :=
  (cellsG (3 * I.1 + 1) (3 * I.1 ^ 3 + 2)).biUnion (DcG (tauI I))

theorem cc_core (I : ThreeDMInstance) (hn : 1 ≤ I.1) :
    (∃ ch : Point → Fin 6, ∀ u, Even ((DI I).filter (fun d => inE u d (ch d))).card) ↔
      ThreeDMYes I := by
  classical
  have hX := XI_lt hn
  have G := gridHyp_tau (N := I.1 ^ 3) (pres := presI I) hn hX
  rw [ecy_iff I hn]
  constructor
  · intro h
    obtain ⟨hb, vb, H⟩ := grid_fwd G h
    obtain ⟨hcov, huniq⟩ := comb_fwd hn hX hb vb H
    refine ⟨fun s => vb 0 (3 * s + 1) = true, fun F hF e he => ?_, fun F hF s s' hY hs hps hY' hs' hps' hX' =>
      huniq F hF s s' hs hps hY hs' hps' hY' hX'⟩
    obtain ⟨s, hs, hps, hv, hXe⟩ := hcov F hF e he
    exact ⟨s, hv, hs, hps, hXe⟩
  · rintro ⟨Y, hcov, huniq⟩
    let Yb : ℕ → Bool := fun s => decide (Y s ∧ s < I.1 ^ 3 ∧ presI I s = true)
    have hsem := comb_bwd (N := I.1 ^ 3) (pres := presI I) hn hX Yb
      (fun s h => by simp only [Yb, decide_eq_true_eq] at h; exact h.2)
      (fun F hF e he => by
        obtain ⟨s, h1, h2, h3, h4⟩ := hcov F hF e he
        exact ⟨s, by simp [Yb, h1, h2, h3], h4⟩)
      (fun F hF s s' h h' hx => by
        simp only [Yb, decide_eq_true_eq] at h h'
        exact huniq F hF s s' h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2 hx)
    exact grid_bwd G _ (fun _ c => Yb ((c - 1) / 3)) hsem

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Core

section S_Solutions_CC_Main

namespace QECDecodingHardness.AllThree.CC

open Finset PricingWithTips

def kI (I : ThreeDMInstance) : ℕ := 48 * (3 * I.1 ^ 3 + 2) + 48 * (3 * I.1 + 1) + 10

theorem DI_facts (I : ThreeDMInstance) {d : Point} (hd : d ∈ DI I) :
    inColorChecks (kI I) d ∧ ∀ o, inColorChecks (kI I) (nbP d o) := by
  unfold DI at hd
  rw [mem_biUnion] at hd
  obtain ⟨⟨r, c⟩, hj, hd⟩ := hd
  simp only [cellsG, mem_product, mem_range] at hj
  simp only [DcG, List.mem_toFinset, List.mem_map] at hd
  obtain ⟨k, hk, rfl⟩ := hd
  have BF := bandF' (tauI I) r c
  obtain ⟨hv, -⟩ := chkF (tauI I) r c
  have hK : ∀ k' ∈ NK (TT (tauI I) r c), inColorChecks (kI I) (emb r c k') := by
    intro k' hk'
    obtain ⟨a1, a2, a3, a4, -⟩ := BF.pt k' hk'
    have m1 := Nat.mod_lt k' (show 64 > 0 by norm_num)
    unfold inColorChecks emb kI
    simp only [hN, vN] at a1 a2 a3 a4
    have : (r : ℤ) ≤ 3 * I.1 := by exact_mod_cast (by omega : r ≤ 3 * I.1)
    have : (c : ℤ) ≤ 3 * I.1 ^ 3 + 1 := by exact_mod_cast (by omega : c ≤ 3 * I.1 ^ 3 + 1)
    push_cast
    refine ⟨by omega, by omega, by omega⟩
  refine ⟨hK k (List.mem_append_left _ hk), fun o => ?_⟩
  rw [← emb_nb (hv k hk)]
  exact hK _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, hk, (mem_nbs _ _).2 ⟨o, rfl⟩⟩))

theorem DI_iso (I : ThreeDMInstance) (hn : 1 ≤ I.1) : Iso (DI I) := by
  have G := gridHyp_tau (N := I.1 ^ 3) (pres := presI I) hn (XI_lt hn)
  refine (glueHyp G).iso (fun ⟨r, c⟩ _ => ?_)
  intro d hd o hn'
  simp only [DcG, List.mem_toFinset, List.mem_map] at hd hn'
  obtain ⟨k, hk, rfl⟩ := hd
  obtain ⟨k', hk', he⟩ := hn'
  obtain ⟨hv, -⟩ := chkF (tauI I) r c
  rw [← emb_nb (hv k hk)] at he
  rw [emb_inj he] at hk'
  exact (bandF' (tauI I) r c).iso k hk _ ((mem_nbs _ _).2 ⟨o, rfl⟩) hk'

theorem kI_pos (I : ThreeDMInstance) : kI I ≠ 0 := by unfold kI; omega

theorem DI_zero (I : ThreeDMInstance) (h0 : I.1 = 0) : DI I = ∅ := by
  ext d
  simp only [Finset.notMem_empty, iff_false]
  intro hd
  unfold DI at hd
  rw [mem_biUnion] at hd
  obtain ⟨⟨r, c⟩, hj, hd⟩ := hd
  simp only [cellsG, mem_product, mem_range, h0] at hj
  have hr : r = 0 := by omega
  subst hr
  have : ¬ colP (I.1 ^ 3) (presI I) c := by
    rintro ⟨h1, h2, -⟩; rw [h0] at h2; simp at h2; omega
  simp only [DcG, tauI, TT] at hd
  rw [tau_r0_nocol this, show (tmOf 27).defs = [] from rfl] at hd
  simp at hd

theorem cc_decode_iff (I : ThreeDMInstance) :
    (∃ e : Error (colorCodeZ (kI I)), Allowed _ e ∧ syndrome _ e = synOf (kI I) (DI I) ∧
      errorWeight e ≤ (DI I).card) ↔ ThreeDMYes I := by
  rcases Nat.eq_zero_or_pos I.1 with h0 | hn
  · have hD := DI_zero I h0
    refine iff_of_true ?_ ?_
    · refine ⟨fun _ => 0, Or.inr (fun _ => rfl), ?_, ?_⟩
      · funext c
        simp [syndrome, synOf, hD]
      · simp [errorWeight, errorSupport]
    · obtain ⟨n, E⟩ := I
      simp only at h0
      subst h0
      exact ⟨⟨fun b => b.elim0, fun b => b.elim0, fun b => b.elim0⟩, fun b => b.elim0,
        fun b => b.elim0⟩
  · rw [cc_bridge (kI I) (kI_pos I) (DI I) (DI_iso I hn) (fun d hd => DI_facts I hd)]
    exact cc_core I hn

theorem synOf_eq_one (k : ℕ) (D : Finset Point) (c : Fin (colorChecks k).length) :
    synOf k D c = 1 ↔ (colorChecks k).get c ∈ D := by
  unfold synOf
  split_ifs with h
  · simp only [true_iff]; exact h
  · simp only [h, iff_false]; decide

theorem card_synOf (k : ℕ) (D : Finset Point) (hD : ∀ d ∈ D, d ∈ colorChecks k) :
    (univ.filter (fun c => synOf k D c = 1)).card = D.card := by
  classical
  have hinj : Function.Injective (fun c : Fin (colorChecks k).length => (colorChecks k).get c) :=
    fun a b h => (List.Nodup.get_inj_iff (colorChecks_nodup k)).1 h
  rw [← card_image_of_injective _ hinj]
  congr 1
  ext d
  simp only [mem_image, mem_filter, mem_univ, true_and, synOf_eq_one]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hd
    obtain ⟨c, hc⟩ := List.get_of_mem (hD d hd)
    exact ⟨c, hc ▸ hd, hc⟩

theorem DI_sub (I : ThreeDMInstance) : ∀ d ∈ DI I, d ∈ colorChecks (kI I) :=
  fun d hd => (mem_colorChecks _ _).2 (DI_facts I hd).1

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Main

section S_Solutions_QEC_PolyBase

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree

section PolyHelpers

variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

@[fun_prop] theorem poly_decide_and {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  have := Poly.comp Poly.bool_and (Poly.pair hp hq)
  simpa only [Bool.decide_and] using this

@[fun_prop] theorem poly_decide_or {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∨ q x)) := by
  have := Poly.comp Poly.bool_or (Poly.pair hp hq)
  simpa only [Bool.decide_or] using this

@[fun_prop] theorem poly_decide_not {p : α → Prop} [DecidablePred p]
    (hp : Poly (fun x => decide (p x))) : Poly (fun x => decide (¬ p x)) := by
  have := Poly.comp Poly.bool_not hp
  simpa only [decide_not] using this

@[fun_prop] theorem poly_bool_eq {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := by
  have h : (fun x => decide (f x = g x)) = fun x => (f x && g x) || (!f x && !g x) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [h]; fun_prop

@[fun_prop] theorem poly_prod_eq [DecidableEq β] [DecidableEq γ] {f g : α → β × γ}
    (h1 : Poly (fun x => decide ((f x).1 = (g x).1)))
    (h2 : Poly (fun x => decide ((f x).2 = (g x).2))) :
    Poly (fun x => decide (f x = g x)) := by
  have := Poly.comp Poly.bool_and (Poly.pair h1 h2)
  simpa only [Prod.ext_iff, Bool.decide_and] using this

@[fun_prop] theorem poly_list_drop [Inhabited β] : Poly (fun x : List β × ℕ => x.1.drop x.2) :=
  ⟨OAI.MetricKMedian.Binary.PolyProgram.listDrop enc default⟩

@[fun_prop] theorem poly_list_drop_comp [Inhabited β] {f : α → List β} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => (f x).drop (g x)) :=
  Poly.comp poly_list_drop (Poly.pair hf hg)

@[fun_prop] theorem poly_length_comp [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => (f x).length) := Poly.comp Poly.list_length hf

@[fun_prop] theorem poly_isEmpty_comp {f : α → List β} (hf : Poly f) :
    Poly (fun x => (f x).isEmpty) := Poly.comp Poly.list_empty hf

@[fun_prop] theorem poly_append_comp [Inhabited β] {f g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Poly.comp Poly.list_append (Poly.pair hf hg)

@[fun_prop] theorem poly_cons_comp {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x :: g x) := Poly.comp Poly.list_cons (Poly.pair hf hg)

@[fun_prop] theorem poly_nat_add {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp Poly.nat_add (Poly.pair hf hg)

@[fun_prop] theorem poly_nat_sub {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp Poly.nat_sub (Poly.pair hf hg)

@[fun_prop] theorem poly_nat_mul {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp Poly.nat_mul (Poly.pair hf hg)

@[fun_prop] theorem poly_bool_and {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp Poly.bool_and (Poly.pair hf hg)

@[fun_prop] theorem poly_bool_or {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := Poly.comp Poly.bool_or (Poly.pair hf hg)

@[fun_prop] theorem poly_bool_not {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !f x) := Poly.comp Poly.bool_not hf

end PolyHelpers

def rangeB (B : List Bool) (m : ℕ) : List ℕ := (List.range B.length).filter (fun i => decide (i < m))

theorem rangeB_poly0 : Poly (fun x : List Bool × ℕ => rangeB x.1 x.2) := by
  unfold rangeB
  exact Poly.list_filter (f := fun (x : List Bool × ℕ) (i : ℕ) => decide (i < x.2))
    (as := fun x => List.range x.1.length) (by fun_prop)
    (Poly.comp (f := fun xs : List Bool => List.range xs.length) (g := Prod.fst)
      Poly.list_indices Poly.fst)

@[fun_prop] theorem rangeB_poly {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => rangeB (f x) (g x)) :=
  Poly.comp rangeB_poly0 (Poly.pair hf hg)

theorem range_filter_lt (m : ℕ) : ∀ k, m ≤ k →
    (List.range k).filter (fun i => decide (i < m)) = List.range m := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact List.filter_eq_self.2 (fun i hi => by simpa using List.mem_range.1 hi)
  | succ k hk ih =>
    rw [List.range_succ, List.filter_append, ih]
    simp; omega

theorem rangeB_eq {B : List Bool} {m : ℕ} (h : m ≤ B.length) : rangeB B m = List.range m :=
  range_filter_lt m B.length h

-- test
def testInc (x : (ℕ × ℕ) × Bool × ℕ) : Bool :=
  decide (x.1.1 = x.2.2 ∧ (x.2.1 = true ∨ x.1.2 + 1 = x.2.2)) && decide (x.1 = (3, x.2.2))

example : Poly testInc := by unfold testInc; fun_prop

end QECDecodingHardness.AllThree

end S_Solutions_QEC_PolyBase

section S_Solutions_CC_EncL

namespace QECDecodingHardness.AllThree.CC

open Finset

def ckN (K : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 ≤ p.2 + K) && decide (p.1 + 2 * p.2 ≤ K + 1 + 3 * (K + 2)) &&
    decide (3 * (K + 2) + 1 ≤ K + 2 * p.1 + p.2)

def boxL (R : ℕ → List ℕ) (K : ℕ) : List (ℕ × ℕ) :=
  (R (2 * K + 5)).flatMap (fun i => (R (2 * K + 5)).map (fun j => (i, j)))

def checksL (R : ℕ → List ℕ) (K : ℕ) : List (ℕ × ℕ) := (boxL R K).filter (ckN K)

def vertsN (t : Bool × ℕ × ℕ) : List (ℕ × ℕ) :=
  if t.1 then [(t.2.1 + 1, t.2.2), (t.2.1, t.2.2 + 1), (t.2.1 + 1, t.2.2 + 1)]
  else [(t.2.1, t.2.2), (t.2.1 + 1, t.2.2), (t.2.1, t.2.2 + 1)]

def eqP (p q : ℕ × ℕ) : Bool := decide (p.1 = q.1) && decide (p.2 = q.2)

def memP (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : Bool := !(l.filter (fun q => eqP q p)).isEmpty

def qbN (K : ℕ) (t : Bool × ℕ × ℕ) : Bool :=
  if K = 0 then (!t.1 && eqP t.2 (2, 2))
  else decide (2 ≤ ((vertsN t).filter (ckN K)).length) ||
    (t.1 && (eqP t.2 (K + 1, 2) || eqP t.2 (2, 2 * K + 2) || eqP t.2 (2 * K + 2, K + 1)))

def qubitsL (R : ℕ → List ℕ) (K : ℕ) : List (Bool × ℕ × ℕ) :=
  [false, true].flatMap (fun b => ((boxL R K).map (fun p => (b, p))).filter (qbN K))

def toZ (K : ℕ) (p : ℕ × ℕ) : Point := ((p.1 : ℤ) - (K + 2), (p.2 : ℤ) - (K + 2))
def toZt (K : ℕ) (t : Bool × ℕ × ℕ) : Triangle := (t.1, toZ K t.2)

theorem toZ_inj (K : ℕ) : Function.Injective (toZ K) := by
  intro p q h
  simp only [toZ, Prod.mk.injEq] at h
  ext <;> omega

theorem toZt_inj (K : ℕ) : Function.Injective (toZt K) := by
  intro p q h
  simp only [toZt, Prod.mk.injEq] at h
  exact Prod.ext h.1 (toZ_inj K h.2)

theorem eqP_iff (p q : ℕ × ℕ) : eqP p q = true ↔ p = q := by
  simp [eqP, Prod.ext_iff]

theorem memP_eq (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : memP p l = decide (p ∈ l) := by
  unfold memP
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff,
    eqP_iff, not_forall, not_not, exists_prop, decide_eq_true_eq]
  constructor
  · rintro ⟨q, h, rfl⟩; exact h
  · intro h; exact ⟨p, h, rfl⟩

theorem ckN_iff (K : ℕ) (p : ℕ × ℕ) : ckN K p = true ↔ inColorChecks K (toZ K p) := by
  simp only [ckN, Bool.and_eq_true, decide_eq_true_eq, inColorChecks, toZ]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨by omega, by omega⟩, by omega⟩

theorem boxL_map (K : ℕ) : (boxL List.range K).map (toZ K) = integerBox (-((K : ℤ) + 2)) ((K : ℤ) + 3) := by
  rw [integerBox_eq, show ((K : ℤ) + 3 - -((K : ℤ) + 2)).toNat = 2 * K + 5 by omega]
  unfold boxL
  rw [List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, toZ, Prod.mk.injEq]
  constructor <;> ring

theorem checksL_map (K : ℕ) : (checksL List.range K).map (toZ K) = colorChecks K := by
  unfold checksL colorChecks
  rw [← boxL_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, ckN_iff, decide_eq_true_eq]

theorem vertsN_map (K : ℕ) (t : Bool × ℕ × ℕ) :
    ((vertsN t).map (toZ K)).toFinset = triangleVertices (toZt K t) := by
  obtain ⟨b, u, v⟩ := t
  unfold vertsN triangleVertices toZt
  cases b
  · simp only [Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil]
    rw [Finset.insert_empty]
    unfold toZ; push_cast; ring_nf
  · simp only [if_true, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil]
    rw [Finset.insert_empty]
    unfold toZ; push_cast; ring_nf

theorem vertsN_nodup (t : Bool × ℕ × ℕ) : (vertsN t).Nodup := by
  obtain ⟨b, u, v⟩ := t
  cases b <;> simp [vertsN]

theorem mem_vertsN (K : ℕ) (c : ℕ × ℕ) (t : Bool × ℕ × ℕ) :
    c ∈ vertsN t ↔ toZ K c ∈ triangleVertices (toZt K t) := by
  rw [← vertsN_map, List.mem_toFinset, List.mem_map]
  constructor
  · intro h; exact ⟨c, h, rfl⟩
  · rintro ⟨c', h, e⟩; rw [← toZ_inj K e]; exact h

theorem qbN_iff (K : ℕ) (t : Bool × ℕ × ℕ) : qbN K t = true ↔ inColorQubits K (toZt K t) := by
  have hcard : ((triangleVertices (toZt K t)).filter (inColorChecks K)).card =
      ((vertsN t).filter (ckN K)).length := by
    rw [← vertsN_map, card_filter_map_toFinset _ _ (toZ_inj K) (vertsN_nodup t),
      List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro p _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, ckN_iff]
  have e1 : ((true, (-1, -(K : ℤ))) : Triangle) = toZt K (true, (K + 1, 2)) := by
    simp only [toZt, toZ, Prod.mk.injEq, true_and]; push_cast; constructor <;> ring
  have e2 : ((true, (-(K : ℤ), (K : ℤ))) : Triangle) = toZt K (true, (2, 2 * K + 2)) := by
    simp only [toZt, toZ, Prod.mk.injEq, true_and]; push_cast; constructor <;> ring
  have e3 : ((true, ((K : ℤ), -1)) : Triangle) = toZt K (true, (2 * K + 2, K + 1)) := by
    simp only [toZt, toZ, Prod.mk.injEq, true_and]; push_cast; constructor <;> ring
  unfold qbN inColorQubits
  by_cases hK : K = 0
  · subst hK
    have e0 : ((false, (0, 0)) : Triangle) = toZt 0 (false, (2, 2)) := by
      simp only [toZt, toZ, Prod.mk.injEq, true_and]; norm_num
    rw [if_pos rfl, if_pos rfl, e0, (toZt_inj 0).eq_iff]
    obtain ⟨b, p⟩ := t
    simp only [Bool.and_eq_true, Bool.not_eq_true', eqP_iff, Prod.mk.injEq]
  · rw [if_neg hK, if_neg hK, e1, e2, e3, (toZt_inj K).eq_iff, (toZt_inj K).eq_iff,
      (toZt_inj K).eq_iff, hcard]
    obtain ⟨b, p⟩ := t
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, eqP_iff, Prod.mk.injEq]
    cases b <;> simp [or_assoc]

theorem qubitsL_map (K : ℕ) : (qubitsL List.range K).map (toZt K) = colorQubits K := by
  unfold qubitsL colorQubits
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro b _
  rw [← boxL_map, List.map_map,
    show (fun p => (b, p)) ∘ toZ K = toZt K ∘ (fun p => (b, p)) from rfl, ← List.map_map]
  conv_rhs => rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro t _
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, qbN_iff, decide_eq_true_eq]

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_EncL

section S_Solutions_CC_EncD

namespace QECDecodingHardness.AllThree.CC

open Finset PricingWithTips

def divR (R : ℕ → List ℕ) (x m : ℕ) : ℕ :=
  if m = 0 then 0 else ((R (x + 1)).filter (fun q => decide ((q + 1) * m ≤ x))).length

theorem divR_eq {R : ℕ → List ℕ} {x : ℕ} (hR : R (x + 1) = List.range (x + 1)) (m : ℕ) :
    divR R x m = x / m := by
  unfold divR
  split_ifs with hm
  · subst hm; simp
  · rw [hR]
    have : (List.range (x + 1)).filter (fun q => decide ((q + 1) * m ≤ x)) =
        (List.range (x + 1)).filter (fun q => decide (q < x / m)) := by
      apply List.filter_congr
      intro q _
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Nat.lt_iff_add_one_le,
        Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)]
    rw [this, range_filter_lt _ _ (by have := Nat.div_le_self x m; omega), List.length_range]

def modC (dv : ℕ → ℕ → ℕ) (x m : ℕ) : ℕ := x - m * dv x m

def colPB (dv : ℕ → ℕ → ℕ) (N : ℕ) (pres : ℕ → Bool) (c : ℕ) : Bool :=
  decide (1 ≤ c) && decide (c ≤ 3 * N) && pres (dv (c - 1) 3)

def FcC (dv : ℕ → ℕ → ℕ) (c : ℕ) : ℕ := pcol (modC dv (c - 1) 3)

def XC (dv : ℕ → ℕ → ℕ) (n F s : ℕ) : ℕ :=
  if F = 0 then modC dv (dv (dv s n) n) n else if F = 1 then modC dv (dv s n) n else modC dv s n

def rhoC (dv : ℕ → ℕ → ℕ) (n c : ℕ) : ℕ := 1 + FcC dv c * n + XC dv n (FcC dv c) (dv (c - 1) 3)

def tauC (dv : ℕ → ℕ → ℕ) (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ) : ℕ :=
  if r = 0 then (if colPB dv N pres c = true then 24 + modC dv (c - 1) 3 else 27)
  else if c = 0 then 6 + dv (r - 1) n
  else if c = 3 * N + 1 then 9 + dv (r - 1) n
  else if colPB dv N pres c = false then dv (r - 1) n
  else if r < rhoC dv n c then
    (if dv (r - 1) n = FcC dv c then 12 + dv (r - 1) n else 15 + 3 * dv (r - 1) n + FcC dv c)
  else if r = rhoC dv n c then 3 + dv (r - 1) n
  else dv (r - 1) n

theorem tauC_div (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ) :
    tauC (fun x m => x / m) n N pres r c = tau n N pres (XI n) r c := by
  have hm : ∀ x m, modC (fun x m => x / m) x m = x % m := fun x m => by
    unfold modC; rw [Nat.mod_eq_sub_mul_div]
  have hX : ∀ F s, XC (fun x m => x / m) n F s = XI n F s := fun F s => by
    unfold XC XI; simp only [hm]
  have hP : colPB (fun x m => x / m) N pres c = true ↔ colP N pres c := by
    simp [colPB, colP, and_assoc]
  have hF : FcC (fun x m => x / m) c = Fc c := by unfold FcC Fc; rw [hm]
  have hR : rhoC (fun x m => x / m) n c = rho n (XI n) c := by unfold rhoC rho; rw [hF, hX]
  unfold tauC tau kap
  simp only [hR, hF, hm, hP]
  by_cases hc : colP N pres c
  · have : colPB (fun x m => x / m) N pres c = true := hP.2 hc
    simp [hc, this]
  · have : colPB (fun x m => x / m) N pres c = false := by
      cases h : colPB (fun x m => x / m) N pres c
      · rfl
      · exact absurd (hP.1 h) hc
    simp [hc, this]

/-- the computed layout agrees when the division oracle is exact on all relevant arguments -/
theorem tauC_congr (dv : ℕ → ℕ → ℕ) (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ)
    (hdv : ∀ x m, x ≤ 3 * N + 3 * n + 2 → dv x m = x / m) (hr : r ≤ 3 * n) (hc : c ≤ 3 * N + 1) :
    tauC dv n N pres r c = tauC (fun x m => x / m) n N pres r c := by
  have h1 : dv (c - 1) 3 = (c - 1) / 3 := hdv _ _ (by omega)
  have h2 : dv (r - 1) n = (r - 1) / n := hdv _ _ (by omega)
  have hs : (c - 1) / 3 ≤ 3 * N + 3 * n + 2 := by have := Nat.div_le_self (c - 1) 3; omega
  have h3 : ∀ s, s ≤ 3 * N + 3 * n + 2 → XC dv n 0 s = XC (fun x m => x / m) n 0 s ∧
      XC dv n 1 s = XC (fun x m => x / m) n 1 s ∧ XC dv n 2 s = XC (fun x m => x / m) n 2 s := by
    intro s hs'
    have e1 : dv s n = s / n := hdv _ _ hs'
    have hs1 : s / n ≤ 3 * N + 3 * n + 2 := le_trans (Nat.div_le_self _ _) hs'
    have e2 : dv (s / n) n = s / n / n := hdv _ _ hs1
    have hs2 : s / n / n ≤ 3 * N + 3 * n + 2 := le_trans (Nat.div_le_self _ _) hs1
    have e3 : dv (s / n / n) n = s / n / n / n := hdv _ _ hs2
    unfold XC modC
    simp only [e1, e2, e3, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl
  have hmod : modC dv (c - 1) 3 = modC (fun x m => x / m) (c - 1) 3 := by unfold modC; rw [h1]
  have hF : FcC dv c = FcC (fun x m => x / m) c := by unfold FcC; rw [hmod]
  have hXF : ∀ F, F < 3 → XC dv n F ((c - 1) / 3) = XC (fun x m => x / m) n F ((c - 1) / 3) := by
    intro F hF3
    obtain ⟨a, b, d⟩ := h3 _ hs
    interval_cases F <;> assumption
  have hR : rhoC dv n c = rhoC (fun x m => x / m) n c := by
    unfold rhoC; rw [hF, h1, hXF _ (by unfold FcC; exact pcol_lt _)]
  have hP : colPB dv N pres c = colPB (fun x m => x / m) N pres c := by unfold colPB; rw [h1]
  unfold tauC
  rw [hP, hmod, h2, hR, hF]

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_EncD

section S_Solutions_CC_EncD2

namespace QECDecodingHardness.AllThree.CC

open Finset PricingWithTips

def TPL : List (List (ℕ × ℕ)) := (List.range 28).map (fun i => (tmOf i).defs.map (fun k => (k / 64, k % 64)))

theorem tmOf_big (j : ℕ) : tmOf (j + 27) = ⟨[], [], [[]]⟩ := rfl

theorem TPL_get (i : ℕ) : TPL[i]?.getD [] = (tmOf i).defs.map (fun k => (k / 64, k % 64)) := by
  unfold TPL
  by_cases hi : i < 28
  · rw [List.getElem?_map, List.getElem?_range hi]; rfl
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 27 := ⟨i - 27, by omega⟩
    rw [tmOf_big]; rfl

def KN (n : ℕ) : ℕ := 48 * (3 * (n * n * n) + 2) + 48 * (3 * n + 1) + 10

theorem kI_eq (I : ThreeDMInstance) : kI I = KN I.1 := by
  unfold kI KN; rw [pow_three']

def cellsL (R : ℕ → List ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  (R (3 * n + 1)).flatMap (fun r => (R (3 * (n * n * n) + 2)).map (fun c => (r, c)))

def placeP (n r c : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ :=
  (ab.1 + 16 * c + 16 * r + (KN n + 2) - 4, ab.2 + 16 * c + (KN n + 2) - (40 + 32 * r))

def DlC (R : ℕ → List ℕ) (dv : ℕ → ℕ → ℕ) (pres : ℕ → Bool) (n : ℕ) : List (ℕ × ℕ) :=
  (cellsL R n).flatMap (fun rc =>
    (TPL[tauC dv n (n * n * n) pres rc.1 rc.2]?.getD []).map (placeP n rc.1 rc.2))

theorem toZ_place (n r c k : ℕ) (hr : r ≤ 3 * n) :
    toZ (KN n) (placeP n r c (k / 64, k % 64)) = emb r c k := by
  unfold toZ placeP emb KN
  generalize n * n * n = N
  simp only [Prod.mk.injEq]
  constructor <;> omega

theorem mem_DlC (I : ThreeDMInstance) (p : ℕ × ℕ) :
    p ∈ DlC List.range (fun x m => x / m) (presI I) I.1 ↔ toZ (KN I.1) p ∈ DI I := by
  unfold DlC DI
  rw [List.mem_flatMap, mem_biUnion]
  simp only [cellsL, List.mem_flatMap, List.mem_map, List.mem_range, TPL_get, cellsG, mem_product,
    mem_range, DcG, List.mem_toFinset, tauC_div, tauI, TT, pow_three']
  constructor
  · rintro ⟨rc, ⟨r, hr, c, hc, rfl⟩, ab, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨(r, c), ⟨hr, hc⟩, k, hk, (toZ_place _ _ _ _ (by omega)).symm⟩
  · rintro ⟨⟨r, c⟩, ⟨hr, hc⟩, k, hk, he⟩
    refine ⟨(r, c), ⟨r, hr, c, hc, rfl⟩, _, ⟨k, hk, rfl⟩, ?_⟩
    apply toZ_inj (KN I.1)
    rw [toZ_place _ _ _ _ (by omega), he]

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_EncD2

section S_Solutions_CC_EncO

namespace QECDecodingHardness.AllThree.CC

open Finset PricingWithTips

def encOutC (R : ℕ → List ℕ) (K : ℕ) (Dl : List (ℕ × ℕ)) : List Bool :=
  (R K).map (fun _ => true) ++ [false] ++
    (qubitsL R K).map (fun _ => true) ++ [false] ++
    (checksL R K).map (fun _ => true) ++ [false] ++
    (checksL R K).flatMap (fun c => (qubitsL R K).flatMap (fun t => [false, memP c (vertsN t)])) ++
    (checksL R K).map (fun c => memP c Dl)

theorem finRange_map_getC {β : Type} (l : List β) : (List.finRange l.length).map l.get = l := by
  apply List.ext_getElem <;> simp

theorem flatMap_finRange_getC {α β : Type} (l : List α) (h : α → List β) :
    (List.finRange l.length).flatMap (fun c => h (l.get c)) = l.flatMap h := by
  conv_rhs => rw [← finRange_map_getC l]
  rw [List.flatMap_map]

theorem map_finRange_getC {α β : Type} (l : List α) (h : α → β) :
    (List.finRange l.length).map (fun c => h (l.get c)) = l.map h := by
  conv_rhs => rw [← finRange_map_getC l]
  rw [List.map_map]; rfl

theorem decide_ite_bitC (p : Prop) [Decidable p] :
    decide ((if p then (1 : Bit) else 0) = 1) = decide p := by
  by_cases hp : p <;> simp [hp]

theorem dec01 : decide ((0 : Bit) = 1) = false := by decide

theorem encOutC_eq (K : ℕ) (D : Finset Point) (Dl : List (ℕ × ℕ))
    (hD : ∀ p, memP p Dl = decide (toZ K p ∈ D)) :
    encOutC List.range K Dl = encodeDecodingInstance (f := .colorCodeZ) ⟨K, synOf K D⟩ := by
  have hQ : (qubitsL List.range K).length = (colorQubits K).length := by
    rw [← qubitsL_map, List.length_map]
  have hC : (checksL List.range K).length = (colorChecks K).length := by
    rw [← checksL_map, List.length_map]
  unfold encOutC encodeDecodingInstance
  simp only [familySystem, colorCodeZ, systemOfLists]
  simp only [List.map_const', List.length_range, hQ, hC]
  congr 1
  · -- table
    congr 1
    symm
    refine (List.flatMap_congr (fun c _ => ?_)).trans ((flatMap_finRange_getC (colorChecks K)
      (fun c => (colorQubits K).flatMap (fun t => [false, decide (c ∈ triangleVertices t)]))).trans ?_)
    · refine (List.flatMap_congr (fun q _ => ?_)).trans (flatMap_finRange_getC (colorQubits K)
        (fun t => [false, decide ((colorChecks K).get c ∈ triangleVertices t)]))
      by_cases h : (colorChecks K).get c ∈ triangleVertices ((colorQubits K).get q)
      · simp only [h, if_true, decide_true]
        rfl
      · simp only [h, if_false, decide_false]
        rfl
    rw [← checksL_map, List.flatMap_map]
    apply List.flatMap_congr
    intro c _
    rw [← qubitsL_map, List.flatMap_map]
    apply List.flatMap_congr
    intro t _
    rw [memP_eq]
    simp only [List.cons.injEq, and_true, true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, mem_vertsN K]
  · -- syndrome
    symm
    refine (List.map_congr_left (fun c _ => ?_)).trans ((map_finRange_getC (colorChecks K)
      (fun p => decide (p ∈ D))).trans ?_)
    · show decide (synOf K D c = 1) = _
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, synOf_eq_one]
    rw [← checksL_map, List.map_map]
    apply List.map_congr_left
    intro c _
    rw [hD, Function.comp_apply]

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_EncO

section S_Solutions_CC_EncW

namespace QECDecodingHardness.AllThree.CC

open Finset PricingWithTips

def nC (w : List Bool) : ℕ := w.findIdx (fun b => !b)

def bigW (w : List Bool) : List Bool := (List.replicate 400 false).flatMap (fun _ => w)

def presW (w : List Bool) (n s : ℕ) : Bool := decide (s < n * n * n) && ((w.drop (n + 1))[s]?.getD false)

def Gcc (w : List Bool) : List Bool :=
  encOutC (rangeB (bigW w)) (KN (nC w))
    (DlC (rangeB (bigW w)) (divR (rangeB (bigW w))) (presW w (nC w)) (nC w))

theorem rep_flatMap_length (w : List Bool) (k : ℕ) :
    ((List.replicate k false).flatMap (fun _ => w)).length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatMap_cons, List.length_append, ih]; ring

theorem bigW_length (w : List Bool) : (bigW w).length = 400 * w.length :=
  rep_flatMap_length w 400

theorem getElem?_flatMap_uniformC {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (hm : ∀ a, (f a).length = m) (i j : ℕ) (hj : j < m) :
    (l.flatMap f)[i * m + j]? = (l[i]?).bind (fun a => (f a)[j]?) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [hm]; omega)]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [hm]; nlinarith), hm]
      rw [show (i + 1) * m + j - m = i * m + j by rw [Nat.succ_mul]; omega, ih]
      simp

def tblC (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) : List Bool :=
  (List.finRange n).flatMap (fun b =>
    (List.finRange n).flatMap (fun s => (List.finRange n).map (fun d => E b s d)))

theorem encode3DM_eqC (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) :
    encodeThreeDMInstance ⟨n, E⟩ = List.replicate n true ++ false :: tblC n E := by
  simp [encodeThreeDMInstance, tblC]

theorem tblC_length (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) : (tblC n E).length = n * n * n := by
  simp [tblC, List.length_flatMap, List.sum_replicate]; ring

theorem tblC_get (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) (a s d : Fin n) :
    (tblC n E)[a.val * n * n + s.val * n + d.val]? = some (E a s d) := by
  have hn : 0 < n := by have := a.2; omega
  unfold tblC
  rw [show a.val * n * n + s.val * n + d.val = a.val * (n * n) + (s.val * n + d.val) by ring,
    getElem?_flatMap_uniformC _ _ (n * n) (fun b => by simp) _ _ (by nlinarith [s.2, d.2])]
  have ha : (List.finRange n)[a.val]? = some a := by simp
  have hs : (List.finRange n)[s.val]? = some s := by simp
  rw [ha, Option.bind_some, getElem?_flatMap_uniformC _ _ n (fun b => by simp) _ _ d.2, hs,
    Option.bind_some]
  simp

theorem findIdx_repC (k : ℕ) (t : List Bool) :
    (List.replicate k true ++ false :: t).findIdx (fun b => !b) = k := by
  induction k with
  | zero => rw [List.replicate_zero, List.nil_append, List.findIdx_cons]; rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.findIdx_cons, ih]; rfl

theorem nC_eq (I : ThreeDMInstance) : nC (encodeThreeDMInstance I) = I.1 := by
  obtain ⟨n, E⟩ := I
  rw [encode3DM_eqC]; exact findIdx_repC n _

theorem wC_length (I : ThreeDMInstance) :
    (encodeThreeDMInstance I).length = I.1 + 1 + I.1 * I.1 * I.1 := by
  obtain ⟨n, E⟩ := I
  rw [encode3DM_eqC]; simp [tblC_length]; ring

theorem presW_eq (I : ThreeDMInstance) : presW (encodeThreeDMInstance I) I.1 = presI I := by
  funext s
  obtain ⟨n, E⟩ := I
  unfold presW presI
  simp only [pow_three']
  by_cases hs : s < n * n * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hs
      · exact h
    rw [dif_pos hs]
    simp only [hs, decide_true, Bool.true_and]
    have hw : encodeThreeDMInstance ⟨n, E⟩ = (List.replicate n true ++ [false]) ++ tblC n E := by
      rw [encode3DM_eqC]; simp
    rw [hw, List.drop_left' (by simp)]
    have ha : s / n / n % n = s / n / n := Nat.mod_eq_of_lt (by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]; simpa [Nat.mul_assoc] using hs)
    have key : s = (s / n / n % n) * n * n + (s / n % n) * n + s % n := by
      rw [ha]
      have h1 := Nat.div_add_mod s n
      have h2 := Nat.div_add_mod (s / n) n
      nlinarith [h1, h2]
    have := tblC_get n E ⟨s / n / n % n, Nat.mod_lt _ hn⟩ ⟨s / n % n, Nat.mod_lt _ hn⟩
      ⟨s % n, Nat.mod_lt _ hn⟩
    simp only at this
    rw [← key] at this
    rw [this]; rfl
  · rw [dif_neg hs]; simp [hs]

theorem DlC_congr (R : ℕ → List ℕ) (dv : ℕ → ℕ → ℕ) (pres : ℕ → Bool) (n : ℕ)
    (hR : ∀ m, m ≤ 3 * (n * n * n) + 3 * n + 3 → R m = List.range m)
    (hdv : ∀ x m, x ≤ 3 * (n * n * n) + 3 * n + 2 → dv x m = x / m) :
    DlC R dv pres n = DlC List.range (fun x m => x / m) pres n := by
  unfold DlC cellsL
  rw [hR (3 * n + 1) (by omega), hR (3 * (n * n * n) + 2) (by omega)]
  apply List.flatMap_congr
  intro rc hrc
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hrc
  obtain ⟨r, hr, c, hc, rfl⟩ := hrc
  rw [tauC_congr dv n (n * n * n) pres r c hdv (by omega) (by omega)]

theorem Gcc_correct (I : ThreeDMInstance) :
    Gcc (encodeThreeDMInstance I) =
      encodeDecodingInstance (f := .colorCodeZ) ⟨kI I, synOf (kI I) (DI I)⟩ := by
  have hwl := wC_length I
  have hBl : (bigW (encodeThreeDMInstance I)).length = 400 * (I.1 + 1 + I.1 * I.1 * I.1) := by
    rw [bigW_length, hwl]
  unfold Gcc
  rw [nC_eq, presW_eq]
  set B := bigW (encodeThreeDMInstance I)
  have hR : ∀ m, m ≤ 2 * KN I.1 + 5 → rangeB B m = List.range m := by
    intro m hm; apply rangeB_eq; rw [hBl]; unfold KN at hm; nlinarith
  have hR' : ∀ m, m ≤ 3 * (I.1 * I.1 * I.1) + 3 * I.1 + 3 → rangeB B m = List.range m := by
    intro m hm; apply hR; unfold KN; omega
  have hdv : ∀ x m, x ≤ 3 * (I.1 * I.1 * I.1) + 3 * I.1 + 2 → divR (rangeB B) x m = x / m :=
    fun x m hx => divR_eq (hR' (x + 1) (by omega)) m
  rw [DlC_congr _ _ _ _ hR' hdv]
  have hE : encOutC (rangeB B) (KN I.1) (DlC List.range (fun x m => x / m) (presI I) I.1) =
      encOutC List.range (KN I.1) (DlC List.range (fun x m => x / m) (presI I) I.1) := by
    unfold encOutC checksL qubitsL boxL
    rw [hR (KN I.1) (by omega), hR (2 * KN I.1 + 5) le_rfl]
  rw [hE, encOutC_eq (KN I.1) (DI I)]
  · rw [kI_eq]
  · intro p
    rw [memP_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, mem_DlC]

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_EncW

section S_Solutions_CC_EncP

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree.CC

theorem nC_poly : Poly nC := by unfold nC; fun_prop
theorem bigW_poly : Poly bigW := by unfold bigW; fun_prop

theorem divRB_poly : Poly (fun x : List Bool × ℕ × ℕ => divR (rangeB x.1) x.2.1 x.2.2) := by
  unfold divR; fun_prop
@[fun_prop] theorem divRB_poly' {α : Type} [Coding α] {B : α → List Bool} {a b : α → ℕ}
    (hB : Poly B) (ha : Poly a) (hb : Poly b) : Poly (fun x => divR (rangeB (B x)) (a x) (b x)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ => divR (rangeB x.1) x.2.1 x.2.2)
    (g := fun x => (B x, a x, b x)) divRB_poly (Poly.pair hB (Poly.pair ha hb))

theorem presW_poly : Poly (fun x : List Bool × ℕ × ℕ => presW x.1 x.2.1 x.2.2) := by
  unfold presW; fun_prop
@[fun_prop] theorem presW_poly' {α : Type} [Coding α] {w : α → List Bool} {a b : α → ℕ}
    (hw : Poly w) (ha : Poly a) (hb : Poly b) : Poly (fun x => presW (w x) (a x) (b x)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ => presW x.1 x.2.1 x.2.2)
    (g := fun x => (w x, a x, b x)) presW_poly (Poly.pair hw (Poly.pair ha hb))

@[fun_prop] theorem pcol_poly' {α : Type} [Coding α] {a : α → ℕ} (ha : Poly a) :
    Poly (fun x => pcol (a x)) := by unfold pcol; fun_prop

theorem tauW_poly : Poly (fun x : List Bool × List Bool × ℕ × ℕ × ℕ =>
    tauC (divR (rangeB x.1)) x.2.2.1 (x.2.2.1 * x.2.2.1 * x.2.2.1) (presW x.2.1 x.2.2.1)
      x.2.2.2.1 x.2.2.2.2) := by
  unfold tauC rhoC XC FcC colPB modC; fun_prop

@[fun_prop] theorem tauW_poly' {α : Type} [Coding α] {B w : α → List Bool} {n r c : α → ℕ}
    (hB : Poly B) (hw : Poly w) (hn : Poly n) (hr : Poly r) (hc : Poly c) :
    Poly (fun x => tauC (divR (rangeB (B x))) (n x) (n x * n x * n x) (presW (w x) (n x)) (r x) (c x)) :=
  Poly.comp (f := fun x : List Bool × List Bool × ℕ × ℕ × ℕ =>
    tauC (divR (rangeB x.1)) x.2.2.1 (x.2.2.1 * x.2.2.1 * x.2.2.1) (presW x.2.1 x.2.2.1)
      x.2.2.2.1 x.2.2.2.2)
    (g := fun x => (B x, w x, n x, r x, c x)) tauW_poly
    (Poly.pair hB (Poly.pair hw (Poly.pair hn (Poly.pair hr hc))))

theorem placeP_poly : Poly (fun x : ℕ × ℕ × ℕ × (ℕ × ℕ) => placeP x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold placeP KN; fun_prop
@[fun_prop] theorem placeP_poly' {α : Type} [Coding α] {n r c : α → ℕ} {ab : α → ℕ × ℕ}
    (hn : Poly n) (hr : Poly r) (hc : Poly c) (hab : Poly ab) :
    Poly (fun x => placeP (n x) (r x) (c x) (ab x)) :=
  Poly.comp (f := fun x : ℕ × ℕ × ℕ × (ℕ × ℕ) => placeP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (g := fun x => (n x, r x, c x, ab x)) placeP_poly
    (Poly.pair hn (Poly.pair hr (Poly.pair hc hab)))

theorem DlW_poly : Poly (fun x : List Bool × List Bool × ℕ =>
    DlC (rangeB x.1) (divR (rangeB x.1)) (presW x.2.1 x.2.2) x.2.2) := by
  unfold DlC cellsL; fun_prop

theorem ckN_poly : Poly (fun x : ℕ × (ℕ × ℕ) => ckN x.1 x.2) := by unfold ckN; fun_prop
@[fun_prop] theorem ckN_poly' {α : Type} [Coding α] {K : α → ℕ} {p : α → ℕ × ℕ}
    (hK : Poly K) (hp : Poly p) : Poly (fun x => ckN (K x) (p x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × ℕ) => ckN x.1 x.2) (g := fun x => (K x, p x)) ckN_poly
    (Poly.pair hK hp)

theorem vertsN_poly : Poly vertsN := by unfold vertsN; fun_prop
@[fun_prop] theorem vertsN_poly' {α : Type} [Coding α] {t : α → Bool × ℕ × ℕ}
    (ht : Poly t) : Poly (fun x => vertsN (t x)) := Poly.comp vertsN_poly ht

theorem eqP_poly : Poly (fun x : (ℕ × ℕ) × (ℕ × ℕ) => eqP x.1 x.2) := by unfold eqP; fun_prop
@[fun_prop] theorem eqP_poly' {α : Type} [Coding α] {p q : α → ℕ × ℕ}
    (hp : Poly p) (hq : Poly q) : Poly (fun x => eqP (p x) (q x)) :=
  Poly.comp (f := fun x : (ℕ × ℕ) × (ℕ × ℕ) => eqP x.1 x.2) (g := fun x => (p x, q x)) eqP_poly
    (Poly.pair hp hq)

theorem memP_poly : Poly (fun x : (ℕ × ℕ) × List (ℕ × ℕ) => memP x.1 x.2) := by unfold memP; fun_prop
@[fun_prop] theorem memP_poly' {α : Type} [Coding α] {p : α → ℕ × ℕ} {l : α → List (ℕ × ℕ)}
    (hp : Poly p) (hl : Poly l) : Poly (fun x => memP (p x) (l x)) :=
  Poly.comp (f := fun x : (ℕ × ℕ) × List (ℕ × ℕ) => memP x.1 x.2) (g := fun x => (p x, l x)) memP_poly
    (Poly.pair hp hl)

theorem qbN_poly : Poly (fun x : ℕ × (Bool × ℕ × ℕ) => qbN x.1 x.2) := by unfold qbN; fun_prop
@[fun_prop] theorem qbN_poly' {α : Type} [Coding α] {K : α → ℕ} {t : α → Bool × ℕ × ℕ}
    (hK : Poly K) (ht : Poly t) : Poly (fun x => qbN (K x) (t x)) :=
  Poly.comp (f := fun x : ℕ × (Bool × ℕ × ℕ) => qbN x.1 x.2) (g := fun x => (K x, t x)) qbN_poly
    (Poly.pair hK ht)

theorem encOutW_poly : Poly (fun x : List Bool × ℕ × List (ℕ × ℕ) => encOutC (rangeB x.1) x.2.1 x.2.2) := by
  unfold encOutC checksL qubitsL boxL; fun_prop

theorem Gcc_poly : Poly Gcc := by
  have hn := nC_poly
  have hB := bigW_poly
  have hD : Poly (fun w : List Bool => DlC (rangeB (bigW w)) (divR (rangeB (bigW w))) (presW w (nC w)) (nC w)) :=
    Poly.comp (f := fun x : List Bool × List Bool × ℕ =>
      DlC (rangeB x.1) (divR (rangeB x.1)) (presW x.2.1 x.2.2) x.2.2)
      (g := fun w => (bigW w, w, nC w)) DlW_poly (Poly.pair hB (Poly.pair Poly.identity hn))
  have hK : Poly (fun w : List Bool => KN (nC w)) := by unfold KN; fun_prop
  unfold Gcc
  exact Poly.comp (f := fun x : List Bool × ℕ × List (ℕ × ℕ) => encOutC (rangeB x.1) x.2.1 x.2.2)
    (g := fun w => (bigW w, KN (nC w), DlC (rangeB (bigW w)) (divR (rangeB (bigW w))) (presW w (nC w)) (nC w)))
    encOutW_poly (Poly.pair hB (Poly.pair hK hD))

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_EncP

section S_Solutions_CC_Mono

namespace QECDecodingHardness.AllThree.CC

open Finset

theorem mem_colorQubits_iff (k : ℕ) (t : Triangle) :
    t ∈ colorQubits k ↔ (-((k : ℤ) + 2) ≤ t.2.1 ∧ t.2.1 < (k : ℤ) + 3 ∧
      -((k : ℤ) + 2) ≤ t.2.2 ∧ t.2.2 < (k : ℤ) + 3) ∧ inColorQubits k t := by
  obtain ⟨b, p⟩ := t
  unfold colorQubits
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq, mem_integerBox]
  constructor
  · rintro ⟨b', -, ⟨q, hq, h⟩, hi⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hq, hi⟩
  · rintro ⟨hq, hi⟩
    exact ⟨b, by cases b <;> simp, ⟨p, hq, rfl⟩, hi⟩

theorem two_le_card_of {s : Finset Point} {a b : Point} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    2 ≤ s.card := by
  have : ({a, b} : Finset Point) ⊆ s := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have h2 := card_le_card this
  rw [card_pair hab] at h2; exact h2

theorem inColorQubits_succ (k : ℕ) (t : Triangle) (h : inColorQubits k t) :
    inColorQubits (k + 1) t := by
  unfold inColorQubits at h ⊢
  rw [if_neg (by omega)]
  left
  by_cases hk : k = 0
  · rw [if_pos hk] at h
    subst hk h
    refine two_le_card_of (a := (0, 0)) (b := (1, 0)) ?_ ?_ (by decide)
    · simp only [mem_filter, triangleVertices]; refine ⟨by simp, ?_⟩; unfold inColorChecks; norm_num
    · simp only [mem_filter, triangleVertices]; refine ⟨by simp, ?_⟩; unfold inColorChecks; norm_num
  rw [if_neg hk] at h
  rcases h with h | rfl | rfl | rfl
  · refine le_trans h (card_le_card ?_)
    intro p hp
    simp only [mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have := hp.2; unfold inColorChecks at this ⊢; push_cast; omega
  · refine two_le_card_of (a := (0, -(k : ℤ))) (b := (0, -(k : ℤ) + 1)) ?_ ?_
      (by simp [Prod.ext_iff])
    · simp only [mem_filter, triangleVertices, if_true]
      refine ⟨by simp, ?_⟩; unfold inColorChecks; push_cast; omega
    · simp only [mem_filter, triangleVertices, if_true]
      refine ⟨by simp [triangleVertices] <;> omega, ?_⟩
      unfold inColorChecks; push_cast; omega
  · refine two_le_card_of (a := (-(k : ℤ) + 1, (k : ℤ))) (b := (-(k : ℤ), (k : ℤ) + 1)) ?_ ?_
      (by simp only [ne_eq, Prod.mk.injEq, not_and]; omega)
    · simp only [mem_filter, triangleVertices, if_true]
      refine ⟨by simp, ?_⟩; unfold inColorChecks; push_cast; omega
    · simp only [mem_filter, triangleVertices, if_true]
      refine ⟨by simp, ?_⟩; unfold inColorChecks; push_cast; omega
  · refine two_le_card_of (a := ((k : ℤ), 0)) (b := ((k : ℤ) + 1, 0)) ?_ ?_
      (by simp only [ne_eq, Prod.mk.injEq, not_and]; omega)
    · simp only [mem_filter, triangleVertices, if_true]
      refine ⟨by simp [triangleVertices] <;> omega, ?_⟩
      unfold inColorChecks; push_cast; omega
    · simp only [mem_filter, triangleVertices, if_true]
      refine ⟨by simp [triangleVertices] <;> omega, ?_⟩
      unfold inColorChecks; push_cast; omega

theorem newTip_not (k : ℕ) : ¬ inColorQubits k (true, (-1, -((k : ℤ) + 1))) := by
  unfold inColorQubits
  split_ifs with hk
  · simp
  · rintro (h | h | h | h)
    · have : (triangleVertices (true, (-1, -((k : ℤ) + 1)))).filter (inColorChecks k) = ∅ := by
        apply filter_false_of_mem
        intro p hp
        simp only [triangleVertices, if_true, mem_insert, mem_singleton] at hp
        unfold inColorChecks
        rcases hp with rfl | rfl | rfl <;> simp only <;> omega
      rw [this] at h; simp at h
    · simp only [Prod.mk.injEq, true_and] at h; omega
    · simp only [Prod.mk.injEq, true_and] at h; omega
    · simp only [Prod.mk.injEq, true_and] at h; omega

theorem colorQubits_length_lt (k : ℕ) : (colorQubits k).length < (colorQubits (k + 1)).length := by
  classical
  rw [← List.toFinset_card_of_nodup (colorQubits_nodup k),
    ← List.toFinset_card_of_nodup (colorQubits_nodup (k + 1))]
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨(true, (-1, -((k : ℤ) + 1))), ?_, ?_⟩
    · rw [List.mem_toFinset, mem_colorQubits_iff]
      refine ⟨by push_cast; omega, ?_⟩
      unfold inColorQubits
      rw [if_neg (by omega)]
      right; left; push_cast; rfl
    · rw [List.mem_toFinset, mem_colorQubits_iff]
      exact fun h => newTip_not k h.2
  · intro t ht
    rw [List.mem_toFinset, mem_colorQubits_iff] at ht ⊢
    exact ⟨by push_cast; omega, inColorQubits_succ k t ht.2⟩

theorem colorQubits_length_mono : StrictMono (fun k => (colorQubits k).length) :=
  strictMono_nat_of_lt_succ colorQubits_length_lt

theorem colorQubits_length_ge (k : ℕ) : k + 1 ≤ (colorQubits k).length := by
  induction k with
  | zero =>
    have : (colorQubits 0).length = (colorQubits 0).length := rfl
    rw [← List.toFinset_card_of_nodup (colorQubits_nodup 0)]
    apply Finset.card_pos.2
    refine ⟨(false, (0, 0)), ?_⟩
    rw [List.mem_toFinset, mem_colorQubits_iff]
    refine ⟨by norm_num, ?_⟩
    unfold inColorQubits; simp
  | succ k ih => have := colorQubits_length_lt k; omega

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Mono

section S_Solutions_CC_Dec

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree.CC

def big4 (r : List Bool) : List Bool := r ++ r ++ r ++ r

def findK (r : List Bool) : ℕ :=
  (rangeB (big4 r) (big4 r).length).findIdx
    (fun k => decide (2 * (qubitsL (rangeB (big4 r)) k).length = r.length))

def pairsC (r : List Bool) (m : ℕ) : List (Bool × Bool) :=
  (rangeB (big4 r) m).map (fun q => (r[2 * q]?.getD false, r[2 * q + 1]?.getD false))

def zsC (r : List Bool) (K : ℕ) : List ((Bool × ℕ × ℕ) × Bool × Bool) :=
  (qubitsL (rangeB (big4 r)) K).zip (pairsC r (qubitsL (rangeB (big4 r)) K).length)

def weightC (r : List Bool) (K : ℕ) : ℕ := ((zsC r K).filter (fun z => z.2.1 || z.2.2)).length

def suppC (r : List Bool) (K : ℕ) : List (Bool × ℕ × ℕ) :=
  ((zsC r K).filter (fun z => z.2.2)).map (fun z => z.1)

def evenC (r : List Bool) (m : ℕ) : Bool :=
  !((rangeB (big4 r) (m + 1)).filter (fun i => decide (2 * i = m))).isEmpty

def defectsC (r : List Bool) (K : ℕ) : ℕ :=
  ((checksL (rangeB (big4 r)) K).filter (fun c =>
    !evenC r ((suppC r K).filter (fun t => memP c (vertsN t))).length)).length

def decC (r : List Bool) : Bool := decide (weightC r (findK r) ≤ defectsC r (findK r))

def ccDecoder (a : List Bool) : Bool := (a.head?.getD false) && decC a.tail

section PolyProofs

theorem big4_poly : Poly big4 := by unfold big4; fun_prop
@[fun_prop] theorem big4_poly' {α : Type} [Coding α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun x => big4 (f x)) := Poly.comp big4_poly hf

theorem qubitsW_poly : Poly (fun x : List Bool × ℕ => qubitsL (rangeB x.1) x.2) := by
  unfold qubitsL boxL; fun_prop
@[fun_prop] theorem qubitsW_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => qubitsL (rangeB (f x)) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => qubitsL (rangeB x.1) x.2) (g := fun x => (f x, g x))
    qubitsW_poly (Poly.pair hf hg)

theorem checksW_poly : Poly (fun x : List Bool × ℕ => checksL (rangeB x.1) x.2) := by
  unfold checksL boxL; fun_prop
@[fun_prop] theorem checksW_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => checksL (rangeB (f x)) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => checksL (rangeB x.1) x.2) (g := fun x => (f x, g x))
    checksW_poly (Poly.pair hf hg)

theorem findK_poly : Poly findK := by
  have hf : Poly (fun x : List Bool × ℕ =>
      decide (2 * (qubitsL (rangeB (big4 x.1)) x.2).length = x.1.length)) :=
    Poly.nat_eq_comp (poly_nat_mul (OAI.MetricKMedian.Binary.Automatic.Poly.const 2)
      (poly_length_comp (qubitsW_poly' (big4_poly' Poly.fst) Poly.snd))) (poly_length_comp Poly.fst)
  have ha : Poly (fun r : List Bool => rangeB (big4 r) (big4 r).length) :=
    rangeB_poly (big4_poly' Poly.identity) (poly_length_comp (big4_poly' Poly.identity))
  unfold findK
  exact Poly.list_findIdx (f := fun (r : List Bool) (k : ℕ) =>
    decide (2 * (qubitsL (rangeB (big4 r)) k).length = r.length)) hf ha
@[fun_prop] theorem findK_poly' {α : Type} [Coding α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun x => findK (f x)) := Poly.comp findK_poly hf

theorem zsC_poly : Poly (fun x : List Bool × ℕ => zsC x.1 x.2) := by
  unfold zsC pairsC; fun_prop
@[fun_prop] theorem zsC_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => zsC (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => zsC x.1 x.2) (g := fun x => (f x, g x)) zsC_poly
    (Poly.pair hf hg)

theorem weightC_poly : Poly (fun x : List Bool × ℕ => weightC x.1 x.2) := by
  unfold weightC; fun_prop
@[fun_prop] theorem weightC_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => weightC (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => weightC x.1 x.2) (g := fun x => (f x, g x)) weightC_poly
    (Poly.pair hf hg)

theorem suppC_poly : Poly (fun x : List Bool × ℕ => suppC x.1 x.2) := by
  unfold suppC; fun_prop
@[fun_prop] theorem suppC_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => suppC (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => suppC x.1 x.2) (g := fun x => (f x, g x)) suppC_poly
    (Poly.pair hf hg)

theorem evenC_poly : Poly (fun x : List Bool × ℕ => evenC x.1 x.2) := by
  unfold evenC; fun_prop
@[fun_prop] theorem evenC_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => evenC (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => evenC x.1 x.2) (g := fun x => (f x, g x)) evenC_poly
    (Poly.pair hf hg)

theorem defectsC_poly : Poly (fun x : List Bool × ℕ => defectsC x.1 x.2) := by
  unfold defectsC; fun_prop
@[fun_prop] theorem defectsC_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => defectsC (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => defectsC x.1 x.2) (g := fun x => (f x, g x)) defectsC_poly
    (Poly.pair hf hg)

theorem decC_poly : Poly decC := by
  unfold decC
  exact Poly.nat_le_comp (weightC_poly' Poly.identity (findK_poly' Poly.identity))
    (defectsC_poly' Poly.identity (findK_poly' Poly.identity))

theorem ccDecoder_poly : Poly ccDecoder := by
  unfold ccDecoder
  exact poly_bool_and (Poly.list_head false)
    (Poly.comp (f := decC) (g := List.tail) decC_poly Poly.list_tail)

end PolyProofs

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_Dec

section S_Solutions_CC_DecC

namespace QECDecodingHardness.AllThree.CC
open Finset

theorem pairs_getElem?C {β : Type} (l : List β) (f g : β → Bool) (i : ℕ) :
    (l.flatMap (fun a => [f a, g a]))[2*i]? = (l[i]?).map f ∧
    (l.flatMap (fun a => [f a, g a]))[2*i+1]? = (l[i]?).map g := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h := ih i
      rw [show 2 * (i+1) = 2*i+1+1 by ring]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        List.getElem?_cons_succ]
      exact h

theorem pairs_lengthC {β : Type} (l : List β) (f g : β → Bool) :
    (l.flatMap (fun a => [f a, g a])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring

theorem card_univ_filter_finC {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter p).card = ((List.finRange n).filter (fun x => decide (p x))).length := by
  rw [Fin.univ_def]; rfl

theorem zip_finRangeC {β γ : Type} {n : ℕ} (l : List β) (hl : l.length = n) (g : Fin n → γ) :
    l.zip ((List.finRange n).map g) =
      (List.finRange n).map (fun q => (l[q.val]'(hl ▸ q.2), g q)) := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2; simp

theorem bit_pair_ne_zeroC (x : LocalFault) :
    decide (x ≠ 0) = (decide (x.1 = 1) || decide (x.2 = 1)) := by
  obtain ⟨a, b⟩ := x; revert a b; decide

theorem bit_mul_iteC (x y : Bit) (p : Prop) [Decidable p] :
    (0 : Bit) * x + (if p then (1 : Bit) else 0) * y = if (y = 1 ∧ p) then 1 else 0 := by
  by_cases hp : p <;> simp only [hp, if_true, if_false, and_true, and_false, one_mul, zero_mul,
    add_zero, zero_add, mul_zero]
  revert y; decide

theorem syn_eqC (K : ℕ) (e : Error (colorCodeZ K)) (c : Fin (colorChecks K).length) :
    syndrome (colorCodeZ K) e c = ∑ q : Fin (colorQubits K).length,
      (if ((e q).2 = 1 ∧ (colorChecks K).get c ∈ triangleVertices ((colorQubits K).get q))
        then (1 : Bit) else 0) := by
  unfold syndrome
  apply Finset.sum_congr rfl
  intro q _
  exact bit_mul_iteC (e q).1 (e q).2 _

theorem card_syn_eqC (K : ℕ) (e : Error (colorCodeZ K)) (g : Point → Bool)
    (hsyn : ∀ c : Fin (colorChecks K).length,
      decide (syndrome (colorCodeZ K) e c = 1) = g ((colorChecks K).get c)) :
    (univ.filter (fun c => syndrome (colorCodeZ K) e c = 1)).card = ((colorChecks K).filter g).length := by
  rw [card_univ_filter_finC]
  conv_rhs => rw [← finRange_map_getC (colorChecks K)]
  rw [List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr ?_)
  intro c _
  exact hsyn c

theorem qubitsL_agree (B : List Bool) (k : ℕ) (h : 2 * k + 5 ≤ B.length) :
    qubitsL (rangeB B) k = qubitsL List.range k := by
  unfold qubitsL boxL; rw [rangeB_eq h]

theorem checksL_agree (B : List Bool) (k : ℕ) (h : 2 * k + 5 ≤ B.length) :
    checksL (rangeB B) k = checksL List.range k := by
  unfold checksL boxL; rw [rangeB_eq h]

theorem qubitsL_length (k : ℕ) : (qubitsL List.range k).length = (colorQubits k).length := by
  rw [← qubitsL_map, List.length_map]

theorem big4_length (r : List Bool) : (big4 r).length = 4 * r.length := by
  simp [big4]; ring

theorem findK_eq (K : ℕ) (r : List Bool) (hr : r.length = 2 * (colorQubits K).length) :
    findK r = K := by
  have hge := colorQubits_length_ge K
  have hB := big4_length r
  unfold findK
  rw [rangeB_eq le_rfl, List.findIdx_eq (by simp; omega)]
  refine ⟨?_, ?_⟩
  · simp only [List.getElem_range]
    rw [decide_eq_true_iff, qubitsL_agree _ _ (by omega), qubitsL_length, hr]
  · intro j hj
    simp only [List.getElem_range, decide_eq_false_iff_not]
    rw [qubitsL_agree _ _ (by omega), qubitsL_length, hr]
    have := colorQubits_length_mono hj
    simp only at this
    omega

theorem evenC_eq (r : List Bool) (m : ℕ) (h : m + 1 ≤ (big4 r).length) :
    evenC r m = decide (Even m) := by
  unfold evenC
  rw [rangeB_eq h, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff,
    List.mem_range, decide_eq_true_eq, not_forall, not_not]
  constructor
  · rintro ⟨i, -, hi⟩; exact ⟨i, by omega⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by omega, by omega⟩

theorem decC_correct (K : ℕ) (e : Error (colorCodeZ K)) :
    decC (encodeError e) =
      decide (errorWeight e ≤ (univ.filter (fun c => syndrome _ e c = 1)).card) := by
  set nF := (colorQubits K).length with hnF
  set r := encodeError e with hr_def
  have hr : r.length = 2 * nF := by
    simp only [hr_def, encodeError]; rw [pairs_lengthC]; simp [colorCodeZ, systemOfLists, nF]
  have hge := colorQubits_length_ge K
  have hBl : (big4 r).length = 8 * nF := by rw [big4_length, hr]; ring
  have hfind : findK r = K := findK_eq K r hr
  have hag : 2 * K + 5 ≤ (big4 r).length := by omega
  set FT' := qubitsL List.range K with hFT'
  have hFTlen : FT'.length = nF := qubitsL_length K
  have hFTget : ∀ (q : ℕ) (h : q < FT'.length), toZt K FT'[q] = (colorQubits K)[q]'(by omega) := by
    intro q h
    have := List.getElem_of_eq (qubitsL_map K) (show q < (FT'.map (toZt K)).length by simpa using h)
    simpa using this
  set b1 : Fin nF → Bool := fun q => decide ((e q).1 = 1)
  set b2 : Fin nF → Bool := fun q => decide ((e q).2 = 1)
  have hpair : ∀ q : Fin nF, r[2 * q.val]?.getD false = b1 q ∧ r[2 * q.val + 1]?.getD false = b2 q := by
    intro q
    obtain ⟨h1, h2⟩ := pairs_getElem?C (List.finRange nF) b1 b2 q.val
    have hq : (List.finRange nF)[q.val]? = some q := by simp
    refine ⟨?_, ?_⟩
    · show (encodeError e)[2 * q.val]?.getD false = _
      unfold encodeError
      erw [h1, hq]; rfl
    · show (encodeError e)[2 * q.val + 1]?.getD false = _
      unfold encodeError
      erw [h2, hq]; rfl
  have hpairs : pairsC r nF = (List.finRange nF).map (fun q => (b1 q, b2 q)) := by
    unfold pairsC
    rw [rangeB_eq (by omega)]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      have := hpair ⟨i, by simpa using h2⟩
      rw [this.1, this.2]; rfl
  have hzs : zsC r K = (List.finRange nF).map (fun q => (FT'[q.val]'(by omega), b1 q, b2 q)) := by
    unfold zsC
    rw [qubitsL_agree _ _ hag, ← hFT', show pairsC r FT'.length = pairsC r nF by rw [hFTlen],
      hpairs, zip_finRangeC FT' hFTlen]
  -- weight
  have hw : weightC r K = errorWeight e := by
    rw [errorWeight, errorSupport, card_univ_filter_finC]
    unfold weightC
    rw [hzs, List.filter_map, List.length_map]
    exact congrArg List.length (List.filter_congr (fun q _ => (bit_pair_ne_zeroC (e q)).symm))
  -- defects
  have hsupp : suppC r K = ((List.finRange nF).filter b2).map (fun q => FT'[q.val]'(by omega)) := by
    unfold suppC
    rw [hzs, List.filter_map, List.map_map]
    rfl
  let cnt : Point → ℕ := fun P =>
    ((List.finRange nF).filter (fun q => b2 q && decide (P ∈ triangleVertices ((colorQubits K).get q)))).length
  have hcnt : ∀ c : ℕ × ℕ, ((suppC r K).filter (fun t => memP c (vertsN t))).length = cnt (toZ K c) := by
    intro c
    rw [hsupp, List.filter_map, List.length_map, List.filter_filter]
    refine congrArg List.length (List.filter_congr ?_)
    intro q _
    have hm : memP c (vertsN (FT'[q.val]'(by omega))) =
        decide (toZ K c ∈ triangleVertices ((colorQubits K).get q)) := by
      rw [memP_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, mem_vertsN K, hFTget]
      rfl
    simp only [Function.comp_apply, hm]
    exact Bool.and_comm _ _
  have hcntle : ∀ P, cnt P ≤ nF := fun P => by
    refine le_trans (List.length_filter_le _ _) ?_; simp
  have hdef : defectsC r K = ((colorChecks K).filter (fun P => !decide (Even (cnt P)))).length := by
    unfold defectsC
    rw [checksL_agree _ _ hag, ← checksL_map, List.filter_map, List.length_map]
    refine congrArg List.length (List.filter_congr ?_)
    intro c _
    rw [hcnt, evenC_eq _ _ (by have := hcntle (toZ K c); omega)]
    rfl
  have hsyn : ∀ c : Fin (colorChecks K).length,
      decide (syndrome (colorCodeZ K) e c = 1) = !decide (Even (cnt ((colorChecks K).get c))) := by
    intro c
    have hs := syn_eqC K e c
    rw [hs, Finset.sum_boole, card_univ_filter_finC]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    refine (ZMod.natCast_eq_one_iff_odd).trans ?_
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_even_iff_odd]
    have : ((List.finRange nF).filter (fun q => decide ((e q).2 = 1 ∧
        (colorChecks K).get c ∈ triangleVertices ((colorQubits K).get q)))).length =
        cnt ((colorChecks K).get c) := by
      refine congrArg List.length (List.filter_congr ?_)
      intro q _
      simp only [b2, Bool.decide_and]
    convert Iff.rfl using 2
    exact this.symm
  have hrhs : (univ.filter (fun c => syndrome (colorCodeZ K) e c = 1)).card =
      ((colorChecks K).filter (fun P => !decide (Even (cnt P)))).length := by
    exact card_syn_eqC K e _ hsyn
  unfold decC
  rw [hfind, hw, hdef, hrhs]

end QECDecodingHardness.AllThree.CC

end S_Solutions_CC_DecC

section S_Solutions_CC_Fam

open OAI.MetricKMedian.Binary

namespace QECDecodingHardness.AllThree.CC
open Finset PricingWithTips

theorem cc_answer (K : ℕ) (σ : Syndrome (colorCodeZ K)) (a : List Bool)
    (h : MinimumAnswer (colorCodeZ K) σ a) :
    ccDecoder a = true ↔ ∃ e : Error (colorCodeZ K), Allowed _ e ∧ syndrome _ e = σ ∧
      errorWeight e ≤ (univ.filter (fun c => σ c = 1)).card := by
  rcases h with ⟨rfl, hno⟩ | ⟨e, ⟨hA, hs, hmin⟩, rfl⟩
  · simp only [ccDecoder, List.head?_cons, Option.getD_some, Bool.false_and,
      Bool.false_eq_true, false_iff]
    rintro ⟨e, hA, hs, -⟩; exact hno ⟨e, hA, hs⟩
  · simp only [ccDecoder, List.head?_cons, Option.getD_some, Bool.true_and, List.tail_cons]
    rw [decC_correct K e, hs, decide_eq_true_iff]
    constructor
    · intro hw; exact ⟨e, hA, hs, hw⟩
    · rintro ⟨e', hA', hs', hw'⟩; exact le_trans (hmin e' hA' hs') hw'

noncomputable def gCC (I : ThreeDMInstance) : DecodingInstance .colorCodeZ :=
  ⟨kI I, synOf (kI I) (DI I)⟩

theorem cc_answer_syn (K : ℕ) (D : Finset Point) (hD : ∀ d ∈ D, d ∈ colorChecks K) (a : List Bool)
    (h : MinimumAnswer (colorCodeZ K) (synOf K D) a) :
    ccDecoder a = true ↔ ∃ e : Error (colorCodeZ K), Allowed _ e ∧ syndrome _ e = synOf K D ∧
      errorWeight e ≤ D.card := by
  refine (cc_answer K _ a h).trans
    (exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_)
  have hc := card_synOf K D hD
  constructor
  · intro h1; exact h1.trans (le_of_eq hc)
  · intro h1; exact h1.trans (le_of_eq hc.symm)

theorem gCC_correct (I : ThreeDMInstance) (a : List Bool)
    (h : MinimumAnswer (familySystem .colorCodeZ (gCC I).1) (gCC I).2 a) :
    ccDecoder a = true ↔ ThreeDMYes I :=
  (cc_answer_syn (kI I) (DI I) (DI_sub I) a h).trans (cc_decode_iff I)

theorem Gcc_correct' (I : ThreeDMInstance) : Gcc (encodeThreeDMInstance I) = encodeDecodingInstance (gCC I) :=
  Gcc_correct I

noncomputable def ccDecoderTM :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) ccDecoder :=
  ((BooleanLists.packProgram.comp ccDecoder_poly.program).congr ccDecoder
    (fun _ => rfl)).stock

noncomputable def gccProgram : PolyProgram id id Gcc :=
  ((BooleanLists.packProgram.comp Gcc_poly.program).comp BooleanLists.unpackProgram).congr Gcc
    (fun _ => rfl)

noncomputable def gCCTM :
    Turing.TM2ComputableInPolyTime encodeThreeDMInstance
      (encodeDecodingInstance (f := .colorCodeZ)) gCC :=
  (gccProgram.of_word (f := gCC) (fun I => Gcc_correct' I)).stock

theorem cc_family :
    ∃ (g : ThreeDMInstance → DecodingInstance .colorCodeZ) (D : List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance
        (encodeDecodingInstance (f := .colorCodeZ)) g) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) D) ∧
      ∀ (I : ThreeDMInstance) (a : List Bool),
        MinimumAnswer (familySystem .colorCodeZ (g I).1) (g I).2 a →
          (D a = true ↔ ThreeDMYes I) :=
  ⟨gCC, ccDecoder, ⟨gCCTM⟩, ⟨ccDecoderTM⟩, fun I a h => gCC_correct I a h⟩

end QECDecodingHardness.AllThree.CC

namespace QECDecodingHardness.AllThree
open PricingWithTips in
theorem solution_cc_check :
    ∃ (g : ThreeDMInstance → DecodingInstance .colorCodeZ) (D : List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance
        (encodeDecodingInstance (f := .colorCodeZ)) g) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) D) ∧
      ∀ (I : ThreeDMInstance) (a : List Bool),
        MinimumAnswer (familySystem .colorCodeZ (g I).1) (g I).2 a →
          (D a = true ↔ ThreeDMYes I) := CC.cc_family
end QECDecodingHardness.AllThree

end S_Solutions_CC_Fam

open QECDecodingHardness.AllThree in
open PricingWithTips in
theorem solution :
    ∃ (g : ThreeDMInstance → DecodingInstance .colorCodeZ) (D : List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance
        (encodeDecodingInstance (f := .colorCodeZ)) g) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) D) ∧
      ∀ (I : ThreeDMInstance) (a : List Bool),
        MinimumAnswer (familySystem .colorCodeZ (g I).1) (g I).2 a →
          (D a = true ↔ ThreeDMYes I) := QECDecodingHardness.AllThree.CC.cc_family
