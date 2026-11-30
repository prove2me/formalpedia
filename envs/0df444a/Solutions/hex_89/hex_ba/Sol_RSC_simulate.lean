-- Prove2me | solution 1 for RSC.simulate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:24:13.730457+00:00
-- url     : https://prove2.me/submissions/2e79e145-3e6e-41d7-968d-11b874d18a98

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_d3.hex_32.Def_FuzzyExtractors_ImprovedJSFull_Computation

section
namespace RSC

open FuzzyExtractors.ImprovedJSFull
open Turing

def simRep (T : Tape (Option Bool)) (A : ℤ → Option Bool) (p : ℤ) : Prop :=
  ∀ z : ℤ, T.nth z = A (p + z)

def simDelta : Dir → ℤ
  | .left => -1
  | .right => 1

theorem simRep_move {T : Tape (Option Bool)} {A : ℤ → Option Bool} {p : ℤ} (d : Dir)
    (h : simRep T A p) : simRep (T.move d) A (p + simDelta d) := by
  intro z
  cases d
  · rw [Tape.move_left_nth, h]
    congr 1
    simp only [simDelta]
    ring
  · rw [Tape.move_right_nth, h]
    congr 1
    simp only [simDelta]
    ring

theorem simRep_write {T : Tape (Option Bool)} {A : ℤ → Option Bool} {p : ℤ} (b : Option Bool)
    (h : simRep T A p) : simRep (T.write b) (Function.update A p b) p := by
  intro z
  rw [Tape.write_nth]
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [if_neg hz, h, Function.update_of_ne]
    omega

theorem simRep_head {T : Tape (Option Bool)} {A : ℤ → Option Bool} {p : ℤ}
    (h : simRep T A p) : T.head = A p := by
  have := h 0
  simpa using this

@[ext]
structure SimMS where
  pc : ℕ
  A : Fin 3 → ℤ → Option Bool
  p : Fin 3 → ℤ

def simSt (c : Configuration) (X : SimMS) : Prop :=
  c.pc = some X.pc ∧ ∀ i, simRep (c.tapes i) (X.A i) (X.p i)

def simIt (P : Program) (n : ℕ) (c : Configuration) : Configuration :=
  (step P false)^[n] c

def simReach (P : Program) (c : Configuration) (n : ℕ) (c' : Configuration) : Prop :=
  simIt P n c = c' ∧ ∀ j < n, (simIt P j c).pc ≠ none

def simRun (P : Program) (N : ℕ) (X Y : SimMS) : Prop :=
  ∀ c, simSt c X → ∃ n ≤ N, ∃ c', simReach P c n c' ∧ simSt c' Y

theorem simReach_trans {P : Program} {c c' c'' : Configuration} {n m : ℕ}
    (h1 : simReach P c n c') (h2 : simReach P c' m c'') : simReach P c (n + m) c'' := by
  obtain ⟨e1, h1⟩ := h1
  obtain ⟨e2, h2⟩ := h2
  refine ⟨?_, ?_⟩
  · unfold simIt at *
    rw [Nat.add_comm, Function.iterate_add_apply, e1, e2]
  · intro j hj
    by_cases hjn : j < n
    · exact h1 j hjn
    · have := h2 (j - n) (by omega)
      unfold simIt at *
      have hj' : j = (j - n) + n := by omega
      rw [hj', Function.iterate_add_apply, e1]
      exact this

theorem simRun.trans {P : Program} {N M : ℕ} {X Y Z : SimMS}
    (h1 : simRun P N X Y) (h2 : simRun P M Y Z) : simRun P (N + M) X Z := by
  intro c hc
  obtain ⟨n, hn, c', r1, hc'⟩ := h1 c hc
  obtain ⟨m, hm, c'', r2, hc''⟩ := h2 c' hc'
  exact ⟨n + m, by omega, c'', simReach_trans r1 r2, hc''⟩

theorem simRun.mono {P : Program} {N N' : ℕ} {X Y : SimMS} (h : simRun P N X Y) (hN : N ≤ N') :
    simRun P N' X Y := by
  intro c hc
  obtain ⟨n, hn, c', r, hc'⟩ := h c hc
  exact ⟨n, by omega, c', r, hc'⟩

theorem simRun.zero (P : Program) (X : SimMS) : simRun P 0 X X := by
  intro c hc
  exact ⟨0, le_rfl, c, ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hc⟩

theorem simRun.congr {P : Program} {N : ℕ} {X Y Y' : SimMS} (h : simRun P N X Y) (e : Y = Y') :
    simRun P N X Y' := e ▸ h

theorem simReach_one {P : Program} {c : Configuration} {a : ℕ} (hpc : c.pc = some a) :
    simReach P c 1 (step P false c) := by
  refine ⟨rfl, ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst this
  simp [simIt, hpc]

def simSel : Option Bool → ℕ → ℕ → ℕ → ℕ
  | none, b, _, _ => b
  | some false, _, z, _ => z
  | some true, _, _, o => o

theorem simRun_move {P : Program} {X : SimMS} {i : Fin 3} {d : Dir} {nx : ℕ}
    (h : P[X.pc]? = some (.move i d nx)) :
    simRun P 1 X ⟨nx, X.A, Function.update X.p i (X.p i + simDelta d)⟩ := by
  intro c ⟨hpc, hr⟩
  refine ⟨1, le_rfl, _, simReach_one hpc, ?_⟩
  refine ⟨?_, ?_⟩
  · simp [step, hpc, h]
  · intro j
    have hs : (step P false c).tapes = Function.update c.tapes i ((c.tapes i).move d) := by
      simp [step, hpc, h]
    rw [hs]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact simRep_move d (hr j)
    · dsimp only
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact hr j

theorem simRun_write {P : Program} {X : SimMS} {i : Fin 3} {b : Option Bool} {nx : ℕ}
    (h : P[X.pc]? = some (.write i b nx)) :
    simRun P 1 X ⟨nx, Function.update X.A i (Function.update (X.A i) (X.p i) b), X.p⟩ := by
  intro c ⟨hpc, hr⟩
  refine ⟨1, le_rfl, _, simReach_one hpc, ?_⟩
  refine ⟨?_, ?_⟩
  · simp [step, hpc, h]
  · intro j
    have hs : (step P false c).tapes = Function.update c.tapes i ((c.tapes i).write b) := by
      simp [step, hpc, h]
    rw [hs]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact simRep_write b (hr j)
    · dsimp only
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact hr j

theorem simRun_read {P : Program} {X : SimMS} {i : Fin 3} {x y z : ℕ}
    (h : P[X.pc]? = some (.read i x y z)) :
    simRun P 1 X ⟨simSel (X.A i (X.p i)) x y z, X.A, X.p⟩ := by
  intro c ⟨hpc, hr⟩
  refine ⟨1, le_rfl, _, simReach_one hpc, ?_⟩
  have hh := simRep_head (hr i)
  refine ⟨?_, ?_⟩
  · simp only [step, hpc, h]
    rw [hh]
    rcases X.A i (X.p i) with _ | _ | _ <;> rfl
  · intro j
    have hs : (step P false c).tapes = c.tapes := by
      simp [step, hpc, h]
    rw [hs]
    exact hr j

theorem simReach_halt {P : Program} {c : Configuration} {a : ℕ} (hpc : c.pc = some a)
    (h : P[a]? = some .halt) :
    simReach P c 1 { c with pc := none } := by
  have := simReach_one (P := P) hpc
  have e : step P false c = { c with pc := none } := by
    simp [step, hpc, h]
  rw [e] at this
  exact this

inductive SimPc where
  | mv (i : Fin 3) (d : Dir) (n t : ℕ)
  | scan (d : Dir) (w t : ℕ)
  | wr (i : Fin 3) (b : Option Bool) (t : ℕ)
  | br (i : Fin 3) (x y z : ℕ)
  | hlt

def SimPc.len : SimPc → ℕ
  | .mv _ _ n _ => n + 1
  | .scan _ w _ => w + 1
  | _ => 1

def SimPc.ins : SimPc → ℕ → ℕ → Instruction
  | .mv i d n t, a, j => if j < n then .move i d (a + j + 1) else .read i t t t
  | .scan d w t, a, j => if j = 0 then .read 2 t (a + 1) (a + 1)
      else .move 2 d (if j = w then a else a + j + 1)
  | .wr i b t, _, _ => .write i b t
  | .br i x y z, _, _ => .read i x y z
  | .hlt, _, _ => .halt

def simHas (P : Program) (a : ℕ) (π : SimPc) : Prop :=
  ∀ j < π.len, P[a + j]? = some (π.ins a j)

theorem simRun_straight {P : Program} {i : Fin 3} {d : Dir} {a : ℕ} (m : ℕ)
    (h : ∀ j < m, P[a + j]? = some (.move i d (a + j + 1)))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) :
    simRun P m ⟨a, A, p⟩ ⟨a + m, A, Function.update p i (p i + m * simDelta d)⟩ := by
  induction m with
  | zero =>
    have : Function.update p i (p i + ((0 : ℕ) : ℤ) * simDelta d) = p := by
      simp
    rw [this]
    exact simRun.zero P _
  | succ m ih =>
    have ih' := ih (fun j hj => h j (by omega))
    have hm := h m (by omega)
    have r := simRun_move (P := P)
      (X := ⟨a + m, A, Function.update p i (p i + m * simDelta d)⟩) hm
    refine (ih'.trans r).congr ?_
    ext1
    · show a + m + 1 = a + (m + 1)
      omega
    · rfl
    · simp only [Function.update_idem, Function.update_self]
      push_cast
      ring_nf

theorem simPiece_mv {P : Program} {i : Fin 3} {d : Dir} {n t a : ℕ}
    (h : simHas P a (.mv i d n t)) (X : SimMS) (hpc : X.pc = a) :
    simRun P (n + 1) X ⟨t, X.A, Function.update X.p i (X.p i + n * simDelta d)⟩ := by
  obtain ⟨pc, A, p⟩ := X
  simp only at hpc
  subst hpc
  have r1 := simRun_straight (P := P) (i := i) (d := d) (a := pc) n (fun j hj => by
    have := h j (by simp [SimPc.len]; omega)
    simpa [SimPc.ins, hj] using this) A p
  have hj := h n (by simp [SimPc.len])
  simp only [SimPc.ins, lt_irrefl, if_false] at hj
  have r2 := simRun_read (P := P)
    (X := ⟨pc + n, A, Function.update p i (p i + n * simDelta d)⟩) hj
  refine (r1.trans r2).congr ?_
  ext1
  · simp only
    rcases A i (Function.update p i (p i + n * simDelta d) i) with _ | _ | _ <;> rfl
  · rfl
  · rfl

theorem simPiece_wr {P : Program} {i : Fin 3} {b : Option Bool} {t a : ℕ}
    (h : simHas P a (.wr i b t)) (X : SimMS) (hpc : X.pc = a) :
    simRun P 1 X ⟨t, Function.update X.A i (Function.update (X.A i) (X.p i) b), X.p⟩ := by
  have hj := h 0 (by simp [SimPc.len])
  simp only [SimPc.ins, Nat.add_zero] at hj
  rw [← hpc] at hj
  exact simRun_write hj

theorem simPiece_br {P : Program} {i : Fin 3} {x y z a : ℕ}
    (h : simHas P a (.br i x y z)) (X : SimMS) (hpc : X.pc = a) :
    simRun P 1 X ⟨simSel (X.A i (X.p i)) x y z, X.A, X.p⟩ := by
  have hj := h 0 (by simp [SimPc.len])
  simp only [SimPc.ins, Nat.add_zero] at hj
  rw [← hpc] at hj
  exact simRun_read hj

theorem simPiece_scan {P : Program} {d : Dir} {w t a : ℕ} (hw : 1 ≤ w)
    (h : simHas P a (.scan d w t)) (m : ℕ) :
    ∀ (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ),
    (∀ j < m, A 2 (p 2 + j * (w * simDelta d)) ≠ none) →
    A 2 (p 2 + m * (w * simDelta d)) = none →
    simRun P (m * (w + 1) + 1) ⟨a, A, p⟩
      ⟨t, A, Function.update p 2 (p 2 + m * (w * simDelta d))⟩ := by
  induction m with
  | zero =>
    intro A p _ hb
    have hj := h 0 (by simp [SimPc.len])
    simp only [SimPc.ins, Nat.add_zero, if_true] at hj
    have r := simRun_read (P := P) (X := ⟨a, A, p⟩) hj
    refine (r.mono (by omega)).congr ?_
    ext1
    · simp only
      simp only [Nat.cast_zero, zero_mul, add_zero] at hb
      rw [hb]
      rfl
    · rfl
    · simp
  | succ m ih =>
    intro A p hs hb
    have h0 : A 2 (p 2) ≠ none := by
      have := hs 0 (by omega)
      simpa using this
    have hj := h 0 (by simp [SimPc.len])
    simp only [SimPc.ins, Nat.add_zero, if_true] at hj
    have r1 := simRun_read (P := P) (X := ⟨a, A, p⟩) hj
    have e1 : simSel (A 2 (p 2)) t (a + 1) (a + 1) = a + 1 := by
      rcases hA : A 2 (p 2) with _ | _ | _
      · exact absurd hA h0
      · rfl
      · rfl
    rw [e1] at r1
    have r2 := simRun_straight (P := P) (i := 2) (d := d) (a := a + 1) (w - 1) (fun j hj => by
      have hne : j + 1 ≠ w := by omega
      rw [show a + 1 + j = a + (j + 1) by omega, h (j + 1) (by simp [SimPc.len]; omega)]
      simp only [SimPc.ins, Nat.succ_ne_zero, hne, if_false]) A p
    have hl := h w (by simp [SimPc.len])
    have hw0 : w ≠ 0 := by omega
    simp only [SimPc.ins, hw0, if_false, if_true] at hl
    have hl' : P[a + 1 + (w - 1)]? = some (.move 2 d a) := by
      rw [show a + 1 + (w - 1) = a + w by omega]
      exact hl
    have r3 := simRun_move (P := P)
      (X := ⟨a + 1 + (w - 1), A, Function.update p 2 (p 2 + ((w - 1 : ℕ) : ℤ) * simDelta d)⟩) hl'
    have e3 : Function.update (Function.update p 2 (p 2 + ((w - 1 : ℕ) : ℤ) * simDelta d)) 2
        (Function.update p 2 (p 2 + ((w - 1 : ℕ) : ℤ) * simDelta d) 2 + simDelta d) =
        Function.update p 2 (p 2 + (w : ℤ) * simDelta d) := by
      simp only [Function.update_idem, Function.update_self]
      congr 1
      push_cast [Nat.cast_sub hw]
      ring_nf
    rw [e3] at r3
    set p' := Function.update p 2 (p 2 + (w : ℤ) * simDelta d) with hp'
    have hp2 : p' 2 = p 2 + (w : ℤ) * simDelta d := by simp [hp']
    have r4 := ih A p' (fun j hj => by
      have := hs (j + 1) (by omega)
      rw [hp2]
      convert this using 2
      push_cast
      ring) (by
      rw [hp2]
      convert hb using 2
      push_cast
      ring)
    refine (((r1.trans r2).trans r3).trans r4).mono ?_ |>.congr ?_
    · have : w - 1 + 1 = w := by omega
      nlinarith
    · ext1
      · rfl
      · rfl
      · simp only [hp', Function.update_idem, Function.update_self]
        congr 1
        push_cast
        ring

end RSC
end

section
namespace RSC

open FuzzyExtractors.ImprovedJSFull
open Turing

section Enc

variable {K : Type} [DecidableEq K] {w : ℕ} (e : K ≃ Fin (w + 1))

def simEnc (S : K → List Bool) (x : ℤ) : Option Bool :=
  if x < 0 then none
  else (S (e.symm ⟨x.toNat % (w + 1), Nat.mod_lt _ (Nat.succ_pos w)⟩)).reverse[x.toNat / (w + 1)]?

def simPos (g : ℕ) (k : K) : ℤ := ((g * (w + 1) + (e k : ℕ) : ℕ) : ℤ)

theorem simPos_eq (g : ℕ) (k : K) : simPos e g k = (e k : ℤ) + g * (w + 1) := by
  simp only [simPos]
  push_cast
  ring

theorem simMod_aux (g r : ℕ) (hr : r < w + 1) :
    (g * (w + 1) + r) % (w + 1) = r ∧ (g * (w + 1) + r) / (w + 1) = g := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos w), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem simEnc_pos (S : K → List Bool) (g : ℕ) (k : K) :
    simEnc e S (simPos e g k) = (S k).reverse[g]? := by
  unfold simEnc simPos
  rw [if_neg (by omega)]
  simp only [Int.toNat_natCast]
  obtain ⟨h1, h2⟩ := simMod_aux (w := w) g (e k) (e k).isLt
  have : (⟨(g * (w + 1) + (e k : ℕ)) % (w + 1), Nat.mod_lt _ (Nat.succ_pos w)⟩ : Fin (w + 1)) =
      e k := Fin.ext h1
  rw [this, Equiv.symm_apply_apply, h2]

theorem simEnc_at (S : K → List Bool) (k : K) (g : ℕ) (z : ℤ)
    (hz : z = (e k : ℤ) + g * (w + 1)) : simEnc e S z = (S k).reverse[g]? := by
  rw [hz, ← simPos_eq]
  exact simEnc_pos e S g k

theorem simEnc_neg (S : K → List Bool) (z : ℤ) (hz : z < 0) : simEnc e S z = none := by
  unfold simEnc
  rw [if_pos hz]

theorem simPos_decomp (z : ℤ) (hz : 0 ≤ z) : ∃ g k, z = simPos e g k := by
  refine ⟨z.toNat / (w + 1), e.symm ⟨z.toNat % (w + 1), Nat.mod_lt _ (Nat.succ_pos w)⟩, ?_⟩
  unfold simPos
  rw [Equiv.apply_symm_apply]
  simp only
  rw [Nat.div_add_mod']
  omega

theorem simPos_inj {g g' : ℕ} {k k' : K} (h : simPos e g k = simPos e g' k') : g = g' ∧ k = k' := by
  unfold simPos at h
  have h' : g * (w + 1) + (e k : ℕ) = g' * (w + 1) + (e k' : ℕ) := by exact_mod_cast h
  obtain ⟨a1, a2⟩ := simMod_aux (w := w) g (e k) (e k).isLt
  obtain ⟨b1, b2⟩ := simMod_aux (w := w) g' (e k') (e k').isLt
  refine ⟨?_, ?_⟩
  · rw [← a2, ← b2, h']
  · apply e.injective
    apply Fin.ext
    rw [← a1, ← b1, h']

theorem simRev_cons (b : Bool) (l : List Bool) (g : ℕ) :
    (b :: l).reverse[g]? = if g = l.length then some b else l.reverse[g]? := by
  rw [List.reverse_cons, List.getElem?_append]
  simp only [List.length_reverse]
  by_cases h1 : g < l.length
  · rw [if_pos h1, if_neg (by omega)]
  · rw [if_neg h1]
    by_cases h2 : g = l.length
    · subst h2
      simp
    · rw [if_neg h2]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem simEnc_push (S : K → List Bool) (k : K) (b : Bool) :
    simEnc e (Function.update S k (b :: S k)) =
      Function.update (simEnc e S) (simPos e (S k).length k) (some b) := by
  funext z
  by_cases hz : z < 0
  · rw [simEnc_neg e _ z hz, Function.update_of_ne, simEnc_neg e _ z hz]
    unfold simPos
    omega
  · obtain ⟨g, k', rfl⟩ := simPos_decomp e z (by omega)
    rw [simEnc_pos]
    by_cases hpk : simPos e g k' = simPos e (S k).length k
    · obtain ⟨rfl, rfl⟩ := simPos_inj e hpk
      rw [Function.update_self, Function.update_self, simRev_cons, if_pos rfl]
    · rw [Function.update_of_ne hpk, simEnc_pos]
      by_cases hk : k' = k
      · subst hk
        rw [Function.update_self, simRev_cons, if_neg]
        intro hg
        exact hpk (by rw [hg])
      · rw [Function.update_of_ne hk]

theorem simEnc_pop (S : K → List Bool) (k : K) (b : Bool) (l : List Bool) (hS : S k = b :: l) :
    simEnc e (Function.update S k l) =
      Function.update (simEnc e S) (simPos e l.length k) none := by
  funext z
  by_cases hz : z < 0
  · rw [simEnc_neg e _ z hz, Function.update_of_ne, simEnc_neg e _ z hz]
    unfold simPos
    omega
  · obtain ⟨g, k', rfl⟩ := simPos_decomp e z (by omega)
    rw [simEnc_pos]
    by_cases hpk : simPos e g k' = simPos e l.length k
    · obtain ⟨rfl, rfl⟩ := simPos_inj e hpk
      rw [Function.update_self, Function.update_self]
      simp
    · rw [Function.update_of_ne hpk, simEnc_pos]
      by_cases hk : k' = k
      · subst hk
        rw [Function.update_self, hS, simRev_cons, if_neg]
        intro hg
        exact hpk (by rw [hg])
      · rw [Function.update_of_ne hk]

theorem simUpd_self (p : Fin 3 → ℤ) (hp : p 2 = 0) : Function.update p 2 0 = p := by
  rw [← hp, Function.update_eq_self]

variable {P : Program}

theorem simFind (S : K → List Bool) (k : K) {a0 a1 a2 : ℕ}
    (h0 : simHas P a0 (.mv 2 .right (e k) a1))
    (h1 : simHas P a1 (.scan .right (w + 1) a2))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) (hA : A 2 = simEnc e S) (hp : p 2 = 0) :
    simRun P ((w + 2) * ((S k).length + 2)) ⟨a0, A, p⟩
      ⟨a2, A, Function.update p 2 (simPos e (S k).length k)⟩ := by
  have r0 := simPiece_mv h0 ⟨a0, A, p⟩ rfl
  have r1 := simPiece_scan (P := P) (by omega : 1 ≤ w + 1) h1 (S k).length A
    (Function.update p 2 (p 2 + ((e k : ℕ) : ℤ) * simDelta .right))
    (fun j hj => by
      simp only [Function.update_self, hp, hA]
      rw [simEnc_at e S k j _ (by simp [simDelta])]
      simp [List.getElem?_eq_getElem (by simp; omega : j < (S k).reverse.length)])
    (by
      simp only [Function.update_self, hp, hA]
      rw [simEnc_at e S k (S k).length _ (by simp [simDelta])]
      simp)
  refine ((r0.trans r1).mono ?_).congr ?_
  · have : (e k : ℕ) < w + 1 := (e k).isLt
    nlinarith
  · ext1
    · rfl
    · rfl
    · simp only [Function.update_idem, Function.update_self, hp]
      congr 1
      rw [simPos_eq]
      simp [simDelta]

theorem simHome (k : K) {a0 a1 t : ℕ}
    (h0 : simHas P a0 (.mv 2 .right (w + 1) a1))
    (h1 : simHas P a1 (.mv 2 .left (e k) t))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) (hp : p 2 = (e k : ℤ) - (w + 1)) :
    simRun P (2 * (w + 2)) ⟨a0, A, p⟩ ⟨t, A, Function.update p 2 0⟩ := by
  have r0 := simPiece_mv h0 ⟨a0, A, p⟩ rfl
  have r1 := simPiece_mv h1
    ⟨a1, A, Function.update p 2 (p 2 + ((w + 1 : ℕ) : ℤ) * simDelta .right)⟩ rfl
  refine ((r0.trans r1).mono ?_).congr ?_
  · have : (e k : ℕ) < w + 1 := (e k).isLt
    omega
  · ext1
    · rfl
    · rfl
    · simp only [Function.update_idem, Function.update_self, hp]
      congr 1
      simp [simDelta]

theorem simReturn (S : K → List Bool) (k : K) {a0 a1 a2 t : ℕ}
    (h0 : simHas P a0 (.scan .left (w + 1) a1))
    (h1 : simHas P a1 (.mv 2 .right (w + 1) a2))
    (h2 : simHas P a2 (.mv 2 .left (e k) t))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) (hA : A 2 = simEnc e S) (m : ℕ)
    (hm : m ≤ (S k).length) (hp : p 2 = (e k : ℤ) + ((m : ℤ) - 1) * (w + 1)) :
    simRun P ((w + 2) * (m + 3)) ⟨a0, A, p⟩ ⟨t, A, Function.update p 2 0⟩ := by
  have r0 := simPiece_scan (P := P) (by omega : 1 ≤ w + 1) h0 m A p
    (fun j hj => by
      rw [hA, simEnc_at e S k (m - 1 - j) _ (by
        rw [hp]; simp only [simDelta]; push_cast [Nat.cast_sub (show j ≤ m - 1 by omega),
          Nat.cast_sub (show 1 ≤ m by omega)]; ring)]
      simp [List.getElem?_eq_getElem (by simp; omega : m - 1 - j < (S k).reverse.length)])
    (by
      rw [hA, simEnc_neg]
      rw [hp]
      simp only [simDelta]
      have : (e k : ℕ) < w + 1 := (e k).isLt
      push_cast
      nlinarith)
  have r1 := simHome e k h1 h2 A
    (Function.update p 2 (p 2 + (m : ℤ) * (((w + 1 : ℕ) : ℤ) * simDelta Dir.left))) (by
    simp only [Function.update_self, hp, simDelta]
    push_cast
    ring)
  refine ((r0.trans r1).mono ?_).congr ?_
  · nlinarith
  · ext1
    · rfl
    · rfl
    · simp only [Function.update_idem]

theorem simEnc_top (S : K → List Bool) (k : K) (A2 : ℤ → Option Bool) (hA : A2 = simEnc e S) :
    A2 ((e k : ℤ) + (((S k).length : ℤ) - 1) * (w + 1)) = (S k).head? := by
  rw [hA]
  rcases hS : S k with _ | ⟨b, l⟩
  · rw [simEnc_neg]
    · rfl
    · have : (e k : ℕ) < w + 1 := (e k).isLt
      simp only [List.length_nil, Nat.cast_zero, zero_sub]
      linarith
  · rw [simEnc_at e S k l.length _ (by simp), hS, simRev_cons, if_pos rfl]
    rfl

theorem simPush (S : K → List Bool) (k : K) (b : Bool) {a0 a1 a2 a3 a4 a5 t : ℕ}
    (h0 : simHas P a0 (.mv 2 .right (e k) a1))
    (h1 : simHas P a1 (.scan .right (w + 1) a2))
    (h2 : simHas P a2 (.wr 2 (some b) a3))
    (h3 : simHas P a3 (.scan .left (w + 1) a4))
    (h4 : simHas P a4 (.mv 2 .right (w + 1) a5))
    (h5 : simHas P a5 (.mv 2 .left (e k) t))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) (hA : A 2 = simEnc e S) (hp : p 2 = 0) :
    simRun P (4 * (w + 2) * ((S k).length + 2)) ⟨a0, A, p⟩
      ⟨t, Function.update A 2 (simEnc e (Function.update S k (b :: S k))), p⟩ := by
  have r0 := simFind e S k h0 h1 A p hA hp
  have r1 := simPiece_wr h2 ⟨a2, A, Function.update p 2 (simPos e (S k).length k)⟩ rfl
  have hA' : (Function.update A 2 (Function.update (A 2) (simPos e (S k).length k) (some b))) 2 =
      simEnc e (Function.update S k (b :: S k)) := by
    rw [Function.update_self, simEnc_push, hA]
  have r2 := simReturn e (Function.update S k (b :: S k)) k h3 h4 h5 _
    (Function.update p 2 (simPos e (S k).length k)) hA' ((S k).length + 1) (by simp)
    (by simp [simPos_eq])
  refine (((r0.trans r1).trans r2).mono ?_).congr ?_
  · nlinarith
  · ext1
    · rfl
    · simp only
      rw [simEnc_push, hA]
    · simp only [Function.update_idem]
      exact simUpd_self p hp

theorem simPre (S : K → List Bool) (k : K) {a0 a1 a2 a3 aN aF aT : ℕ}
    (h0 : simHas P a0 (.mv 2 .right (e k) a1))
    (h1 : simHas P a1 (.scan .right (w + 1) a2))
    (h2 : simHas P a2 (.mv 2 .left (w + 1) a3))
    (h3 : simHas P a3 (.br 2 aN aF aT))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) (hA : A 2 = simEnc e S) (hp : p 2 = 0) :
    simRun P (2 * (w + 2) * ((S k).length + 2)) ⟨a0, A, p⟩
      ⟨simSel (S k).head? aN aF aT, A,
        Function.update p 2 ((e k : ℤ) + (((S k).length : ℤ) - 1) * (w + 1))⟩ := by
  have r0 := simFind e S k h0 h1 A p hA hp
  have r1 := simPiece_mv h2 ⟨a2, A, Function.update p 2 (simPos e (S k).length k)⟩ rfl
  have hpos : (Function.update p 2 (simPos e (S k).length k)) 2 +
      (((w + 1 : ℕ) : ℤ)) * simDelta .left =
      (e k : ℤ) + (((S k).length : ℤ) - 1) * (w + 1) := by
    simp only [Function.update_self, simPos_eq, simDelta]
    push_cast
    ring
  rw [hpos, Function.update_idem] at r1
  have r2 := simPiece_br h3
    ⟨a3, A, Function.update p 2 ((e k : ℤ) + (((S k).length : ℤ) - 1) * (w + 1))⟩ rfl
  simp only [Function.update_self] at r2
  rw [simEnc_top e S k (A 2) hA] at r2
  refine (((r0.trans r1).trans r2).mono ?_)
  nlinarith

theorem simPopTail (S : K → List Bool) (k : K) (b : Bool) (l : List Bool) (hS : S k = b :: l)
    {x0 x1 x2 x3 x4 t : ℕ}
    (h0 : simHas P x0 (.wr 2 none x1))
    (h1 : simHas P x1 (.mv 2 .left (w + 1) x2))
    (h2 : simHas P x2 (.scan .left (w + 1) x3))
    (h3 : simHas P x3 (.mv 2 .right (w + 1) x4))
    (h4 : simHas P x4 (.mv 2 .left (e k) t))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) (hA : A 2 = simEnc e S)
    (hp : p 2 = (e k : ℤ) + (((S k).length : ℤ) - 1) * (w + 1)) :
    simRun P ((w + 2) * (l.length + 5)) ⟨x0, A, p⟩
      ⟨t, Function.update A 2 (simEnc e (Function.update S k l)), Function.update p 2 0⟩ := by
  have hp' : p 2 = simPos e l.length k := by
    rw [hp, hS, simPos_eq]
    simp
  have r0 := simPiece_wr h0 ⟨x0, A, p⟩ rfl
  have r1 := simPiece_mv h1 ⟨x1, Function.update A 2 (Function.update (A 2) (p 2) none), p⟩ rfl
  have hA' : (Function.update A 2 (Function.update (A 2) (p 2) none)) 2 =
      simEnc e (Function.update S k l) := by
    rw [Function.update_self, simEnc_pop e S k b l hS, hA, hp']
  have r2 := simReturn e (Function.update S k l) k h2 h3 h4 _
    (Function.update p 2 (p 2 + ((w + 1 : ℕ) : ℤ) * simDelta .left)) hA' l.length (by simp)
    (by simp [hp', simPos_eq, simDelta]; ring)
  refine (((r0.trans r1).trans r2).mono ?_).congr ?_
  · nlinarith
  · ext1
    · rfl
    · simp only
      rw [simEnc_pop e S k b l hS, hA, hp']
    · simp only [Function.update_idem]

theorem simPop (S : K → List Bool) (k : K)
    {a0 a1 a2 a3 aN aN1 aF aF1 aF2 aF3 aF4 aT aT1 aT2 aT3 aT4 tN tF tT : ℕ}
    (h0 : simHas P a0 (.mv 2 .right (e k) a1))
    (h1 : simHas P a1 (.scan .right (w + 1) a2))
    (h2 : simHas P a2 (.mv 2 .left (w + 1) a3))
    (h3 : simHas P a3 (.br 2 aN aF aT))
    (hN0 : simHas P aN (.mv 2 .right (w + 1) aN1))
    (hN1 : simHas P aN1 (.mv 2 .left (e k) tN))
    (hF0 : simHas P aF (.wr 2 none aF1))
    (hF1 : simHas P aF1 (.mv 2 .left (w + 1) aF2))
    (hF2 : simHas P aF2 (.scan .left (w + 1) aF3))
    (hF3 : simHas P aF3 (.mv 2 .right (w + 1) aF4))
    (hF4 : simHas P aF4 (.mv 2 .left (e k) tF))
    (hT0 : simHas P aT (.wr 2 none aT1))
    (hT1 : simHas P aT1 (.mv 2 .left (w + 1) aT2))
    (hT2 : simHas P aT2 (.scan .left (w + 1) aT3))
    (hT3 : simHas P aT3 (.mv 2 .right (w + 1) aT4))
    (hT4 : simHas P aT4 (.mv 2 .left (e k) tT))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) (hA : A 2 = simEnc e S) (hp : p 2 = 0) :
    simRun P (4 * (w + 2) * ((S k).length + 2)) ⟨a0, A, p⟩
      ⟨simSel (S k).head? tN tF tT,
        Function.update A 2 (simEnc e (Function.update S k (S k).tail)), p⟩ := by
  have r0 := simPre e S k h0 h1 h2 h3 A p hA hp
  rcases hS : S k with _ | ⟨b, l⟩
  · rw [hS] at r0
    have r1 := simHome e k hN0 hN1 A
      (Function.update p 2 ((e k : ℤ) + ((([] : List Bool).length : ℤ) - 1) * (w + 1)))
      (by simp; ring)
    refine ((r0.trans r1).mono ?_).congr ?_
    · nlinarith
    · ext1
      · rfl
      · simp only [List.tail_nil]
        rw [← hS, Function.update_eq_self, ← hA, Function.update_eq_self]
      · simp only [Function.update_idem]
        exact simUpd_self p hp
  · rw [hS] at r0
    cases b
    · have r1 := simPopTail e S k false l hS hF0 hF1 hF2 hF3 hF4 A
        (Function.update p 2 ((e k : ℤ) + (((false :: l).length : ℤ) - 1) * (w + 1))) hA
        (by simp [hS])
      refine ((r0.trans r1).mono ?_).congr ?_
      · simp only [List.length_cons]
        nlinarith
      · ext1
        · rfl
        · rfl
        · simp only [Function.update_idem]
          exact simUpd_self p hp
    · have r1 := simPopTail e S k true l hS hT0 hT1 hT2 hT3 hT4 A
        (Function.update p 2 ((e k : ℤ) + (((true :: l).length : ℤ) - 1) * (w + 1))) hA
        (by simp [hS])
      refine ((r0.trans r1).mono ?_).congr ?_
      · simp only [List.length_cons]
        nlinarith
      · ext1
        · rfl
        · rfl
        · simp only [Function.update_idem]
          exact simUpd_self p hp

theorem simPeek (S : K → List Bool) (k : K)
    {a0 a1 a2 a3 aN aN1 aF aF1 aF2 aT aT1 aT2 tN tF tT : ℕ}
    (h0 : simHas P a0 (.mv 2 .right (e k) a1))
    (h1 : simHas P a1 (.scan .right (w + 1) a2))
    (h2 : simHas P a2 (.mv 2 .left (w + 1) a3))
    (h3 : simHas P a3 (.br 2 aN aF aT))
    (hN0 : simHas P aN (.mv 2 .right (w + 1) aN1))
    (hN1 : simHas P aN1 (.mv 2 .left (e k) tN))
    (hF0 : simHas P aF (.scan .left (w + 1) aF1))
    (hF1 : simHas P aF1 (.mv 2 .right (w + 1) aF2))
    (hF2 : simHas P aF2 (.mv 2 .left (e k) tF))
    (hT0 : simHas P aT (.scan .left (w + 1) aT1))
    (hT1 : simHas P aT1 (.mv 2 .right (w + 1) aT2))
    (hT2 : simHas P aT2 (.mv 2 .left (e k) tT))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) (hA : A 2 = simEnc e S) (hp : p 2 = 0) :
    simRun P (4 * (w + 2) * ((S k).length + 2)) ⟨a0, A, p⟩
      ⟨simSel (S k).head? tN tF tT, A, p⟩ := by
  have r0 := simPre e S k h0 h1 h2 h3 A p hA hp
  rcases hS : S k with _ | ⟨b, l⟩
  · rw [hS] at r0
    have r1 := simHome e k hN0 hN1 A
      (Function.update p 2 ((e k : ℤ) + ((([] : List Bool).length : ℤ) - 1) * (w + 1)))
      (by simp; ring)
    refine ((r0.trans r1).mono ?_).congr ?_
    · nlinarith
    · ext1
      · rfl
      · rfl
      · simp only [Function.update_idem]
        exact simUpd_self p hp
  · rw [hS] at r0
    cases b
    · have r1 := simReturn e S k hF0 hF1 hF2 A
        (Function.update p 2 ((e k : ℤ) + (((false :: l).length : ℤ) - 1) * (w + 1))) hA
        (l.length + 1) (by simp [hS]) (by simp)
      refine ((r0.trans r1).mono ?_).congr ?_
      · simp only [List.length_cons]
        nlinarith
      · ext1
        · rfl
        · rfl
        · simp only [Function.update_idem]
          exact simUpd_self p hp
    · have r1 := simReturn e S k hT0 hT1 hT2 A
        (Function.update p 2 ((e k : ℤ) + (((false :: l).length : ℤ) - 1) * (w + 1))) hA
        (l.length + 1) (by simp [hS]) (by simp)
      refine ((r0.trans r1).mono ?_).congr ?_
      · simp only [List.length_cons]
        nlinarith
      · ext1
        · rfl
        · rfl
        · simp only [Function.update_idem]
          exact simUpd_self p hp

end Enc

end RSC
end

section
namespace RSC

open FuzzyExtractors.ImprovedJSFull
open Turing
open OAI.MetricKMedian.Binary

noncomputable section Prog

variable (M : Machine)

abbrev SimStmt := TM2.Stmt (fun _ : M.K => Bool) M.Label M.State

noncomputable def simW : ℕ := Fintype.card M.K - 1

theorem simW_card : Fintype.card M.K = simW M + 1 := by
  have : 0 < Fintype.card M.K := Fintype.card_pos_iff.mpr ⟨M.input⟩
  unfold simW
  omega

noncomputable def simE : M.K ≃ Fin (simW M + 1) :=
  (Fintype.equivFin M.K).trans (finCongr (simW_card M))

noncomputable def simAll : Finset (SimStmt M) := by
  classical
  exact Finset.univ.biUnion fun l => TM2.stmts₁ (M.code l)

abbrev SimCP := {q // q ∈ simAll M} × M.State

noncomputable def simIdx : SimCP M ≃ Fin (Fintype.card (SimCP M)) := Fintype.equivFin _

def simB : ℕ := simW M + 3

open Classical in
noncomputable def simCI (q : SimStmt M) (v : M.State) : ℕ :=
  if h : q ∈ simAll M then (simIdx M (⟨q, h⟩, v)).val else 0

noncomputable def simCA (q : SimStmt M) (v : M.State) (j : ℕ) : ℕ :=
  (44 + 16 * simCI M q v + j) * simB M

def simOut : ℕ := 20 * simB M

noncomputable def simCP (Q : SimStmt M) (v : M.State) (j : ℕ) : SimPc :=
  match Q, j with
  | .push k f q, 0 => .mv 2 .right (simE M k) (simCA M Q v 1)
  | .push _ _ _, 1 => .scan .right (simW M + 1) (simCA M Q v 2)
  | .push _ f _, 2 => .wr 2 (some (f v)) (simCA M Q v 3)
  | .push _ _ _, 3 => .scan .left (simW M + 1) (simCA M Q v 4)
  | .push _ _ _, 4 => .mv 2 .right (simW M + 1) (simCA M Q v 5)
  | .push k _ q, 5 => .mv 2 .left (simE M k) (simCA M q v 0)
  | .peek k _ _, 0 => .mv 2 .right (simE M k) (simCA M Q v 1)
  | .peek _ _ _, 1 => .scan .right (simW M + 1) (simCA M Q v 2)
  | .peek _ _ _, 2 => .mv 2 .left (simW M + 1) (simCA M Q v 3)
  | .peek _ _ _, 3 => .br 2 (simCA M Q v 4) (simCA M Q v 6) (simCA M Q v 9)
  | .peek _ _ _, 4 => .mv 2 .right (simW M + 1) (simCA M Q v 5)
  | .peek k f q, 5 => .mv 2 .left (simE M k) (simCA M q (f v none) 0)
  | .peek _ _ _, 6 => .scan .left (simW M + 1) (simCA M Q v 7)
  | .peek _ _ _, 7 => .mv 2 .right (simW M + 1) (simCA M Q v 8)
  | .peek k f q, 8 => .mv 2 .left (simE M k) (simCA M q (f v (some false)) 0)
  | .peek _ _ _, 9 => .scan .left (simW M + 1) (simCA M Q v 10)
  | .peek _ _ _, 10 => .mv 2 .right (simW M + 1) (simCA M Q v 11)
  | .peek k f q, 11 => .mv 2 .left (simE M k) (simCA M q (f v (some true)) 0)
  | .pop k _ _, 0 => .mv 2 .right (simE M k) (simCA M Q v 1)
  | .pop _ _ _, 1 => .scan .right (simW M + 1) (simCA M Q v 2)
  | .pop _ _ _, 2 => .mv 2 .left (simW M + 1) (simCA M Q v 3)
  | .pop _ _ _, 3 => .br 2 (simCA M Q v 4) (simCA M Q v 6) (simCA M Q v 11)
  | .pop _ _ _, 4 => .mv 2 .right (simW M + 1) (simCA M Q v 5)
  | .pop k f q, 5 => .mv 2 .left (simE M k) (simCA M q (f v none) 0)
  | .pop _ _ _, 6 => .wr 2 none (simCA M Q v 7)
  | .pop _ _ _, 7 => .mv 2 .left (simW M + 1) (simCA M Q v 8)
  | .pop _ _ _, 8 => .scan .left (simW M + 1) (simCA M Q v 9)
  | .pop _ _ _, 9 => .mv 2 .right (simW M + 1) (simCA M Q v 10)
  | .pop k f q, 10 => .mv 2 .left (simE M k) (simCA M q (f v (some false)) 0)
  | .pop _ _ _, 11 => .wr 2 none (simCA M Q v 12)
  | .pop _ _ _, 12 => .mv 2 .left (simW M + 1) (simCA M Q v 13)
  | .pop _ _ _, 13 => .scan .left (simW M + 1) (simCA M Q v 14)
  | .pop _ _ _, 14 => .mv 2 .right (simW M + 1) (simCA M Q v 15)
  | .pop k f q, 15 => .mv 2 .left (simE M k) (simCA M q (f v (some true)) 0)
  | .load a q, 0 => .mv 2 .right 0 (simCA M q (a v) 0)
  | .branch f q₁ q₂, 0 => .mv 2 .right 0 (simCA M (cond (f v) q₁ q₂) v 0)
  | .goto f, 0 => .mv 2 .right 0 (simCA M (M.code (f v)) v 0)
  | .halt, 0 => .mv 2 .right 0 (simOut M)
  | _, _ => .hlt

noncomputable def simInitP (b : ℕ) : SimPc :=
  match b with
  | 0 => .br 0 (1 * simB M) (2 * simB M) (2 * simB M)
  | 1 => .mv 0 .left 1 (3 * simB M)
  | 2 => .mv 0 .right 1 0
  | 3 => .br 0 (simCA M (M.code M.main) M.initial 0) (4 * simB M) (10 * simB M)
  | 4 => .mv 2 .right (simE M M.input) (5 * simB M)
  | 5 => .scan .right (simW M + 1) (6 * simB M)
  | 6 => .wr 2 (some false) (7 * simB M)
  | 7 => .scan .left (simW M + 1) (8 * simB M)
  | 8 => .mv 2 .right (simW M + 1) (9 * simB M)
  | 9 => .mv 2 .left (simE M M.input) (16 * simB M)
  | 10 => .mv 2 .right (simE M M.input) (11 * simB M)
  | 11 => .scan .right (simW M + 1) (12 * simB M)
  | 12 => .wr 2 (some true) (13 * simB M)
  | 13 => .scan .left (simW M + 1) (14 * simB M)
  | 14 => .mv 2 .right (simW M + 1) (15 * simB M)
  | 15 => .mv 2 .left (simE M M.input) (16 * simB M)
  | 16 => .mv 0 .left 1 (3 * simB M)
  | _ => .hlt

def simOutP (j : ℕ) : SimPc :=
  match j with
  | 0 => .mv 2 .right (simE M M.output) (21 * simB M)
  | 1 => .scan .right (simW M + 1) (22 * simB M)
  | 2 => .mv 2 .left (simW M + 1) (23 * simB M)
  | 3 => .br 2 (24 * simB M) (26 * simB M) (31 * simB M)
  | 4 => .mv 2 .right (simW M + 1) (25 * simB M)
  | 5 => .mv 2 .left (simE M M.output) (36 * simB M)
  | 6 => .wr 2 none (27 * simB M)
  | 7 => .mv 2 .left (simW M + 1) (28 * simB M)
  | 8 => .scan .left (simW M + 1) (29 * simB M)
  | 9 => .mv 2 .right (simW M + 1) (30 * simB M)
  | 10 => .mv 2 .left (simE M M.output) (37 * simB M)
  | 11 => .wr 2 none (32 * simB M)
  | 12 => .mv 2 .left (simW M + 1) (33 * simB M)
  | 13 => .scan .left (simW M + 1) (34 * simB M)
  | 14 => .mv 2 .right (simW M + 1) (35 * simB M)
  | 15 => .mv 2 .left (simE M M.output) (39 * simB M)
  | 16 => .mv 1 .left 1 (41 * simB M)
  | 17 => .wr 1 (some false) (38 * simB M)
  | 18 => .mv 1 .right 1 (20 * simB M)
  | 19 => .wr 1 (some true) (40 * simB M)
  | 20 => .mv 1 .right 1 (20 * simB M)
  | 21 => .br 1 (42 * simB M) (36 * simB M) (36 * simB M)
  | 22 => .mv 1 .right 1 (43 * simB M)
  | 23 => .hlt
  | _ => .hlt

noncomputable def simPiece (b : ℕ) : SimPc :=
  if b < 20 then simInitP M b
  else if b < 44 then simOutP M (b - 20)
  else if h : (b - 44) / 16 < Fintype.card (SimCP M) then
    simCP M ((simIdx M).symm ⟨(b - 44) / 16, h⟩).1.val ((simIdx M).symm ⟨(b - 44) / 16, h⟩).2
      ((b - 44) % 16)
  else .hlt

noncomputable def simNB : ℕ := 44 + 16 * Fintype.card (SimCP M)

noncomputable def simProg : Program :=
  List.ofFn fun a : Fin (simNB M * simB M) =>
    (simPiece M (a.val / simB M)).ins (a.val / simB M * simB M) (a.val % simB M)

theorem simB_pos : 0 < simB M := by
  unfold simB
  omega

theorem simHasAt (b : ℕ) (hb : b < simNB M) (hl : (simPiece M b).len ≤ simB M) :
    simHas (simProg M) (b * simB M) (simPiece M b) := by
  intro j hj
  have hjB : j < simB M := by omega
  have hlt : b * simB M + j < simNB M * simB M := by
    have : (b + 1) * simB M ≤ simNB M * simB M := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this
    omega
  have hdiv : (b * simB M + j) / simB M = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (simB_pos M), Nat.div_eq_of_lt hjB, Nat.zero_add]
  have hmod : (b * simB M + j) % simB M = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjB]
  unfold simProg
  rw [List.getElem?_ofFn]
  simp only [hlt, dif_pos, hdiv, hmod]

theorem simPiece_cp (q : SimStmt M) (hq : q ∈ simAll M) (v : M.State) (j : ℕ) (hj : j < 16) :
    simPiece M (44 + 16 * simCI M q v + j) = simCP M q v j := by
  unfold simPiece
  rw [if_neg (by omega), if_neg (by omega)]
  have hi : simCI M q v = (simIdx M (⟨q, hq⟩, v)).val := by
    unfold simCI
    rw [dif_pos hq]
  have h1 : (44 + 16 * simCI M q v + j - 44) / 16 = simCI M q v := by
    omega
  have h2 : (44 + 16 * simCI M q v + j - 44) % 16 = j := by
    omega
  have hlt : simCI M q v < Fintype.card (SimCP M) := by
    rw [hi]
    exact (simIdx M _).isLt
  rw [dif_pos (by rw [h1]; exact hlt)]
  have hf : (⟨(44 + 16 * simCI M q v + j - 44) / 16, by rw [h1]; exact hlt⟩ :
      Fin (Fintype.card (SimCP M))) = simIdx M (⟨q, hq⟩, v) := by
    apply Fin.ext
    show (44 + 16 * simCI M q v + j - 44) / 16 = _
    rw [h1, hi]
  rw [hf, Equiv.symm_apply_apply, h2]

theorem simHasCP (q : SimStmt M) (hq : q ∈ simAll M) (v : M.State) (j : ℕ) (hj : j < 16)
    (hl : (simCP M q v j).len ≤ simB M) :
    simHas (simProg M) (simCA M q v j) (simCP M q v j) := by
  have hlt : simCI M q v < Fintype.card (SimCP M) := by
    unfold simCI
    rw [dif_pos hq]
    exact (simIdx M _).isLt
  have := simHasAt M (44 + 16 * simCI M q v + j) (by unfold simNB; omega)
    (by rw [simPiece_cp M q hq v j hj]; exact hl)
  rw [simPiece_cp M q hq v j hj] at this
  exact this

theorem simHasInit (b : ℕ) (hb : b < 20) (hl : (simInitP M b).len ≤ simB M) :
    simHas (simProg M) (b * simB M) (simInitP M b) := by
  have := simHasAt M b (by unfold simNB; omega) (by unfold simPiece; rw [if_pos hb]; exact hl)
  unfold simPiece at this
  rw [if_pos hb] at this
  exact this

theorem simHasOut (j : ℕ) (hj : j < 24) (hl : (simOutP M j).len ≤ simB M) :
    simHas (simProg M) ((20 + j) * simB M) (simOutP M j) := by
  have e1 : simPiece M (20 + j) = simOutP M j := by
    unfold simPiece
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1
    omega
  have := simHasAt M (20 + j) (by unfold simNB; omega) (by rw [e1]; exact hl)
  rw [e1] at this
  exact this

theorem simPc_ins_ne_coin (π : SimPc) (a j x y : ℕ) : π.ins a j ≠ .coin x y := by
  cases π <;> simp only [SimPc.ins] <;> (try split_ifs) <;> simp

theorem simProg_det : Deterministic (simProg M) := by
  intro i hi
  unfold simProg at hi
  rw [List.mem_ofFn] at hi
  obtain ⟨a, ha⟩ := hi
  cases i with
  | coin x y => exact simPc_ins_ne_coin _ _ _ x y ha
  | _ => trivial

theorem simAll_code (l : M.Label) : M.code l ∈ simAll M := by
  classical
  unfold simAll
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, TM2.stmts₁_self⟩

theorem simAll_sub {Q q : SimStmt M} (hQ : Q ∈ simAll M) (h : q ∈ TM2.stmts₁ Q) :
    q ∈ simAll M := by
  classical
  unfold simAll at *
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hQ
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, TM2.stmts₁_trans hl h⟩

end Prog

end RSC
end

section
namespace RSC

open FuzzyExtractors.ImprovedJSFull
open Turing
open OAI.MetricKMedian.Binary

def simDepth {K L S : Type} : TM2.Stmt (fun _ : K => Bool) L S → ℕ
  | .push _ _ q => simDepth q + 1
  | .peek _ _ q => simDepth q + 1
  | .pop _ _ q => simDepth q + 1
  | .load _ q => simDepth q + 1
  | .branch _ q r => max (simDepth q) (simDepth r) + 1
  | .goto _ => 1
  | .halt => 1

theorem simCost_step (C a d V V' : ℕ) (ha : a ≤ C * (V + 2)) (hV : V' ≤ V + 1) :
    a + d * C * (V' + d + 2) ≤ (d + 1) * C * (V + (d + 1) + 2) := by
  have h1 : d * C * (V' + d + 2) ≤ d * C * (V + d + 3) := Nat.mul_le_mul_left _ (by omega)
  have h2 : C * (V + 2) ≤ C * (V + d + 3) := Nat.mul_le_mul_left _ (by omega)
  have e : (d + 1) * C * (V + (d + 1) + 2) = d * C * (V + d + 3) + C * (V + d + 3) := by ring
  omega

theorem simCost_mono (C d d' V : ℕ) (h : d ≤ d') :
    d * C * (V + d + 2) ≤ d' * C * (V + d' + 2) :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (by omega)

theorem simSel_ca {X : Type} (g : X → ℕ) (f : Option Bool → X) (h : Option Bool) :
    simSel h (g (f none)) (g (f (some false))) (g (f (some true))) = g (f h) := by
  rcases h with _ | _ | _ <;> rfl

theorem simVol_le {K : Type} [DecidableEq K] [Fintype K] (S : K → List Bool) (k : K) :
    (S k).length ≤ Machine.volume S :=
  Finset.single_le_sum (f := fun j => (S j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem simJump {P : Program} {a t : ℕ} (h : simHas P a (.mv 2 .right 0 t))
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ) : simRun P 1 ⟨a, A, p⟩ ⟨t, A, p⟩ := by
  have r := simPiece_mv h ⟨a, A, p⟩ rfl
  refine r.congr ?_
  ext1
  · rfl
  · rfl
  · simp

section Stmt

variable (M : Machine)

noncomputable def simTgt (c : M.Cfg) : ℕ :=
  match c.l with
  | some l => simCA M (M.code l) c.var 0
  | none => simOut M

theorem simStmt (q : SimStmt M) : ∀ (_ : q ∈ simAll M) (v : M.State) (S : M.K → List Bool)
    (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ), A 2 = simEnc (simE M) S → p 2 = 0 →
    simRun (simProg M) (simDepth q * (4 * (simW M + 2)) * (Machine.volume S + simDepth q + 2))
      ⟨simCA M q v 0, A, p⟩
      ⟨simTgt M (TM2.stepAux q v S),
        Function.update A 2 (simEnc (simE M) (TM2.stepAux q v S).stk), p⟩ := by
  induction q with
  | push k f q ih =>
    intro hq v S A p hA hp
    have hq' : q ∈ simAll M := simAll_sub M hq (by
      simp only [TM2.stmts₁, Finset.mem_insert, TM2.stmts₁_self, or_true])
    have hk := (simE M k).isLt
    have H := fun j hj hl => simHasCP M (.push k f q) hq v j hj hl
    have h0 := H 0 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h1 := H 1 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h2 := H 2 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h3 := H 3 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h4 := H 4 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h5 := H 5 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    simp only [simCP] at h0 h1 h2 h3 h4 h5
    have r0 := simPush (simE M) S k (f v) h0 h1 h2 h3 h4 h5 A p hA hp
    have r1 := ih hq' v (Function.update S k (f v :: S k))
      (Function.update A 2 (simEnc (simE M) (Function.update S k (f v :: S k)))) p (by simp) hp
    have hV := Machine.volume_update S k (f v :: S k)
    have hn := simVol_le S k
    simp only [List.length_cons] at hV
    refine ((r0.trans r1).mono ?_).congr ?_
    · simp only [simDepth]
      apply simCost_step
      · nlinarith
      · omega
    · ext1
      · rfl
      · simp only [TM2.stepAux, Function.update_idem]
      · rfl
  | peek k f q ih =>
    intro hq v S A p hA hp
    have hq' : q ∈ simAll M := simAll_sub M hq (by
      simp only [TM2.stmts₁, Finset.mem_insert, TM2.stmts₁_self, or_true])
    have hk := (simE M k).isLt
    have H := fun j hj hl => simHasCP M (.peek k f q) hq v j hj hl
    have h0 := H 0 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h1 := H 1 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h2 := H 2 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h3 := H 3 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h4 := H 4 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h5 := H 5 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h6 := H 6 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h7 := H 7 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h8 := H 8 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h9 := H 9 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h10 := H 10 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h11 := H 11 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    simp only [simCP] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have r0 := simPeek (simE M) S k h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 A p hA hp
    rw [simSel_ca (fun x => simCA M q x 0) (f v)] at r0
    have r1 := ih hq' (f v (S k).head?) S A p hA hp
    have hn := simVol_le S k
    refine ((r0.trans r1).mono ?_).congr ?_
    · simp only [simDepth]
      apply simCost_step
      · nlinarith
      · omega
    · rfl
  | pop k f q ih =>
    intro hq v S A p hA hp
    have hq' : q ∈ simAll M := simAll_sub M hq (by
      simp only [TM2.stmts₁, Finset.mem_insert, TM2.stmts₁_self, or_true])
    have hk := (simE M k).isLt
    have H := fun j hj hl => simHasCP M (.pop k f q) hq v j hj hl
    have h0 := H 0 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h1 := H 1 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h2 := H 2 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h3 := H 3 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h4 := H 4 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h5 := H 5 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h6 := H 6 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h7 := H 7 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h8 := H 8 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h9 := H 9 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h10 := H 10 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h11 := H 11 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h12 := H 12 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h13 := H 13 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h14 := H 14 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    have h15 := H 15 (by norm_num) (by simp only [simCP, SimPc.len, simB]; omega)
    simp only [simCP] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    have r0 := simPop (simE M) S k h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 A p hA hp
    rw [simSel_ca (fun x => simCA M q x 0) (f v)] at r0
    have r1 := ih hq' (f v (S k).head?) (Function.update S k (S k).tail)
      (Function.update A 2 (simEnc (simE M) (Function.update S k (S k).tail))) p (by simp) hp
    have hV := Machine.volume_update S k (S k).tail
    have hn := simVol_le S k
    have ht := List.length_tail (l := S k)
    refine ((r0.trans r1).mono ?_).congr ?_
    · simp only [simDepth]
      apply simCost_step
      · nlinarith
      · omega
    · ext1
      · rfl
      · simp only [TM2.stepAux, Function.update_idem]
      · rfl
  | load a q ih =>
    intro hq v S A p hA hp
    have hq' : q ∈ simAll M := simAll_sub M hq (by
      simp only [TM2.stmts₁, Finset.mem_insert, TM2.stmts₁_self, or_true])
    have h0 := simHasCP M (.load a q) hq v 0 (by norm_num)
      (by simp only [simCP, SimPc.len, simB]; omega)
    simp only [simCP] at h0
    have r0 := simJump h0 A p
    have r1 := ih hq' (a v) S A p hA hp
    refine ((r0.trans r1).mono ?_)
    simp only [simDepth]
    apply simCost_step
    · nlinarith
    · omega
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hq v S A p hA hp
    have hq1 : q₁ ∈ simAll M := simAll_sub M hq (by
      simp only [TM2.stmts₁, Finset.mem_insert, Finset.mem_union, TM2.stmts₁_self, true_or,
        or_true])
    have hq2 : q₂ ∈ simAll M := simAll_sub M hq (by
      simp only [TM2.stmts₁, Finset.mem_insert, Finset.mem_union, TM2.stmts₁_self, true_or,
        or_true])
    have h0 := simHasCP M (.branch f q₁ q₂) hq v 0 (by norm_num)
      (by simp only [simCP, SimPc.len, simB]; omega)
    simp only [simCP] at h0
    have r0 := simJump h0 A p
    cases hf : f v
    · rw [hf] at r0
      have r1 := ih₂ hq2 v S A p hA hp
      refine ((r0.trans r1).mono ?_).congr ?_
      · simp only [simDepth]
        have := simCost_mono (4 * (simW M + 2)) (simDepth q₂) (max (simDepth q₁) (simDepth q₂))
          (Machine.volume S) (le_max_right _ _)
        have := simCost_step (4 * (simW M + 2)) 1 (max (simDepth q₁) (simDepth q₂))
          (Machine.volume S) (Machine.volume S) (by nlinarith) (by omega)
        omega
      · simp [TM2.stepAux, hf]
    · rw [hf] at r0
      have r1 := ih₁ hq1 v S A p hA hp
      refine ((r0.trans r1).mono ?_).congr ?_
      · simp only [simDepth]
        have := simCost_mono (4 * (simW M + 2)) (simDepth q₁) (max (simDepth q₁) (simDepth q₂))
          (Machine.volume S) (le_max_left _ _)
        have := simCost_step (4 * (simW M + 2)) 1 (max (simDepth q₁) (simDepth q₂))
          (Machine.volume S) (Machine.volume S) (by nlinarith) (by omega)
        omega
      · simp [TM2.stepAux, hf]
  | goto f =>
    intro hq v S A p hA hp
    have h0 := simHasCP M (.goto f) hq v 0 (by norm_num)
      (by simp only [simCP, SimPc.len, simB]; omega)
    simp only [simCP] at h0
    have r0 := simJump h0 A p
    refine (r0.mono ?_).congr ?_
    · simp only [simDepth]
      nlinarith
    · ext1
      · rfl
      · simp only [TM2.stepAux]
        rw [← hA, Function.update_eq_self]
      · rfl
  | halt =>
    intro hq v S A p hA hp
    have h0 := simHasCP M .halt hq v 0 (by norm_num)
      (by simp only [simCP, SimPc.len, simB]; omega)
    simp only [simCP] at h0
    have r0 := simJump h0 A p
    refine (r0.mono ?_).congr ?_
    · simp only [simDepth]
      nlinarith
    · ext1
      · rfl
      · simp only [TM2.stepAux]
        rw [← hA, Function.update_eq_self]
      · rfl

end Stmt

end RSC
end

section
namespace RSC

open FuzzyExtractors.ImprovedJSFull
open Turing
open OAI.MetricKMedian.Binary

section Trace

variable (M : Machine)

noncomputable def simD : ℕ := ∑ l, simDepth (M.code l)

theorem simDepth_le (l : M.Label) : simDepth (M.code l) ≤ simD M :=
  Finset.single_le_sum (f := fun x => simDepth (M.code x)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ l)

theorem simTrace_cost (X D V V' G n : ℕ) (hV : V' ≤ V + G) :
    X * (V + D + 2) + n * (X * (V' + n * G + D + 2)) ≤
      (n + 1) * (X * (V + (n + 1) * G + D + 2)) := by
  have h1 : X * (V' + n * G + D + 2) ≤ X * (V + (n + 1) * G + D + 2) :=
    Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)
  have h2 : n * (X * (V' + n * G + D + 2)) ≤ n * (X * (V + (n + 1) * G + D + 2)) :=
    Nat.mul_le_mul_left _ h1
  have h3 : X * (V + D + 2) ≤ X * (V + (n + 1) * G + D + 2) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem simTrace (u : List Bool) (n : ℕ) (a : M.Cfg) (h : Trace M.step n a (M.finalCfg u)) :
    ∀ (l : M.Label), a.l = some l → ∀ (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ),
    A 2 = simEnc (simE M) a.stk → p 2 = 0 →
    simRun (simProg M)
      (n * (simD M * (4 * (simW M + 2)) * (Machine.volume a.stk + n * M.growth + simD M + 2)))
      ⟨simCA M (M.code l) a.var 0, A, p⟩
      ⟨simOut M, Function.update A 2 (simEnc (simE M) (fun k => if k = M.output then u else [])),
        p⟩ := by
  generalize hc : M.finalCfg u = c at h
  induction h with
  | refl a =>
    intro l hl
    rw [← hc] at hl
    simp [Machine.finalCfg] at hl
  | @cons n a b c hab hbc ih =>
    intro l hl A p hA hp
    obtain ⟨al, av, aS⟩ := a
    simp only at hl
    subst hl
    have hb : b = TM2.stepAux (M.code l) av aS := by
      have : TM2.step M.code ⟨some l, av, aS⟩ = some (TM2.stepAux (M.code l) av aS) := rfl
      rw [Machine.step, this] at hab
      exact (Option.some.inj hab).symm
    have r0 := simStmt M (M.code l) (simAll_code M l) av aS A p hA hp
    rw [← hb] at r0
    have hd := simDepth_le M l
    have hcost0 : simDepth (M.code l) * (4 * (simW M + 2)) *
        (Machine.volume aS + simDepth (M.code l) + 2) ≤
        simD M * (4 * (simW M + 2)) * (Machine.volume aS + simD M + 2) :=
      simCost_mono _ _ _ _ hd
    have hV : Machine.volume b.stk ≤ Machine.volume aS + M.growth :=
      M.step_volume ⟨some l, av, aS⟩ b hab
    rcases hbl : b.l with _ | l'
    ·
      have hbn : n = 0 ∧ b = c := by
        cases hbc with
        | refl => exact ⟨rfl, rfl⟩
        | cons hs _ =>
          obtain ⟨bl, bv, bS⟩ := b
          simp only at hbl
          subst hbl
          simp [Machine.step, TM2.step] at hs
      obtain ⟨rfl, rfl⟩ := hbn
      have htgt : simTgt M b = simOut M := by
        unfold simTgt
        rw [hbl]
      rw [htgt] at r0
      refine (r0.mono ?_).congr ?_
      · simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
        have := simCost_mono (4 * (simW M + 2)) (simDepth (M.code l)) (simD M)
          (Machine.volume aS) hd
        calc _ ≤ simD M * (4 * (simW M + 2)) * (Machine.volume aS + simD M + 2) := this
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      · rw [← hc]
        rfl
    · have htgt : simTgt M b = simCA M (M.code l') b.var 0 := by
        unfold simTgt
        rw [hbl]
      rw [htgt] at r0
      have r1 := ih hc l' hbl (Function.update A 2 (simEnc (simE M) b.stk)) p (by simp) hp
      refine ((r0.trans r1).mono ?_).congr ?_
      · simp only
        have := simTrace_cost (simD M * (4 * (simW M + 2))) (simD M) (Machine.volume aS)
          (Machine.volume b.stk) M.growth n hV
        omega
      · simp only [Function.update_idem]

end Trace

end RSC
end

section
namespace RSC

open FuzzyExtractors.ImprovedJSFull
open Turing
open OAI.MetricKMedian.Binary

def simInp (l : List Bool) (z : ℤ) : Option Bool := if z < 0 then none else l[z.toNat]?

theorem simRep_mk₁ (l : List Bool) : simRep (Tape.mk₁ (l.map some)) (simInp l) 0 := by
  intro z
  rcases z with n | n
  · have : (Tape.mk₁ (l.map some)).nth (n : ℤ) = (l.map some).getI n := by
      simp [Tape.mk₁, Tape.mk₂]
    rw [Int.ofNat_eq_natCast, this]
    simp only [simInp, zero_add, Int.toNat_natCast]
    rw [if_neg (by omega)]
    simp only [List.getI]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases l[n]? with _ | _ <;> rfl
  · have : (Tape.mk₁ (l.map some)).nth (Int.negSucc n) = none := rfl
    rw [this]
    simp only [simInp, zero_add]
    rw [if_pos (Int.negSucc_lt_zero n)]

theorem simInp_nat (l : List Bool) (n : ℕ) : simInp l n = l[n]? := by
  simp [simInp]

theorem simInp_neg (l : List Bool) (z : ℤ) (h : z < 0) : simInp l z = none := by
  simp [simInp, h]

theorem simInp_take_succ (u : List Bool) (i : ℕ) (hi : i < u.length) :
    Function.update (simInp (u.take i)) (i : ℤ) (some u[i]) = simInp (u.take (i + 1)) := by
  funext z
  by_cases hz : z < 0
  · rw [Function.update_of_ne (by omega), simInp_neg _ _ hz, simInp_neg _ _ hz]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = m := ⟨z.toNat, by omega⟩
    rw [simInp_nat, Function.update_apply, simInp_nat, List.getElem?_take, List.getElem?_take]
    by_cases hm : m = i
    · subst hm
      simp
    · have : (m : ℤ) ≠ i := by omega
      rw [if_neg this]
      by_cases h2 : m < i
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem simEnc_empty {K : Type} [DecidableEq K] {w : ℕ} (e : K ≃ Fin (w + 1)) (S : K → List Bool)
    (hS : ∀ k, S k = []) : simEnc e S = fun _ => none := by
  funext z
  unfold simEnc
  split_ifs
  · rfl
  · rw [hS]
    rfl

def simRunB (P : Program) (L N : ℕ) (X Y : SimMS) : Prop :=
  ∀ c, simSt c X → ∃ n, L ≤ n ∧ n ≤ N ∧ ∃ c', simReach P c n c' ∧ simSt c' Y

theorem simRun.toB {P : Program} {N : ℕ} {X Y : SimMS} (h : simRun P N X Y) :
    simRunB P 0 N X Y := by
  intro c hc
  obtain ⟨n, hn, c', r, hc'⟩ := h c hc
  exact ⟨n, Nat.zero_le _, hn, c', r, hc'⟩

theorem simRun.toB1 {P : Program} {N : ℕ} {X Y : SimMS} (h : simRun P N X Y) (hne : X.pc ≠ Y.pc) :
    simRunB P 1 N X Y := by
  intro c hc
  obtain ⟨n, hn, c', r, hc'⟩ := h c hc
  refine ⟨n, ?_, hn, c', r, hc'⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : c' = c := r.1.symm
    subst this
    have := hc.1.symm.trans hc'.1
    exact absurd (Option.some.inj this) hne
  · exact h0

theorem simRunB.trans {P : Program} {L L' N N' : ℕ} {X Y Z : SimMS}
    (h1 : simRunB P L N X Y) (h2 : simRunB P L' N' Y Z) : simRunB P (L + L') (N + N') X Z := by
  intro c hc
  obtain ⟨n, hl, hn, c', r1, hc'⟩ := h1 c hc
  obtain ⟨m, hl', hm, c'', r2, hc''⟩ := h2 c' hc'
  exact ⟨n + m, by omega, by omega, c'', simReach_trans r1 r2, hc''⟩

theorem simRunB.mono {P : Program} {L L' N N' : ℕ} {X Y : SimMS} (h : simRunB P L N X Y)
    (hL : L' ≤ L) (hN : N ≤ N') : simRunB P L' N' X Y := by
  intro c hc
  obtain ⟨n, hl, hn, c', r, hc'⟩ := h c hc
  exact ⟨n, by omega, by omega, c', r, hc'⟩

theorem simRunB.congr {P : Program} {L N : ℕ} {X Y Y' : SimMS} (h : simRunB P L N X Y)
    (e : Y = Y') : simRunB P L N X Y' := e ▸ h

section Phases

variable (M : Machine)

theorem simInitScan (s : List Bool) (m : ℕ) : ∀ (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ),
    A 0 = simInp s → p 0 = (s.length : ℤ) - m → m ≤ s.length →
    simRun (simProg M) (3 * m + 3) ⟨0, A, p⟩
      ⟨3 * simB M, A, Function.update p 0 ((s.length : ℤ) - 1)⟩ := by
  have hb0 := simHasInit M 0 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb1 := simHasInit M 1 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb2 := simHasInit M 2 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  simp only [simInitP, Nat.zero_mul, Nat.one_mul] at hb0 hb1 hb2
  induction m with
  | zero =>
    intro A p hA hp _
    have r0 := simPiece_br hb0 ⟨0, A, p⟩ rfl
    have hc : A 0 (p 0) = none := by
      rw [hA, hp, Nat.cast_zero, sub_zero, simInp_nat]
      simp
    simp only [hc, simSel] at r0
    have r1 := simPiece_mv hb1 ⟨simB M, A, p⟩ rfl
    refine ((r0.trans r1).mono (by omega)).congr ?_
    ext1
    · rfl
    · rfl
    · simp only [hp, simDelta]
      congr 1
  | succ m ih =>
    intro A p hA hp hm
    have r0 := simPiece_br hb0 ⟨0, A, p⟩ rfl
    have hc : A 0 (p 0) = some s[s.length - (m + 1)] := by
      rw [hA, hp, show (s.length : ℤ) - ((m + 1 : ℕ) : ℤ) = ((s.length - (m + 1) : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hm]; ring, simInp_nat]
      simp
    dsimp only at r0
    rw [hc] at r0
    have e0 : simSel (some s[s.length - (m + 1)]) (simB M) (2 * simB M) (2 * simB M) =
        2 * simB M := by
      rcases s[s.length - (m + 1)] with _ | _ <;> rfl
    rw [e0] at r0
    have r1 := simPiece_mv hb2 ⟨2 * simB M, A, p⟩ rfl
    have r2 := ih A (Function.update p 0 (p 0 + ((1 : ℕ) : ℤ) * simDelta .right)) hA
      (by simp only [Function.update_self, hp, simDelta]; push_cast; ring) (by omega)
    refine (((r0.trans r1).trans r2).mono (by omega)).congr ?_
    ext1
    · rfl
    · rfl
    · simp only [Function.update_idem]

def simIS (s : List Bool) (j : ℕ) : M.K → List Bool :=
  fun k => if k = M.input then s.drop j else []

theorem simInitPush (s : List Bool) (j : ℕ) : ∀ (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ),
    A 0 = simInp s → A 2 = simEnc (simE M) (simIS M s j) → p 0 = (j : ℤ) - 1 → p 2 = 0 →
    j ≤ s.length →
    simRun (simProg M) (j * (4 * (simW M + 2) * (s.length + 2) + 3) + 1) ⟨3 * simB M, A, p⟩
      ⟨simCA M (M.code M.main) M.initial 0, Function.update A 2 (simEnc (simE M) (simIS M s 0)),
        Function.update p 0 (-1)⟩ := by
  have hk := (simE M M.input).isLt
  have hb3 := simHasInit M 3 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb4 := simHasInit M 4 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb5 := simHasInit M 5 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb6 := simHasInit M 6 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb7 := simHasInit M 7 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb8 := simHasInit M 8 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb9 := simHasInit M 9 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb10 := simHasInit M 10 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb11 := simHasInit M 11 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb12 := simHasInit M 12 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb13 := simHasInit M 13 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb14 := simHasInit M 14 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb15 := simHasInit M 15 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  have hb16 := simHasInit M 16 (by norm_num) (by simp only [simInitP, SimPc.len, simB]; omega)
  simp only [simInitP] at hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16
  induction j with
  | zero =>
    intro A p hA hA2 hp hp2 _
    have r0 := simPiece_br hb3 ⟨3 * simB M, A, p⟩ rfl
    have hc : A 0 (p 0) = none := by
      rw [hA, hp, simInp_neg _ _ (by norm_num)]
    dsimp only at r0
    rw [hc] at r0
    refine (r0.mono (by omega)).congr ?_
    ext1
    · rfl
    · simp only
      rw [← hA2, Function.update_eq_self]
    · simp only
      rw [show (-1 : ℤ) = p 0 by rw [hp]; norm_num, Function.update_eq_self]
  | succ j ih =>
    intro A p hA hA2 hp hp2 hj
    have hlt : j < s.length := by omega
    have r0 := simPiece_br hb3 ⟨3 * simB M, A, p⟩ rfl
    have hc : A 0 (p 0) = some s[j] := by
      rw [hA, hp, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, simInp_nat]
      simp [hlt]
    dsimp only at r0
    rw [hc] at r0
    have hS : Function.update (simIS M s (j + 1)) M.input (s[j] :: simIS M s (j + 1) M.input) =
        simIS M s j := by
      funext k
      by_cases hk : k = M.input
      · subst hk
        simp only [Function.update_self, simIS, if_true]
        exact (List.drop_eq_getElem_cons hlt).symm
      · rw [Function.update_of_ne hk]
        simp [simIS, hk]
    have hlen : (simIS M s (j + 1) M.input).length ≤ s.length := by
      simp [simIS]
    have hcost : 4 * (simW M + 2) * ((simIS M s (j + 1) M.input).length + 2) ≤
        4 * (simW M + 2) * (s.length + 2) := Nat.mul_le_mul_left _ (by omega)
    have tail : ∀ (A' : Fin 3 → ℤ → Option Bool), A' 0 = simInp s →
        A' 2 = simEnc (simE M) (simIS M s j) →
        simRun (simProg M) (2 + (j * (4 * (simW M + 2) * (s.length + 2) + 3) + 1))
          ⟨16 * simB M, A', p⟩
          ⟨simCA M (M.code M.main) M.initial 0,
            Function.update A' 2 (simEnc (simE M) (simIS M s 0)), Function.update p 0 (-1)⟩ := by
      intro A' hA' hA2'
      have r2 := simPiece_mv hb16 ⟨16 * simB M, A', p⟩ rfl
      have r3 := ih A' (Function.update p 0 (p 0 + ((1 : ℕ) : ℤ) * simDelta .left)) hA' hA2'
        (by simp only [Function.update_self, hp, simDelta]; push_cast; ring)
        (by simp [hp2]) (by omega)
      refine (r2.trans r3).congr ?_
      ext1
      · rfl
      · rfl
      · simp only [Function.update_idem]
    rcases hsj : s[j] with _ | _
    · rw [hsj] at r0 hS
      simp only [simSel] at r0
      have r1 := simPush (simE M) (simIS M s (j + 1)) M.input false hb4 hb5 hb6 hb7 hb8 hb9 A p
        hA2 hp2
      rw [hS] at r1
      have r23 := tail (Function.update A 2 (simEnc (simE M) (simIS M s j))) (by simp [hA])
        (by simp)
      refine (((r0.trans r1).trans r23).mono ?_).congr ?_
      · nlinarith
      · ext1
        · rfl
        · simp only [Function.update_idem]
        · rfl
    · rw [hsj] at r0 hS
      simp only [simSel] at r0
      have r1 := simPush (simE M) (simIS M s (j + 1)) M.input true hb10 hb11 hb12 hb13 hb14 hb15
        A p hA2 hp2
      rw [hS] at r1
      have r23 := tail (Function.update A 2 (simEnc (simE M) (simIS M s j))) (by simp [hA])
        (by simp)
      refine (((r0.trans r1).trans r23).mono ?_).congr ?_
      · nlinarith
      · ext1
        · rfl
        · simp only [Function.update_idem]
        · rfl

end Phases

end RSC
end

section
namespace RSC

open FuzzyExtractors.ImprovedJSFull
open Turing
open OAI.MetricKMedian.Binary

theorem simUpd12 (A A' : Fin 3 → ℤ → Option Bool) (x y : ℤ → Option Bool)
    (h : A 0 = A' 0) :
    Function.update (Function.update A 1 x) 2 y = Function.update (Function.update A' 1 x) 2 y := by
  funext j
  fin_cases j
  · simpa using h
  · simp
  · simp

section Out

variable (M : Machine)

def simFS (u : List Bool) (i : ℕ) : M.K → List Bool :=
  fun k => if k = M.output then u.drop i else []

theorem simOutLoop (u : List Bool) (m : ℕ) : ∀ (i : ℕ) (A : Fin 3 → ℤ → Option Bool)
    (p : Fin 3 → ℤ), i + m = u.length → A 1 = simInp (u.take i) → p 1 = i →
    A 2 = simEnc (simE M) (simFS M u i) → p 2 = 0 →
    simRunB (simProg M) m
      (m * (4 * (simW M + 2) * (u.length + 2) + 3) + 4 * (simW M + 2) * (u.length + 2))
      ⟨20 * simB M, A, p⟩
      ⟨36 * simB M, Function.update (Function.update A 1 (simInp u)) 2
        (simEnc (simE M) (simFS M u u.length)), Function.update p 1 u.length⟩ := by
  have hk := (simE M M.output).isLt
  have hB := simB_pos M
  have H := fun j hj hl => simHasOut M j hj hl
  have h0 := H 0 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h1 := H 1 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h2 := H 2 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h3 := H 3 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h4 := H 4 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h5 := H 5 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h6 := H 6 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h7 := H 7 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h8 := H 8 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h9 := H 9 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h10 := H 10 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h11 := H 11 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h12 := H 12 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h13 := H 13 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h14 := H 14 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h15 := H 15 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h17 := H 17 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h18 := H 18 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h19 := H 19 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h20 := H 20 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  simp only [simOutP, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h17 h18 h19 h20
  induction m with
  | zero =>
    intro i A p hi hA1 hp1 hA2 hp2
    have r0 := simPop (simE M) (simFS M u i) M.output h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      h13 h14 h15 A p hA2 hp2
    have hnil : simFS M u i M.output = [] := by
      simp [simFS]
      omega
    rw [hnil] at r0
    have hlen : ([] : List Bool).length + 2 ≤ u.length + 2 := by simp
    refine ((r0.mono ?_).toB.mono le_rfl le_rfl).congr ?_
    · simp only [Nat.zero_mul, Nat.zero_add]
      exact Nat.mul_le_mul_left _ hlen
    · ext1
      · rfl
      · simp only [List.tail_nil]
        rw [← hnil, Function.update_eq_self, show u.length = i by omega]
        funext j
        fin_cases j
        · rfl
        · simp [hA1, show i = u.length by omega]
        · simp
      · simp only
        rw [show u.length = i by omega, ← hp1, Function.update_eq_self]
  | succ m ih =>
    intro i A p hi hA1 hp1 hA2 hp2
    have hlt : i < u.length := by omega
    have r0 := simPop (simE M) (simFS M u i) M.output h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      h13 h14 h15 A p hA2 hp2
    have hhd : (simFS M u i M.output).head? = some u[i] := by
      simp [simFS, hlt]
    have htl : Function.update (simFS M u i) M.output (simFS M u i M.output).tail =
        simFS M u (i + 1) := by
      funext k
      by_cases hk : k = M.output
      · subst hk
        simp [simFS, List.tail_drop]
      · rw [Function.update_of_ne hk]
        simp [simFS, hk]
    rw [hhd, htl] at r0
    have hlen : (simFS M u i M.output).length + 2 ≤ u.length + 2 := by simp [simFS]
    have hc0 : 4 * (simW M + 2) * ((simFS M u i M.output).length + 2) ≤
        4 * (simW M + 2) * (u.length + 2) := Nat.mul_le_mul_left _ hlen
    set A' := Function.update A 2 (simEnc (simE M) (simFS M u (i + 1))) with hA'
    have tail : ∀ (b : Bool) (x y : ℕ), simHas (simProg M) x (.wr 1 (some b) y) →
        simHas (simProg M) y (.mv 1 .right 1 (20 * simB M)) → x ≠ y → u[i] = b →
        simRunB (simProg M) (m + 1)
          (3 + (m * (4 * (simW M + 2) * (u.length + 2) + 3) + 4 * (simW M + 2) * (u.length + 2)))
          ⟨x, A', p⟩
          ⟨36 * simB M, Function.update (Function.update A 1 (simInp u)) 2
            (simEnc (simE M) (simFS M u u.length)), Function.update p 1 u.length⟩ := by
      intro b x y hx hy hxy hb
      have r1 := (simPiece_wr hx ⟨x, A', p⟩ rfl).toB1 hxy
      have r2 := simPiece_mv hy
        ⟨y, Function.update A' 1 (Function.update (A' 1) (p 1) (some b)), p⟩ rfl
      have r3 := ih (i + 1)
        (Function.update A' 1 (Function.update (A' 1) (p 1) (some b)))
        (Function.update p 1 (p 1 + ((1 : ℕ) : ℤ) * simDelta .right)) (by omega)
        (by
          simp only [Function.update_self, hA', hp1]
          rw [Function.update_of_ne (by decide), hA1, ← hb]
          exact simInp_take_succ u i hlt)
        (by simp only [Function.update_self, hp1, simDelta]; push_cast; ring)
        (by simp [hA'])
        (by simp [hp2])
      refine (((r1.trans r2.toB).trans r3).mono (by omega) (by omega)).congr ?_
      ext1
      · rfl
      · apply simUpd12
        simp [hA']
      · simp only [Function.update_idem]
    rcases hb : u[i] with _ | _
    · rw [hb] at r0
      simp only [simSel] at r0
      have := tail false _ _ h17 h18 (by omega) hb
      refine ((r0.toB.trans this).mono (by omega) ?_)
      nlinarith
    · rw [hb] at r0
      simp only [simSel] at r0
      have := tail true _ _ h19 h20 (by omega) hb
      refine ((r0.toB.trans this).mono (by omega) ?_)
      nlinarith

theorem simOutFinal (u : List Bool) (m : ℕ) : ∀ (A : Fin 3 → ℤ → Option Bool) (p : Fin 3 → ℤ),
    A 1 = simInp u → p 1 = m → m ≤ u.length →
    simRun (simProg M) (3 * m + 5) ⟨36 * simB M, A, p⟩ ⟨43 * simB M, A, Function.update p 1 0⟩ := by
  have hB := simB_pos M
  have H := fun j hj hl => simHasOut M j hj hl
  have h16 := H 16 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h21 := H 21 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have h22 := H 22 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  simp only [simOutP, Nat.reduceAdd] at h16 h21 h22
  induction m with
  | zero =>
    intro A p hA hp _
    have r0 := simPiece_mv h16 ⟨36 * simB M, A, p⟩ rfl
    have r1 := simPiece_br h21
      ⟨41 * simB M, A, Function.update p 1 (p 1 + ((1 : ℕ) : ℤ) * simDelta .left)⟩ rfl
    dsimp only at r1
    have hc : A 1 (Function.update p 1 (p 1 + ((1 : ℕ) : ℤ) * simDelta .left) 1) = none := by
      simp only [Function.update_self, hp, hA, simDelta]
      exact simInp_neg _ _ (by norm_num)
    rw [hc] at r1
    simp only [simSel] at r1
    have r2 := simPiece_mv h22
      ⟨42 * simB M, A, Function.update p 1 (p 1 + ((1 : ℕ) : ℤ) * simDelta .left)⟩ rfl
    refine (((r0.trans r1).trans r2).mono (by omega)).congr ?_
    ext1
    · rfl
    · rfl
    · simp only [Function.update_idem, Function.update_self, hp, simDelta]
      congr 1
  | succ m ih =>
    intro A p hA hp hm
    have r0 := simPiece_mv h16 ⟨36 * simB M, A, p⟩ rfl
    have r1 := simPiece_br h21
      ⟨41 * simB M, A, Function.update p 1 (p 1 + ((1 : ℕ) : ℤ) * simDelta .left)⟩ rfl
    dsimp only at r1
    have hc : A 1 (Function.update p 1 (p 1 + ((1 : ℕ) : ℤ) * simDelta .left) 1) = some u[m] := by
      simp only [Function.update_self, hp, hA, simDelta]
      rw [show ((m + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * -1 = (m : ℤ) by push_cast; ring, simInp_nat]
      simp [show m < u.length by omega]
    rw [hc] at r1
    have e0 : simSel (some u[m]) (42 * simB M) (36 * simB M) (36 * simB M) = 36 * simB M := by
      rcases u[m] with _ | _ <;> rfl
    rw [e0] at r1
    have r2 := ih A (Function.update p 1 (p 1 + ((1 : ℕ) : ℤ) * simDelta .left)) hA
      (by simp only [Function.update_self, hp, simDelta]; push_cast; ring) (by omega)
    refine (((r0.trans r1).trans r2).mono (by omega)).congr ?_
    ext1
    · rfl
    · rfl
    · simp only [Function.update_idem]

end Out

end RSC
end

section
namespace RSC

open OAI.MetricKMedian.Binary

theorem simRun_eq_it (P : FuzzyExtractors.ImprovedJSFull.Program) (s : List Bool) (n : ℕ) :
    FuzzyExtractors.ImprovedJSFull.run P s (fun _ => false) n =
      simIt P n (FuzzyExtractors.ImprovedJSFull.initial s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [FuzzyExtractors.ImprovedJSFull.run, ih, simIt]
    rw [Function.iterate_succ_apply']

theorem simTakeWhile (u : List Bool) : ∀ t : ℕ, u.length ≤ t →
    ((List.ofFn fun i : Fin (t + 1) => u[i.val]?).takeWhile Option.isSome).filterMap id = u := by
  induction u with
  | nil =>
    intro t _
    rw [List.ofFn_succ]
    simp
  | cons b u ih =>
    intro t ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by simp at ht; omega⟩
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ]
    rw [List.takeWhile_cons_of_pos (by rfl)]
    simp only [List.filterMap_cons, id]
    congr 1
    exact ih t' (by simp at ht; omega)

theorem simReadOut (c : FuzzyExtractors.ImprovedJSFull.Configuration) (u : List Bool) (t : ℕ)
    (h : simRep (c.tapes 1) (simInp u) 0) (ht : u.length ≤ t) :
    FuzzyExtractors.ImprovedJSFull.readOutput c t = u := by
  unfold FuzzyExtractors.ImprovedJSFull.readOutput
  have e : (fun i : Fin (t + 1) => (c.tapes 1).right₀.nth i.val) = fun i => u[i.val]? := by
    funext i
    rw [Turing.Tape.right₀_nth, h, zero_add, simInp_nat]
  rw [e]
  exact simTakeWhile u t ht

theorem simInitSt (s : List Bool) :
    simSt (FuzzyExtractors.ImprovedJSFull.initial s)
      ⟨0, fun i => if i = 0 then simInp s else simInp [], fun _ => 0⟩ := by
  refine ⟨rfl, ?_⟩
  intro i
  fin_cases i
  · exact simRep_mk₁ s
  · exact simRep_mk₁ []
  · exact simRep_mk₁ []

theorem simBound (Q X G D n t U Z : ℕ) (hZ : Z = t + n + 1) (hU : U ≤ n + t * G) :
    (3 * n + 3) + (n * (Q * (n + 2) + 3) + 1) + t * (X * (n + t * G + D + 2)) +
      (U * (Q * (U + 2) + 3) + Q * (U + 2)) + (3 * U + 5) + 1 ≤
      (9 * Q + 3 * X + 22) * (G + D + 3) ^ 2 * Z ^ 3 := by
  set R := (G + D + 3) * Z with hR
  have hZ1 : 1 ≤ Z := by omega
  have hR1 : Z ≤ R := Nat.le_mul_of_pos_left Z (by omega)
  have hn : n ≤ R := by omega
  have ht : t ≤ R := by omega
  have htG : t * G ≤ G * Z := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hGZ : G * Z + (D + 2) * Z + Z ≤ R := by
    have : (G + D + 3) * Z = G * Z + (D + 2) * Z + Z := by ring
    omega
  have hDZ : D + 2 ≤ (D + 2) * Z := Nat.le_mul_of_pos_right _ (by omega)
  have hU' : U ≤ R := by omega
  have hlin : n + t * G + D + 2 ≤ 3 * R := by omega
  have a1 : 3 * n + 3 ≤ 6 * (R * R) := by nlinarith
  have a2 : n * (Q * (n + 2) + 3) + 1 ≤ (3 * Q + 4) * (R * R) := by
    have : Q * (n + 2) ≤ Q * (3 * R) := Nat.mul_le_mul_left _ (by omega)
    have h2 : n * (Q * (n + 2) + 3) ≤ R * (Q * (3 * R) + 3 * R) :=
      Nat.mul_le_mul hn (by omega)
    nlinarith
  have a3 : t * (X * (n + t * G + D + 2)) ≤ 3 * X * (R * R) := by
    have : X * (n + t * G + D + 2) ≤ X * (3 * R) := Nat.mul_le_mul_left _ hlin
    have h2 : t * (X * (n + t * G + D + 2)) ≤ R * (X * (3 * R)) := Nat.mul_le_mul ht this
    nlinarith
  have a4 : U * (Q * (U + 2) + 3) + Q * (U + 2) ≤ (6 * Q + 3) * (R * R) := by
    have : Q * (U + 2) ≤ Q * (3 * R) := Nat.mul_le_mul_left _ (by omega)
    have h2 : U * (Q * (U + 2) + 3) ≤ R * (Q * (3 * R) + 3 * R) := Nat.mul_le_mul hU' (by omega)
    have h3 : Q * (3 * R) ≤ Q * (3 * (R * R)) := Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith
  have a5 : 3 * U + 5 + 1 ≤ 9 * (R * R) := by nlinarith
  have hsum : (3 * n + 3) + (n * (Q * (n + 2) + 3) + 1) + t * (X * (n + t * G + D + 2)) +
      (U * (Q * (U + 2) + 3) + Q * (U + 2)) + (3 * U + 5) + 1 ≤
      (9 * Q + 3 * X + 22) * (R * R) := by nlinarith
  have hRR : R * R = (G + D + 3) ^ 2 * Z ^ 2 := by rw [hR]; ring
  have hZ3 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ1 (by norm_num)
  calc _ ≤ (9 * Q + 3 * X + 22) * (R * R) := hsum
    _ = (9 * Q + 3 * X + 22) * (G + D + 3) ^ 2 * Z ^ 2 := by rw [hRR]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hZ3

theorem simulate (M : Machine) :
    ∃ P : FuzzyExtractors.ImprovedJSFull.Program, FuzzyExtractors.ImprovedJSFull.Deterministic P ∧
      ∃ c : ℕ, ∀ (s u : List Bool) (t : ℕ),
        Trace M.step t (M.initialCfg s) (M.finalCfg u) →
        ∃ T : ℕ, FuzzyExtractors.ImprovedJSFull.firstHalt P s (fun _ => false) T ∧
          T ≤ c * (t + s.length + 1) ^ 3 ∧
          FuzzyExtractors.ImprovedJSFull.readOutput
            (FuzzyExtractors.ImprovedJSFull.run P s (fun _ => false) T) T = u := by
  refine ⟨simProg M, simProg_det M,
    (9 * (4 * (simW M + 2)) + 3 * (simD M * (4 * (simW M + 2))) + 22) *
      (M.growth + simD M + 3) ^ 2, ?_⟩
  intro s u t ht

  have hU : u.length ≤ s.length + t * M.growth := by
    have := M.trace_volume ht
    simpa using this
  set A0 : Fin 3 → ℤ → Option Bool := fun i => if i = 0 then simInp s else simInp [] with hA0
  set p0 : Fin 3 → ℤ := fun _ => 0 with hp0
  have hnone : simInp [] = simEnc (simE M) (simIS M s s.length) := by
    rw [simEnc_empty]
    · funext z
      unfold simInp
      split_ifs <;> rfl
    · intro k
      simp [simIS]
  have rA := simInitScan M s s.length A0 p0 (by simp [hA0]) (by simp [hp0]) le_rfl
  have rB := simInitPush M s s.length A0 (Function.update p0 0 ((s.length : ℤ) - 1))
    (by simp [hA0]) (by simp [hA0, hnone]) (by simp) (by simp [hp0]) le_rfl
  set A2 := Function.update A0 2 (simEnc (simE M) (simIS M s 0)) with hA2
  set p1 := Function.update (Function.update p0 0 ((s.length : ℤ) - 1)) 0 (-1) with hp1
  have hst : (M.initialCfg s).stk = simIS M s 0 := by
    funext k
    simp [Machine.initialCfg, simIS]
  have rC := simTrace M u t (M.initialCfg s) ht M.main rfl A2 p1 (by rw [hst]; simp [hA2])
    (by simp [hp1, hp0])
  rw [Machine.initial_volume] at rC
  set A3 := Function.update A2 2
    (simEnc (simE M) (fun k => if k = M.output then u else [])) with hA3
  have hfs : (fun k => if k = M.output then u else []) = simFS M u 0 := by
    funext k
    simp [simFS]
  have rD := simOutLoop M u u.length 0 A3 p1 (by omega)
    (by simp [hA3, hA2, hA0]) (by simp [hp1, hp0]) (by simp [hA3, hfs])
    (by simp [hp1, hp0])
  set A4 := Function.update (Function.update A3 1 (simInp u)) 2
    (simEnc (simE M) (simFS M u u.length)) with hA4
  have rE := simOutFinal M u u.length A4 (Function.update p1 1 u.length) (by simp [hA4])
    (by simp) le_rfl
  have rAll := ((((rA.trans rB).trans rC).toB.trans rD).trans rE.toB)
  obtain ⟨n, hnl, hnN, c', hr, hc'⟩ := rAll _ (simInitSt s)

  have hh := simHasOut M 23 (by norm_num) (by simp only [simOutP, SimPc.len, simB]; omega)
  have hh0 := hh 0 (by simp [simOutP, SimPc.len])
  simp only [simOutP, SimPc.ins, Nat.add_zero, Nat.reduceAdd] at hh0
  have hr2 := simReach_trans hr (simReach_halt hc'.1 hh0)
  refine ⟨n + 1, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [simRun_eq_it, hr2.1]
  · intro j hj
    rw [simRun_eq_it]
    exact hr2.2 j hj
  · have hb := simBound (4 * (simW M + 2)) (simD M * (4 * (simW M + 2))) M.growth (simD M)
      s.length t u.length (t + s.length + 1) rfl hU
    omega
  · rw [simRun_eq_it, hr2.1]
    apply simReadOut
    · have := hc'.2 1
      simpa [hA4] using this
    · omega

end RSC
end

section
open OAI.MetricKMedian.Binary
theorem solution (M : Machine) :
    ∃ P : FuzzyExtractors.ImprovedJSFull.Program, FuzzyExtractors.ImprovedJSFull.Deterministic P ∧
      ∃ c : ℕ, ∀ (s u : List Bool) (t : ℕ),
        Trace M.step t (M.initialCfg s) (M.finalCfg u) →
        ∃ T : ℕ, FuzzyExtractors.ImprovedJSFull.firstHalt P s (fun _ => false) T ∧
          T ≤ c * (t + s.length + 1) ^ 3 ∧
          FuzzyExtractors.ImprovedJSFull.readOutput
            (FuzzyExtractors.ImprovedJSFull.run P s (fun _ => false) T) T = u :=
  RSC.simulate M
end
