-- Prove2me | solution 1 for PPADSIS.SubexpSIS.Compile.uniform_circuits
-- status  : ACCEPTED   (prove)
-- author  : @arka
-- created : 2026-11-30T22:37:32.761729+00:00
-- url     : https://prove2.me/submissions/35026e33-ad9d-4595-9bd0-2090391cd5d2

import Mathlib
import Definitions.hex_aa.hex_7d.Def_PPADSIS_SubexpSIS_Circuit
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_93.hex_2f.Def_CircuitLowerBound_Tab_Frame
import Theorems.hex_fc.hex_b4.Thm_CircuitLowerBound_Tab_stay_eq
import Theorems.hex_54.hex_ee.Thm_CircuitLowerBound_Tab_ops_le_dep
import Theorems.hex_32.hex_24.Thm_CircuitLowerBound_Tab_stay_of_evals
import Theorems.hex_91.hex_55.Thm_CircuitLowerBound_Tab_one_le_dep

namespace PPADSIS.SubexpSIS.Compile
open PPADSIS.SubexpSIS

/-! ### Running a gate list -/

def run (gs : List Gate) (x : List Bool) : List Bool := gs.foldl (fun ws g => ws ++ [g.value ws]) x

theorem run_nil (x : List Bool) : run [] x = x := rfl
theorem run_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    run (g :: gs) x = run gs (x ++ [g.value x]) := rfl
theorem run_append (g1 g2 : List Gate) (x : List Bool) : run (g1 ++ g2) x = run g2 (run g1 x) := by
  simp [run, List.foldl_append]

theorem run_prefix : ∀ (gs : List Gate) (x : List Bool), ∃ r, run gs x = x ++ r
  | [], x => ⟨[], by simp [run_nil]⟩
  | g :: gs, x => by
    obtain ⟨r, hr⟩ := run_prefix gs (x ++ [g.value x])
    exact ⟨[g.value x] ++ r, by rw [run_cons, hr, List.append_assoc]⟩

theorem run_length : ∀ (gs : List Gate) (x : List Bool), (run gs x).length = x.length + gs.length
  | [], x => by simp [run_nil]
  | g :: gs, x => by rw [run_cons, run_length]; simp; omega

theorem getD_append_lt {l r : List Bool} {i : ℕ} (h : i < l.length) :
    (l ++ r).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem run_getD_lt (gs : List Gate) (x : List Bool) {i : ℕ} (h : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  obtain ⟨r, hr⟩ := run_prefix gs x
  rw [hr, getD_append_lt h]

/-- The wire written by the first gate. -/
theorem run_cons_new (g : Gate) (gs : List Gate) (x : List Bool) :
    (run (g :: gs) x).getD x.length false = g.value x := by
  rw [run_cons, run_getD_lt _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

theorem value_append (g : Gate) (x y : List Bool) (hg : g.WF x.length) :
    g.value (x ++ y) = g.value x := by
  cases g with
  | const b => rfl
  | not i => simp only [Gate.value]; rw [getD_append_lt hg]
  | and i j => simp only [Gate.value]; rw [getD_append_lt hg.1, getD_append_lt hg.2]
  | or i j => simp only [Gate.value]; rw [getD_append_lt hg.1, getD_append_lt hg.2]

theorem all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem any_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-! ### Conjunction of literals -/

/-- A literal gate: a copy of wire `i` if `b`, its negation otherwise. -/
def litGate (i : ℕ) (b : Bool) : Gate := if b then .and i i else .not i

theorem litGate_value (i : ℕ) (b : Bool) (x : List Bool) :
    (litGate i b).value x = (x.getD i false == b) := by
  cases b <;> simp [litGate, Gate.value]

/-- With the accumulator at wire `a`, append two gates per literal: the literal, then the
conjunction with the accumulator (written at `a + 2`). -/
def andAux : List (ℕ × Bool) → ℕ → List Gate
  | [], _ => []
  | (i, b) :: l, a => litGate i b :: .and a (a + 1) :: andAux l (a + 2)

theorem andAux_length : ∀ (l : List (ℕ × Bool)) (a : ℕ), (andAux l a).length = 2 * l.length
  | [], _ => rfl
  | (i, b) :: l, a => by simp [andAux, andAux_length l]; ring

theorem andAux_spec : ∀ (l : List (ℕ × Bool)) (x : List Bool) (a : ℕ), x.length = a + 1 →
    (∀ p ∈ l, p.1 < x.length) →
    (run (andAux l a) x).getD (a + 2 * l.length) false =
      (x.getD a false && l.all (fun p => x.getD p.1 false == p.2))
  | [], x, a, _, _ => by simp [andAux, run_nil]
  | (i, b) :: l, x, a, hx, hl => by
    have hi : i < x.length := hl (i, b) (by simp)
    set lv := x.getD i false == b
    set x' := x ++ [lv] ++ [x.getD a false && lv] with hx'
    have h2 : (Gate.and a (a + 1)).value (x ++ [lv]) = (x.getD a false && lv) := by
      simp only [Gate.value]; rw [getD_append_lt (by omega)]
      congr 1; simp [List.getD_eq_getElem?_getD, show a + 1 = x.length by omega]
    have hrun : run (andAux ((i, b) :: l) a) x = run (andAux l (a + 2)) x' := by
      rw [andAux, run_cons, run_cons, litGate_value, h2]
    have hlen : x'.length = a + 2 + 1 := by simp [hx']; omega
    have hl' : ∀ p ∈ l, p.1 < x'.length := fun p hp => by
      have := hl p (List.mem_cons_of_mem _ hp); rw [hlen]; omega
    rw [hrun, show a + 2 * ((i, b) :: l).length = (a + 2) + 2 * l.length by simp; ring,
      andAux_spec l x' (a + 2) hlen hl']
    have hacc : x'.getD (a + 2) false = (x.getD a false && lv) := by
      simp [hx', List.getD_eq_getElem?_getD, List.getElem?_append_right, hx]
    have hkeep : ∀ p ∈ l, x'.getD p.1 false = x.getD p.1 false := fun p hp => by
      have := hl p (List.mem_cons_of_mem _ hp)
      rw [hx', List.append_assoc, getD_append_lt this]
    rw [hacc, List.all_cons, all_congr' (fun p hp => by rw [hkeep p hp])]
    simp [lv, Bool.and_assoc]

/-! ### Disjunction of wires -/

/-- With the accumulator at wire `a`, append one gate per wire: the disjunction with it. -/
def orAux : List ℕ → ℕ → List Gate
  | [], _ => []
  | o :: os, a => .or a o :: orAux os (a + 1)

theorem orAux_length : ∀ (os : List ℕ) (a : ℕ), (orAux os a).length = os.length
  | [], _ => rfl
  | o :: os, a => by simp [orAux, orAux_length os]

theorem orAux_spec : ∀ (os : List ℕ) (x : List Bool) (a : ℕ), x.length = a + 1 →
    (∀ o ∈ os, o < x.length) →
    (run (orAux os a) x).getD (a + os.length) false =
      (x.getD a false || os.any (fun o => x.getD o false))
  | [], x, a, _, _ => by simp [orAux, run_nil]
  | o :: os, x, a, hx, hos => by
    have ho : o < x.length := hos o (by simp)
    set x' := x ++ [x.getD a false || x.getD o false] with hx'
    have hrun : run (orAux (o :: os) a) x = run (orAux os (a + 1)) x' := by
      simp [orAux, run_cons, Gate.value, hx']
    have hlen : x'.length = a + 1 + 1 := by simp [hx']; omega
    have hos' : ∀ o' ∈ os, o' < x'.length := fun o' h => by
      have := hos o' (List.mem_cons_of_mem _ h); rw [hlen]; omega
    rw [hrun, show a + (o :: os).length = (a + 1) + os.length by simp; ring,
      orAux_spec os x' (a + 1) hlen hos']
    have hacc : x'.getD (a + 1) false = (x.getD a false || x.getD o false) := by
      simp [hx', List.getD_eq_getElem?_getD, List.getElem?_append_right, hx]
    have hkeep : ∀ o' ∈ os, x'.getD o' false = x.getD o' false := fun o' h => by
      rw [hx', getD_append_lt (hos o' (List.mem_cons_of_mem _ h))]
    rw [hacc, List.any_cons, any_congr' (fun o' h => by rw [hkeep o' h])]
    simp [Bool.or_assoc]


/-! ### Well-formedness of appended gates -/

/-- Gate `k` of `gs`, appended after `b` wires, reads only earlier wires. -/
def GWF (gs : List Gate) (b : ℕ) : Prop := ∀ k (hk : k < gs.length), (gs[k]'hk).WF (b + k)

theorem gwf_nil (b : ℕ) : GWF [] b := fun k hk => by simp at hk
theorem gwf_cons {g : Gate} {gs : List Gate} {b : ℕ} (h1 : g.WF b) (h2 : GWF gs (b + 1)) :
    GWF (g :: gs) b := by
  intro k hk
  cases k with
  | zero => simpa using h1
  | succ k => simpa [show b + (k + 1) = b + 1 + k by ring] using h2 k (by simpa using hk)
theorem gwf_append {g1 g2 : List Gate} {b : ℕ} (h1 : GWF g1 b) (h2 : GWF g2 (b + g1.length)) :
    GWF (g1 ++ g2) b := by
  intro k hk
  by_cases hk1 : k < g1.length
  · rw [List.getElem_append_left hk1]; exact h1 k hk1
  · rw [List.getElem_append_right (by omega)]
    have := h2 (k - g1.length) (by simp at hk; omega)
    rwa [show b + g1.length + (k - g1.length) = b + k by omega] at this

theorem andAux_wf : ∀ (l : List (ℕ × Bool)) (a : ℕ), (∀ p ∈ l, p.1 ≤ a) → GWF (andAux l a) (a + 1)
  | [], _, _ => gwf_nil _
  | (i, b) :: l, a, h => by
    have hi : i ≤ a := h (i, b) (by simp)
    refine gwf_cons ?_ (gwf_cons ?_ ?_)
    · cases b <;> simp [litGate, Gate.WF] <;> omega
    · simp [Gate.WF]
    · have := andAux_wf l (a + 2) (fun p hp => by have := h p (List.mem_cons_of_mem _ hp); omega)
      simpa [show a + 1 + 1 + 1 = a + 2 + 1 by ring] using this

theorem orAux_wf : ∀ (os : List ℕ) (a : ℕ), (∀ o ∈ os, o ≤ a) → GWF (orAux os a) (a + 1)
  | [], _, _ => gwf_nil _
  | o :: os, a, h => by
    refine gwf_cons ?_ ?_
    · have := h o (by simp); simp [Gate.WF]; omega
    · exact orAux_wf os (a + 1) (fun o' h' => by have := h o' (List.mem_cons_of_mem _ h'); omega)

/-! ### Truth-table blocks -/

def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap (fun a => [false :: a, true :: a])

theorem mem_allBits : ∀ (n : ℕ) (a : List Bool), a ∈ allBits n ↔ a.length = n
  | 0, a => by simp [allBits, List.length_eq_zero_iff]
  | n + 1, a => by
    cases a with
    | nil => simp [allBits]
    | cons c a => cases c <;> simp [allBits, mem_allBits n]

theorem zip_all_eq : ∀ (ins : List ℕ) (a : List Bool) (v : ℕ → Bool), a.length = ins.length →
    (ins.zip a).all (fun p => v p.1 == p.2) = (ins.map v == a)
  | [], [], _, _ => rfl
  | i :: ins, c :: a, v, h => by
    have ih := zip_all_eq ins a v (by simpa using h)
    simp only [List.zip_cons_cons, List.all_cons, List.map_cons, ih]
    cases v i <;> cases c <;> simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- One conjunction block per assignment, each `2n + 1` gates. -/
def ands (ins : List ℕ) : List (List Bool) → ℕ → List Gate
  | [], _ => []
  | a :: as, b => (.const true :: andAux (ins.zip a) b) ++ ands ins as (b + 1 + 2 * ins.length)

theorem ands_length (ins : List ℕ) : ∀ (as : List (List Bool)) (b : ℕ), (∀ a ∈ as, a.length = ins.length) →
    (ands ins as b).length = as.length * (2 * ins.length + 1)
  | [], _, _ => by simp [ands]
  | a :: as, b, h => by
    rw [ands, List.length_append, ands_length ins as _ (fun a' h' => h a' (List.mem_cons_of_mem _ h'))]
    simp [andAux_length, List.length_zip, h a (by simp)]; ring

theorem ands_spec (ins : List ℕ) : ∀ (as : List (List Bool)) (x : List Bool) (b : ℕ), x.length = b →
    (∀ a ∈ as, a.length = ins.length) → (∀ i ∈ ins, i < b) →
    ∀ j (hj : j < as.length), (run (ands ins as b) x).getD (b + j * (2 * ins.length + 1) + 2 * ins.length) false =
      (ins.map (fun i => x.getD i false) == as[j])
  | [], _, _, _, _, _, j, hj => by simp at hj
  | a :: as, x, b, hx, has, hins, j, hj => by
    have ha : a.length = ins.length := has a (by simp)
    set blk := Gate.const true :: andAux (ins.zip a) b
    set x1 := run blk x with hx1
    have hx1len : x1.length = b + 1 + 2 * ins.length := by
      rw [hx1, run_length]; simp [blk, andAux_length, List.length_zip, ha, hx]; ring
    have hkeep : ∀ i ∈ ins, x1.getD i false = x.getD i false := fun i hi =>
      run_getD_lt _ _ (by rw [hx]; exact hins i hi)
    rw [ands, run_append]
    cases j with
    | zero =>
      rw [run_getD_lt _ _ (by rw [hx1len]; omega)]
      simp only [Nat.zero_mul, Nat.add_zero, hx1, blk, run_cons]
      have := andAux_spec (ins.zip a) (x ++ [(Gate.const true).value x]) b (by simp [hx])
        (fun p hp => by
          have := (List.of_mem_zip hp).1; simp; have := hins _ this; omega)
      rw [List.length_zip, ha, Nat.min_self] at this
      rw [this]
      have hv : ∀ p ∈ ins.zip a, (x ++ [(Gate.const true).value x]).getD p.1 false = x.getD p.1 false :=
        fun p hp => getD_append_lt (by rw [hx]; exact hins _ (List.of_mem_zip hp).1)
      rw [all_congr' (fun p hp => by rw [hv p hp])]
      have hb : (x ++ [(Gate.const true).value x]).getD b false = true := by
        simp [Gate.value, List.getD_eq_getElem?_getD, ← hx]
      rw [hb, Bool.true_and, zip_all_eq ins a (fun i => x.getD i false) ha]
      simp
    | succ j =>
      have := ands_spec ins as x1 (b + 1 + 2 * ins.length) hx1len
        (fun a' h' => has a' (List.mem_cons_of_mem _ h')) (fun i hi => by have := hins i hi; omega) j
        (by simpa using hj)
      rw [show b + (j + 1) * (2 * ins.length + 1) + 2 * ins.length =
        b + 1 + 2 * ins.length + j * (2 * ins.length + 1) + 2 * ins.length by ring, this]
      simp only [List.getElem_cons_succ]
      congr 1
      exact List.map_congr_left (fun i hi => hkeep i hi)

theorem ands_wf (ins : List ℕ) : ∀ (as : List (List Bool)) (b : ℕ), (∀ a ∈ as, a.length = ins.length) →
    (∀ i ∈ ins, i < b) → GWF (ands ins as b) b
  | [], _, _, _ => gwf_nil _
  | a :: as, b, has, hins => by
    have ha : a.length = ins.length := has a (by simp)
    refine gwf_append (gwf_cons (by simp [Gate.WF]) (andAux_wf _ _ (fun p hp => by
      have := hins _ (List.of_mem_zip hp).1; omega))) ?_
    have := ands_wf ins as (b + 1 + 2 * ins.length) (fun a' h' => has a' (List.mem_cons_of_mem _ h'))
      (fun i hi => by have := hins i hi; omega)
    simpa [andAux_length, List.length_zip, ha, show b + (2 * ins.length + 1) = b + 1 + 2 * ins.length by ring]
      using this

/-- The assignments on which `F` is true. -/
def sat (n : ℕ) (F : List Bool → Bool) : List (List Bool) := (allBits n).filter F

theorem sat_length (n : ℕ) (F : List Bool → Bool) : ∀ a ∈ sat n F, a.length = n := fun a ha =>
  (mem_allBits n a).1 (List.mem_filter.1 ha).1

/-- A DNF block computing `F` of the wires `ins`, appended after `b` wires. -/
def dnf (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) : List Gate :=
  let J := (sat ins.length F).length
  let w := 2 * ins.length + 1
  ands ins (sat ins.length F) b ++
    (.const false :: orAux ((List.range J).map (fun j => b + j * w + 2 * ins.length)) (b + J * w))

/-- Its output wire. -/
def dnfOut (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) : ℕ :=
  b + (sat ins.length F).length * (2 * ins.length + 1) + (sat ins.length F).length

theorem dnf_length (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) :
    (dnf ins F b).length = dnfOut ins F b + 1 - b := by
  simp [dnf, dnfOut, ands_length ins _ b (sat_length _ F), orAux_length]; omega

theorem dnf_spec (ins : List ℕ) (F : List Bool → Bool) (x : List Bool) (b : ℕ) (hx : x.length = b)
    (hins : ∀ i ∈ ins, i < b) :
    (run (dnf ins F b) x).getD (dnfOut ins F b) false = F (ins.map (fun i => x.getD i false)) := by
  set n := ins.length
  set as := sat n F
  set J := as.length
  set w := 2 * n + 1
  set x2 := run (ands ins as b) x with hx2
  have hx2len : x2.length = b + J * w := by
    rw [hx2, run_length, ands_length ins as b (sat_length n F), hx]
  rw [dnf, run_append, run_cons]
  set outs := (List.range J).map (fun j => b + j * w + 2 * n)
  have hspec := orAux_spec outs (x2 ++ [(Gate.const false).value x2]) (b + J * w) (by simp [hx2len])
    (fun o ho => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
      rw [List.mem_range] at hj; simp [hx2len]
      have : (j + 1) * w ≤ J * w := Nat.mul_le_mul_right _ hj
      simp only [w] at this ⊢; nlinarith)
  rw [show dnfOut ins F b = b + J * w + outs.length by simp [dnfOut, outs, J, w, as, n], hspec]
  have hfalse : (x2 ++ [(Gate.const false).value x2]).getD (b + J * w) false = false := by
    simp [Gate.value, List.getD_eq_getElem?_getD, ← hx2len]
  rw [hfalse, Bool.false_or]
  have hval : ∀ o ∈ outs, (x2 ++ [(Gate.const false).value x2]).getD o false = x2.getD o false := by
    intro o ho
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
    rw [List.mem_range] at hj
    apply getD_append_lt; rw [hx2len]
    have : (j + 1) * w ≤ J * w := Nat.mul_le_mul_right _ hj
    simp only [w] at this ⊢; nlinarith
  rw [any_congr' hval]
  -- each output is the test `ins = a_j`
  have hout : ∀ j (hj : j < J), x2.getD (b + j * w + 2 * n) false =
      (ins.map (fun i => x.getD i false) == as[j]) := fun j hj =>
    ands_spec ins as x b hx (sat_length n F) hins j hj
  set v := ins.map (fun i => x.getD i false)
  have hvlen : v.length = n := by simp [v, n]
  calc outs.any (fun o => x2.getD o false)
      = (List.range J).any (fun j => x2.getD (b + j * w + 2 * n) false) := by
        simp [outs, List.any_map, Function.comp_def]
    _ = decide (v ∈ as) := by
        rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
        constructor
        · rintro ⟨j, hj, h⟩
          rw [List.mem_range] at hj
          rw [hout j hj, beq_iff_eq] at h
          rw [h]; exact List.getElem_mem hj
        · intro h
          obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem h
          exact ⟨j, List.mem_range.2 hj, by rw [hout j hj, beq_iff_eq, hjv]⟩
    _ = F v := by
        simp only [as, sat, List.mem_filter, mem_allBits, hvlen, true_and, decide_eq_decide]
        cases F v <;> simp

theorem dnf_wf (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) (hins : ∀ i ∈ ins, i < b) :
    GWF (dnf ins F b) b := by
  set n := ins.length
  set J := (sat n F).length
  set w := 2 * n + 1
  refine gwf_append (ands_wf ins _ b (sat_length n F) hins) ?_
  rw [ands_length ins _ b (sat_length n F)]
  refine gwf_cons (by simp [Gate.WF]) (orAux_wf _ _ ?_)
  intro o ho
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
  rw [List.mem_range] at hj
  have : (j + 1) * w ≤ J * w := Nat.mul_le_mul_right _ hj
  simp only [w] at this ⊢; nlinarith

theorem dnfOut_lt (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) : dnfOut ins F b < b + (dnf ins F b).length := by
  rw [dnf_length]; have : b ≤ dnfOut ins F b := by unfold dnfOut; omega
  omega

theorem dnfOut_ge (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) : b ≤ dnfOut ins F b := by
  unfold dnfOut; omega


/-! ### Parallel truth-table blocks -/

/-- A list of finite functions of given input wires, computed one after another after `b` wires;
returns the gates and the output wires. -/
def par : List (List ℕ × (List Bool → Bool)) → ℕ → List Gate × List ℕ
  | [], _ => ([], [])
  | (ins, F) :: rest, b =>
    ((dnf ins F b) ++ (par rest (b + (dnf ins F b).length)).1,
      dnfOut ins F b :: (par rest (b + (dnf ins F b).length)).2)

theorem par_spec : ∀ (fs : List (List ℕ × (List Bool → Bool))) (x : List Bool) (b : ℕ), x.length = b →
    (∀ f ∈ fs, ∀ i ∈ f.1, i < b) →
    (par fs b).2.length = fs.length ∧
    GWF (par fs b).1 b ∧
    (∀ o ∈ (par fs b).2, b ≤ o ∧ o < b + (par fs b).1.length) ∧
    (par fs b).2.Pairwise (· < ·) ∧
    ∀ j (hj : j < fs.length), (run (par fs b).1 x).getD ((par fs b).2.getD j 0) false =
      fs[j].2 (fs[j].1.map (fun i => x.getD i false))
  | [], x, b, _, _ => by simp [par, gwf_nil]
  | (ins, F) :: rest, x, b, hx, hfs => by
    have hins : ∀ i ∈ ins, i < b := hfs (ins, F) (by simp)
    set x1 := run (dnf ins F b) x with hx1
    have hx1len : x1.length = b + (dnf ins F b).length := by rw [hx1, run_length, hx]
    obtain ⟨hl, hwf, hrange, hpw, hval⟩ := par_spec rest x1 (b + (dnf ins F b).length) hx1len
      (fun f hf i hi => by have := hfs f (List.mem_cons_of_mem _ hf) i hi; omega)
    have hout := dnfOut_lt ins F b
    have hge := dnfOut_ge ins F b
    simp only [par]
    refine ⟨by simp [hl], gwf_append (dnf_wf ins F b hins) hwf, ?_, ?_, ?_⟩
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · simp; omega
      · have := hrange o ho; simp; omega
    · refine List.Pairwise.cons (fun o ho => by have := hrange o ho; omega) hpw
    · intro j hj
      rw [run_append]
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero]
        rw [run_getD_lt _ _ (by rw [hx1len]; omega), dnf_spec ins F x b hx hins]
      | succ j =>
        simp only [List.getD_cons_succ, List.getElem_cons_succ]
        rw [hval j (by simpa using hj)]
        have hj' : j < rest.length := by simpa using hj
        have hm : List.map (fun i => x1.getD i false) rest[j].1 = List.map (fun i => x.getD i false) rest[j].1 :=
          List.map_congr_left (fun i hi => run_getD_lt _ _
            (by rw [hx]; exact hfs _ (List.mem_cons_of_mem _ (List.getElem_mem hj')) i hi))
        rw [hm]

end PPADSIS.SubexpSIS.Compile


namespace PPADSIS.SubexpSIS.Compile
open Turing CircuitLowerBound.Tab Classical
open OAI.MetricKMedian.Binary (Machine)

/-! ### Length bounds for one step -/

theorem stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} :
    ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + ops q := by
  intro q
  induction q with
  | push k' f q ih =>
    intro v S k
    have := ih v (Function.update S k' (f v :: S k')) k
    simp only [TM2.stepAux, ops]
    refine this.trans ?_
    by_cases h : k = k'
    · subst h; simp only [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | peek k' f q ih => intro v S k; have := ih (f v (S k').head?) S k; simp only [TM2.stepAux, ops]; omega
  | pop k' f q ih =>
    intro v S k
    have := ih (f v (S k').head?) (Function.update S k' (S k').tail) k
    simp only [TM2.stepAux, ops]
    refine this.trans ?_
    by_cases h : k = k'
    · subst h; simp only [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne h]; omega
  | load a q ih => intro v S k; have := ih (a v) S k; simp only [TM2.stepAux, ops]; omega
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S k
    simp only [TM2.stepAux, ops]
    cases f v
    · have := ih₂ v S k; simp only [cond_false]; omega
    · have := ih₁ v S k; simp only [cond_true]; omega
  | goto f => intro v S k; simp [TM2.stepAux]
  | halt => intro v S k; simp [TM2.stepAux]

theorem pref_length_le {α : Type} : ∀ (l : List (Option α)), (pref l).length ≤ l.length
  | [] => by simp [pref]
  | none :: l => by simp [pref]
  | some a :: l => by simp [pref]; exact pref_length_le l

theorem nxt_len (N : TM2ComputableAux Bool Bool) (γ : Case N) (k : N.tm.K) :
    ((nxt N γ).stk k).length ≤ 2 * dep N := by
  have hw : (pref (List.ofFn (γ.2.2 k))).length ≤ dep N := (pref_length_le _).trans (by simp)
  unfold nxt
  rcases γ with ⟨l, v, w⟩
  cases l with
  | none => simpa using hw.trans (by omega)
  | some l =>
    simp only
    have := stepAux_len (N.tm.m l) v (fun k => pref (List.ofFn (w k))) k
    have h2 := ops_le_dep N l
    simp only at hw
    omega


/-! ### Encoding configurations of a library machine -/

section Enc
variable (M : Machine) (H : ℕ)

/-- The machine as a `TM2ComputableAux` over `Bool`. -/
def NM : TM2ComputableAux Bool Bool := ⟨M.tm, Equiv.refl _, Equiv.refl _⟩

/-- Bit positions of a configuration: label (one-hot, with `none`), state (one-hot), and a
(present, value) pair for each stack and height `< H`. -/
abbrev Idx := Option M.Label ⊕ M.State ⊕ (M.K × Fin H × Bool)

abbrev Cf := (NM M).tm.Cfg

variable {M H}

noncomputable def encBit (c : Cf M) : Idx M H → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr (k, i, b)) => if b then ((c.stk k)[i.val]?).getD false else ((c.stk k)[i.val]?).isSome

noncomputable def cellR (ρ : Idx M H → Bool) (k : M.K) (i : Fin H) : Option Bool :=
  if ρ (.inr (.inr (k, i, false))) then some (ρ (.inr (.inr (k, i, true)))) else none

noncomputable def labR (ρ : Idx M H → Bool) : Option M.Label :=
  if h : ∃ l, ρ (.inl l) = true then Classical.choose h else none

noncomputable def staR (ρ : Idx M H → Bool) : M.State :=
  if h : ∃ s, ρ (.inr (.inl s)) = true then Classical.choose h else M.initial

noncomputable def caseR (hdep : dep (NM M) ≤ H) (ρ : Idx M H → Bool) : Case (NM M) :=
  (labR ρ, staR ρ, fun k j => cellR ρ k ⟨j.val, by omega⟩)

/-- The predicted bit `p` of the next configuration, from the bits `ρ` of the current one. -/
noncomputable def G (hdep : dep (NM M) ≤ H) (p : Idx M H) (ρ : Idx M H → Bool) : Bool :=
  match p with
  | .inl l => decide ((nxt (NM M) (caseR hdep ρ)).l = l)
  | .inr (.inl s) => decide ((nxt (NM M) (caseR hdep ρ)).var = s)
  | .inr (.inr (k, i, b)) =>
    let seg := (nxt (NM M) (caseR hdep ρ)).stk k
    let cell : Option Bool := if i.val < seg.length then seg[i.val]? else
      (if h : i.val - seg.length + dep (NM M) < H then cellR ρ k ⟨_, h⟩ else none)
    if b then cell.getD false else cell.isSome

/-- The window: label, state, and the top `dep` cells of every stack. -/
noncomputable def isWin : Idx M H → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr (_, i, _)) => decide (i.val < dep (NM M))

/-- Cells of the same stack within distance `dep` of the cell `p`. -/
noncomputable def isNbr : Idx M H → Idx M H → Bool
  | .inr (.inr (k, i, _)), .inr (.inr (k', j, _)) =>
    decide (k' = k) && decide (i.val ≤ j.val + dep (NM M)) && decide (j.val ≤ i.val + dep (NM M))
  | _, _ => false

theorem cellR_enc (c : Cf M) (ρ : Idx M H → Bool) (k : M.K) (i : Fin H)
    (h0 : ρ (.inr (.inr (k, i, false))) = encBit c (.inr (.inr (k, i, false))))
    (h1 : ρ (.inr (.inr (k, i, true))) = encBit c (.inr (.inr (k, i, true)))) :
    cellR ρ k i = (c.stk k)[i.val]? := by
  unfold cellR; rw [h0, h1]
  simp only [encBit, if_false, if_true]
  cases (c.stk k)[i.val]? <;> rfl

theorem caseR_eq (hdep : dep (NM M) ≤ H) (c : Cf M) (ρ : Idx M H → Bool)
    (hρ : ∀ q, isWin q = true → ρ q = encBit c q) : caseR hdep ρ = caseOf (NM M) c := by
  have hl : labR ρ = c.l := by
    have hex : ∃ l, ρ (.inl l) = true := ⟨c.l, by rw [hρ _ rfl]; simp [encBit]⟩
    unfold labR; rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hρ _ rfl] at this; simp only [encBit, decide_eq_true_eq] at this; exact this.symm
  have hs : staR ρ = c.var := by
    have hex : ∃ s, ρ (.inr (.inl s)) = true := ⟨c.var, by rw [hρ _ rfl]; simp [encBit]⟩
    unfold staR; rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hρ _ rfl] at this; simp only [encBit, decide_eq_true_eq] at this; exact this.symm
  simp only [caseR, caseOf, hl, hs]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k j
  exact cellR_enc c ρ k ⟨j.val, by omega⟩ (hρ _ (by simp [isWin])) (hρ _ (by simp [isWin]))

/-- **One step, semantically**: the predicted bits are the bits of the next configuration. -/
theorem G_correct (hdep : dep (NM M) ≤ H) (c : Cf M) (hc : ∀ k, (c.stk k).length ≤ H)
    (p : Idx M H) (ρ : Idx M H → Bool)
    (hρ : ∀ q, (isWin q || isNbr p q) = true → ρ q = encBit c q) :
    G hdep p ρ = encBit (stay (NM M) c) p := by
  have hcase := caseR_eq hdep c ρ (fun q hq => hρ q (by simp [hq]))
  have hst := stay_eq (NM M) c
  rcases p with l | s | ⟨k, i, b⟩
  · simp only [G, hcase, encBit, hst]
  · simp only [G, hcase, encBit, hst]
  · simp only [G, hcase]
    have hlen := nxt_len (NM M) (caseOf (NM M) c) k
    set seg := (nxt (NM M) (caseOf (NM M) c)).stk k with hseg
    have hcell : ((stay (NM M) c).stk k)[i.val]? =
        if i.val < seg.length then seg[i.val]? else (c.stk k)[i.val - seg.length + dep (NM M)]? := by
      rw [hst]
      simp only
      rw [← hseg]
      split_ifs with h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
        congr 1; omega
    have hcell' : (if i.val < seg.length then seg[i.val]? else
        (if h : i.val - seg.length + dep (NM M) < H then cellR ρ k ⟨_, h⟩ else none)) =
        ((stay (NM M) c).stk k)[i.val]? := by
      rw [hcell]
      by_cases h1 : i.val < seg.length
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i.val - seg.length + dep (NM M) < H
        · simp only [h2, ↓reduceDIte]
          apply cellR_enc
          · apply hρ; simp [isNbr]; omega
          · apply hρ; simp [isNbr]; omega
        · simp only [h2, ↓reduceDIte]; symm
          exact List.getElem?_eq_none (by have := hc k; omega)
    simp only [encBit]
    rw [hseg] at hcell'
    exact congrArg (fun o : Option Bool => if b then o.getD false else o.isSome) hcell'

end Enc


/-! ### One step as a layer of gates -/

section Layer
variable {M : Machine} {H : ℕ}

noncomputable def idxList (M : Machine) (H : ℕ) : List (Idx M H) := (Finset.univ : Finset (Idx M H)).toList

theorem mem_idxList (q : Idx M H) : q ∈ idxList M H := by simp [idxList]
theorem idxList_nodup : (idxList M H).Nodup := Finset.nodup_toList _

/-- The input positions of output bit `p`. -/
noncomputable def ins (p : Idx M H) : List (Idx M H) :=
  (idxList M H).filter (fun q => isWin q || isNbr p q)

/-- Position of `q` in `l` (by `findIdx`, avoiding `BEq` instances). -/
noncomputable def posIn {α : Type} (l : List α) (q : α) : ℕ := l.findIdx (fun q' => decide (q' = q))

theorem posIn_lt {α : Type} {l : List α} {q : α} (hq : q ∈ l) : posIn l q < l.length :=
  List.findIdx_lt_length_of_exists ⟨q, hq, by simp⟩

theorem getElem_posIn {α : Type} {l : List α} {q : α} (hq : q ∈ l) : l[posIn l q]'(posIn_lt hq) = q := by
  have := List.findIdx_getElem (w := posIn_lt hq) (p := fun q' => decide (q' = q))
  exact of_decide_eq_true this

noncomputable def look {α : Type} (l : List α) (bits : List Bool) (q : α) : Bool :=
  bits.getD (posIn l q) false

theorem look_map {α : Type} (l : List α) (ρ : α → Bool) {q : α} (hq : q ∈ l) :
    look l (l.map ρ) q = ρ q := by
  have h := posIn_lt hq
  simp only [look, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some, getElem_posIn hq]

noncomputable def layerFs (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) :
    List (List ℕ × (List Bool → Bool)) :=
  (idxList M H).map (fun p => ((ins p).map cw, fun bits => G hdep p (look (ins p) bits)))

noncomputable def layer (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) : List Gate × List ℕ :=
  par (layerFs hdep cw) b

noncomputable def newCw (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) : Idx M H → ℕ :=
  fun q => (layer hdep cw b).2.getD (posIn (idxList M H) q) 0

theorem layer_spec (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) (x : List Bool) (c : Cf M)
    (hx : x.length = b) (hcw : ∀ q, cw q < b) (hval : ∀ q, x.getD (cw q) false = encBit c q)
    (hc : ∀ k, (c.stk k).length ≤ H) :
    (∀ q, (run (layer hdep cw b).1 x).getD (newCw hdep cw b q) false = encBit (stay (NM M) c) q) ∧
    (∀ q, b ≤ newCw hdep cw b q ∧ newCw hdep cw b q < b + (layer hdep cw b).1.length) ∧
    GWF (layer hdep cw b).1 b ∧ Function.Injective (newCw hdep cw b) := by
  obtain ⟨hl, hwf, hrange, hpw, hv⟩ := par_spec (layerFs hdep cw) x b hx (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
    exact hcw q)
  have hlen : (layer hdep cw b).2.length = (idxList M H).length := by
    simpa [layer, layerFs] using hl
  have hj : ∀ q, posIn (idxList M H) q < (layer hdep cw b).2.length := fun q => by
    rw [hlen]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, newCw hdep cw b q ∈ (layer hdep cw b).2 := fun q => by
    simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => hrange _ (hmem q), hwf, ?_⟩
  · intro q
    have hjq : posIn (idxList M H) q < (layerFs hdep cw).length := by
      simpa [layerFs] using posIn_lt (mem_idxList q)
    have := hv _ hjq
    rw [show newCw hdep cw b q = (par (layerFs hdep cw) b).2.getD (posIn (idxList M H) q) 0 from rfl,
      show (layer hdep cw b).1 = (par (layerFs hdep cw) b).1 from rfl, this]
    simp only [layerFs, List.getElem_map, getElem_posIn (mem_idxList q), List.map_map]
    apply G_correct hdep c hc q
    intro q' hq'
    have hq'mem : q' ∈ ins q := List.mem_filter.2 ⟨mem_idxList q', hq'⟩
    have := look_map (ins q) (fun q => x.getD (cw q) false) hq'mem
    simp only [Function.comp_def] at this ⊢
    rw [this, hval]
  · intro q1 q2 h
    simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj _), Option.getD_some] at h
    have hnd := (List.Pairwise.nodup (r := (· < ·)) hpw)
    have hidx := (hnd.getElem_inj_iff).1 h
    have e1 := getElem_posIn (mem_idxList q1)
    have e2 := getElem_posIn (mem_idxList q2)
    rw [← e1, ← e2]
    simp only [hidx]

/-- `t` layers. -/
noncomputable def layers (hdep : dep (NM M) ≤ H) : ℕ → (Idx M H → ℕ) → ℕ → List Gate × (Idx M H → ℕ)
  | 0, cw, _ => ([], cw)
  | t + 1, cw, b =>
    ((layer hdep cw b).1 ++ (layers hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)).1,
      (layers hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)).2)

/-- **T steps of the machine as `T` layers.** -/
theorem layers_spec (hdep : dep (NM M) ≤ H) : ∀ (t : ℕ) (cw : Idx M H → ℕ) (b : ℕ) (x : List Bool) (c : Cf M),
    x.length = b → (∀ q, cw q < b) → (∀ q, x.getD (cw q) false = encBit c q) →
    (∀ s ≤ t, ∀ k, (((stay (NM M))^[s] c).stk k).length ≤ H) →
    (∀ q, (run (layers hdep t cw b).1 x).getD ((layers hdep t cw b).2 q) false =
      encBit ((stay (NM M))^[t] c) q) ∧
    (∀ q, (layers hdep t cw b).2 q < b + (layers hdep t cw b).1.length) ∧
    GWF (layers hdep t cw b).1 b
  | 0, cw, b, x, c, hx, hcw, hval, _ => by
    refine ⟨fun q => by simpa [layers, run_nil] using hval q, fun q => by simp [layers, hcw], gwf_nil _⟩
  | t + 1, cw, b, x, c, hx, hcw, hval, hc => by
    obtain ⟨hv1, hr1, hw1, -⟩ := layer_spec hdep cw b x c hx hcw hval (hc 0 (by omega))
    set x1 := run (layer hdep cw b).1 x with hx1
    have hx1len : x1.length = b + (layer hdep cw b).1.length := by rw [hx1, run_length, hx]
    obtain ⟨hv, hr, hw⟩ := layers_spec hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length) x1 (stay (NM M) c)
      hx1len (fun q => (hr1 q).2) hv1
      (fun s hs k => by have := hc (s + 1) (by omega) k; rwa [Function.iterate_succ_apply] at this)
    refine ⟨fun q => ?_, fun q => ?_, gwf_append hw1 hw⟩
    · simp only [layers, run_append]
      rw [hv q, ← Function.iterate_succ_apply]
    · have := hr q; simp only [layers, List.length_append]; omega

end Layer

end PPADSIS.SubexpSIS.Compile


namespace PPADSIS.SubexpSIS.Compile
open Turing CircuitLowerBound.Tab Classical
open OAI.MetricKMedian.Binary (Machine)

variable {M : Machine}

/-! ### Stack heights along a run -/

theorem stay_len (c : Cf M) (k : M.K) :
    ((stay (NM M) c).stk k).length ≤ max (c.stk k).length (dep (NM M)) + dep (NM M) := by
  rw [stay_eq]
  simp only [List.length_append, List.length_drop]
  have := nxt_len (NM M) (caseOf (NM M) c) k
  omega

theorem iter_len (c : Cf M) (k : M.K) : ∀ s : ℕ,
    (((stay (NM M))^[s] c).stk k).length ≤ max (c.stk k).length (dep (NM M)) + s * dep (NM M)
  | 0 => by simp
  | s + 1 => by
    rw [Function.iterate_succ_apply']
    have h1 := stay_len ((stay (NM M))^[s] c) k
    have h2 := iter_len c k s
    have : max (((stay (NM M))^[s] c).stk k).length (dep (NM M)) ≤
        max (c.stk k).length (dep (NM M)) + s * dep (NM M) := by
      apply max_le h2; omega
    nlinarith

/-! ### Halting -/

theorem stay_halted (c : Cf M) (h : c.l = none) : stay (NM M) c = c := by
  rcases c with ⟨l, v, S⟩
  simp only at h; subst h
  rfl

theorem iter_halted (c : Cf M) (h : c.l = none) : ∀ j, (stay (NM M))^[j] c = c
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply, stay_halted c h, iter_halted c h j]

theorem iter_of_evalsTo {c₀ c : Cf M} {T : ℕ}
    (h : StateTransition.EvalsToInTime (NM M).tm.step c₀ (some c) T) (hc : c.l = none) :
    (stay (NM M))^[T] c₀ = c := by
  have h1 := stay_of_evals (NM M) h.steps h.evals_in_steps
  have : T = (T - h.steps) + h.steps := by have := h.steps_le_m; omega
  rw [this, Function.iterate_add_apply, h1, iter_halted c hc]

/-! ### The initial configuration -/

theorem init_stk (x : List Bool) (k : M.K) :
    (initList (NM M).tm x).stk k = if k = M.input then x else [] := by
  by_cases h : k = M.input
  · subst h; simp [initList, NM, Machine.tm]; rfl
  · simp [initList, NM, Machine.tm, h]

/-- The constant-or-copy function producing bit `q` of the start configuration on `n` inputs. -/
noncomputable def initF (n : ℕ) {H : ℕ} : Idx M H → List ℕ × (List Bool → Bool)
  | .inl l => ([], fun _ => decide (some M.main = l))
  | .inr (.inl s) => ([], fun _ => decide (M.initial = s))
  | .inr (.inr (k, i, b)) =>
    if k = M.input ∧ i.val < n then (if b then ([i.val], fun bits => bits.headD false) else ([], fun _ => true))
    else ([], fun _ => false)

theorem cellBool (l : List Bool) (i : ℕ) (b : Bool) :
    (if b then (l[i]?).getD false else (l[i]?).isSome) =
      (if i < l.length then (if b then l.getD i false else true) else false) := by
  by_cases h : i < l.length
  · cases b <;> simp [h, List.getD_eq_getElem?_getD]
  · have : l[i]? = none := List.getElem?_eq_none (by omega)
    cases b <;> simp [h, this]

theorem encBit_init_cell (x : List Bool) {H : ℕ} (k : M.K) (i : Fin H) (b : Bool) :
    encBit (H := H) (initList (NM M).tm x) (.inr (.inr (k, i, b))) =
      (if k = M.input then (if i.val < x.length then (if b then x.getD i.val false else true) else false)
        else false) := by
  by_cases hk : k = M.input
  · subst hk
    have hs : (initList (NM M).tm x).stk M.input = x := by rw [init_stk]; simp only [if_true]; rfl
    rw [if_pos rfl, ← cellBool]
    show (if b then (((initList (NM M).tm x).stk M.input)[i.val]?).getD false
      else (((initList (NM M).tm x).stk M.input)[i.val]?).isSome) = _
    rw [hs]; rfl
  · have hs : (initList (NM M).tm x).stk k = [] := by rw [init_stk]; simp only [hk, if_false]; rfl
    rw [if_neg hk]
    show (if b then (((initList (NM M).tm x).stk k)[i.val]?).getD false
      else (((initList (NM M).tm x).stk k)[i.val]?).isSome) = false
    rw [hs]; cases b <;> rfl

theorem initF_spec (n H : ℕ) (x : List Bool) (hx : x.length = n) (q : Idx M H) :
    (initF n q).2 ((initF n q).1.map (fun i => x.getD i false)) = encBit (initList (NM M).tm x) q := by
  rcases q with l | s | ⟨k, i, b⟩
  · simp [initF, encBit, initList, NM, Machine.tm, eq_comm]
  · simp [initF, encBit, initList, NM, Machine.tm, eq_comm]
  · rw [encBit_init_cell, hx]
    by_cases hk : k = M.input <;> by_cases hi : i.val < n
    · cases b <;> simp [initF, hk, hi]
    · simp [initF, hk, hi]
    · simp [initF, hk]
    · simp [initF, hk]

theorem initF_ins (n H : ℕ) (q : Idx M H) : ∀ i ∈ (initF n q).1, i < n := by
  rcases q with l | s | ⟨k, i, b⟩ <;> simp only [initF]
  · simp
  · simp
  · split_ifs with h1 h2
    · simp [h1.2]
    · simp
    · simp

noncomputable def initPar (n H : ℕ) : List Gate × List ℕ := par ((idxList M H).map (initF n)) n

noncomputable def initCw (n H : ℕ) : Idx M H → ℕ :=
  fun q => (initPar (M := M) n H).2.getD (posIn (idxList M H) q) 0

theorem initPar_spec (n H : ℕ) (x : List Bool) (hx : x.length = n) :
    (∀ q, (run (initPar (M := M) n H).1 x).getD (initCw n H q) false = encBit (initList (NM M).tm x) q) ∧
    (∀ q, initCw (M := M) n H q < n + (initPar (M := M) n H).1.length) ∧
    GWF (initPar (M := M) n H).1 n ∧ Function.Injective (initCw (M := M) n H) := by
  obtain ⟨hl, hwf, hrange, hpw, hv⟩ := par_spec ((idxList M H).map (initF n)) x n hx (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    exact initF_ins n H p i hi)
  have hj : ∀ q, posIn (idxList M H) q < (initPar (M := M) n H).2.length := fun q => by
    simp only [initPar, hl, List.length_map]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, initCw (M := M) n H q ∈ (initPar (M := M) n H).2 := fun q => by
    simp only [initCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => (hrange _ (hmem q)).2, hwf, ?_⟩
  · intro q
    have hjq : posIn (idxList M H) q < ((idxList M H).map (initF n)).length := by
      simpa using posIn_lt (mem_idxList q)
    have := hv _ hjq
    rw [show initCw (M := M) n H q = (par ((idxList M H).map (initF n)) n).2.getD (posIn (idxList M H) q) 0 from rfl,
      show (initPar (M := M) n H).1 = (par ((idxList M H).map (initF n)) n).1 from rfl, this]
    simp only [List.getElem_map, getElem_posIn (mem_idxList q)]
    exact initF_spec n H x hx q
  · intro q1 q2 h
    simp only [initCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj _), Option.getD_some] at h
    have hnd := (List.Pairwise.nodup (r := (· < ·)) hpw)
    have hidx := (hnd.getElem_inj_iff).1 h
    rw [← getElem_posIn (mem_idxList q1), ← getElem_posIn (mem_idxList q2)]
    simp only [hidx]


/-! ### Injectivity of the wiring (independent of the input) -/

theorem newCw_inj {H : ℕ} (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) (hcw : ∀ q, cw q < b) :
    Function.Injective (newCw hdep cw b) ∧ ∀ q, newCw hdep cw b q < b + (layer hdep cw b).1.length := by
  obtain ⟨hl, -, hrange, hpw, -⟩ := par_spec (layerFs hdep cw) (List.replicate b false) b (by simp) (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
    exact hcw q)
  have hlen : (layer hdep cw b).2.length = (idxList M H).length := by
    simpa [layer, layerFs] using hl
  have hj : ∀ q, posIn (idxList M H) q < (layer hdep cw b).2.length := fun q => by
    rw [hlen]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, newCw hdep cw b q ∈ (layer hdep cw b).2 := fun q => by
    simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => (hrange _ (hmem q)).2⟩
  intro q1 q2 h
  simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj _), Option.getD_some] at h
  have hnd := (List.Pairwise.nodup (r := (· < ·)) hpw)
  have hidx := (hnd.getElem_inj_iff).1 h
  rw [← getElem_posIn (mem_idxList q1), ← getElem_posIn (mem_idxList q2)]
  simp only [hidx]

theorem layers_inj {H : ℕ} (hdep : dep (NM M) ≤ H) : ∀ (t : ℕ) (cw : Idx M H → ℕ) (b : ℕ),
    Function.Injective cw → (∀ q, cw q < b) → Function.Injective (layers hdep t cw b).2
  | 0, cw, b, hi, _ => hi
  | t + 1, cw, b, _, hcw => by
    obtain ⟨hi', hr'⟩ := newCw_inj hdep cw b hcw
    exact layers_inj hdep t _ _ hi' hr'

/-! ### The compiled circuit -/

theorem halt_stk (s : List Bool) (k : M.K) :
    (haltList (NM M).tm s).stk k = if k = M.output then s else [] := by
  by_cases h : k = M.output
  · subst h; simp [haltList, NM, Machine.tm]; rfl
  · simp [haltList, NM, Machine.tm, h]

theorem encBit_halt_out (s : List Bool) {H : ℕ} (i : Fin H) :
    encBit (H := H) (haltList (NM M).tm s) (.inr (.inr (M.output, i, true))) = s.getD i.val false := by
  have hs : (haltList (NM M).tm s).stk M.output = s := by
    have e := halt_stk (M := M) s M.output; rw [e]; simp only [if_true]; rfl
  show ((((haltList (NM M).tm s).stk M.output)[i.val]?).getD false) = _
  rw [hs, List.getD_eq_getElem?_getD]; rfl

variable (M)

noncomputable def height (n m T : ℕ) : ℕ := max (n + (T + 1) * dep (NM M)) m

theorem dep_le_height (n m T : ℕ) : dep (NM M) ≤ height M n m T := by
  unfold height; have : dep (NM M) ≤ (T + 1) * dep (NM M) := Nat.le_mul_of_pos_left _ (by omega)
  omega

noncomputable def outWire (n m T : ℕ) (cwT : Idx M (height M n m T) → ℕ) (i : ℕ) : ℕ :=
  if h : i < height M n m T then cwT (.inr (.inr (M.output, ⟨i, h⟩, true))) else 0

/-- **The compiled circuit**: the start block, `T` step layers, and the first `m` output cells. -/
noncomputable def circ (n m T : ℕ) : Circuit :=
  let H := height M n m T
  let I := initPar (M := M) n H
  let Ls := layers (dep_le_height M n m T) T (initCw n H) (n + I.1.length)
  ⟨n, I.1 ++ Ls.1, (List.range m).map (outWire M n m T Ls.2)⟩

variable {M}

theorem eval_eq_run (C : Circuit) (x : List Bool) :
    C.eval x = C.outs.map (fun o => (run C.gates x).getD o false) := rfl

/-- **Correctness and well-formedness of the compiled circuit.** -/
theorem circ_spec (n m T : ℕ) :
    (circ M n m T).WF ∧ (circ M n m T).nIn = n ∧ (circ M n m T).outs.length = m ∧
    ∀ (x s : List Bool), x.length = n → s.length = m →
      StateTransition.EvalsToInTime (NM M).tm.step (initList (NM M).tm x) (some (haltList (NM M).tm s)) T →
      (circ M n m T).eval x = s := by
  set H := height M n m T with hH
  have hdep := dep_le_height M n m T
  set I := initPar (M := M) n H with hI
  set Ls := layers hdep T (initCw n H) (n + I.1.length) with hLs
  -- facts that hold for every input of length n (instantiated at a dummy input)
  have hfacts : ∀ x : List Bool, x.length = n →
      (∀ q, (run Ls.1 (run I.1 x)).getD (Ls.2 q) false =
        encBit ((stay (NM M))^[T] (initList (NM M).tm x)) q) ∧
      (∀ q, Ls.2 q < n + I.1.length + Ls.1.length) ∧ GWF Ls.1 (n + I.1.length) := by
    intro x hx
    obtain ⟨hv0, hr0, hw0, -⟩ := initPar_spec (M := M) n H x hx
    have hx1 : (run I.1 x).length = n + I.1.length := by rw [run_length, hx]
    exact layers_spec hdep T (initCw n H) _ (run I.1 x) (initList (NM M).tm x) hx1 hr0 hv0
      (fun s' hs' k => by
        refine (iter_len _ k s').trans ?_
        have h0 : ((initList (NM M).tm x).stk k).length ≤ n := by
          have e := init_stk (M := M) x k
          rw [e]; split_ifs
          · exact hx.le
          · exact Nat.zero_le _
        have h1 : max ((initList (NM M).tm x).stk k).length (dep (NM M)) ≤ n + dep (NM M) :=
          max_le (by omega) (by omega)
        have h2 : s' * dep (NM M) ≤ T * dep (NM M) := Nat.mul_le_mul_right _ hs'
        have h3 : n + (T + 1) * dep (NM M) ≤ height M n m T := le_max_left _ _
        have h4 : (T + 1) * dep (NM M) = T * dep (NM M) + dep (NM M) := by ring
        omega)
  obtain ⟨-, hr, hw⟩ := hfacts (List.replicate n false) (by simp)
  obtain ⟨-, -, hwI, hinjI⟩ := initPar_spec (M := M) n H (List.replicate n false) (by simp)
  have hrI := (initPar_spec (M := M) n H (List.replicate n false) (by simp)).2.1
  have hinj := layers_inj hdep T (initCw n H) (n + I.1.length) hinjI hrI
  have hmH : m ≤ H := le_max_right _ _
  have hmH' : m ≤ height M n m T := le_max_right _ _
  have hout : ∀ i (hi : i < m), outWire M n m T Ls.2 i =
      Ls.2 (.inr (.inr (M.output, ⟨i, lt_of_lt_of_le hi hmH'⟩, true))) :=
    fun i hi => by simp only [outWire]; rw [dif_pos (lt_of_lt_of_le hi hmH')]
  refine ⟨⟨?_, ?_, ?_⟩, rfl, by simp [circ], ?_⟩
  · intro k hk
    exact gwf_append hwI (by simpa using hw) k hk
  · intro o ho
    simp only [circ, List.mem_map, List.mem_range] at ho
    obtain ⟨i, hi, rfl⟩ := ho
    rw [← hLs, hout i hi]
    have := hr (.inr (.inr (M.output, ⟨i, lt_of_lt_of_le hi hmH'⟩, true)))
    show _ < n + (I.1 ++ Ls.1).length
    rw [List.length_append]; omega
  · simp only [circ]
    rw [← hLs]
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj h
    rw [List.mem_range] at hi hj
    rw [hout i hi, hout j hj] at h
    have := hinj h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, and_true] at this
    exact this
  · intro x s hx hs hrun
    have hT := iter_of_evalsTo hrun rfl
    obtain ⟨hv, -, -⟩ := hfacts x hx
    rw [eval_eq_run]
    simp only [circ, run_append]
    rw [← hI, ← hLs]
    apply List.ext_getElem (by simp [hs])
    intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    rw [hout i hi1, hv, hT]
    rw [encBit_halt_out]
    simp [List.getD_eq_getElem?_getD, hi2]


/-! ### Size bounds -/

theorem allBits_length : ∀ n, (allBits n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allBits, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    rw [allBits_length n]; ring

/-- The cost of a DNF block on `d` inputs. -/
def dnfCost (d : ℕ) : ℕ := 2 ^ d * (2 * d + 2) + 1

theorem dnf_length_le (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) :
    (dnf ins F b).length ≤ dnfCost ins.length := by
  have hJ : (sat ins.length F).length ≤ 2 ^ ins.length := by
    rw [← allBits_length]; exact List.length_filter_le _ _
  simp only [dnf, List.length_append, List.length_cons, ands_length ins _ b (sat_length _ F),
    orAux_length, List.length_map, List.length_range, dnfCost]
  nlinarith

theorem dnfCost_mono {a b : ℕ} (h : a ≤ b) : dnfCost a ≤ dnfCost b := by
  unfold dnfCost
  have := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h) (show 2 * a + 2 ≤ 2 * b + 2 by omega)
  omega

theorem par_length_le (D : ℕ) : ∀ (fs : List (List ℕ × (List Bool → Bool))) (b : ℕ),
    (∀ f ∈ fs, f.1.length ≤ D) → (par fs b).1.length ≤ fs.length * dnfCost D
  | [], _, _ => by simp [par]
  | (ins, F) :: rest, b, h => by
    simp only [par, List.length_append, List.length_cons]
    have h1 := (dnf_length_le ins F b).trans (dnfCost_mono (h (ins, F) (by simp)))
    have h2 := par_length_le D rest (b + (dnf ins F b).length) (fun f hf => h f (List.mem_cons_of_mem _ hf))
    nlinarith

theorem length_filter_or_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun a => p a || q a)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases hp : p a <;> by_cases hq : q a <;> simp [List.filter_cons, hp, hq] <;> omega

theorem length_le_of_injOn {α β : Type} [Fintype β] (l : List α) (hl : l.Nodup) (f : α → β)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : l.length ≤ Fintype.card β := by
  rw [← List.length_map (f := f)]
  exact List.Nodup.length_le_card (List.Nodup.map_on (fun a ha b hb h => hf a ha b hb h) hl)

/-- The number of inputs read by one output bit. -/
noncomputable def insBound (M : Machine) : ℕ :=
  Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (dep (NM M) * 2) +
    (2 * dep (NM M) + 1) * 2

theorem isWin_cell {H : ℕ} (k : M.K) (i : Fin H) (b : Bool) :
    isWin (.inr (.inr (k, i, b)) : Idx M H) = decide (i.val < dep (NM M)) := rfl
theorem isNbr_cell {H : ℕ} (k k' : M.K) (i j : Fin H) (b c : Bool) :
    isNbr (.inr (.inr (k, i, b)) : Idx M H) (.inr (.inr (k', j, c))) =
      (decide (k' = k) && decide (i.val ≤ j.val + dep (NM M)) && decide (j.val ≤ i.val + dep (NM M))) := rfl
theorem isNbr_cell_inl {H : ℕ} (k : M.K) (i : Fin H) (b : Bool) (l : Option M.Label) :
    isNbr (.inr (.inr (k, i, b)) : Idx M H) (.inl l) = false := rfl
theorem isNbr_cell_inrl {H : ℕ} (k : M.K) (i : Fin H) (b : Bool) (s : M.State) :
    isNbr (.inr (.inr (k, i, b)) : Idx M H) (.inr (.inl s)) = false := rfl

theorem card_win : Fintype.card (Option M.Label ⊕ M.State ⊕ (M.K × Fin (dep (NM M)) × Bool)) =
    Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (dep (NM M) * 2) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

theorem win_length_le (H : ℕ) :
    ((idxList M H).filter isWin).length ≤
      Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (dep (NM M) * 2) := by
  have hdep := one_le_dep (NM M)
  let f : Idx M H → Option M.Label ⊕ M.State ⊕ (M.K × Fin (dep (NM M)) × Bool) := fun q =>
    match q with
    | .inl l => .inl l
    | .inr (.inl s) => .inr (.inl s)
    | .inr (.inr (k, i, b)) => .inr (.inr (k, ⟨i.val % dep (NM M), Nat.mod_lt _ (by omega)⟩, b))
  have := length_le_of_injOn ((idxList M H).filter isWin) (idxList_nodup.filter isWin) f (by
    intro a ha b hb hab
    have ha' := (List.mem_filter.1 ha).2
    have hb' := (List.mem_filter.1 hb).2
    rcases a with l | s | ⟨k, i, c⟩ <;> rcases b with l' | s' | ⟨k', i', c'⟩ <;>
      simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, Fin.mk.injEq] at hab
    · rw [hab]
    · rw [hab]
    · obtain ⟨rfl, h2, rfl⟩ := hab
      rw [isWin_cell, decide_eq_true_eq] at ha' hb'
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
      rw [Fin.ext h2])
  rwa [card_win] at this

theorem nbr_length_le {H : ℕ} (p : Idx M H) :
    ((idxList M H).filter (isNbr p)).length ≤ (2 * dep (NM M) + 1) * 2 := by
  rcases p with l | s | ⟨k, i, b⟩
  · have : ∀ q : Idx M H, isNbr (.inl l) q = false := fun q => by rcases q with _ | _ | _ <;> rfl
    rw [List.filter_eq_nil_iff.2 (fun q _ => by simp [this])]; simp
  · have : ∀ q : Idx M H, isNbr (.inr (.inl s)) q = false := fun q => by rcases q with _ | _ | _ <;> rfl
    rw [List.filter_eq_nil_iff.2 (fun q _ => by simp [this])]; simp
  · let f : Idx M H → Fin (2 * dep (NM M) + 1) × Bool := fun q =>
      match q with
      | .inr (.inr (_, j, c)) => (⟨(j.val + dep (NM M) - i.val) % (2 * dep (NM M) + 1), Nat.mod_lt _ (by omega)⟩, c)
      | _ => (⟨0, by omega⟩, false)
    have := length_le_of_injOn ((idxList M H).filter (isNbr (.inr (.inr (k, i, b)))))
      (idxList_nodup.filter _) f (by
      intro a ha c hc hac
      have ha' := (List.mem_filter.1 ha).2
      have hc' := (List.mem_filter.1 hc).2
      rcases a with l1 | s1 | ⟨k1, j1, c1⟩
      · rw [isNbr_cell_inl] at ha'; exact absurd ha' (by simp)
      · rw [isNbr_cell_inrl] at ha'; exact absurd ha' (by simp)
      rcases c with l2 | s2 | ⟨k2, j2, c2⟩
      · rw [isNbr_cell_inl] at hc'; exact absurd hc' (by simp)
      · rw [isNbr_cell_inrl] at hc'; exact absurd hc' (by simp)
      rw [isNbr_cell] at ha' hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha' hc'
      obtain ⟨⟨rfl, ha1⟩, ha2⟩ := ha'
      obtain ⟨⟨rfl, hc1⟩, hc2⟩ := hc'
      simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hac
      obtain ⟨h1, rfl⟩ := hac
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      have : j1 = j2 := Fin.ext (by omega)
      rw [this])
    have hcard : Fintype.card (Fin (2 * dep (NM M) + 1) × Bool) = (2 * dep (NM M) + 1) * 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rwa [hcard] at this

theorem ins_length_le {H : ℕ} (p : Idx M H) : (ins p).length ≤ insBound M := by
  calc (ins p).length
      ≤ ((idxList M H).filter isWin).length + ((idxList M H).filter (isNbr p)).length :=
        length_filter_or_le _ _ _
    _ ≤ (Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (dep (NM M) * 2)) +
          (2 * dep (NM M) + 1) * 2 := Nat.add_le_add (win_length_le H) (nbr_length_le p)
    _ = insBound M := by unfold insBound; ring

theorem card_idx (H : ℕ) : (idxList M H).length =
    Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (H * 2) := by
  simp [idxList, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

theorem layer_length_le {H : ℕ} (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) :
    (layer hdep cw b).1.length ≤ (idxList M H).length * dnfCost (insBound M) := by
  have := par_length_le (insBound M) (layerFs hdep cw) b (by
    intro f hf
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    simpa using ins_length_le p)
  simpa [layer, layerFs] using this

theorem layers_length_le {H : ℕ} (hdep : dep (NM M) ≤ H) : ∀ (t : ℕ) (cw : Idx M H → ℕ) (b : ℕ),
    (layers hdep t cw b).1.length ≤ t * ((idxList M H).length * dnfCost (insBound M))
  | 0, _, _ => by simp [layers]
  | t + 1, cw, b => by
    simp only [layers, List.length_append]
    have := layer_length_le hdep cw b
    have := layers_length_le hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)
    nlinarith

theorem initPar_length_le (n H : ℕ) : (initPar (M := M) n H).1.length ≤ (idxList M H).length * dnfCost 1 := by
  have := par_length_le 1 ((idxList M H).map (initF n)) n (by
    intro f hf
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    rcases p with l | s | ⟨k, i, b⟩ <;> simp only [initF]
    · simp
    · simp
    · split_ifs <;> simp)
  simpa [initPar] using this

/-- **Size of the compiled circuit**: `O((T + 1) · H)` gates with `H = max(n + (T+1) dep, m)`. -/
theorem circ_size_le (n m T : ℕ) :
    (circ M n m T).size ≤ n + (T + 1) * ((Fintype.card (Option M.Label) + Fintype.card M.State +
      Fintype.card M.K * (height M n m T * 2)) * dnfCost (insBound M)) := by
  simp only [circ, Circuit.size, List.length_append]
  have h1 := initPar_length_le (M := M) n (height M n m T)
  have h2 := layers_length_le (dep_le_height M n m T) T (initCw n (height M n m T))
    (n + (initPar (M := M) n (height M n m T)).1.length)
  have h3 : dnfCost 1 ≤ dnfCost (insBound M) := dnfCost_mono (by unfold insBound; omega)
  rw [card_idx] at h1 h2
  set X := Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (height M n m T * 2)
  have h4 := Nat.mul_le_mul_left X h3
  have h5 : (T + 1) * (X * dnfCost (insBound M)) = T * (X * dnfCost (insBound M)) + X * dnfCost (insBound M) := by ring
  omega


/-! ### Polynomial bounds -/

section Bounds

theorem le_pow_self' (K X : ℕ) (hX : 2 ≤ X) : K ≤ X ^ K := (Nat.lt_pow_self (by omega)).le

theorem add_le_pow {a b X p : ℕ} (hX : 2 ≤ X) (ha : a ≤ X ^ p) (hb : b ≤ X ^ p) : a + b ≤ X ^ (p + 1) := by
  rw [pow_succ]; nlinarith

theorem mul_le_pow {a b X p q : ℕ} (ha : a ≤ X ^ p) (hb : b ≤ X ^ q) : a * b ≤ X ^ (p + q) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem pow_mono' {X p q : ℕ} (hX : 1 ≤ X) (h : p ≤ q) : X ^ p ≤ X ^ q := Nat.pow_le_pow_right hX h

theorem poly_bound (p : Polynomial ℕ) : ∃ c, ∀ n, p.eval n ≤ (n + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c1, h1⟩ := hp
    obtain ⟨c2, h2⟩ := hq
    refine ⟨max c1 c2 + 1, fun n => ?_⟩
    rw [Polynomial.eval_add]
    exact add_le_pow (by omega) ((h1 n).trans (pow_mono' (by omega) (le_max_left _ _)))
      ((h2 n).trans (pow_mono' (by omega) (le_max_right _ _)))
  | monomial k a =>
    refine ⟨a + k, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    exact mul_le_pow (le_pow_self' a (n + 2) (by omega)) (Nat.pow_le_pow_left (by omega) k)

end Bounds

/-- **Compilation of polynomial-time word functions into polynomial-size circuits.** For every
library program computing `f`, there is an exponent `c` such that for all `n, m` some well-formed
circuit with `n` inputs, `m` outputs and size at most `(n + m + 2)^c` agrees with `f` on every
`n`-bit input whose output has length `m`. -/
theorem compile_poly {f : List Bool → List Bool} (P : OAI.MetricKMedian.Binary.PolyProgram id id f) :
    ∃ c : ℕ, ∀ n m : ℕ, ∃ C : Circuit, C.WF ∧ C.nIn = n ∧ C.outs.length = m ∧
      C.size ≤ (n + m + 2) ^ c ∧ ∀ x, x.length = n → (f x).length = m → C.eval x = f x := by
  obtain ⟨c0, hc0⟩ := poly_bound P.time
  set M := P.machine
  set E := Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K + dep (NM M) +
    dnfCost (insBound M) + 1 with hE
  refine ⟨2 * c0 + 3 * E + 8, fun n m => ⟨circ M n m (P.time.eval n), ?_⟩⟩
  obtain ⟨hwf, hn, hm, hcorr⟩ := circ_spec (M := M) n m (P.time.eval n)
  refine ⟨hwf, hn, hm, ?_, fun x hx hfx => hcorr x (f x) hx hfx ?_⟩
  · -- the size bound
    set X := n + m + 2
    have hX : 2 ≤ X := by omega
    have hX1 : 1 ≤ X := by omega
    set T := P.time.eval n
    have hT : T ≤ X ^ c0 := (hc0 n).trans (Nat.pow_le_pow_left (by omega) _)
    have hT1 : T + 1 ≤ X ^ (c0 + 1) := add_le_pow hX hT (Nat.one_le_pow _ _ (by omega))
    have hEX : E ≤ X ^ E := le_pow_self' E X hX
    have hd : dep (NM M) ≤ X ^ E := le_trans (by omega) hEX
    have hD : dnfCost (insBound M) ≤ X ^ E := le_trans (by omega) hEX
    have hcLS : Fintype.card (Option M.Label) + Fintype.card M.State ≤ X ^ E := le_trans (by omega) hEX
    have hcK : Fintype.card M.K ≤ X ^ E := le_trans (by omega) hEX
    -- height
    have hH : height M n m T ≤ X ^ (c0 + E + 3) := by
      have h1 : (T + 1) * dep (NM M) ≤ X ^ (c0 + 1 + E) := mul_le_pow hT1 hd
      have h2 : n + (T + 1) * dep (NM M) ≤ X ^ (c0 + 1 + E + 1) :=
        add_le_pow hX ((show n ≤ X by omega).trans (by simpa using pow_mono' hX1 (show 1 ≤ c0 + 1 + E by omega))) h1
      have h3 : m ≤ X ^ (c0 + 1 + E + 1) :=
        (show m ≤ X by omega).trans (by simpa using pow_mono' hX1 (show 1 ≤ c0 + 1 + E + 1 by omega))
      unfold height
      exact (max_le h2 h3).trans (pow_mono' hX1 (by omega))
    have hInner : Fintype.card (Option M.Label) + Fintype.card M.State +
        Fintype.card M.K * (height M n m T * 2) ≤ X ^ (c0 + 2 * E + 6) := by
      have h1 : height M n m T * 2 ≤ X ^ (c0 + E + 3 + 1) :=
        mul_le_pow hH ((show 2 ≤ X from hX).trans (by simpa using pow_mono' hX1 (le_refl 1)))
      have h2 : Fintype.card M.K * (height M n m T * 2) ≤ X ^ (E + (c0 + E + 3 + 1)) := mul_le_pow hcK h1
      have h3 := add_le_pow hX (hcLS.trans (pow_mono' hX1 (show E ≤ E + (c0 + E + 3 + 1) by omega))) h2
      exact h3.trans (pow_mono' hX1 (by omega))
    have hAll : (T + 1) * ((Fintype.card (Option M.Label) + Fintype.card M.State +
        Fintype.card M.K * (height M n m T * 2)) * dnfCost (insBound M)) ≤ X ^ (c0 + 1 + (c0 + 2 * E + 6 + E)) :=
      mul_le_pow hT1 (mul_le_pow hInner hD)
    have hn' : n ≤ X ^ (c0 + 1 + (c0 + 2 * E + 6 + E)) :=
      (show n ≤ X by omega).trans (by simpa using pow_mono' hX1 (show 1 ≤ c0 + 1 + (c0 + 2 * E + 6 + E) by omega))
    refine (circ_size_le (M := M) n m T).trans ((add_le_pow hX hn' hAll).trans (pow_mono' hX1 (by omega)))
  · -- the machine halts in time with output `f x`
    have h := P.outputs x
    simp only [id_eq, hx] at h
    exact h

end PPADSIS.SubexpSIS.Compile


namespace PPADSIS.SubexpSIS.Compile
open PPADSIS.SubexpSIS

/-! ### Relabelling wires -/

def Gate.relab (ρ : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .not i => .not (ρ i)
  | .and i j => .and (ρ i) (ρ j)
  | .or i j => .or (ρ i) (ρ j)

theorem relab_litGate (ρ : ℕ → ℕ) (i : ℕ) (b : Bool) : Gate.relab ρ (litGate i b) = litGate (ρ i) b := by
  cases b <;> rfl

theorem andAux_relab (ρ : ℕ → ℕ) : ∀ (l : List (ℕ × Bool)) (a a' : ℕ), (∀ t, ρ (a + t) = a' + t) →
    (andAux l a).map (Gate.relab ρ) = andAux (l.map (fun p => (ρ p.1, p.2))) a'
  | [], _, _, _ => rfl
  | (i, b) :: l, a, a', h => by
    simp only [andAux, List.map_cons]
    rw [relab_litGate]
    simp only [Gate.relab]
    have h0 := h 0; have h1 := h 1
    simp only [Nat.add_zero] at h0
    rw [h0, h1, andAux_relab ρ l (a + 2) (a' + 2) (fun t => by rw [show a + 2 + t = a + (t + 2) by ring, h]; ring)]

theorem orAux_relab (ρ : ℕ → ℕ) : ∀ (os : List ℕ) (a a' : ℕ), (∀ t, ρ (a + t) = a' + t) →
    (orAux os a).map (Gate.relab ρ) = orAux (os.map ρ) a'
  | [], _, _, _ => rfl
  | o :: os, a, a', h => by
    simp only [orAux, List.map_cons, Gate.relab]
    have h0 := h 0; simp only [Nat.add_zero] at h0
    rw [h0, orAux_relab ρ os (a + 1) (a' + 1) (fun t => by rw [show a + 1 + t = a + (t + 1) by ring, h]; ring)]

/-- The relabelling that turns the template block (inputs `0, …, d-1`, base `d`) into the block on
input wires `ins` at base `b`. -/
def tmplMap (ins : List ℕ) (b : ℕ) (w : ℕ) : ℕ := if w < ins.length then ins.getD w 0 else w - ins.length + b

theorem tmplMap_int (ins : List ℕ) (b t : ℕ) : tmplMap ins b (ins.length + t) = b + t := by
  simp [tmplMap]; omega

theorem range_map_tmpl (ins : List ℕ) (b : ℕ) : (List.range ins.length).map (tmplMap ins b) = ins := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, tmplMap]
  rw [if_pos (by simpa using h1)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem ands_relab (ins : List ℕ) (b : ℕ) : ∀ (as : List (List Bool)) (j : ℕ),
    (∀ a ∈ as, a.length = ins.length) →
    (ands (List.range ins.length) as (ins.length + j)).map (Gate.relab (tmplMap ins b)) = ands ins as (b + j)
  | [], _, _ => rfl
  | a :: as, j, h => by
    have ha : a.length = ins.length := h a (by simp)
    simp only [ands, List.map_append, List.map_cons, Gate.relab, List.length_range]
    rw [andAux_relab (tmplMap ins b) _ (ins.length + j) (b + j)
      (fun t => by rw [show ins.length + j + t = ins.length + (j + t) by ring, tmplMap_int]; ring)]
    have hz : ((List.range ins.length).zip a).map (fun p => (tmplMap ins b p.1, p.2)) = ins.zip a := by
      conv_rhs => rw [← range_map_tmpl ins b]
      rw [List.zip_map_left]; rfl
    rw [hz, show ins.length + j + 1 + 2 * ins.length = ins.length + (j + 1 + 2 * ins.length) by ring,
      ands_relab ins b as _ (fun a' h' => h a' (List.mem_cons_of_mem _ h'))]
    congr 2; ring


/-- **A DNF block is the relabelled template.** -/
theorem dnf_relab (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) :
    (dnf (List.range ins.length) F ins.length).map (Gate.relab (tmplMap ins b)) = dnf ins F b := by
  set d := ins.length
  have hd : (List.range d).length = d := List.length_range
  simp only [dnf, hd, List.map_append, List.map_cons, Gate.relab]
  have h1 := ands_relab ins b (sat d F) 0 (sat_length d F)
  simp only [Nat.add_zero] at h1
  rw [h1]
  congr 1
  rw [orAux_relab (tmplMap ins b) _ (d + (sat d F).length * (2 * d + 1)) (b + (sat d F).length * (2 * d + 1))
    (fun t => by rw [show d + (sat d F).length * (2 * d + 1) + t = d + ((sat d F).length * (2 * d + 1) + t) by ring,
      tmplMap_int]; ring)]
  congr 2
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  rw [show d + j * (2 * d + 1) + 2 * d = d + (j * (2 * d + 1) + 2 * d) by ring, tmplMap_int]; ring

/-- The size of a block for `F` on `d` inputs (independent of the base). -/
def blockSize (d : ℕ) (F : List Bool → Bool) : ℕ := (dnf (List.range d) F d).length

theorem dnf_length_eq (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) :
    (dnf ins F b).length = blockSize ins.length F := by
  rw [blockSize, ← dnf_relab ins F b, List.length_map]

theorem dnfOut_eq (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) :
    dnfOut ins F b = b + blockSize ins.length F - 1 := by
  have h := dnf_length ins F b
  have hge := dnfOut_ge ins F b
  rw [dnf_length_eq] at h
  omega

theorem blockSize_pos (d : ℕ) (F : List Bool → Bool) : 1 ≤ blockSize d F := by
  have := dnfOut_lt (List.range d) F d
  rw [dnf_length_eq, List.length_range] at this
  have := dnfOut_ge (List.range d) F d
  omega

/-- **`par` over identical blocks**: block `j` sits at `b + j S`, its output at `b + j S + S - 1`. -/
theorem par_uniform (F : List Bool → Bool) (d : ℕ) : ∀ (fs : List (List ℕ × (List Bool → Bool))) (b : ℕ),
    (∀ f ∈ fs, f.2 = F ∧ f.1.length = d) →
    (par fs b).1 = (List.range fs.length).flatMap
        (fun j => dnf (fs.getD j ([], F)).1 F (b + j * blockSize d F)) ∧
    (par fs b).2 = (List.range fs.length).map (fun j => b + j * blockSize d F + (blockSize d F - 1))
  | [], b, _ => by simp [par]
  | (ins, G) :: rest, b, h => by
    obtain ⟨rfl, hd⟩ := h (ins, G) (by simp)
    obtain ⟨ih1, ih2⟩ := par_uniform G d rest (b + blockSize d G) (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have hlen : (dnf ins G b).length = blockSize d G := by rw [dnf_length_eq, hd]
    simp only [par, hlen, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.map_cons,
      List.flatMap_map, List.map_map]
    refine ⟨?_, ?_⟩
    · simp only [List.getD_cons_zero, Nat.zero_mul, Nat.add_zero, ih1]
      congr 1
      apply List.flatMap_congr
      intro j _
      simp only [Function.comp_apply, List.getD_cons_succ, Nat.succ_eq_add_one]
      congr 1; ring
    · rw [dnfOut_eq, hd, ih2]
      simp only [Nat.zero_mul, Nat.add_zero]
      congr 1
      · have := blockSize_pos d G; omega
      · apply List.map_congr_left; intro j _; simp only [Function.comp_apply, Nat.succ_eq_add_one]; ring

end PPADSIS.SubexpSIS.Compile


namespace PPADSIS.SubexpSIS.Compile
open Turing CircuitLowerBound.Tab Classical
open OAI.MetricKMedian.Binary (Machine)

variable {M : Machine}

/-! ### The local view of one output bit -/

/-- Window positions: label, state, top `dep` cells of every stack. -/
abbrev WI (M : Machine) := Option M.Label ⊕ M.State ⊕ (M.K × Fin (dep (NM M)) × Bool)
/-- Relative neighbour positions `r ∈ [0, 2 dep]` (cell `i - dep + r`). -/
abbrev NI (M : Machine) := Fin (2 * dep (NM M) + 1) × Bool
abbrev LIdx (M : Machine) := WI M ⊕ NI M
/-- What an output bit is: a label bit, a state bit, or a cell bit `(k, b)` with position class
`min(i, 2 dep + 1)`. -/
abbrev Tag (M : Machine) := Option M.Label ⊕ M.State ⊕ (M.K × Bool × Fin (2 * dep (NM M) + 2))

noncomputable def cellL (ρl : LIdx M → Bool) (k : M.K) (j : Fin (dep (NM M))) : Option Bool :=
  if ρl (.inl (.inr (.inr (k, j, false)))) then some (ρl (.inl (.inr (.inr (k, j, true))))) else none

noncomputable def nbrL (ρl : LIdx M → Bool) (r : Fin (2 * dep (NM M) + 1)) : Option Bool :=
  if ρl (.inr (r, false)) then some (ρl (.inr (r, true))) else none

noncomputable def caseL (ρl : LIdx M → Bool) : Case (NM M) :=
  ((if h : ∃ l, ρl (.inl (.inl l)) = true then Classical.choose h else none),
   (if h : ∃ s, ρl (.inl (.inr (.inl s))) = true then Classical.choose h else M.initial),
   fun k j => cellL ρl k j)

/-- The universal local step function, on a tag and a local view. -/
noncomputable def Gloc (t : Tag M) (ρl : LIdx M → Bool) : Bool :=
  match t with
  | .inl l => decide ((nxt (NM M) (caseL ρl)).l = l)
  | .inr (.inl s) => decide ((nxt (NM M) (caseL ρl)).var = s)
  | .inr (.inr (k, b, c)) =>
    let seg := (nxt (NM M) (caseL ρl)).stk k
    let cell : Option Bool := if c.val < seg.length then seg[c.val]? else
      (if h : 2 * dep (NM M) - seg.length < 2 * dep (NM M) + 1 then nbrL ρl ⟨_, h⟩ else none)
    if b then cell.getD false else cell.isSome

variable {H : ℕ}

/-- The tag of an output bit. -/
noncomputable def tagOf (q : Idx M H) : Tag M :=
  match q with
  | .inl l => .inl l
  | .inr (.inl s) => .inr (.inl s)
  | .inr (.inr (k, i, b)) => .inr (.inr (k, b, ⟨min i.val (2 * dep (NM M) + 1), by omega⟩))

/-- The cell of the configuration behind a window position. -/
def winIdx (hdep : dep (NM M) ≤ H) : WI M → Idx M H
  | .inl l => .inl l
  | .inr (.inl s) => .inr (.inl s)
  | .inr (.inr (k, j, b)) => .inr (.inr (k, ⟨j.val, by omega⟩, b))

/-- The value of a relative neighbour of output bit `q` in configuration `c` (absent: `false`). -/
noncomputable def nbrVal (c : Cf M) (q : Idx M H) (r : Fin (2 * dep (NM M) + 1)) (b : Bool) : Bool :=
  match q with
  | .inr (.inr (k, i, _)) =>
    if h : dep (NM M) ≤ i.val + r.val ∧ i.val + r.val - dep (NM M) < H then
      encBit c (.inr (.inr (k, ⟨i.val + r.val - dep (NM M), h.2⟩, b))) else false
  | _ => false

theorem caseL_eq (hdep : dep (NM M) ≤ H) (c : Cf M) (ρl : LIdx M → Bool)
    (hw : ∀ w, ρl (.inl w) = encBit c (winIdx hdep w)) : caseL ρl = caseOf (NM M) c := by
  have hl : (if h : ∃ l, ρl (.inl (.inl l)) = true then Classical.choose h else none) = c.l := by
    have hex : ∃ l, ρl (.inl (.inl l)) = true := ⟨c.l, by rw [hw]; simp [winIdx, encBit]⟩
    rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hw] at this; simp only [winIdx, encBit, decide_eq_true_eq] at this; exact this.symm
  have hs : (if h : ∃ s, ρl (.inl (.inr (.inl s))) = true then Classical.choose h else M.initial) = c.var := by
    have hex : ∃ s, ρl (.inl (.inr (.inl s))) = true := ⟨c.var, by rw [hw]; simp [winIdx, encBit]⟩
    rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hw] at this; simp only [winIdx, encBit, decide_eq_true_eq] at this; exact this.symm
  simp only [caseL, caseOf]
  refine Prod.ext hl (Prod.ext hs ?_)
  funext k j
  simp only [cellL]
  rw [hw, hw]
  simp only [winIdx, encBit, if_false, if_true]
  cases (c.stk k)[j.val]? <;> rfl

/-- **The universal local function computes the next configuration.** -/
theorem Gloc_correct (hdep : dep (NM M) ≤ H) (c : Cf M) (hc : ∀ k, (c.stk k).length ≤ H)
    (q : Idx M H) (ρl : LIdx M → Bool)
    (hw : ∀ w, ρl (.inl w) = encBit c (winIdx hdep w))
    (hn : ∀ r b, ρl (.inr (r, b)) = nbrVal c q r b) :
    Gloc (tagOf q) ρl = encBit (stay (NM M) c) q := by
  have hcase := caseL_eq hdep c ρl hw
  have hst := stay_eq (NM M) c
  rcases q with l | s | ⟨k, i, b⟩
  · simp only [tagOf, Gloc, hcase, encBit, hst]
  · simp only [tagOf, Gloc, hcase, encBit, hst]
  · simp only [tagOf, Gloc, hcase]
    have hlen := nxt_len (NM M) (caseOf (NM M) c) k
    set seg := (nxt (NM M) (caseOf (NM M) c)).stk k with hseg
    have hcell : ((stay (NM M) c).stk k)[i.val]? =
        if i.val < seg.length then seg[i.val]? else (c.stk k)[i.val - seg.length + dep (NM M)]? := by
      rw [hst]
      simp only
      rw [← hseg]
      split_ifs with h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
        congr 1; omega
    have hmin : (min i.val (2 * dep (NM M) + 1) < seg.length) ↔ (i.val < seg.length) := by
      constructor <;> intro h <;> omega
    have hcell' : (if min i.val (2 * dep (NM M) + 1) < seg.length then seg[min i.val (2 * dep (NM M) + 1)]? else
        (if h : 2 * dep (NM M) - seg.length < 2 * dep (NM M) + 1 then nbrL ρl ⟨_, h⟩ else none)) =
        ((stay (NM M) c).stk k)[i.val]? := by
      rw [hcell]
      by_cases h1 : i.val < seg.length
      · rw [if_pos (hmin.2 h1), if_pos h1, show min i.val (2 * dep (NM M) + 1) = i.val by omega]
      · rw [if_neg (fun h => h1 (hmin.1 h)), if_neg h1]
        simp only [show 2 * dep (NM M) - seg.length < 2 * dep (NM M) + 1 from by omega, ↓reduceDIte]
        simp only [nbrL, hn, nbrVal]
        by_cases h2 : i.val - seg.length + dep (NM M) < H
        · have hcond : dep (NM M) ≤ i.val + (2 * dep (NM M) - seg.length) ∧
              i.val + (2 * dep (NM M) - seg.length) - dep (NM M) < H := ⟨by omega, by omega⟩
          simp only [dif_pos hcond]
          have e : i.val + (2 * dep (NM M) - seg.length) - dep (NM M) = i.val - seg.length + dep (NM M) := by omega
          simp only [e]
          have := cellR_enc c (encBit c) k ⟨i.val - seg.length + dep (NM M), h2⟩ rfl rfl
          simp only [cellR] at this
          exact this
        · have hcond : ¬ (dep (NM M) ≤ i.val + (2 * dep (NM M) - seg.length) ∧
              i.val + (2 * dep (NM M) - seg.length) - dep (NM M) < H) := by omega
          simp only [dif_neg hcond, Bool.false_eq_true, if_false]
          symm; exact List.getElem?_eq_none (by have := hc k; omega)
    simp only [encBit]
    rw [hseg] at hcell'
    exact congrArg (fun o : Option Bool => if b then o.getD false else o.isSome) hcell'


/-! ### The uniform layer -/

variable (M) in
noncomputable def locList : List (LIdx M) := (Finset.univ : Finset (LIdx M)).toList
variable (M) in
noncomputable def tagList : List (Tag M) := (Finset.univ : Finset (Tag M)).toList

theorem mem_locList (l : LIdx M) : l ∈ locList M := by simp [locList]
theorem mem_tagList (t : Tag M) : t ∈ tagList M := by simp [tagList]

/-- The decoded tag: the first tag whose wire is on. -/
noncomputable def decodeTag (tb : List Bool) : Tag M := (tagList M).getD (tb.findIdx id) (.inl none)

/-- **The universal function**: local view, then one-hot tag. -/
noncomputable def Funi (M : Machine) (bits : List Bool) : Bool :=
  Gloc (decodeTag (M := M) (bits.drop (locList M).length)) (look (locList M) (bits.take (locList M).length))

variable (M) in
/-- Explicit output order: labels, states, then stacks cell by cell. -/
noncomputable def oList (H : ℕ) : List (Idx M H) :=
  (Finset.univ : Finset (Option M.Label)).toList.map .inl ++
  (Finset.univ : Finset M.State).toList.map (fun s => .inr (.inl s)) ++
  (Finset.univ : Finset M.K).toList.flatMap (fun k => (List.finRange H).flatMap
    (fun i => [.inr (.inr (k, i, false)), .inr (.inr (k, i, true))]))

theorem mem_oList (q : Idx M H) : q ∈ oList M H := by
  rcases q with l | s | ⟨k, i, b⟩
  · simp [oList]
  · simp [oList]
  · simp only [oList, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_finRange]
    right; refine ⟨k, by simp, i, by simp, ?_⟩; cases b <;> simp

theorem oList_nodup : (oList M H).Nodup := by
  simp only [oList]
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
  · exact (Finset.nodup_toList _).map (fun a b h => by simpa using h)
  · exact (Finset.nodup_toList _).map (fun a b h => by simpa using h)
  · simp [List.disjoint_left]
  · refine List.nodup_flatMap.2 ⟨fun k _ => List.nodup_flatMap.2 ⟨fun i _ => by simp, ?_⟩, ?_⟩
    · exact (List.nodup_finRange H).pairwise_of_forall_ne (fun i _ j _ hij => by simp [List.disjoint_left, hij])
    · exact (Finset.nodup_toList _).pairwise_of_forall_ne (fun k _ k' _ hkk => by
        simp only [List.disjoint_left, List.mem_flatMap, List.mem_finRange, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false, true_and, not_exists, not_and]
        rintro a ⟨i, ha⟩ j hb
        rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp_all)
  · simp [List.disjoint_left]

/-- The wire feeding local position `l` of output bit `q`. -/
noncomputable def wireL (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (zero : ℕ) (q : Idx M H) : LIdx M → ℕ
  | .inl w => cw (winIdx hdep w)
  | .inr (r, b) =>
    match q with
    | .inr (.inr (k, i, _)) =>
      if h : dep (NM M) ≤ i.val + r.val ∧ i.val + r.val - dep (NM M) < H then
        cw (.inr (.inr (k, ⟨i.val + r.val - dep (NM M), h.2⟩, b))) else zero
    | _ => zero

/-- All input wires of output bit `q`: its local view, then its one-hot tag. -/
noncomputable def insU (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (zero one : ℕ) (q : Idx M H) : List ℕ :=
  (locList M).map (wireL hdep cw zero q) ++ (tagList M).map (fun t => if t = tagOf q then one else zero)

theorem insU_length (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (zero one : ℕ) (q : Idx M H) :
    (insU hdep cw zero one q).length = (locList M).length + (tagList M).length := by simp [insU]

noncomputable def layerU (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (zero one b : ℕ) : List Gate × List ℕ :=
  par ((oList M H).map (fun q => (insU hdep cw zero one q, Funi M))) b

/-- The size of every block of the uniform layers. -/
noncomputable def SU (M : Machine) : ℕ := blockSize ((locList M).length + (tagList M).length) (Funi M)

theorem layerU_closed (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (zero one b : ℕ) :
    (layerU hdep cw zero one b).1 = (List.range (oList M H).length).flatMap
        (fun j => dnf (insU hdep cw zero one ((oList M H).getD j (.inl none))) (Funi M) (b + j * SU M)) ∧
    (layerU hdep cw zero one b).2 = (List.range (oList M H).length).map (fun j => b + j * SU M + (SU M - 1)) := by
  obtain ⟨h1, h2⟩ := par_uniform (Funi M) ((locList M).length + (tagList M).length)
    ((oList M H).map (fun q => (insU hdep cw zero one q, Funi M))) b (by
      intro f hf; obtain ⟨q, -, rfl⟩ := List.mem_map.1 hf; exact ⟨rfl, insU_length _ _ _ _ _⟩)
  refine ⟨?_, ?_⟩
  · rw [layerU, h1, List.length_map]
    apply List.flatMap_congr
    intro j hj
    rw [List.mem_range] at hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, SU]
  · rw [layerU, h2, List.length_map]; rfl

/-- Wire of output bit `q` after the layer. -/
noncomputable def newCwU (b : ℕ) (q : Idx M H) : ℕ := b + posIn (oList M H) q * SU M + (SU M - 1)

theorem decodeTag_onehot (t : Tag M) :
    decodeTag (M := M) ((tagList M).map (fun t' => decide (t' = t))) = t := by
  unfold decodeTag
  have h := posIn_lt (mem_tagList t)
  have hf : ((tagList M).map (fun t' => decide (t' = t))).findIdx id = posIn (tagList M) t := by
    rw [List.findIdx_map]; unfold posIn; congr 1; funext t'; simp only [Function.comp_apply, id]; congr
  rw [hf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, getElem_posIn (mem_tagList t)]

theorem look_eq_fun (f : LIdx M → Bool) : look (locList M) ((locList M).map f) = f := by
  funext l; exact look_map _ _ (mem_locList l)

/-- **The uniform layer computes one step.** -/
theorem layerU_spec (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (zero one b : ℕ) (x : List Bool) (c : Cf M)
    (hx : x.length = b) (hcw : ∀ q, cw q < b) (hval : ∀ q, x.getD (cw q) false = encBit c q)
    (hz : zero < b) (ho : one < b) (hzv : x.getD zero false = false) (hov : x.getD one false = true)
    (hc : ∀ k, (c.stk k).length ≤ H) :
    (∀ q : Idx M H, (run (layerU hdep cw zero one b).1 x).getD (newCwU b q) false = encBit (stay (NM M) c) q) ∧
    (∀ q : Idx M H, newCwU (M := M) b q < b + (layerU hdep cw zero one b).1.length) ∧
    GWF (layerU hdep cw zero one b).1 b := by
  obtain ⟨hl, hwf, hrange, -, hv⟩ := par_spec ((oList M H).map (fun q => (insU hdep cw zero one q, Funi M))) x b hx (by
    intro f hf i hi
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hf
    simp only [insU, List.mem_append, List.mem_map] at hi
    rcases hi with ⟨l, -, rfl⟩ | ⟨t, -, rfl⟩
    · rcases l with w | ⟨r, bb⟩
      · exact hcw _
      · simp only [wireL]; split
        · split_ifs <;> [exact hcw _; exact hz]
        all_goals exact hz
    · split_ifs <;> assumption)
  obtain ⟨hc1, hc2⟩ := layerU_closed hdep cw zero one b
  have hpos : ∀ q, posIn (oList M H) q < (oList M H).length := fun q => posIn_lt (mem_oList q)
  have hnew : ∀ q : Idx M H, newCwU (M := M) b q = (layerU hdep cw zero one b).2.getD (posIn (oList M H) q) 0 := fun q => by
    rw [hc2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (hpos q)]; rfl
  refine ⟨?_, fun q => by rw [hnew]; exact (hrange _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hc2, List.length_map, List.length_range]; exact hpos q)]
    exact List.getElem_mem _)).2, hwf⟩
  intro q
  have hj : posIn (oList M H) q < ((oList M H).map (fun q => (insU hdep cw zero one q, Funi M))).length := by
    simpa using hpos q
  rw [hnew, show (layerU hdep cw zero one b).1 = (par _ b).1 from rfl,
    show (layerU hdep cw zero one b).2 = (par _ b).2 from rfl, hv _ hj]
  simp only [List.getElem_map, getElem_posIn (mem_oList q)]
  -- the input values
  set v := fun i => x.getD i false
  have hins : (insU hdep cw zero one q).map v =
      (locList M).map (fun l => v (wireL hdep cw zero q l)) ++ (tagList M).map (fun t => decide (t = tagOf q)) := by
    simp only [insU, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left; intro t _
    simp only [Function.comp_apply]
    split_ifs with h
    · simp only [v]; rw [hov]; exact (decide_eq_true h).symm
    · simp only [v]; rw [hzv]; exact (decide_eq_false h).symm
  rw [hins, Funi, List.drop_left' (by simp), List.take_left' (by simp), decodeTag_onehot, look_eq_fun]
  apply Gloc_correct hdep c hc q
  · intro w; simp only [wireL, v]; exact hval _
  · intro r bb
    rcases q with l | s | ⟨k, i, b'⟩
    · simp only [wireL, nbrVal, v]; exact hzv
    · simp only [wireL, nbrVal, v]; exact hzv
    · simp only [wireL, nbrVal, v]
      split_ifs with h
      · exact hval _
      · exact hzv


theorem layerU_length (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (zero one b : ℕ) :
    (layerU hdep cw zero one b).1.length = (oList M H).length * SU M := by
  rw [(layerU_closed hdep cw zero one b).1, List.length_flatMap]
  simp only [dnf_length_eq, insU_length, SU]
  simp [List.map_const', List.sum_replicate]

theorem SU_pos : 1 ≤ SU M := blockSize_pos _ _

theorem newCwU_inj (b : ℕ) : Function.Injective (newCwU (M := M) (H := H) b) := by
  intro q1 q2 h
  simp only [newCwU] at h
  have hS := SU_pos (M := M)
  have : posIn (oList M H) q1 = posIn (oList M H) q2 := by
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < SU M) (by omega : posIn (oList M H) q1 * SU M = posIn (oList M H) q2 * SU M)
    exact this
  rw [← getElem_posIn (mem_oList q1), ← getElem_posIn (mem_oList q2)]
  simp only [this]

/-- `t` uniform layers. -/
noncomputable def layersU (hdep : dep (NM M) ≤ H) (zero one : ℕ) : ℕ → (Idx M H → ℕ) → ℕ → List Gate × (Idx M H → ℕ)
  | 0, cw, _ => ([], cw)
  | t + 1, cw, b =>
    ((layerU hdep cw zero one b).1 ++ (layersU hdep zero one t (newCwU b) (b + (layerU hdep cw zero one b).1.length)).1,
      (layersU hdep zero one t (newCwU b) (b + (layerU hdep cw zero one b).1.length)).2)

theorem layersU_spec (hdep : dep (NM M) ≤ H) (zero one : ℕ) : ∀ (t : ℕ) (cw : Idx M H → ℕ) (b : ℕ) (x : List Bool) (c : Cf M),
    x.length = b → (∀ q, cw q < b) → (∀ q, x.getD (cw q) false = encBit c q) →
    zero < b → one < b → x.getD zero false = false → x.getD one false = true →
    (∀ s ≤ t, ∀ k, (((stay (NM M))^[s] c).stk k).length ≤ H) →
    (∀ q, (run (layersU hdep zero one t cw b).1 x).getD ((layersU hdep zero one t cw b).2 q) false =
      encBit ((stay (NM M))^[t] c) q) ∧
    (∀ q, (layersU hdep zero one t cw b).2 q < b + (layersU hdep zero one t cw b).1.length) ∧
    GWF (layersU hdep zero one t cw b).1 b ∧
    (layersU hdep zero one t cw b).1.length = t * ((oList M H).length * SU M)
  | 0, cw, b, x, c, _, hcw, hval, _, _, _, _, _ => by
    refine ⟨fun q => by simpa [layersU, run_nil] using hval q, fun q => by simp [layersU, hcw], gwf_nil _, by simp [layersU]⟩
  | t + 1, cw, b, x, c, hx, hcw, hval, hz, ho, hzv, hov, hc => by
    obtain ⟨hv1, hr1, hw1⟩ := layerU_spec hdep cw zero one b x c hx hcw hval hz ho hzv hov (hc 0 (by omega))
    set x1 := run (layerU hdep cw zero one b).1 x with hx1
    have hx1len : x1.length = b + (layerU hdep cw zero one b).1.length := by rw [hx1, run_length, hx]
    obtain ⟨hv, hr, hw, hl⟩ := layersU_spec hdep zero one t (newCwU b) (b + (layerU hdep cw zero one b).1.length) x1
      (stay (NM M) c) hx1len hr1 hv1 (by omega) (by omega)
      (by rw [hx1, run_getD_lt _ _ (by omega)]; exact hzv) (by rw [hx1, run_getD_lt _ _ (by omega)]; exact hov)
      (fun s hs k => by have := hc (s + 1) (by omega) k; rwa [Function.iterate_succ_apply] at this)
    refine ⟨fun q => ?_, fun q => ?_, gwf_append hw1 hw, ?_⟩
    · simp only [layersU, run_append]
      rw [hv q, ← Function.iterate_succ_apply]
    · have := hr q; simp only [layersU, List.length_append]; omega
    · show ((layerU hdep cw zero one b).1 ++ (layersU hdep zero one t (newCwU b)
          (b + (layerU hdep cw zero one b).1.length)).1).length = _
      rw [List.length_append, hl, layerU_length]; ring

theorem layersU_inj (hdep : dep (NM M) ≤ H) (zero one : ℕ) : ∀ (t : ℕ) (cw : Idx M H → ℕ) (b : ℕ),
    Function.Injective cw → Function.Injective (layersU hdep zero one t cw b).2
  | 0, _, _, h => h
  | t + 1, _, _, _ => layersU_inj hdep zero one t _ _ (newCwU_inj _)

/-! ### The start block: one gate per bit -/

noncomputable def initGate (n : ℕ) : Idx M H → Gate
  | .inl l => .const (decide (some M.main = l))
  | .inr (.inl s) => .const (decide (M.initial = s))
  | .inr (.inr (k, i, b)) =>
    if k = M.input ∧ i.val < n then (if b then .and i.val i.val else .const true) else .const false

theorem initGate_wf (n : ℕ) (q : Idx M H) : (initGate n q).WF n := by
  rcases q with l | s | ⟨k, i, b⟩ <;> simp only [initGate]
  · trivial
  · trivial
  · split_ifs with h1 h2
    · simp [Gate.WF, h1.2]
    · trivial
    · trivial

theorem initGate_value (n : ℕ) (x : List Bool) (hx : x.length = n) (q : Idx M H) :
    (initGate n q).value x = encBit (initList (NM M).tm x) q := by
  rcases q with l | s | ⟨k, i, b⟩
  · simp [initGate, Gate.value, encBit, initList, NM, Machine.tm, eq_comm]
  · simp [initGate, Gate.value, encBit, initList, NM, Machine.tm, eq_comm]
  · rw [encBit_init_cell, hx]
    by_cases hk : k = M.input <;> by_cases hi : i.val < n
    · cases b <;> simp [initGate, hk, hi, Gate.value]
    · simp [initGate, hk, hi, Gate.value]
    · simp [initGate, hk, Gate.value]
    · simp [initGate, hk, Gate.value]

theorem gateWF_mono {g : Gate} {a b : ℕ} (h : g.WF a) (hab : a ≤ b) : g.WF b := by
  cases g <;> simp only [Gate.WF] at h ⊢ <;> omega

/-- Gates reading only the first `N ≤ |x|` wires are evaluated on `x` directly. -/
theorem run_indep : ∀ (gs : List Gate) (x : List Bool) (N : ℕ), N ≤ x.length → (∀ g ∈ gs, g.WF N) →
    ∀ j (hj : j < gs.length), (run gs x).getD (x.length + j) false = gs[j].value x
  | [], _, _, _, _, j, hj => by simp at hj
  | g :: gs, x, N, hN, hg, j, hj => by
    rw [run_cons]
    cases j with
    | zero =>
      rw [run_getD_lt _ _ (by simp)]
      simp [List.getD_eq_getElem?_getD]
    | succ j =>
      have := run_indep gs (x ++ [g.value x]) N (by simp; omega) (fun g' h => hg g' (List.mem_cons_of_mem _ h)) j
        (by simpa using hj)
      simp only [List.length_append, List.length_singleton] at this
      rw [show x.length + (j + 1) = x.length + 1 + j by ring, this, List.getElem_cons_succ]
      exact value_append _ _ _ (gateWF_mono (hg _ (List.mem_cons_of_mem _ (List.getElem_mem _))) hN)

end PPADSIS.SubexpSIS.Compile


namespace PPADSIS.SubexpSIS.Compile
open Turing CircuitLowerBound.Tab Classical
open OAI.MetricKMedian.Binary (Machine)

variable {M : Machine}

variable (M) in
/-- **The uniform compiled circuit**: two constant wires, one start gate per bit, `T` uniform
layers, and the first `m` output cells. -/
noncomputable def circU (n m T : ℕ) : Circuit :=
  let H := height M n m T
  let cw0 : Idx M H → ℕ := fun q => n + 2 + posIn (oList M H) q
  let Ls := layersU (dep_le_height M n m T) n (n + 1) T cw0 (n + 2 + (oList M H).length)
  ⟨n, [.const false, .const true] ++ (oList M H).map (initGate n) ++ Ls.1,
    (List.range m).map (outWire M n m T Ls.2)⟩

theorem circU_spec (n m T : ℕ) :
    (circU M n m T).WF ∧ (circU M n m T).nIn = n ∧ (circU M n m T).outs.length = m ∧
    (circU M n m T).gates.length = 2 + (oList M (height M n m T)).length +
      T * ((oList M (height M n m T)).length * SU M) ∧
    ∀ (x s : List Bool), x.length = n → s.length = m →
      StateTransition.EvalsToInTime (NM M).tm.step (initList (NM M).tm x) (some (haltList (NM M).tm s)) T →
      (circU M n m T).eval x = s := by
  have hdep := dep_le_height M n m T
  set K := (oList M (height M n m T)).length with hK
  set cw0 : Idx M (height M n m T) → ℕ := fun q => n + 2 + posIn (oList M (height M n m T)) q with hcw0
  set G0 : List Gate := [.const false, .const true] ++ (oList M (height M n m T)).map (initGate n) with hG0
  set Ls := layersU hdep n (n + 1) T cw0 (n + 2 + K) with hLs
  have hG0len : G0.length = 2 + K := by simp [hG0, hK]; ring
  have hG0wf : ∀ g ∈ G0, g.WF n := by
    intro g hg
    simp only [hG0, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | ⟨q, -, rfl⟩
    · trivial
    · trivial
    · exact initGate_wf n q
  -- the start block on an input of length n
  have hstart : ∀ x : List Bool, x.length = n →
      (run G0 x).length = n + 2 + K ∧ (run G0 x).getD n false = false ∧ (run G0 x).getD (n + 1) false = true ∧
      ∀ q, (run G0 x).getD (cw0 q) false = encBit (initList (NM M).tm x) q := by
    intro x hx
    have hri := run_indep G0 x n (by omega) hG0wf
    refine ⟨by rw [run_length, hx, hG0len]; ring, ?_, ?_, ?_⟩
    · have := hri 0 (by omega); rw [hx, Nat.add_zero] at this; rw [this]; rfl
    · have := hri 1 (by omega); rw [hx] at this; rw [this]; rfl
    · intro q
      have hp := posIn_lt (mem_oList (H := height M n m T) q)
      have := hri (posIn (oList M (height M n m T)) q + 2) (by omega)
      rw [hx] at this
      rw [show cw0 q = n + (posIn (oList M (height M n m T)) q + 2) by simp only [hcw0]; ring, this]
      simp only [hG0, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_map,
        getElem_posIn (mem_oList q)]
      exact initGate_value n x hx q
  have hfacts : ∀ x : List Bool, x.length = n →
      (∀ q, (run Ls.1 (run G0 x)).getD (Ls.2 q) false = encBit ((stay (NM M))^[T] (initList (NM M).tm x)) q) ∧
      (∀ q, Ls.2 q < n + 2 + K + Ls.1.length) ∧ GWF Ls.1 (n + 2 + K) ∧
      Ls.1.length = T * (K * SU M) := by
    intro x hx
    obtain ⟨hl0, hz, ho, hv0⟩ := hstart x hx
    exact layersU_spec hdep n (n + 1) T cw0 _ (run G0 x) (initList (NM M).tm x) hl0
      (fun q => by
        have := posIn_lt (mem_oList (H := height M n m T) q)
        change n + 2 + posIn (oList M (height M n m T)) q < n + 2 + K; omega) hv0 (by omega) (by omega) hz ho
      (fun s' hs' k => by
        refine (iter_len _ k s').trans ?_
        have h0 : ((initList (NM M).tm x).stk k).length ≤ n := by
          have e := init_stk (M := M) x k
          rw [e]; split_ifs
          · exact hx.le
          · exact Nat.zero_le _
        have h1 : max ((initList (NM M).tm x).stk k).length (dep (NM M)) ≤ n + dep (NM M) :=
          max_le (by omega) (by omega)
        have h2 : s' * dep (NM M) ≤ T * dep (NM M) := Nat.mul_le_mul_right _ hs'
        have h3 : n + (T + 1) * dep (NM M) ≤ height M n m T := le_max_left _ _
        have h4 : (T + 1) * dep (NM M) = T * dep (NM M) + dep (NM M) := by ring
        omega)
  obtain ⟨-, hr, hw, hlen⟩ := hfacts (List.replicate n false) (by simp)
  have hinj := layersU_inj hdep n (n + 1) T cw0 (n + 2 + K) (by
    intro q1 q2 h
    change n + 2 + posIn (oList M (height M n m T)) q1 = n + 2 + posIn (oList M (height M n m T)) q2 at h
    have h' : posIn (oList M (height M n m T)) q1 = posIn (oList M (height M n m T)) q2 := by omega
    rw [← getElem_posIn (mem_oList q1), ← getElem_posIn (mem_oList q2)]
    simp only [h'])
  have hmH' : m ≤ height M n m T := le_max_right _ _
  have hout : ∀ i (hi : i < m), outWire M n m T Ls.2 i =
      Ls.2 (.inr (.inr (M.output, ⟨i, lt_of_lt_of_le hi hmH'⟩, true))) :=
    fun i hi => by simp only [outWire]; rw [dif_pos (lt_of_lt_of_le hi hmH')]
  have hgates : (circU M n m T).gates = G0 ++ Ls.1 := rfl
  refine ⟨⟨?_, ?_, ?_⟩, rfl, by simp [circU], by rw [hgates, List.length_append, hG0len, hlen], ?_⟩
  · have hall : GWF (G0 ++ Ls.1) n := by
      refine gwf_append (fun j hj => gateWF_mono (hG0wf _ (List.getElem_mem hj)) (by omega)) ?_
      rw [hG0len]; simpa [show n + (2 + K) = n + 2 + K by ring] using hw
    exact hall
  · intro o ho
    simp only [circU, List.mem_map, List.mem_range] at ho
    obtain ⟨i, hi, rfl⟩ := ho
    rw [← hLs, hout i hi]
    have := hr (.inr (.inr (M.output, ⟨i, lt_of_lt_of_le hi hmH'⟩, true)))
    show _ < n + (G0 ++ Ls.1).length
    rw [List.length_append, hG0len]; omega
  · simp only [circU]
    rw [← hLs]
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj h
    rw [List.mem_range] at hi hj
    rw [hout i hi, hout j hj] at h
    have := hinj h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, and_true] at this
    exact this
  · intro x s hx hs hrun
    have hT := iter_of_evalsTo hrun rfl
    obtain ⟨hv, -, -, -⟩ := hfacts x hx
    rw [eval_eq_run, hgates, run_append]
    apply List.ext_getElem (by simp [circU, hs])
    intro i hi1 hi2
    simp only [circU, List.length_map, List.length_range] at hi1
    simp only [circU, List.getElem_map, List.getElem_range]
    rw [← hLs, hout i hi1, hv, hT, encBit_halt_out]
    simp [List.getD_eq_getElem?_getD, hi2]

end PPADSIS.SubexpSIS.Compile


namespace PPADSIS.SubexpSIS.Compile
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open CircuitLowerBound.Tab Classical Turing

/-! ### `Poly` helpers -/

section PolyUtil
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem take_poly : Poly (fun x : List Bool × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake encodeBool false⟩
theorem bits_poly : Poly (Nat.bits : ℕ → List Bool) := ⟨PolyProgram.natAsList⟩

theorem app_c [Inhabited β] {f g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Poly.comp Poly.list_append (Poly.pair hf hg)
theorem add_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Poly.comp Poly.nat_add (Poly.pair hf hg)
theorem sub_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Poly.comp Poly.nat_sub (Poly.pair hf hg)
theorem mul_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Poly.comp Poly.nat_mul (Poly.pair hf hg)
theorem div_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x / g x) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 / x.2) ⟨PolyProgram.natDiv⟩ (Poly.pair hf hg)
theorem mod_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x % g x) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 % x.2) ⟨PolyProgram.natMod⟩ (Poly.pair hf hg)
theorem len_c [Inhabited β] {f : α → List β} (hf : Poly f) : Poly (fun x => (f x).length) :=
  Poly.comp Poly.list_length hf
theorem range_c [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.range (f x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) (g := f) Poly.list_indices hf
theorem const_c (b : β) : Poly (fun _ : α => b) := Automatic.Poly.const b
theorem getD_c [Inhabited β] (l : List β) (d : β) {f : α → ℕ} (hf : Poly f) : Poly (fun x => l.getD (f x) d) := by
  have : (fun x => l.getD (f x) d) = fun x => l[f x]?.getD d := by funext x; rw [List.getD_eq_getElem?_getD]
  rw [this]; exact Poly.list_getD_comp d (const_c l) hf

theorem encNat_poly : Poly encNat := by
  unfold encNat
  refine app_c ?_ (const_c _)
  exact Poly.list_flatMap (f := fun (_ : ℕ) (b : Bool) => [true, b]) (as := Nat.bits)
    (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (true, [p.2]))
      Poly.list_cons (Poly.pair (const_c true)
      (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (p.2, []))
        Poly.list_cons (Poly.pair Poly.snd (const_c []))))) bits_poly
theorem encNat_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => encNat (f x)) := Poly.comp encNat_poly hf

theorem pow_c (k : ℕ) {f : α → ℕ} (hf : Poly f) : Poly (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using const_c 1
  | succ k ih => simpa [pow_succ] using mul_c ih hf

/-- A fixed polynomial is polynomial-time. -/
theorem peval_c (p : Polynomial ℕ) {f : α → ℕ} (hf : Poly f) : Poly (fun x => p.eval (f x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using add_c hp hq
  | monomial k a => simpa [Polynomial.eval_monomial] using mul_c (const_c a) (pow_c k hf)

/-- Unary lists: `replicate` of a polynomial in the length of a list. -/
theorem rep_len_c [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.replicate (f x).length ()) := by
  have : (fun x => List.replicate (f x).length ()) = fun x => (f x).map (fun _ => ()) := by
    funext x; simp [List.map_const']
  rw [this]
  exact Poly.list_map (f := fun (_ : α) (_ : β) => ()) (as := f) (const_c ()) hf

theorem unit_list_eq (l : List Unit) : l = List.replicate l.length () :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

theorem rep_mul (a b : ℕ) :
    List.replicate (a * b) () = (List.replicate a ()).flatMap (fun _ => List.replicate b ()) := by
  rw [unit_list_eq ((List.replicate a ()).flatMap (fun _ => List.replicate b ()))]
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

theorem rep_peval_c [Inhabited β] (p : Polynomial ℕ) {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.replicate (p.eval (f x).length) ()) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : (fun x => List.replicate ((p + q).eval (f x).length) ()) =
        fun x => List.replicate (p.eval (f x).length) () ++ List.replicate (q.eval (f x).length) () := by
      funext x; rw [Polynomial.eval_add, List.replicate_add]
    rw [e]; exact app_c hp hq
  | monomial k a =>
    have hlen : Poly (fun p : α × Unit => List.replicate (f p.1).length ()) :=
      Poly.comp (f := fun x => List.replicate (f x).length ()) (g := Prod.fst) (rep_len_c hf) Poly.fst
    have hpow : Poly (fun x => List.replicate ((f x).length ^ k) ()) := by
      induction k with
      | zero => simpa using const_c [()]
      | succ k ih =>
        have e : (fun x => List.replicate ((f x).length ^ (k + 1)) ()) =
            fun x => (List.replicate ((f x).length ^ k) ()).flatMap (fun _ => List.replicate (f x).length ()) := by
          funext x; rw [pow_succ, rep_mul]
        rw [e]
        exact Poly.list_flatMap (f := fun x (_ : Unit) => List.replicate (f x).length ())
          (as := fun x => List.replicate ((f x).length ^ k) ()) hlen ih
    have e : (fun x => List.replicate ((Polynomial.monomial k a).eval (f x).length) ()) =
        fun x => (List.replicate a ()).flatMap (fun _ => List.replicate ((f x).length ^ k) ()) := by
      funext x; rw [Polynomial.eval_monomial, rep_mul]
    rw [e]
    exact Poly.list_flatMap (f := fun x (_ : Unit) => List.replicate ((f x).length ^ k) ())
      (as := fun _ => List.replicate a ())
      (Poly.comp (f := fun x => List.replicate ((f x).length ^ k) ()) (g := Prod.fst) hpow Poly.fst) (const_c _)

end PolyUtil


/-! ### Layout arithmetic -/

theorem getElem?_flatMap_unif {α β : Type} (f : α → List β) (c : ℕ) (hf : ∀ a, (f a).length = c) :
    ∀ (l : List α) (a r : ℕ) (ha : a < l.length), r < c → (l.flatMap f)[a * c + r]? = (f l[a])[r]?
  | [], a, r, ha, _ => by simp at ha
  | x :: l, 0, r, _, hr => by
    simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getElem?_append_left (by rw [hf]; exact hr)]
  | x :: l, a + 1, r, ha, hr => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getElem?_append_right (by rw [hf]; nlinarith), hf,
      show (a + 1) * c + r - c = a * c + r by rw [Nat.add_mul, Nat.one_mul]; omega]
    exact getElem?_flatMap_unif f c hf l a r (by simpa using ha) hr

theorem posIn_of_getElem? {α : Type} {l : List α} (hl : l.Nodup) {j : ℕ} {q : α} (h : l[j]? = some q) :
    posIn l q = j := by
  have hj : j < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  have hq : q ∈ l := List.mem_of_getElem? h
  have h1 := getElem_posIn hq
  have h2 : l[j] = q := by rw [List.getElem?_eq_getElem hj] at h; exact Option.some.inj h
  exact (hl.getElem_inj_iff (hi := posIn_lt hq) (hj := hj)).1 (h1.trans h2.symm)

section Layout
variable (M : Machine)

noncomputable def labsC : List (Option M.Label) := (Finset.univ : Finset (Option M.Label)).toList
noncomputable def stsC : List M.State := (Finset.univ : Finset M.State).toList
noncomputable def ksC : List M.K := (Finset.univ : Finset M.K).toList
noncomputable def cLS : ℕ := (labsC M).length + (stsC M).length

variable {M}

theorem oList_eq (H : ℕ) : oList M H = ((labsC M).map Sum.inl ++ (stsC M).map (fun s => Sum.inr (Sum.inl s))) ++
    (ksC M).flatMap (fun k => (List.finRange H).flatMap
      (fun i => [Sum.inr (Sum.inr (k, i, false)), Sum.inr (Sum.inr (k, i, true))])) := rfl

theorem oList_length (H : ℕ) : (oList M H).length = cLS M + (ksC M).length * (2 * H) := by
  rw [oList_eq]
  simp only [List.length_append, List.length_map, List.length_flatMap, List.length_cons, List.length_nil,
    List.length_finRange, cLS, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- Position of the cell bit `(k, i, b)`. -/
noncomputable def posCell (H : ℕ) (kI i : ℕ) (b : Bool) : ℕ := cLS M + kI * (2 * H) + (2 * i + b.toNat)

theorem oList_cell (H : ℕ) (k : M.K) (i : Fin H) (b : Bool) :
    (oList M H)[posCell (M := M) H (posIn (ksC M) k) i.val b]? = some (.inr (.inr (k, i, b))) := by
  have hk := posIn_lt (show k ∈ ksC M by simp [ksC])
  rw [oList_eq, posCell, List.append_assoc, List.getElem?_append_right (by simp [cLS]; omega),
    List.getElem?_append_right (by simp [cLS]; omega)]
  simp only [List.length_map, cLS]
  rw [show (labsC M).length + (stsC M).length + posIn (ksC M) k * (2 * H) + (2 * i.val + b.toNat) -
      (labsC M).length - (stsC M).length = posIn (ksC M) k * (2 * H) + (2 * i.val + b.toNat) by omega]
  rw [getElem?_flatMap_unif _ (2 * H) (fun k => by simp; ring) _ _ _ hk (by have := i.isLt; cases b <;> simp <;> omega)]
  rw [getElem_posIn (show k ∈ ksC M by simp [ksC])]
  rw [show 2 * i.val + b.toNat = i.val * 2 + b.toNat by ring]
  rw [getElem?_flatMap_unif _ 2 (fun i => by simp) _ _ _ (by simpa using i.isLt) (by cases b <;> simp)]
  simp only [List.getElem_finRange]
  cases b <;> simp

theorem posIn_oList_cell (H : ℕ) (k : M.K) (i : Fin H) (b : Bool) :
    posIn (oList M H) (.inr (.inr (k, i, b))) = posCell (M := M) H (posIn (ksC M) k) i.val b :=
  posIn_of_getElem? oList_nodup (oList_cell H k i b)

theorem oList_label (H : ℕ) (l : Option M.Label) :
    (oList M H)[posIn (labsC M) l]? = some (.inl l) := by
  have hl := posIn_lt (show l ∈ labsC M by simp [labsC])
  rw [oList_eq, List.append_assoc, List.getElem?_append_left (by simpa using hl), List.getElem?_map,
    List.getElem?_eq_getElem hl, getElem_posIn (show l ∈ labsC M by simp [labsC])]
  rfl

theorem oList_state (H : ℕ) (s : M.State) :
    (oList M H)[(labsC M).length + posIn (stsC M) s]? = some (.inr (.inl s)) := by
  have hs := posIn_lt (show s ∈ stsC M by simp [stsC])
  rw [oList_eq, List.append_assoc, List.getElem?_append_right (by simp),
    List.getElem?_append_left (by simpa using hs)]
  simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_eq_getElem hs, getElem_posIn (show s ∈ stsC M by simp [stsC])]
  rfl

end Layout


/-! ### The layers in closed form -/

section Closed
variable {M : Machine} {H : ℕ}

/-- The wire of the bit at position `p` before layer `t` (after `t` layers). -/
def cwPos (n K S t p : ℕ) : ℕ := if t = 0 then n + 2 + p else n + 2 + K + (t - 1) * (K * S) + p * S + (S - 1)

noncomputable def cwAt (n : ℕ) (t : ℕ) : Idx M H → ℕ :=
  fun q => cwPos n (oList M H).length (SU M) t (posIn (oList M H) q)

def bAt (n K S t : ℕ) : ℕ := n + 2 + K + t * (K * S)

theorem newCwU_cwAt (n t : ℕ) :
    newCwU (M := M) (H := H) (bAt n (oList M H).length (SU M) t) = cwAt n (t + 1) := by
  funext q; simp [newCwU, cwAt, cwPos, bAt]

theorem layersU_closed (hdep : dep (NM M) ≤ H) (n : ℕ) : ∀ (T t : ℕ),
    (layersU hdep n (n + 1) T (cwAt n t) (bAt n (oList M H).length (SU M) t)).1 =
      (List.range T).flatMap (fun s => (layerU hdep (cwAt n (t + s)) n (n + 1) (bAt n (oList M H).length (SU M) (t + s))).1) ∧
    (layersU hdep n (n + 1) T (cwAt n t) (bAt n (oList M H).length (SU M) t)).2 = cwAt n (t + T)
  | 0, t => by simp [layersU]
  | T + 1, t => by
    have hb : bAt n (oList M H).length (SU M) t + (layerU hdep (cwAt n t) n (n + 1) (bAt n (oList M H).length (SU M) t)).1.length =
        bAt n (oList M H).length (SU M) (t + 1) := by rw [layerU_length]; simp [bAt]; ring
    obtain ⟨ih1, ih2⟩ := layersU_closed hdep n T (t + 1)
    simp only [layersU, hb, newCwU_cwAt, ih1, ih2, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      Nat.add_zero]
    refine ⟨?_, by rw [show t + 1 + T = t + (T + 1) by ring]⟩
    congr 1
    apply List.flatMap_congr; intro s _
    simp only [Function.comp_apply, show t + 1 + s = t + (s + 1) by ring]

end Closed


/-! ### Decoding a block index -/

section Decode
variable {M : Machine} {H : ℕ}

def cellK (c H j : ℕ) : ℕ := (j - c) / (2 * H)
def cellI (c H j : ℕ) : ℕ := (j - c) % (2 * H) / 2
def cellB (c j : ℕ) : ℕ := (j - c) % 2

theorem ksC_nodup : (ksC M).Nodup := Finset.nodup_toList _
theorem labsC_nodup : (labsC M).Nodup := Finset.nodup_toList _
theorem stsC_nodup : (stsC M).Nodup := Finset.nodup_toList _

theorem posIn_getElem {α : Type} {l : List α} (hl : l.Nodup) {j : ℕ} (hj : j < l.length) : posIn l l[j] = j :=
  posIn_of_getElem? hl (List.getElem?_eq_getElem hj)

theorem decode_cell {j : ℕ} (hj : j < (oList M H).length) (hc : cLS M ≤ j) :
    ∃ (hk : cellK (cLS M) H j < (ksC M).length) (hi : cellI (cLS M) H j < H),
      (oList M H)[j]? = some (.inr (.inr ((ksC M)[cellK (cLS M) H j], ⟨cellI (cLS M) H j, hi⟩,
        decide (cellB (cLS M) j = 1)))) := by
  rw [oList_length] at hj
  have hH : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h | h
    · subst h; simp at hj; omega
    · exact h
  have hk : cellK (cLS M) H j < (ksC M).length := by
    unfold cellK; rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have hi : cellI (cLS M) H j < H := by
    unfold cellI; have := Nat.mod_lt (j - cLS M) (show 0 < 2 * H by omega); omega
  refine ⟨hk, hi, ?_⟩
  have := oList_cell (M := M) H (ksC M)[cellK (cLS M) H j] ⟨cellI (cLS M) H j, hi⟩ (decide (cellB (cLS M) j = 1))
  rw [posIn_getElem ksC_nodup hk] at this
  convert this using 2
  simp only [posCell, cellK, cellI, cellB]
  have h1 : (j - cLS M) / (2 * H) * (2 * H) + (j - cLS M) % (2 * H) = j - cLS M := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have h2 := Nat.div_add_mod ((j - cLS M) % (2 * H)) 2
  have h3 : (j - cLS M) % (2 * H) % 2 = (j - cLS M) % 2 := Nat.mod_mod_of_dvd _ (by simp)
  have h4 : (j - cLS M) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases hb : (j - cLS M) % 2 = 1
  · simp only [hb, decide_true, Bool.toNat_true]; omega
  · simp only [hb, decide_false, Bool.toNat_false]; omega

theorem decode_label {j : ℕ} (hj : j < (labsC M).length) :
    (oList M H)[j]? = some (.inl (labsC M)[j]) := by
  have := oList_label (M := M) H (labsC M)[j]
  rwa [posIn_getElem labsC_nodup hj] at this

theorem decode_state {j : ℕ} (hj1 : (labsC M).length ≤ j) (hs : j - (labsC M).length < (stsC M).length) :
    (oList M H)[j]? = some (.inr (.inl ((stsC M)[j - (labsC M).length]'hs))) := by
  have := oList_state (M := M) H (stsC M)[j - (labsC M).length]
  rwa [posIn_getElem stsC_nodup hs, show (labsC M).length + (j - (labsC M).length) = j by omega] at this

end Decode


/-! ### Numeric wiring -/

section Recipe
variable {M : Machine} {H : ℕ}

/-- A constant descriptor of each local position: `(0, p)` a fixed position, `(1, kI, off)` a
window cell, `(2, r, b)` the relative neighbour `r`. -/
noncomputable def recOf : LIdx M → ℕ × ℕ × ℕ
  | .inl (.inl l) => (0, posIn (labsC M) l, 0)
  | .inl (.inr (.inl s)) => (0, (labsC M).length + posIn (stsC M) s, 0)
  | .inl (.inr (.inr (k, j, b))) => (1, posIn (ksC M) k, 2 * j.val + b.toNat)
  | .inr (r, b) => (2, r.val, b.toNat)

variable (M) in
/-- The wire read at a local position with descriptor `r`, in block `j` of layer `t`. -/
noncomputable def wireNum (n H K S t j : ℕ) (r : ℕ × ℕ × ℕ) : ℕ :=
  if r.1 = 0 then cwPos n K S t r.2.1
  else if r.1 = 1 then cwPos n K S t (cLS M + r.2.1 * (2 * H) + r.2.2)
  else if cLS M ≤ j ∧ dep (NM M) ≤ cellI (cLS M) H j + r.2.1 ∧ cellI (cLS M) H j + r.2.1 - dep (NM M) < H then
    cwPos n K S t (cLS M + cellK (cLS M) H j * (2 * H) + (2 * (cellI (cLS M) H j + r.2.1 - dep (NM M)) + r.2.2))
  else n

theorem cwAt_eq (n t : ℕ) (q : Idx M H) :
    cwAt n t q = cwPos n (oList M H).length (SU M) t (posIn (oList M H) q) := rfl

theorem getD_of_getElem? {α : Type} {l : List α} {j : ℕ} {q d : α} (h : l[j]? = some q) : l.getD j d = q := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem wireL_num (hdep : dep (NM M) ≤ H) (n t j : ℕ) (hj : j < (oList M H).length) (l : LIdx M) :
    wireL hdep (cwAt n t) n ((oList M H).getD j (.inl none)) l =
      wireNum M n H (oList M H).length (SU M) t j (recOf l) := by
  -- window positions do not depend on the block
  rcases l with (lab | s | ⟨k, j', b⟩) | ⟨r, b⟩
  · simp only [wireL, winIdx, recOf, wireNum, if_true, cwAt_eq]
    rw [posIn_of_getElem? oList_nodup (oList_label H lab)]
  · simp only [wireL, winIdx, recOf, wireNum, if_true, cwAt_eq, show (0 : ℕ) ≠ 0 → False from fun h => h rfl]
    rw [posIn_of_getElem? oList_nodup (oList_state H s)]
  · simp only [wireL, winIdx, recOf, wireNum, cwAt_eq, show (1 : ℕ) ≠ 0 by omega, if_false, if_true]
    rw [posIn_oList_cell]; rfl
  · -- neighbours: decode the block
    by_cases hc : cLS M ≤ j
    · obtain ⟨hk, hi, hq⟩ := decode_cell (M := M) (H := H) hj hc
      rw [getD_of_getElem? hq]
      simp only [wireL, recOf, wireNum, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, if_false, hc, true_and]
      by_cases hcond : dep (NM M) ≤ cellI (cLS M) H j + r.val ∧ cellI (cLS M) H j + r.val - dep (NM M) < H
      · rw [dif_pos hcond, if_pos hcond, cwAt_eq, posIn_oList_cell, posIn_getElem ksC_nodup hk]; rfl
      · rw [dif_neg hcond, if_neg hcond]
    · have hq : ∃ q', (oList M H).getD j (.inl none) = q' ∧ (∀ k i b', q' ≠ .inr (.inr (k, i, b'))) := by
        by_cases hl : j < (labsC M).length
        · exact ⟨_, getD_of_getElem? (decode_label (H := H) hl), fun _ _ _ h => by cases h⟩
        · have hs : j - (labsC M).length < (stsC M).length := by unfold cLS at hc; omega
          exact ⟨_, getD_of_getElem? (decode_state (H := H) (by omega) hs), fun _ _ _ h => by cases h⟩
      obtain ⟨q', hq', hnc⟩ := hq
      rw [hq']
      simp only [recOf, wireNum, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, if_false, hc, false_and]
      rcases q' with lab | s | ⟨k, i, b'⟩
      · rfl
      · rfl
      · exact absurd rfl (hnc k i b')

end Recipe


/-! ### Numeric tags and the relabelling map -/

section TagNum
variable {M : Machine} {H : ℕ}

variable (M) in
noncomputable def TLab : List ℕ := (labsC M).map (fun l => posIn (tagList M) (.inl l))
variable (M) in
noncomputable def TSt : List ℕ := (stsC M).map (fun s => posIn (tagList M) (.inr (.inl s)))
variable (M) in
noncomputable def TCell : List ℕ := (ksC M).flatMap (fun k => [false, true].flatMap (fun b =>
  (List.finRange (2 * dep (NM M) + 2)).map (fun c => posIn (tagList M) (.inr (.inr (k, b, c))))))

variable (M) in
noncomputable def tagNum (H j : ℕ) : ℕ :=
  if j < (labsC M).length then (TLab M).getD j 0
  else if j < cLS M then (TSt M).getD (j - (labsC M).length) 0
  else (TCell M).getD ((cellK (cLS M) H j * 2 + cellB (cLS M) j) * (2 * dep (NM M) + 2) +
    min (cellI (cLS M) H j) (2 * dep (NM M) + 1)) 0

theorem tagNum_eq {j : ℕ} (hj : j < (oList M H).length) :
    posIn (tagList M) (tagOf ((oList M H).getD j (.inl none))) = tagNum M H j := by
  by_cases hl : j < (labsC M).length
  · rw [getD_of_getElem? (decode_label (H := H) hl), tagNum, if_pos hl, TLab, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hl]; rfl
  by_cases hc : cLS M ≤ j
  · obtain ⟨hk, hi, hq⟩ := decode_cell (M := M) (H := H) hj hc
    rw [getD_of_getElem? hq, tagNum, if_neg hl, if_neg (by omega), TCell, List.getD_eq_getElem?_getD]
    have hb : cellB (cLS M) j < 2 := Nat.mod_lt _ (by omega)
    have hmin : min (cellI (cLS M) H j) (2 * dep (NM M) + 1) < 2 * dep (NM M) + 2 := by omega
    rw [show (cellK (cLS M) H j * 2 + cellB (cLS M) j) * (2 * dep (NM M) + 2) + min (cellI (cLS M) H j) (2 * dep (NM M) + 1) =
        cellK (cLS M) H j * (2 * (2 * dep (NM M) + 2)) +
          (cellB (cLS M) j * (2 * dep (NM M) + 2) + min (cellI (cLS M) H j) (2 * dep (NM M) + 1)) by ring]
    rw [getElem?_flatMap_unif _ (2 * (2 * dep (NM M) + 2)) (fun k => by simp; ring) _ _ _ hk (by nlinarith)]
    rw [getElem?_flatMap_unif _ (2 * dep (NM M) + 2) (fun b => by simp) _ _ _ (by simpa using hb) hmin]
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hmin), List.getElem_finRange]
    simp only [Option.map_some, Option.getD_some]
    have hbb : [false, true][cellB (cLS M) j]'(by simpa using hb) = decide (cellB (cLS M) j = 1) := by
      interval_cases (cellB (cLS M) j) <;> rfl
    rw [hbb]; rfl
  · have hs : j - (labsC M).length < (stsC M).length := by unfold cLS at hc; omega
    rw [getD_of_getElem? (decode_state (H := H) (by omega) hs), tagNum, if_neg hl, if_pos (by omega), TSt,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hs]; rfl

variable (M) in
/-- The number of inputs of every block. -/
noncomputable def dU : ℕ := (locList M).length + (tagList M).length

variable (M) in
/-- **The numeric relabelling map** of block `j` of layer `t`. -/
noncomputable def rhoNum (n H K S t j w : ℕ) : ℕ :=
  if w < (locList M).length then wireNum M n H K S t j (((locList M).map recOf).getD w (0, 0, 0))
  else if w < dU M then (if tagNum M H j = w - (locList M).length then n + 1 else n)
  else w - dU M + (bAt n K S t + j * S)

theorem tmplMap_num (hdep : dep (NM M) ≤ H) (n t j : ℕ) (hj : j < (oList M H).length) (w : ℕ) :
    tmplMap (insU hdep (cwAt n t) n (n + 1) ((oList M H).getD j (.inl none)))
      (bAt n (oList M H).length (SU M) t + j * SU M) w =
    rhoNum M n H (oList M H).length (SU M) t j w := by
  have hlen := insU_length hdep (cwAt n t) n (n + 1) ((oList M H).getD j (.inl none))
  unfold tmplMap rhoNum
  rw [hlen, show (locList M).length + (tagList M).length = dU M from rfl]
  by_cases h1 : w < (locList M).length
  · rw [if_pos (by unfold dU; omega), if_pos h1, insU, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using h1), List.getElem?_map, List.getElem?_eq_getElem h1]
    simp only [Option.map_some, Option.getD_some]
    rw [wireL_num hdep n t j hj, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1]
    rfl
  · rw [if_neg h1]
    by_cases h2 : w < dU M
    · rw [if_pos h2, if_pos h2, insU, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h1)]
      simp only [List.length_map]
      have hw : w - (locList M).length < (tagList M).length := by unfold dU at h2; omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hw]
      simp only [Option.map_some, Option.getD_some]
      have htag := tagNum_eq (M := M) (H := H) hj
      by_cases he : (tagList M)[w - (locList M).length] = tagOf ((oList M H).getD j (.inl none))
      · rw [if_pos he, if_pos]
        rw [← htag, ← he, posIn_getElem (show (tagList M).Nodup from Finset.nodup_toList _) hw]
      · rw [if_neg he, if_neg]
        intro h'
        apply he
        have e := getElem_posIn (mem_tagList (tagOf ((oList M H).getD j (.inl none))))
        have hp : posIn (tagList M) (tagOf ((oList M H).getD j (.inl none))) = w - (locList M).length := htag.trans h'
        simp only [hp] at e
        exact e
    · rw [if_neg h2, if_neg h2]

end TagNum


/-! ### The description in explicit form -/

section Explicit
variable {M : Machine}

variable (M) in
/-- The template block. -/
noncomputable def tmpl : List Gate := dnf (List.range (dU M)) (Funi M) (dU M)

theorem layer_enc {H : ℕ} (hdep : dep (NM M) ≤ H) (n t : ℕ) :
    (layerU hdep (cwAt n t) n (n + 1) (bAt n (oList M H).length (SU M) t)).1.flatMap Gate.enc =
      (List.range (oList M H).length).flatMap (fun j => (tmpl M).flatMap
        (fun g => (Gate.relab (rhoNum M n H (oList M H).length (SU M) t j) g).enc)) := by
  rw [(layerU_closed hdep (cwAt n t) n (n + 1) _).1, List.flatMap_assoc]
  apply List.flatMap_congr
  intro j hj
  rw [List.mem_range] at hj
  have h := dnf_relab (insU hdep (cwAt n t) n (n + 1) ((oList M H).getD j (.inl none))) (Funi M)
    (bAt n (oList M H).length (SU M) t + j * SU M)
  rw [insU_length] at h
  rw [← h, List.flatMap_map, tmpl, dU]
  apply List.flatMap_congr; intro g _
  congr 2
  funext w
  exact tmplMap_num hdep n t j hj w

theorem list_eq_map_getD {α : Type} (l : List α) (d : α) : l = (List.range l.length).map (fun j => l.getD j d) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

variable (M) in
/-- **The explicit description** of the compiled circuit. -/
noncomputable def genEnc (n m T : ℕ) : List Bool :=
  encNat n ++ encNat (2 + (oList M (height M n m T)).length + T * ((oList M (height M n m T)).length * SU M)) ++
  ((Gate.const false).enc ++ (Gate.const true).enc ++
    (List.range (oList M (height M n m T)).length).flatMap
      (fun j => (initGate n ((oList M (height M n m T)).getD j (.inl none))).enc) ++
    (List.range T).flatMap (fun t => (List.range (oList M (height M n m T)).length).flatMap
      (fun j => (tmpl M).flatMap (fun g => (Gate.relab
        (rhoNum M n (height M n m T) (oList M (height M n m T)).length (SU M) t j) g).enc)))) ++
  encNat m ++ (List.range m).flatMap (fun i => encNat (cwPos n (oList M (height M n m T)).length (SU M) T
    (posCell (M := M) (height M n m T) (posIn (ksC M) M.output) i true)))

theorem circU_enc (n m T : ℕ) : (circU M n m T).enc = genEnc M n m T := by
  obtain ⟨-, -, hm, hlen, -⟩ := circU_spec (M := M) n m T
  have hdep := dep_le_height M n m T
  set H := height M n m T
  set K := (oList M H).length
  have hcw0 : (fun q : Idx M H => n + 2 + posIn (oList M H) q) = cwAt n 0 := by
    funext q; simp [cwAt, cwPos]
  have hb0 : n + 2 + K = bAt n K (SU M) 0 := by simp [bAt]
  have hLs := layersU_closed (M := M) hdep n T 0
  have hgates : (circU M n m T).gates = [.const false, .const true] ++ (oList M H).map (initGate n) ++
      (layersU hdep n (n + 1) T (cwAt n 0) (bAt n K (SU M) 0)).1 := by
    show _ ++ (layersU (dep_le_height M n m T) n (n + 1) T _ (n + 2 + K)).1 = _
    rw [hcw0, hb0]
  have houts : (circU M n m T).outs = (List.range m).map (fun i => cwPos n K (SU M) T
      (posCell (M := M) H (posIn (ksC M) M.output) i true)) := by
    show (List.range m).map (outWire M n m T (layersU (dep_le_height M n m T) n (n + 1) T _ (n + 2 + K)).2) = _
    rw [hcw0, hb0, hLs.2]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hiH : i < H := lt_of_lt_of_le hi (le_max_right _ _)
    simp only [outWire]
    rw [dif_pos hiH, cwAt_eq, posIn_oList_cell, Nat.zero_add]
  have hinit : ((oList M H).map (initGate n)).flatMap Gate.enc =
      (List.range K).flatMap (fun j => (initGate n ((oList M H).getD j (.inl none))).enc) := by
    conv_lhs => rw [list_eq_map_getD (oList M H) (.inl none)]
    rw [List.map_map, List.flatMap_map]; rfl
  have hlay : (List.flatMap (fun s => (layerU hdep (cwAt n (0 + s)) n (n + 1)
      (bAt n (oList M H).length (SU M) (0 + s))).1) (List.range T)).flatMap Gate.enc =
      (List.range T).flatMap (fun t => (List.range K).flatMap (fun j => (tmpl M).flatMap
        (fun g => (Gate.relab (rhoNum M n H K (SU M) t j) g).enc))) := by
    rw [List.flatMap_assoc]; apply List.flatMap_congr; intro s _; rw [Nat.zero_add, layer_enc hdep n s]
  unfold Circuit.enc genEnc
  rw [hlen, hm, hgates, houts, hLs.1]
  simp only [List.flatMap_append]
  rw [hinit, hlay]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, List.append_assoc]
  rfl

end Explicit

end PPADSIS.SubexpSIS.Compile


namespace PPADSIS.SubexpSIS.Compile
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open CircuitLowerBound.Tab Classical Turing

attribute [fun_prop] add_c sub_c mul_c div_c mod_c len_c encNat_c const_c app_c

section T
variable {α : Type} [Coding α]

@[fun_prop] theorem and_c {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  have : (fun x => decide (p x ∧ q x)) = fun x => (decide (p x) && decide (q x)) := by funext x; simp
  rw [this]; exact Poly.comp Poly.bool_and (Poly.pair hp hq)

example (n K S : α → ℕ) (hn : Poly n) (hK : Poly K) (hS : Poly S) (t p : α → ℕ) (ht : Poly t) (hp : Poly p) :
    Poly (fun x => cwPos (n x) (K x) (S x) (t x) (p x)) := by
  unfold cwPos
  fun_prop

end T


section More
variable {α β : Type} [Coding α] [Coding β]

@[fun_prop] theorem cons_c {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x :: g x) :=
  Poly.comp (f := fun x : β × List β => x.1 :: x.2) (g := fun x => (f x, g x)) Poly.list_cons (Poly.pair hf hg)
@[fun_prop] theorem nil_c : Poly (fun _ : α => ([] : List β)) := const_c []
@[fun_prop] theorem getD_cc [Inhabited β] (l : List β) (d : β) {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => l.getD (f x) d) := getD_c l d hf
@[fun_prop] theorem min_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => min (f x) (g x)) := by
  have : (fun x => min (f x) (g x)) = fun x => if f x ≤ g x then f x else g x := by funext x; split_ifs <;> omega
  rw [this]; exact Poly.ite_prop (Poly.nat_le_comp hf hg) hf hg
@[fun_prop] theorem max_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => max (f x) (g x)) := by
  have : (fun x => max (f x) (g x)) = fun x => if f x ≤ g x then g x else f x := by funext x; split_ifs <;> omega
  rw [this]; exact Poly.ite_prop (Poly.nat_le_comp hf hg) hg hf
@[fun_prop] theorem eqtrue_c {f : α → Bool} (hf : Poly f) : Poly (fun x => decide (f x = true)) := by
  simpa using hf
@[fun_prop] theorem fst_c {γ : Type} [Coding γ] {f : α → β × γ} (hf : Poly f) : Poly (fun x => (f x).1) :=
  Poly.comp Poly.fst hf
@[fun_prop] theorem snd_c {γ : Type} [Coding γ] {f : α → β × γ} (hf : Poly f) : Poly (fun x => (f x).2) :=
  Poly.comp Poly.snd hf

end More

/-! ### Numeric start gates and template triples -/

section Num
variable {M : Machine} {H : ℕ}

variable (M) in
noncomputable def LabInit : List Bool := (labsC M).map (fun l => decide (some M.main = l))
variable (M) in
noncomputable def StInit : List Bool := (stsC M).map (fun s => decide (M.initial = s))
variable (M) in
noncomputable def KIn : List Bool := (ksC M).map (fun k => decide (k = M.input))

variable (M) in
noncomputable def initEncNum (n H j : ℕ) : List Bool :=
  if j < (labsC M).length then [false, false, (LabInit M).getD j false]
  else if j < cLS M then [false, false, (StInit M).getD (j - (labsC M).length) false]
  else if (KIn M).getD (cellK (cLS M) H j) false = true ∧ cellI (cLS M) H j < n then
    (if cellB (cLS M) j = 1 then [true, false] ++ encNat (cellI (cLS M) H j) ++ encNat (cellI (cLS M) H j)
      else [false, false, true])
  else [false, false, false]

theorem initEnc_num (n : ℕ) {j : ℕ} (hj : j < (oList M H).length) :
    (initGate n ((oList M H).getD j (.inl none))).enc = initEncNum M n H j := by
  by_cases hl : j < (labsC M).length
  · rw [getD_of_getElem? (decode_label (H := H) hl), initEncNum, if_pos hl, LabInit, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hl]; rfl
  by_cases hc : cLS M ≤ j
  · obtain ⟨hk, hi, hq⟩ := decode_cell (M := M) (H := H) hj hc
    rw [getD_of_getElem? hq, initEncNum, if_neg hl, if_neg (by omega), KIn, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hk]
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq, initGate]
    split_ifs <;> simp_all [Gate.enc]
  · have hs : j - (labsC M).length < (stsC M).length := by unfold cLS at hc; omega
    rw [getD_of_getElem? (decode_state (H := H) (by omega) hs), initEncNum, if_neg hl, if_pos (by omega), StInit,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hs]; rfl

def gtrip : Gate → ℕ × ℕ × ℕ
  | .const b => (0, b.toNat, 0)
  | .not i => (1, i, 0)
  | .and i j => (2, i, j)
  | .or i j => (3, i, j)

def encTr (ρ : ℕ → ℕ) (tr : ℕ × ℕ × ℕ) : List Bool :=
  if tr.1 = 0 then [false, false, decide (tr.2.1 = 1)]
  else if tr.1 = 1 then [false, true] ++ encNat (ρ tr.2.1)
  else if tr.1 = 2 then [true, false] ++ encNat (ρ tr.2.1) ++ encNat (ρ tr.2.2)
  else [true, true] ++ encNat (ρ tr.2.1) ++ encNat (ρ tr.2.2)

theorem enc_relab (ρ : ℕ → ℕ) (g : Gate) : (Gate.relab ρ g).enc = encTr ρ (gtrip g) := by
  cases g with
  | const b => cases b <;> rfl
  | not i => rfl
  | and i j => simp [Gate.relab, gtrip, encTr, Gate.enc]
  | or i j => simp [Gate.relab, gtrip, encTr, Gate.enc]

variable (M) in
noncomputable def tmplTr : List (ℕ × ℕ × ℕ) := (tmpl M).map gtrip

end Num


/-! ### The generator over unary inputs -/

section Gen
variable (M : Machine) (p : Polynomial ℕ)

noncomputable def TL (u : List Unit × List Unit) : List Unit := List.replicate (p.eval u.1.length) ()
noncomputable def AL (u : List Unit × List Unit) : List Unit :=
  u.1 ++ (() :: TL p u).flatMap (fun _ => List.replicate (dep (NM M)) ())
noncomputable def HL (u : List Unit × List Unit) : List Unit :=
  if (AL M p u).length ≤ u.2.length then u.2 else AL M p u
noncomputable def KL (u : List Unit × List Unit) : List Unit :=
  List.replicate (cLS M) () ++ (List.replicate ((ksC M).length * 2) ()).flatMap (fun _ => HL M p u)

theorem HL_length (u : List Unit × List Unit) :
    (HL M p u).length = height M u.1.length u.2.length (p.eval u.1.length) := by
  have hA : (AL M p u).length = u.1.length + (p.eval u.1.length + 1) * dep (NM M) := by
    simp [AL, TL, List.length_flatMap, List.map_const', List.sum_replicate]; ring
  unfold HL height
  split_ifs with h
  · rw [hA] at h; omega
  · rw [hA] at h ⊢; omega

theorem KL_length (u : List Unit × List Unit) :
    (KL M p u).length = (oList M (height M u.1.length u.2.length (p.eval u.1.length))).length := by
  rw [oList_length, ← HL_length]
  simp [KL, List.length_flatMap, List.map_const', List.sum_replicate]; ring

/-- The relabelling map as a function of one tuple `((u, t), (j, w))`. -/
noncomputable def rhoT (x : ((List Unit × List Unit) × ℕ) × ℕ × ℕ) : ℕ :=
  rhoNum M x.1.1.1.length (HL M p x.1.1).length (KL M p x.1.1).length (SU M) x.1.2 x.2.1 x.2.2

/-- The relabelled template gates of block `j` of layer `t`, as a function of `(u, t, j)`. -/
noncomputable def blockEnc (x : (List Unit × List Unit) × ℕ × ℕ) : List Bool :=
  (tmplTr M).flatMap (fun tr => encTr (fun w => rhoT M p ((x.1, x.2.1), (x.2.2, w))) tr)

/-- The start gate of block `j`, as a function of `(u, j)`. -/
noncomputable def initT (x : (List Unit × List Unit) × ℕ) : List Bool :=
  initEncNum M x.1.1.length (HL M p x.1).length x.2

/-- The generator, written with explicit loop lists. -/
noncomputable def genL (u : List Unit × List Unit) : List Bool :=
  encNat u.1.length ++ encNat (2 + (KL M p u).length + (TL p u).length * ((KL M p u).length * SU M)) ++
  ([false, false, false] ++ [false, false, true] ++
    (List.range (KL M p u).length).flatMap (fun j => initT M p (u, j)) ++
    (List.range (TL p u).length).flatMap (fun t => (List.range (KL M p u).length).flatMap
      (fun j => blockEnc M p (u, t, j)))) ++
  encNat u.2.length ++ (List.range u.2.length).flatMap (fun i => encNat (cwPos u.1.length (KL M p u).length (SU M)
    (TL p u).length (posCell (M := M) (HL M p u).length (posIn (ksC M) M.output) i true)))

theorem genL_eq (u : List Unit × List Unit) :
    genL M p u = genEnc M u.1.length u.2.length (p.eval u.1.length) := by
  have hT : (TL p u).length = p.eval u.1.length := by simp [TL]
  have hinit : (List.range (KL M p u).length).flatMap (fun j => initT M p (u, j)) =
      (List.range (oList M (height M u.1.length u.2.length (p.eval u.1.length))).length).flatMap
        (fun j => (initGate u.1.length ((oList M (height M u.1.length u.2.length (p.eval u.1.length))).getD j
          (.inl none))).enc) := by
    rw [KL_length]
    apply List.flatMap_congr; intro j hj
    rw [List.mem_range] at hj
    rw [initT, HL_length]
    exact (initEnc_num _ hj).symm
  have hlay : (List.range (TL p u).length).flatMap (fun t => (List.range (KL M p u).length).flatMap
      (fun j => blockEnc M p (u, t, j))) =
      (List.range (p.eval u.1.length)).flatMap (fun t =>
        (List.range (oList M (height M u.1.length u.2.length (p.eval u.1.length))).length).flatMap
        (fun j => (tmpl M).flatMap (fun g => (Gate.relab (rhoNum M u.1.length (height M u.1.length u.2.length
          (p.eval u.1.length)) (oList M (height M u.1.length u.2.length (p.eval u.1.length))).length (SU M) t j) g).enc))) := by
    rw [hT, KL_length]
    apply List.flatMap_congr; intro t _
    apply List.flatMap_congr; intro j _
    rw [blockEnc, tmplTr, List.flatMap_map]
    apply List.flatMap_congr; intro g _
    rw [enc_relab]
    simp only [rhoT, HL_length, KL_length]
  unfold genL genEnc
  rw [hinit, hlay, hT, HL_length, KL_length]
  rfl

attribute [fun_prop] range_c rep_len_c

theorem genL_poly : Poly (genL M p) := by
  have hTL : Poly (TL p) := by
    unfold TL; exact rep_peval_c p (f := Prod.fst) Poly.fst
  have hAL : Poly (AL M p) := by
    unfold AL
    refine app_c Poly.fst ?_
    exact Poly.list_flatMap (f := fun _ (_ : Unit) => List.replicate (dep (NM M)) ()) (as := fun u => () :: TL p u)
      (const_c _) (cons_c (const_c ()) hTL)
  have hHL : Poly (HL M p) := by
    unfold HL
    exact Poly.ite_prop (Poly.nat_le_comp (len_c hAL) (len_c Poly.snd)) Poly.snd hAL
  have hKL : Poly (KL M p) := by
    unfold KL
    refine app_c (const_c _) ?_
    exact Poly.list_flatMap (f := fun u (_ : Unit) => HL M p u) (as := fun _ => List.replicate ((ksC M).length * 2) ())
      (Poly.comp (f := HL M p) (g := Prod.fst) hHL Poly.fst) (const_c _)
  have hrho : Poly (rhoT M p) := by
    unfold rhoT rhoNum wireNum tagNum cellK cellI cellB bAt cwPos
    fun_prop
  have hblock : Poly (blockEnc M p) := by
    unfold blockEnc encTr
    fun_prop
  have hinit : Poly (initT M p) := by
    unfold initT initEncNum cellK cellI cellB
    fun_prop
  unfold genL posCell cwPos
  fun_prop

end Gen


/-! ### The uniform compiler -/

/-- **Uniform compilation of polynomial-time word functions into polynomial-size circuits.** For
every library program computing `f` there are circuits `C n m` (with `n` inputs and `m` outputs)
such that the description of `C n m` is computable in polynomial time from `(1^n, 1^m)`, and each
`C n m` is well formed, of size at most `(n + m + 2)^c`, and agrees with `f` on every `n`-bit
input whose output has length `m`. -/
theorem compile_uniform {f : List Bool → List Bool} (P : OAI.MetricKMedian.Binary.PolyProgram id id f) :
    Poly (fun u : List Unit × List Unit =>
      (circU P.machine u.1.length u.2.length (P.time.eval u.1.length)).enc) ∧
    ∃ c : ℕ, ∀ n m : ℕ,
      (circU P.machine n m (P.time.eval n)).WF ∧ (circU P.machine n m (P.time.eval n)).nIn = n ∧
      (circU P.machine n m (P.time.eval n)).outs.length = m ∧
      (circU P.machine n m (P.time.eval n)).size ≤ (n + m + 2) ^ c ∧
      ∀ x, x.length = n → (f x).length = m → (circU P.machine n m (P.time.eval n)).eval x = f x := by
  set M := P.machine
  refine ⟨?_, ?_⟩
  · have h := genL_poly M P.time
    have e : (fun u : List Unit × List Unit => (circU M u.1.length u.2.length (P.time.eval u.1.length)).enc) =
        genL M P.time := by
      funext u; rw [genL_eq, circU_enc]
    rw [e]; exact h
  · obtain ⟨c0, hc0⟩ := poly_bound P.time
    set E := cLS M + (ksC M).length + dep (NM M) + SU M + 1 with hE
    refine ⟨2 * c0 + 4 * E + 12, fun n m => ?_⟩
    obtain ⟨hwf, hn, hm, hlen, hcorr⟩ := circU_spec (M := M) n m (P.time.eval n)
    refine ⟨hwf, hn, hm, ?_, fun x hx hfx => hcorr x (f x) hx hfx ?_⟩
    · set X := n + m + 2
      have hX : 2 ≤ X := by omega
      have hX1 : 1 ≤ X := by omega
      set T := P.time.eval n
      have hT : T ≤ X ^ c0 := (hc0 n).trans (Nat.pow_le_pow_left (by omega) _)
      have hT1 : T + 1 ≤ X ^ (c0 + 1) := add_le_pow hX hT (Nat.one_le_pow _ _ (by omega))
      have hEX : E ≤ X ^ E := le_pow_self' E X hX
      have hd : dep (NM M) ≤ X ^ E := le_trans (by omega) hEX
      have hS : SU M ≤ X ^ E := le_trans (by omega) hEX
      have hc : cLS M ≤ X ^ E := le_trans (by omega) hEX
      have hk : (ksC M).length ≤ X ^ E := le_trans (by omega) hEX
      have hXp : ∀ q, 1 ≤ q → X ≤ X ^ q := fun q hq => by simpa using pow_mono' hX1 hq
      have hH : height M n m T ≤ X ^ (c0 + E + 3) := by
        have h1 : (T + 1) * dep (NM M) ≤ X ^ (c0 + 1 + E) := mul_le_pow hT1 hd
        have h2 : n + (T + 1) * dep (NM M) ≤ X ^ (c0 + 1 + E + 1) :=
          add_le_pow hX ((show n ≤ X by omega).trans (hXp _ (by omega))) h1
        have h3 : m ≤ X ^ (c0 + 1 + E + 1) := (show m ≤ X by omega).trans (hXp _ (by omega))
        unfold height
        exact (max_le h2 h3).trans (pow_mono' hX1 (by omega))
      have hK : (oList M (height M n m T)).length ≤ X ^ (c0 + 2 * E + 6) := by
        rw [oList_length]
        have h1 : 2 * height M n m T ≤ X ^ (1 + (c0 + E + 3)) := mul_le_pow (by simpa using hX) hH
        have h2 : (ksC M).length * (2 * height M n m T) ≤ X ^ (E + (1 + (c0 + E + 3))) := mul_le_pow hk h1
        have h3 := add_le_pow hX (hc.trans (pow_mono' hX1 (show E ≤ E + (1 + (c0 + E + 3)) by omega))) h2
        exact h3.trans (pow_mono' hX1 (by omega))
      have hKS : (oList M (height M n m T)).length * SU M ≤ X ^ (c0 + 2 * E + 6 + E) := mul_le_pow hK hS
      have hTKS : T * ((oList M (height M n m T)).length * SU M) ≤ X ^ (c0 + (c0 + 2 * E + 6 + E)) := mul_le_pow hT hKS
      have hbig : ∀ q, q ≤ 2 * c0 + 4 * E + 10 → X ^ q ≤ X ^ (2 * c0 + 4 * E + 10) := fun q hq => pow_mono' hX1 hq
      have hsum : n + (2 + (oList M (height M n m T)).length + T * ((oList M (height M n m T)).length * SU M)) ≤
          X ^ (2 * c0 + 4 * E + 12) := by
        have a1 : n + 2 ≤ X ^ (2 * c0 + 4 * E + 10) := (show n + 2 ≤ X by omega).trans (hXp _ (by omega))
        have a2 := hK.trans (hbig _ (by omega))
        have a3 := hTKS.trans (hbig _ (by omega))
        have b1 := add_le_pow hX a1 a2
        have b2 := add_le_pow (p := 2 * c0 + 4 * E + 10 + 1) hX b1
          (a3.trans (pow_mono' hX1 (show 2 * c0 + 4 * E + 10 ≤ 2 * c0 + 4 * E + 10 + 1 by omega)))
        calc n + (2 + (oList M (height M n m T)).length + T * ((oList M (height M n m T)).length * SU M))
            = (n + 2 + (oList M (height M n m T)).length) + T * ((oList M (height M n m T)).length * SU M) := by ring
          _ ≤ X ^ (2 * c0 + 4 * E + 10 + 1 + 1) := b2
          _ = X ^ (2 * c0 + 4 * E + 12) := by ring_nf
      unfold Circuit.size
      rw [hn, hlen]; exact hsum
    · have h := P.outputs x
      simp only [id_eq, hx] at h
      exact h

end PPADSIS.SubexpSIS.Compile


theorem solution {f : List Bool → List Bool} (P : OAI.MetricKMedian.Binary.PolyProgram id id f) :
    ∃ C : ℕ → ℕ → PPADSIS.SubexpSIS.Circuit,
      OAI.MetricKMedian.Binary.Automatic.Poly
        (fun u : List Unit × List Unit => (C u.1.length u.2.length).enc) ∧
      ∃ c : ℕ, ∀ n m : ℕ, (C n m).WF ∧ (C n m).nIn = n ∧ (C n m).outs.length = m ∧
        (C n m).size ≤ (n + m + 2) ^ c ∧
        ∀ x : List Bool, x.length = n → (f x).length = m → (C n m).eval x = f x :=
  ⟨fun n m => PPADSIS.SubexpSIS.Compile.circU P.machine n m (P.time.eval n),
    PPADSIS.SubexpSIS.Compile.compile_uniform P⟩
