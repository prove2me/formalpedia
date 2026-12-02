-- Prove2me | solution 1 for PPADSIS.SubexpSIS.corollary_4_8_flag
-- status  : ACCEPTED   (prove)
-- author  : @arka
-- created : 2026-12-01T23:28:20.922954+00:00
-- url     : https://prove2.me/submissions/b60f18cf-a113-4bfb-a6e4-7d52eff9edc5

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_93.hex_2f.Def_CircuitLowerBound_Tab_Frame
import Theorems.hex_fc.hex_b4.Thm_CircuitLowerBound_Tab_stay_eq
import Theorems.hex_54.hex_ee.Thm_CircuitLowerBound_Tab_ops_le_dep
import Definitions.hex_aa.hex_7d.Def_PPADSIS_SubexpSIS_Circuit
import Theorems.hex_32.hex_24.Thm_CircuitLowerBound_Tab_stay_of_evals
import Theorems.hex_91.hex_55.Thm_CircuitLowerBound_Tab_one_le_dep
import Definitions.hex_26.hex_7d.Def_PPADSIS_SubexpSIS_Pebbling
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Definitions.hex_9f.hex_65.Def_PPADSIS_SubexpSIS_RSVL
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
import Definitions.hex_9a.hex_1c.Def_PPADSIS_SubexpSIS_Algorithms
import Theorems.hex_5d.hex_61.Thm_PPADSIS_SubexpSIS_Compile_uniform_circuits
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_f1.hex_55.Def_PPADSIS_SubexpSIS_KarpReduction
import Definitions.hex_a3.hex_8f.Def_PPADSIS_SubexpSIS_UUSNARG
import Definitions.hex_b7.hex_41.Def_PPADSIS_SubexpSIS_TreePuzzle
import Theorems.hex_92.hex_35.Thm_PPADSIS_SubexpSIS_lemma_4_2
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_b4.hex_3c.Def_PPADSIS_SubexpSIS_EOML
import Theorems.hex_91.hex_30.Thm_PPADSIS_SubexpSIS_theorem_3_3

/-! ## Part: Solutions.Compile_blocks -/
section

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

end


/-! ## Part: Solutions.Compile_layer -/
section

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

end


/-! ## Part: Solutions.GC_enc -/
section

/-! # Compiling arbitrary `FinTM2` machines: allowed symbols and cell encoding -/

namespace PPADSIS.SubexpSIS.GC
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.Compile

/-! ### Symbols a statement can push -/

def PS {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ PS q
  | .peek _ _ q => PS q
  | .pop _ _ q => PS q
  | .load _ q => PS q
  | .branch _ q₁ q₂ => PS q₁ ∪ PS q₂
  | .goto _ => ∅
  | .halt => ∅

theorem PS_finite {K : Type} {Γ : K → Type} {Λ σ : Type} [Finite σ] :
    ∀ q : TM2.Stmt Γ Λ σ, (PS q).Finite
  | .push k f q => (Set.finite_range _).union (PS_finite q)
  | .peek _ _ q => PS_finite q
  | .pop _ _ q => PS_finite q
  | .load _ q => PS_finite q
  | .branch _ q₁ q₂ => (PS_finite q₁).union (PS_finite q₂)
  | .goto _ => Set.finite_empty
  | .halt => Set.finite_empty

section A
variable (N : TM2ComputableAux Bool Bool)

/-- The symbols that can ever be on a stack: pushed ones and input symbols. -/
def Allowed : Set (Σ k, N.tm.Γ k) :=
  (⋃ l, PS (N.tm.m l)) ∪ Set.range (fun a : N.tm.Γ N.tm.k₀ => (⟨N.tm.k₀, a⟩ : Σ k, N.tm.Γ k))

theorem allowed_finite : (Allowed N).Finite := by
  have := N.tm.ΛFin; have := N.tm.σFin; have := N.tm.Γk₀Fin
  exact (Set.finite_iUnion (fun l => PS_finite (N.tm.m l))).union (Set.finite_range _)

/-- The allowed symbols of stack `k`. -/
def Sym (k : N.tm.K) : Type := {a : N.tm.Γ k // (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N}

instance (k : N.tm.K) : Finite (Sym N k) := by
  unfold Sym
  have : ((fun a : N.tm.Γ k => (⟨k, a⟩ : Σ k, N.tm.Γ k)) ⁻¹' Allowed N).Finite :=
    (allowed_finite N).preimage (fun a _ b _ h => by simpa using h)
  exact this.to_subtype

noncomputable instance (k : N.tm.K) : Fintype (Sym N k) := Fintype.ofFinite _

/-- Every stack symbol of `c` is allowed. -/
def Good (c : N.tm.Cfg) : Prop := ∀ k, ∀ a ∈ c.stk k, (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N

theorem stepAux_good : ∀ (q : TM2.Stmt N.tm.Γ N.tm.Λ N.tm.σ) (v : N.tm.σ) (S : ∀ k, List (N.tm.Γ k)),
    PS q ⊆ Allowed N → (∀ k, ∀ a ∈ S k, (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N) →
    Good N (TM2.stepAux q v S) := by
  intro q
  induction q with
  | push k' f q ih =>
    intro v S hq hS
    apply ih v _ (fun x hx => hq (Or.inr hx))
    intro k a ha
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hq (Or.inl ⟨v, rfl⟩)
      · exact hS k a ha
    · rw [Function.update_of_ne h] at ha; exact hS k a ha
  | peek k' f q ih => intro v S hq hS; exact ih _ S hq hS
  | pop k' f q ih =>
    intro v S hq hS
    apply ih _ _ hq
    intro k a ha
    by_cases h : k = k'
    · subst h; simp only [Function.update_self] at ha; exact hS k a (List.mem_of_mem_tail ha)
    · rw [Function.update_of_ne h] at ha; exact hS k a ha
  | load a q ih => intro v S hq hS; exact ih _ S hq hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S hq hS
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ v S (fun x hx => hq (Or.inr hx)) hS
    · exact ih₁ v S (fun x hx => hq (Or.inl hx)) hS
  | goto f => intro v S _ hS; exact hS
  | halt => intro v S _ hS; exact hS

theorem stay_good (c : N.tm.Cfg) (hc : Good N c) : Good N (stay N c) := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => exact hc
  | some l =>
    show Good N (TM2.stepAux (N.tm.m l) v S)
    exact stepAux_good N _ v S (fun x hx => Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩)) hc

theorem iter_good (c : N.tm.Cfg) (hc : Good N c) : ∀ t, Good N ((stay N)^[t] c)
  | 0 => hc
  | t + 1 => by rw [Function.iterate_succ_apply']; exact stay_good N _ (iter_good c hc t)

theorem init_stk (s : List (N.tm.Γ N.tm.k₀)) (k : N.tm.K) :
    (∃ h : k = N.tm.k₀, HEq ((initList N.tm s).stk k) s) ∨ ((initList N.tm s).stk k = [] ∧ k ≠ N.tm.k₀) := by
  by_cases h : k = N.tm.k₀
  · subst h; left; refine ⟨rfl, ?_⟩; simp [initList]
  · right; refine ⟨?_, h⟩; simp [initList, h]

theorem init_good (s : List (N.tm.Γ N.tm.k₀)) : Good N (initList N.tm s) := by
  intro k a ha
  rcases init_stk N s k with ⟨rfl, h⟩ | ⟨h, -⟩
  · exact Or.inr ⟨a, rfl⟩
  · rw [h] at ha; simp at ha

end A


/-! ### Bit positions of a configuration -/

section E
variable (N : TM2ComputableAux Bool Bool) (H : ℕ)

/-- Label (one-hot, with `none`), state (one-hot), and for each stack and height `< H` a one-hot
code of the cell's content (`none` = empty, or an allowed symbol). -/
abbrev Idx := Option N.tm.Λ ⊕ N.tm.σ ⊕ (Σ k : N.tm.K, Fin H × Option (Sym N k))

noncomputable instance : Fintype (Idx N H) := by
  have := N.tm.ΛFin; have := N.tm.σFin; have := N.tm.kFin
  infer_instance

variable {N H}

noncomputable def encBit (c : N.tm.Cfg) : Idx N H → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr ⟨k, i, g⟩) => decide ((c.stk k)[i.val]? = g.map Subtype.val)

noncomputable def cellR (ρ : Idx N H → Bool) (k : N.tm.K) (i : Fin H) : Option (N.tm.Γ k) :=
  if h : ∃ a : Sym N k, ρ (.inr (.inr ⟨k, i, some a⟩)) = true then some (Classical.choose h).val else none

noncomputable def labR (ρ : Idx N H → Bool) : Option N.tm.Λ :=
  if h : ∃ l, ρ (.inl l) = true then Classical.choose h else none

noncomputable def staR (ρ : Idx N H → Bool) : N.tm.σ :=
  if h : ∃ s, ρ (.inr (.inl s)) = true then Classical.choose h else N.tm.initialState

noncomputable def caseR (hdep : dep N ≤ H) (ρ : Idx N H → Bool) : Case N :=
  (labR ρ, staR ρ, fun k j => cellR ρ k ⟨j.val, by omega⟩)

/-- The predicted bit `p` of the next configuration. -/
noncomputable def G (hdep : dep N ≤ H) (p : Idx N H) (ρ : Idx N H → Bool) : Bool :=
  match p with
  | .inl l => decide ((nxt N (caseR hdep ρ)).l = l)
  | .inr (.inl s) => decide ((nxt N (caseR hdep ρ)).var = s)
  | .inr (.inr ⟨k, i, g⟩) =>
    let seg := (nxt N (caseR hdep ρ)).stk k
    let cell : Option (N.tm.Γ k) := if i.val < seg.length then seg[i.val]? else
      (if h : i.val - seg.length + dep N < H then cellR ρ k ⟨_, h⟩ else none)
    decide (cell = g.map Subtype.val)

noncomputable def isWin : Idx N H → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr ⟨_, i, _⟩) => decide (i.val < dep N)

noncomputable def isNbr : Idx N H → Idx N H → Bool
  | .inr (.inr ⟨k, i, _⟩), .inr (.inr ⟨k', j, _⟩) =>
    decide (k' = k) && decide (i.val ≤ j.val + dep N) && decide (j.val ≤ i.val + dep N)
  | _, _ => false

theorem cellR_enc (c : N.tm.Cfg) (hc : Good N c) (ρ : Idx N H → Bool) (k : N.tm.K) (i : Fin H)
    (h : ∀ g : Option (Sym N k), ρ (.inr (.inr ⟨k, i, g⟩)) = encBit c (.inr (.inr ⟨k, i, g⟩))) :
    cellR ρ k i = (c.stk k)[i.val]? := by
  unfold cellR
  cases hci : (c.stk k)[i.val]? with
  | none =>
    rw [dif_neg]
    rintro ⟨a, ha⟩
    rw [h, encBit, hci] at ha
    have : (none : Option (N.tm.Γ k)) = some a.val := of_decide_eq_true ha
    exact absurd this (by simp)
  | some a =>
    have hmem : a ∈ c.stk k := List.mem_of_getElem? hci
    have hex : ∃ b : Sym N k, ρ (.inr (.inr ⟨k, i, some b⟩)) = true :=
      ⟨⟨a, hc k a hmem⟩, by rw [h, encBit, hci]; exact decide_eq_true rfl⟩
    rw [dif_pos hex]
    have hs := Classical.choose_spec hex
    rw [h, encBit, hci] at hs
    have hs' : some a = some (Classical.choose hex).val := of_decide_eq_true hs
    rw [Option.some.inj hs']

theorem caseR_eq (hdep : dep N ≤ H) (c : N.tm.Cfg) (hc : Good N c) (ρ : Idx N H → Bool)
    (hρ : ∀ q, isWin q = true → ρ q = encBit c q) : caseR hdep ρ = caseOf N c := by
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
  exact cellR_enc c hc ρ k ⟨j.val, by omega⟩ (fun g => hρ _ (by simp [isWin]))

theorem G_correct (hdep : dep N ≤ H) (c : N.tm.Cfg) (hgood : Good N c) (hc : ∀ k, (c.stk k).length ≤ H)
    (p : Idx N H) (ρ : Idx N H → Bool)
    (hρ : ∀ q, (isWin q || isNbr p q) = true → ρ q = encBit c q) :
    G hdep p ρ = encBit (stay N c) p := by
  have hcase := caseR_eq hdep c hgood ρ (fun q hq => hρ q (by simp [hq]))
  have hst := stay_eq N c
  rcases p with l | s | ⟨k, i, g⟩
  · simp only [G, hcase, encBit, hst]
  · simp only [G, hcase, encBit, hst]
  · simp only [G, hcase]
    have hlen := nxt_len N (caseOf N c) k
    set seg := (nxt N (caseOf N c)).stk k with hseg
    have hcell : ((stay N c).stk k)[i.val]? =
        if i.val < seg.length then seg[i.val]? else (c.stk k)[i.val - seg.length + dep N]? := by
      rw [hst]
      simp only
      rw [← hseg]
      split_ifs with h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
        congr 1; omega
    have hcell' : (if i.val < seg.length then seg[i.val]? else
        (if h : i.val - seg.length + dep N < H then cellR ρ k ⟨_, h⟩ else none)) =
        ((stay N c).stk k)[i.val]? := by
      rw [hcell]
      by_cases h1 : i.val < seg.length
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i.val - seg.length + dep N < H
        · simp only [h2, ↓reduceDIte]
          apply cellR_enc c hgood
          intro g'
          apply hρ; simp [isNbr]; omega
        · simp only [h2, ↓reduceDIte]; symm
          exact List.getElem?_eq_none (by have := hc k; omega)
    simp only [encBit]
    rw [hseg] at hcell'
    exact congrArg (fun o : Option (N.tm.Γ k) => decide (o = g.map Subtype.val)) hcell'

end E

end PPADSIS.SubexpSIS.GC

end


/-! ## Part: Solutions.GC_layer -/
section

/-! # Compiling arbitrary `FinTM2` machines: one step as a layer of gates -/

namespace PPADSIS.SubexpSIS.GC
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.Compile

section Layer
variable {N : TM2ComputableAux Bool Bool} {H : ℕ}

noncomputable def idxList (N : TM2ComputableAux Bool Bool) (H : ℕ) : List (Idx N H) := (Finset.univ : Finset (Idx N H)).toList

theorem mem_idxList (q : Idx N H) : q ∈ idxList N H := by simp [idxList]
theorem idxList_nodup : (idxList N H).Nodup := Finset.nodup_toList _

/-- The input positions of output bit `p`. -/
noncomputable def ins (p : Idx N H) : List (Idx N H) :=
  (idxList N H).filter (fun q => isWin q || isNbr p q)

/-- Position of `q` in `l` (by `findIdx`, avoiding `BEq` instances). -/
noncomputable def layerFs (hdep : dep N ≤ H) (cw : Idx N H → ℕ) :
    List (List ℕ × (List Bool → Bool)) :=
  (idxList N H).map (fun p => ((ins p).map cw, fun bits => G hdep p (look (ins p) bits)))

noncomputable def layer (hdep : dep N ≤ H) (cw : Idx N H → ℕ) (b : ℕ) : List Gate × List ℕ :=
  par (layerFs hdep cw) b

noncomputable def newCw (hdep : dep N ≤ H) (cw : Idx N H → ℕ) (b : ℕ) : Idx N H → ℕ :=
  fun q => (layer hdep cw b).2.getD (posIn (idxList N H) q) 0

theorem layer_spec (hdep : dep N ≤ H) (cw : Idx N H → ℕ) (b : ℕ) (x : List Bool) (c : N.tm.Cfg)
    (hx : x.length = b) (hcw : ∀ q, cw q < b) (hval : ∀ q, x.getD (cw q) false = encBit c q)
    (hgood : Good N c) (hc : ∀ k, (c.stk k).length ≤ H) :
    (∀ q, (run (layer hdep cw b).1 x).getD (newCw hdep cw b q) false = encBit (stay N c) q) ∧
    (∀ q, b ≤ newCw hdep cw b q ∧ newCw hdep cw b q < b + (layer hdep cw b).1.length) ∧
    GWF (layer hdep cw b).1 b ∧ Function.Injective (newCw hdep cw b) := by
  obtain ⟨hl, hwf, hrange, hpw, hv⟩ := par_spec (layerFs hdep cw) x b hx (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
    exact hcw q)
  have hlen : (layer hdep cw b).2.length = (idxList N H).length := by
    simpa [layer, layerFs] using hl
  have hj : ∀ q, posIn (idxList N H) q < (layer hdep cw b).2.length := fun q => by
    rw [hlen]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, newCw hdep cw b q ∈ (layer hdep cw b).2 := fun q => by
    simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => hrange _ (hmem q), hwf, ?_⟩
  · intro q
    have hjq : posIn (idxList N H) q < (layerFs hdep cw).length := by
      simpa [layerFs] using posIn_lt (mem_idxList q)
    have := hv _ hjq
    rw [show newCw hdep cw b q = (par (layerFs hdep cw) b).2.getD (posIn (idxList N H) q) 0 from rfl,
      show (layer hdep cw b).1 = (par (layerFs hdep cw) b).1 from rfl, this]
    simp only [layerFs, List.getElem_map, getElem_posIn (mem_idxList q), List.map_map]
    apply G_correct hdep c hgood hc q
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
noncomputable def layers (hdep : dep N ≤ H) : ℕ → (Idx N H → ℕ) → ℕ → List Gate × (Idx N H → ℕ)
  | 0, cw, _ => ([], cw)
  | t + 1, cw, b =>
    ((layer hdep cw b).1 ++ (layers hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)).1,
      (layers hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)).2)

/-- **T steps of the machine as `T` layers.** -/
theorem layers_spec (hdep : dep N ≤ H) : ∀ (t : ℕ) (cw : Idx N H → ℕ) (b : ℕ) (x : List Bool) (c : N.tm.Cfg),
    x.length = b → (∀ q, cw q < b) → (∀ q, x.getD (cw q) false = encBit c q) → Good N c →
    (∀ s ≤ t, ∀ k, (((stay N)^[s] c).stk k).length ≤ H) →
    (∀ q, (run (layers hdep t cw b).1 x).getD ((layers hdep t cw b).2 q) false =
      encBit ((stay N)^[t] c) q) ∧
    (∀ q, (layers hdep t cw b).2 q < b + (layers hdep t cw b).1.length) ∧
    GWF (layers hdep t cw b).1 b
  | 0, cw, b, x, c, hx, hcw, hval, _, _ => by
    refine ⟨fun q => by simpa [layers, run_nil] using hval q, fun q => by simp [layers, hcw], gwf_nil _⟩
  | t + 1, cw, b, x, c, hx, hcw, hval, hg, hc => by
    obtain ⟨hv1, hr1, hw1, -⟩ := layer_spec hdep cw b x c hx hcw hval hg (hc 0 (by omega))
    set x1 := run (layer hdep cw b).1 x with hx1
    have hx1len : x1.length = b + (layer hdep cw b).1.length := by rw [hx1, run_length, hx]
    obtain ⟨hv, hr, hw⟩ := layers_spec hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length) x1 (stay N c)
      hx1len (fun q => (hr1 q).2) hv1 (stay_good N c hg)
      (fun s hs k => by have := hc (s + 1) (by omega) k; rwa [Function.iterate_succ_apply] at this)
    refine ⟨fun q => ?_, fun q => ?_, gwf_append hw1 hw⟩
    · simp only [layers, run_append]
      rw [hv q, ← Function.iterate_succ_apply]
    · have := hr q; simp only [layers, List.length_append]; omega

end Layer

end PPADSIS.SubexpSIS.GC

end


/-! ## Part: Solutions.Compile_main -/
section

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

end


/-! ## Part: Solutions.GC_main -/
section

/-! # Compiling arbitrary `FinTM2` machines with padded inputs and outputs -/

namespace PPADSIS.SubexpSIS.GC
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.Compile

variable {N : TM2ComputableAux Bool Bool}

/-! ### Runs -/

theorem stay_len (c : N.tm.Cfg) (k : N.tm.K) :
    ((stay N c).stk k).length ≤ max (c.stk k).length (dep N) + dep N := by
  rw [stay_eq]
  simp only [List.length_append, List.length_drop]
  have := nxt_len N (caseOf N c) k
  omega

theorem iter_len (c : N.tm.Cfg) (k : N.tm.K) : ∀ s : ℕ,
    (((stay N)^[s] c).stk k).length ≤ max (c.stk k).length (dep N) + s * dep N
  | 0 => by simp
  | s + 1 => by
    rw [Function.iterate_succ_apply']
    have h1 := stay_len ((stay N)^[s] c) k
    have h2 := iter_len c k s
    have : max (((stay N)^[s] c).stk k).length (dep N) ≤ max (c.stk k).length (dep N) + s * dep N := by
      apply max_le h2; omega
    nlinarith

theorem stay_halted (c : N.tm.Cfg) (h : c.l = none) : stay N c = c := by
  rcases c with ⟨l, v, S⟩
  simp only at h; subst h
  rfl

theorem iter_halted (c : N.tm.Cfg) (h : c.l = none) : ∀ j, (stay N)^[j] c = c
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply, stay_halted c h, iter_halted c h j]

theorem iter_of_evalsTo {c₀ c : N.tm.Cfg} {T : ℕ}
    (h : StateTransition.EvalsToInTime N.tm.step c₀ (some c) T) (hc : c.l = none) :
    (stay N)^[T] c₀ = c := by
  have h1 := stay_of_evals N h.steps h.evals_in_steps
  have : T = (T - h.steps) + h.steps := by have := h.steps_le_m; omega
  rw [this, Function.iterate_add_apply, h1, iter_halted c hc]

/-! ### Padded words -/

/-- A word of length at most `n` as `n` (present, bit) pairs. -/
def pad (n : ℕ) (w : List Bool) : List Bool := (List.range n).flatMap (fun i => [decide (i < w.length), w.getD i false])

theorem pad_length (n : ℕ) (w : List Bool) : (pad n w).length = 2 * n := by
  simp [pad, List.length_flatMap, List.sum_replicate]; ring

theorem fm2_get (f : ℕ → Bool × Bool) : ∀ (n i : ℕ), i < n →
    ((List.range n).flatMap (fun i => [(f i).1, (f i).2]))[2 * i]? = some (f i).1 ∧
    ((List.range n).flatMap (fun i => [(f i).1, (f i).2]))[2 * i + 1]? = some (f i).2
  | 0, i, h => absurd h (by omega)
  | n + 1, i, h => by
    have hlen : ((List.range n).flatMap (fun i => [(f i).1, (f i).2])).length = 2 * n := by
      simp [List.length_flatMap, List.sum_replicate]; ring
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge i n with hi | hi
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact fm2_get f n i hi
    · have : i = n := by omega
      subst this
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      simp

theorem pad_get (n : ℕ) (w : List Bool) (i : ℕ) (hi : i < n) :
    (pad n w).getD (2 * i) false = decide (i < w.length) ∧ (pad n w).getD (2 * i + 1) false = w.getD i false := by
  have := fm2_get (fun i => (decide (i < w.length), w.getD i false)) n i hi
  unfold pad
  simp only [List.getD_eq_getElem?_getD] at this ⊢
  rw [this.1, this.2]; simp

/-! ### The start block -/

/-- A word whose `i`-th letter is `val` if `pres`, and which has no `i`-th letter otherwise. -/
def wd (i : ℕ) (pres val : Bool) : List Bool := List.replicate i false ++ (if pres then [val] else [])

theorem wd_get (i : ℕ) (pres val : Bool) : (wd i pres val)[i]? = if pres then some val else none := by
  unfold wd; cases pres <;> simp [List.getElem?_append_right]

theorem init_cell_congr (s s' : List (N.tm.Γ N.tm.k₀)) (k : N.tm.K) (i : ℕ) (h : s[i]? = s'[i]?) :
    ((initList N.tm s).stk k)[i]? = ((initList N.tm s').stk k)[i]? := by
  by_cases hk : k = N.tm.k₀
  · subst hk; simpa [initList] using h
  · simp [initList, hk]

theorem encBit_init_congr {H : ℕ} (s s' : List (N.tm.Γ N.tm.k₀)) (q : Idx N H)
    (h : ∀ k (i : Fin H) g, q = .inr (.inr ⟨k, i, g⟩) → s[i.val]? = s'[i.val]?) :
    encBit (initList N.tm s) q = encBit (initList N.tm s') q := by
  rcases q with l | v | ⟨k, i, g⟩
  · rfl
  · rfl
  · simp only [encBit]; rw [init_cell_congr s s' k i.val (h k i g rfl)]

noncomputable def initF (n : ℕ) {H : ℕ} (q : Idx N H) : List ℕ × (List Bool → Bool) :=
  match q with
  | .inr (.inr ⟨_, i, _⟩) =>
    if i.val < n then ([2 * i.val, 2 * i.val + 1], fun bits =>
      encBit (initList N.tm ((wd i.val (bits.getD 0 false) (bits.getD 1 false)).map N.inputAlphabet.invFun)) q)
    else ([], fun _ => encBit (initList N.tm []) q)
  | _ => ([], fun _ => encBit (initList N.tm []) q)

theorem initF_spec (n H : ℕ) (w : List Bool) (hw : w.length ≤ n) (q : Idx N H) :
    (initF n q).2 ((initF n q).1.map (fun i => (pad n w).getD i false)) =
      encBit (initList N.tm (w.map N.inputAlphabet.invFun)) q := by
  rcases q with l | v | ⟨k, i, g⟩
  · rfl
  · rfl
  · simp only [initF]
    split_ifs with hi
    · obtain ⟨h1, h2⟩ := pad_get n w i.val hi
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, h1, h2]
      apply encBit_init_congr
      intro k' i' g' he
      simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at he
      obtain ⟨rfl, he⟩ := he
      have hi' : i' = i := (Prod.mk.inj (eq_of_heq he)).1.symm
      subst hi'
      rw [List.getElem?_map, List.getElem?_map, wd_get]
      by_cases hl : i'.val < w.length
      · simp [hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      · simp [hl, List.getElem?_eq_none (by omega : w.length ≤ i'.val)]
    · dsimp only
      apply encBit_init_congr
      intro k' i' g' he
      simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at he
      obtain ⟨rfl, he⟩ := he
      have hi' : i' = i := (Prod.mk.inj (eq_of_heq he)).1.symm
      subst hi'
      simp [List.getElem?_eq_none (by omega : w.length ≤ i'.val)]

theorem initF_ins (n H : ℕ) (q : Idx N H) : ∀ j ∈ (initF n q).1, j < 2 * n := by
  rcases q with l | v | ⟨k, i, g⟩ <;> simp only [initF]
  · simp
  · simp
  · split_ifs with h
    · simp; omega
    · simp


noncomputable def initPar (n H : ℕ) : List Gate × List ℕ := par ((idxList N H).map (initF n)) (2 * n)

noncomputable def initCw (n H : ℕ) : Idx N H → ℕ :=
  fun q => (initPar (N := N) n H).2.getD (posIn (idxList N H) q) 0

theorem initPar_spec (n H : ℕ) (w : List Bool) (hw : w.length ≤ n) :
    (∀ q, (run (initPar (N := N) n H).1 (pad n w)).getD (initCw n H q) false =
      encBit (initList N.tm (w.map N.inputAlphabet.invFun)) q) ∧
    (∀ q, initCw (N := N) n H q < 2 * n + (initPar (N := N) n H).1.length) ∧
    GWF (initPar (N := N) n H).1 (2 * n) ∧ Function.Injective (initCw (N := N) n H) := by
  obtain ⟨hl, hwf, hrange, hpw, hv⟩ := par_spec ((idxList N H).map (initF n)) (pad n w) (2 * n)
    (pad_length n w) (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    exact initF_ins n H p i hi)
  have hj : ∀ q, posIn (idxList N H) q < (initPar (N := N) n H).2.length := fun q => by
    simp only [initPar, hl, List.length_map]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, initCw (N := N) n H q ∈ (initPar (N := N) n H).2 := fun q => by
    simp only [initCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => (hrange _ (hmem q)).2, hwf, ?_⟩
  · intro q
    have hjq : posIn (idxList N H) q < ((idxList N H).map (initF n)).length := by
      simpa using posIn_lt (mem_idxList q)
    have := hv _ hjq
    rw [show initCw (N := N) n H q = (par ((idxList N H).map (initF n)) (2 * n)).2.getD (posIn (idxList N H) q) 0 from rfl,
      show (initPar (N := N) n H).1 = (par ((idxList N H).map (initF n)) (2 * n)).1 from rfl, this]
    simp only [List.getElem_map, getElem_posIn (mem_idxList q)]
    exact initF_spec n H w hw q
  · intro q1 q2 h
    simp only [initCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj _), Option.getD_some] at h
    have hnd := (List.Pairwise.nodup (r := (· < ·)) hpw)
    have hidx := (hnd.getElem_inj_iff).1 h
    rw [← getElem_posIn (mem_idxList q1), ← getElem_posIn (mem_idxList q2)]
    simp only [hidx]

/-! ### The output block -/

noncomputable def optList (k : N.tm.K) : List (Option (Sym N k)) := (Finset.univ : Finset (Option (Sym N k))).toList

theorem mem_optList (k : N.tm.K) (g : Option (Sym N k)) : g ∈ optList k := by simp [optList]

/-- Decode a one-hot cell code. -/
noncomputable def decOH (k : N.tm.K) (r : Option (Sym N k) → Bool) : Option (N.tm.Γ k) :=
  if h : ∃ a : Sym N k, r (some a) = true then some (Classical.choose h).val else none

theorem decOH_eq (k : N.tm.K) (x : Option (N.tm.Γ k)) (hx : ∀ a, x = some a → (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N)
    (r : Option (Sym N k) → Bool) (hr : ∀ g, r g = decide (x = g.map Subtype.val)) : decOH k r = x := by
  unfold decOH
  cases x with
  | none =>
    rw [dif_neg]
    rintro ⟨a, ha⟩
    rw [hr] at ha
    have : (none : Option (N.tm.Γ k)) = some a.val := of_decide_eq_true ha
    exact absurd this (by simp)
  | some a =>
    have hex : ∃ b : Sym N k, r (some b) = true := ⟨⟨a, hx a rfl⟩, by rw [hr]; exact decide_eq_true rfl⟩
    rw [dif_pos hex]
    have hs := Classical.choose_spec hex
    rw [hr] at hs
    have hs' : some a = some (Classical.choose hex).val := of_decide_eq_true hs
    rw [Option.some.inj hs']

noncomputable def outCells {H : ℕ} (i : Fin H) : List (Idx N H) :=
  (optList N.tm.k₁).map (fun g => .inr (.inr ⟨N.tm.k₁, i, g⟩))

noncomputable def outFn (b : Bool) (bits : List Bool) : Bool :=
  let x := decOH N.tm.k₁ (fun g => look (optList N.tm.k₁) bits g)
  if b then (x.map N.outputAlphabet).getD false else x.isSome

noncomputable def outF {H : ℕ} (cw : Idx N H → ℕ) (i : Fin H) (b : Bool) : List ℕ × (List Bool → Bool) :=
  ((outCells i).map cw, outFn (N := N) b)

noncomputable def outFs {H : ℕ} (m : ℕ) (hm : m ≤ H) (cw : Idx N H → ℕ) : List (List ℕ × (List Bool → Bool)) :=
  (List.range m).flatMap (fun i => if h : i < m then [outF cw ⟨i, by omega⟩ false, outF cw ⟨i, by omega⟩ true] else [])

theorem halt_cell (s : List (N.tm.Γ N.tm.k₁)) (i : ℕ) :
    ((haltList N.tm s).stk N.tm.k₁)[i]? = s[i]? := by simp [haltList]

theorem outF_val {H : ℕ} (cw : Idx N H → ℕ) (x : List Bool) (s : List Bool) (i : Fin H) (b : Bool)
    (hv : ∀ q, x.getD (cw q) false = encBit (haltList N.tm (s.map N.outputAlphabet.invFun)) q)
    (hg : Good N (haltList N.tm (s.map N.outputAlphabet.invFun))) :
    (outF cw i b).2 ((outF cw i b).1.map (fun j => x.getD j false)) =
      if b then s.getD i.val false else decide (i.val < s.length) := by
  simp only [outF, outFn, outCells, List.map_map]
  have hdec : decOH N.tm.k₁ (fun g => look (optList N.tm.k₁)
      ((optList N.tm.k₁).map ((fun j => x.getD j false) ∘ cw ∘ fun g => .inr (.inr ⟨N.tm.k₁, i, g⟩))) g) =
      (s.map N.outputAlphabet.invFun)[i.val]? := by
    apply decOH_eq
    · intro a ha
      exact hg N.tm.k₁ a (List.mem_of_getElem? (by rw [halt_cell]; exact ha))
    · intro g
      rw [look_map _ _ (mem_optList _ g)]
      simp only [Function.comp, hv, encBit, halt_cell]
  rw [hdec, List.getElem?_map]
  by_cases hi : i.val < s.length
  · rw [List.getElem?_eq_getElem hi]; cases b <;> simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (by omega)]; cases b <;> simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : s.length ≤ i.val)]


/-! ### The compiled circuit -/

theorem outFs_length {H : ℕ} (m : ℕ) (hm : m ≤ H) (cw : Idx N H → ℕ) : (outFs m hm cw).length = 2 * m := by
  unfold outFs
  rw [List.length_flatMap]
  rw [List.map_congr_left (g := fun _ => 2) (fun i hi => by
    have : i < m := List.mem_range.1 hi
    simp [this])]
  simp [List.sum_replicate]; ring

theorem outFs_get {H : ℕ} (m : ℕ) (hm : m ≤ H) (cw : Idx N H → ℕ) (i : ℕ) (hi : i < m) (b : Bool) :
    ∃ h : 2 * i + (if b then 1 else 0) < (outFs m hm cw).length,
      (outFs m hm cw)[2 * i + (if b then 1 else 0)] = outF cw ⟨i, by omega⟩ b := by
  have hlen := outFs_length m hm cw
  refine ⟨by rw [hlen]; split_ifs <;> omega, ?_⟩
  have := fm2_get (fun j => (j, j)) m i hi  -- only for the shape; we argue directly below
  clear this
  unfold outFs
  have key : ∀ (m' : ℕ) (hm' : m' ≤ m), i < m' →
      ∀ h, ((List.range m').flatMap (fun i => if h : i < m then
        [outF cw ⟨i, by omega⟩ false, outF cw ⟨i, by omega⟩ true] else []))[2 * i + (if b then 1 else 0)]'h =
        outF cw ⟨i, by omega⟩ b := by
    intro m'
    induction m' with
    | zero => intro _ h; omega
    | succ m' ih =>
      intro hm' hi' h
      have hl : ((List.range m').flatMap (fun i => if h : i < m then
          [outF cw ⟨i, by omega⟩ false, outF cw ⟨i, by omega⟩ true] else [])).length = 2 * m' := by
        rw [List.length_flatMap]
        rw [List.map_congr_left (g := fun _ => 2) (fun j hj => by
          have : j < m := by have := List.mem_range.1 hj; omega
          simp [this])]
        simp [List.sum_replicate]; ring
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h ⊢
      rcases Nat.lt_or_ge i m' with hlt | hge
      · rw [List.getElem_append_left (by rw [hl]; split_ifs <;> omega)]
        exact ih (by omega) hlt _
      · have : i = m' := by omega
        subst this
        rw [List.getElem_append_right (by rw [hl]; split_ifs <;> omega)]
        simp only [hl, show i < m from hi, ↓reduceDIte]
        cases b <;> simp
  exact key m le_rfl hi _

variable (N)

noncomputable def height (n m T : ℕ) : ℕ := max (n + (T + 1) * dep N) m

theorem dep_le_height (n m T : ℕ) : dep N ≤ height N n m T := by
  unfold height; have : dep N ≤ (T + 1) * dep N := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem m_le_height (n m T : ℕ) : m ≤ height N n m T := le_max_right _ _

/-- **The compiled circuit**: start block on the padded input, `T` step layers, output block. -/
noncomputable def circ (n m T : ℕ) : Circuit :=
  let H := height N n m T
  let I := initPar (N := N) n H
  let Ls := layers (dep_le_height N n m T) T (initCw n H) (2 * n + I.1.length)
  let O := par (outFs m (m_le_height N n m T) Ls.2) (2 * n + I.1.length + Ls.1.length)
  ⟨2 * n, I.1 ++ Ls.1 ++ O.1, O.2⟩

variable {N}

theorem circ_spec (n m T : ℕ) :
    (circ N n m T).WF ∧ (circ N n m T).nIn = 2 * n ∧ (circ N n m T).outs.length = 2 * m ∧
    ∀ (w s : List Bool), w.length ≤ n → s.length ≤ m →
      TM2OutputsInTime N.tm (w.map N.inputAlphabet.invFun) (some (s.map N.outputAlphabet.invFun)) T →
      (circ N n m T).eval (pad n w) = pad m s := by
  set H := height N n m T with hH
  have hdep := dep_le_height N n m T
  have hmH := m_le_height N n m T
  set I := initPar (N := N) n H with hI
  set Ls := layers hdep T (initCw n H) (2 * n + I.1.length) with hLs
  set b2 := 2 * n + I.1.length + Ls.1.length with hb2
  set O := par (outFs m hmH Ls.2) b2 with hO
  -- input-independent facts
  have hfacts : ∀ w : List Bool, w.length ≤ n →
      (∀ q, (run Ls.1 (run I.1 (pad n w))).getD (Ls.2 q) false =
        encBit ((stay N)^[T] (initList N.tm (w.map N.inputAlphabet.invFun))) q) ∧
      (∀ q, Ls.2 q < b2) ∧ GWF Ls.1 (2 * n + I.1.length) := by
    intro w hw
    obtain ⟨hv0, hr0, hw0, -⟩ := initPar_spec (N := N) n H w hw
    have hx1 : (run I.1 (pad n w)).length = 2 * n + I.1.length := by rw [run_length, pad_length]
    have := layers_spec hdep T (initCw n H) _ (run I.1 (pad n w)) (initList N.tm (w.map N.inputAlphabet.invFun))
      hx1 hr0 hv0 (init_good N _)
      (fun s' hs' k => by
        refine (iter_len _ k s').trans ?_
        have h0 : ((initList N.tm (w.map N.inputAlphabet.invFun)).stk k).length ≤ n := by
          by_cases hk : k = N.tm.k₀
          · subst hk; simp [initList]; exact hw
          · simp [initList, hk]
        have h1 : max ((initList N.tm (w.map N.inputAlphabet.invFun)).stk k).length (dep N) ≤ n + dep N :=
          max_le (by omega) (by omega)
        have h2 : s' * dep N ≤ T * dep N := Nat.mul_le_mul_right _ hs'
        have h3 : n + (T + 1) * dep N ≤ height N n m T := le_max_left _ _
        have h4 : (T + 1) * dep N = T * dep N + dep N := by ring
        omega)
    exact ⟨this.1, this.2.1, this.2.2⟩
  obtain ⟨-, hr, hw⟩ := hfacts [] (by simp)
  obtain ⟨-, -, hwI, -⟩ := initPar_spec (N := N) n H [] (by simp)
  have hOspec := fun x (hx : x.length = b2) => par_spec (outFs m hmH Ls.2) x b2 hx (by
    intro f hf i hi
    unfold outFs at hf
    simp only [List.mem_flatMap, List.mem_range] at hf
    obtain ⟨j, hj, hf⟩ := hf
    simp only [hj, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      simp only [outF, outCells, List.map_map, List.mem_map] at hi
      obtain ⟨g, -, rfl⟩ := hi
      exact hr _)
  obtain ⟨hOl, hOw, hOr, hOp, -⟩ := hOspec (List.replicate b2 false) (by simp)
  rw [← hO] at hOl hOw hOr hOp
  have hc : circ N n m T = ⟨2 * n, I.1 ++ Ls.1 ++ O.1, O.2⟩ := rfl
  rw [hc]
  refine ⟨⟨?_, ?_, ?_⟩, rfl, by show O.2.length = 2 * m; exact hOl.trans (outFs_length m hmH Ls.2), ?_⟩
  · intro k hk
    have hbase : 2 * n + (I.1 ++ Ls.1).length = b2 := by simp only [List.length_append, hb2]; omega
    exact gwf_append (gwf_append hwI hw) (by rw [hbase]; exact hOw) k hk
  · intro o ho
    have := (hOr o ho).2
    show o < 2 * n + (I.1 ++ Ls.1 ++ O.1).length
    simp only [List.length_append]; omega
  · exact List.Pairwise.nodup hOp
  · intro w s hw hs hrun
    have hT := iter_of_evalsTo (N := N) hrun rfl
    obtain ⟨hv, -, -⟩ := hfacts w hw
    have hgood : Good N (haltList N.tm (s.map N.outputAlphabet.invFun)) := by
      rw [← hT]; exact iter_good N _ (init_good N _) T
    set x2 := run Ls.1 (run I.1 (pad n w)) with hx2
    have hx2l : x2.length = b2 := by rw [hx2, run_length, run_length, pad_length]
    obtain ⟨hl2, -, -, -, hv2⟩ := hOspec x2 hx2l
    rw [← hO] at hl2 hv2
    rw [eval_eq_run]
    show (O.2).map (fun o => (run (I.1 ++ Ls.1 ++ O.1) (pad n w)).getD o false) = pad m s
    rw [run_append, run_append, ← hx2]
    apply List.ext_getElem (by simp [hl2, outFs_length, pad_length])
    intro j hj1 hj2
    simp only [List.length_map] at hj1
    rw [hl2, outFs_length] at hj1
    simp only [List.getElem_map]
    have hval : ∀ q, x2.getD (Ls.2 q) false = encBit (haltList N.tm (s.map N.outputAlphabet.invFun)) q := by
      intro q; rw [hv, hT]
    obtain ⟨i, b, hib, rfl⟩ : ∃ i b, i < m ∧ j = 2 * i + (if b then 1 else 0) :=
      ⟨j / 2, decide (j % 2 = 1), by omega, by split_ifs with h <;> simp at h <;> omega⟩
    obtain ⟨hlt, hget⟩ := outFs_get m hmH Ls.2 i hib b
    have := hv2 _ hlt
    rw [List.getD_eq_getElem O.2 0 (by rw [hl2]; exact hlt)] at this
    rw [this, hget, outF_val Ls.2 x2 s ⟨i, by omega⟩ b hval hgood]
    obtain ⟨p1, p2⟩ := pad_get m s i hib
    have hp : ∀ j (hj : j < (pad m s).length), (pad m s)[j] = (pad m s).getD j false := fun j hj => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hp]
    cases b
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]; exact p1.symm
    · simp only [if_true]; exact p2.symm

end PPADSIS.SubexpSIS.GC

end


/-! ## Part: Solutions.PolyHelpers -/
section

namespace PPADSIS.SubexpSIS.Compile
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Classical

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

attribute [fun_prop] add_c sub_c mul_c div_c mod_c len_c encNat_c const_c app_c

section T
variable {α : Type} [Coding α]

@[fun_prop] theorem and_c {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  have : (fun x => decide (p x ∧ q x)) = fun x => (decide (p x) && decide (q x)) := by funext x; simp
  rw [this]; exact Poly.comp Poly.bool_and (Poly.pair hp hq)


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

end PPADSIS.SubexpSIS.Compile

end


/-! ## Part: Solutions.C1_proof -/
section

namespace PPADSIS.SubexpSIS.Pebble

/-! ### Toggle runs -/

/-- The net effect of a run. -/
def eff (l : List ℕ) : Finset ℕ := app l ∅

theorem app_nil (s : Finset ℕ) : app [] s = s := rfl
theorem app_cons (j : ℕ) (l : List ℕ) (s : Finset ℕ) : app (j :: l) s = app l (tog s j) := rfl
theorem app_append (l1 l2 : List ℕ) (s : Finset ℕ) : app (l1 ++ l2) s = app l2 (app l1 s) := by
  simp [app, List.foldl_append]

theorem empty_symmDiff (t : Finset ℕ) : symmDiff (∅ : Finset ℕ) t = t := by
  ext; simp [Finset.mem_symmDiff]
theorem symmDiff_empty (t : Finset ℕ) : symmDiff t (∅ : Finset ℕ) = t := by
  ext; simp [Finset.mem_symmDiff]
theorem tog_tog (s : Finset ℕ) (j : ℕ) : tog (tog s j) j = s := by
  simp [tog, symmDiff_assoc, symmDiff_self, symmDiff_empty]

theorem app_eq (l : List ℕ) (s : Finset ℕ) : app l s = symmDiff s (eff l) := by
  induction l generalizing s with
  | nil => rw [app_nil, eff, app_nil, symmDiff_empty]
  | cons j l ih =>
    have he : eff (j :: l) = symmDiff (tog ∅ j) (eff l) := by rw [eff, app_cons, ih]
    rw [app_cons, ih, he, tog, tog, empty_symmDiff, symmDiff_assoc]

theorem eff_append (l1 l2 : List ℕ) : eff (l1 ++ l2) = symmDiff (eff l1) (eff l2) := by
  rw [eff, app_append, app_eq]; rfl

theorem eff_cons (j : ℕ) (l : List ℕ) : eff (j :: l) = symmDiff {j} (eff l) := by
  rw [eff, app_cons, app_eq]; simp [tog]

theorem eff_single (j : ℕ) : eff [j] = {j} := by
  rw [eff_cons, eff, app_nil, symmDiff_empty]

theorem eff_reverse (l : List ℕ) : eff l.reverse = eff l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.reverse_cons, eff_append, ih, eff_single, eff_cons, symmDiff_comm]

theorem app_reverse_app (l : List ℕ) (s : Finset ℕ) : app l.reverse (app l s) = s := by
  rw [app_eq, app_eq, eff_reverse, symmDiff_assoc, symmDiff_self]
  exact symmDiff_empty s

theorem symmDiff_singleton_of_not_mem {s : Finset ℕ} {x : ℕ} (h : x ∉ s) :
    symmDiff s {x} = insert x s := by
  ext i; by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, h]

theorem mem_app {l : List ℕ} {s : Finset ℕ} {i : ℕ} (h : i ∈ app l s) : i ∈ s ∨ i ∈ l := by
  induction l generalizing s with
  | nil => exact Or.inl h
  | cons j l ih =>
    rcases ih h with h' | h'
    · simp only [tog, Finset.mem_symmDiff, Finset.mem_singleton] at h'
      by_cases hij : i = j
      · exact Or.inr (by simp [hij])
      · exact Or.inl (by tauto)
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-! ### Legality and pebble counts along a run -/

/-- Every toggled `j` has `j ≥ 1` and `j - 1` pebbled at that time. -/
def Legal : List ℕ → Finset ℕ → Prop
  | [], _ => True
  | j :: l, s => 1 ≤ j ∧ j - 1 ∈ s ∧ Legal l (tog s j)

/-- Every visited configuration has at most `c` pebbles. -/
def Bnd : List ℕ → Finset ℕ → ℕ → Prop
  | [], s, c => s.card ≤ c
  | j :: l, s, c => s.card ≤ c ∧ Bnd l (tog s j) c

theorem legal_append (l1 l2 : List ℕ) (s : Finset ℕ) :
    Legal (l1 ++ l2) s ↔ Legal l1 s ∧ Legal l2 (app l1 s) := by
  induction l1 generalizing s with
  | nil => simp [Legal, app]
  | cons j l ih => simp only [List.cons_append, Legal, ih, app_cons, and_assoc]

theorem bnd_first {l : List ℕ} {s : Finset ℕ} {c : ℕ} (h : Bnd l s c) : s.card ≤ c := by
  cases l with
  | nil => exact h
  | cons j l => exact h.1

theorem bnd_append (l1 l2 : List ℕ) (s : Finset ℕ) (c : ℕ) :
    Bnd (l1 ++ l2) s c ↔ Bnd l1 s c ∧ Bnd l2 (app l1 s) c := by
  induction l1 generalizing s with
  | nil =>
    simp only [List.nil_append, app_nil]
    exact ⟨fun h => ⟨bnd_first h, h⟩, fun h => h.2⟩
  | cons j l ih => simp only [List.cons_append, Bnd, ih, app_cons, and_assoc]

theorem legal_reverse (l : List ℕ) (s : Finset ℕ) (h : Legal l s) : Legal l.reverse (app l s) := by
  induction l generalizing s with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.reverse_cons, legal_append, app_cons]
    refine ⟨ih _ h3, ?_⟩
    rw [app_reverse_app]
    refine ⟨h1, ?_, trivial⟩
    simp only [tog, Finset.mem_symmDiff, Finset.mem_singleton]; left; exact ⟨h2, by omega⟩

theorem bnd_last (l : List ℕ) (s : Finset ℕ) (c : ℕ) (h : Bnd l s c) : (app l s).card ≤ c := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih => exact ih _ h.2

theorem bnd_reverse (l : List ℕ) (s : Finset ℕ) (c : ℕ) (h : Bnd l s c) :
    Bnd l.reverse (app l s) c := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih =>
    rw [List.reverse_cons, bnd_append, app_cons]
    refine ⟨ih _ h.2, ?_⟩
    rw [app_reverse_app]
    exact ⟨bnd_first h.2, by show (tog (tog s j) j).card ≤ c; rw [tog_tog]; exact h.1⟩

theorem bnd_mono {l : List ℕ} {s : Finset ℕ} {c c' : ℕ} (hc : c ≤ c') (h : Bnd l s c) : Bnd l s c' := by
  induction l generalizing s with
  | nil => exact h.trans hc
  | cons j l ih => exact ⟨h.1.trans hc, ih h.2⟩

theorem tog_symmDiff (t : Finset ℕ) (j x : ℕ) :
    tog (symmDiff t {x}) j = symmDiff (tog t j) {x} := by
  simp only [tog, symmDiff_assoc, symmDiff_comm ({x} : Finset ℕ)]

theorem legal_symmDiff {l : List ℕ} {t : Finset ℕ} {x : ℕ} (hx : ∀ j ∈ l, j - 1 ≠ x)
    (h : Legal l t) : Legal l (symmDiff t {x}) := by
  induction l generalizing t with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_, ?_⟩
    · simp only [Finset.mem_symmDiff, Finset.mem_singleton]; left
      exact ⟨h2, hx j (by simp)⟩
    · rw [tog_symmDiff]; exact ih (fun k hk => hx k (List.mem_cons_of_mem _ hk)) h3

theorem card_symmDiff_singleton_le (t : Finset ℕ) (x : ℕ) : (symmDiff t {x}).card ≤ t.card + 1 := by
  by_cases hx : x ∈ t
  · have : symmDiff t {x} = t.erase x := by
      ext i; by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, hx]
    rw [this]; have := Finset.card_erase_le (s := t) (a := x); omega
  · rw [symmDiff_singleton_of_not_mem hx, Finset.card_insert_of_notMem hx]

theorem bnd_symmDiff {l : List ℕ} {t : Finset ℕ} {x c : ℕ} (h : Bnd l t c) :
    Bnd l (symmDiff t {x}) (c + 1) := by
  induction l generalizing t with
  | nil => exact (card_symmDiff_singleton_le t x).trans (by have := h; simp [Bnd] at this; omega)
  | cons j l ih =>
    refine ⟨(card_symmDiff_singleton_le t x).trans (by have := h.1; omega), ?_⟩
    rw [tog_symmDiff]; exact ih h.2

/-! ### Bennett's recursive pebbling -/

theorem eff_up (a d : ℕ) : eff (up a d) = {a + 2 ^ d} := by
  induction d generalizing a with
  | zero => simp [up, eff, app, tog]
  | succ d ih =>
    rw [up, eff_append, eff_append, eff_reverse, ih, ih, pow_succ]
    ext i; by_cases h1 : i = a + 2 ^ d <;> simp [Finset.mem_symmDiff, h1]; omega

theorem mem_up {a d j : ℕ} (h : j ∈ up a d) : a < j ∧ j ≤ a + 2 ^ d := by
  induction d generalizing a with
  | zero => simp [up] at h; omega
  | succ d ih =>
    simp only [up, List.mem_append, List.mem_reverse] at h
    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    rcases h with (h | h) | h
    · have := ih h; omega
    · have := ih h; have := Nat.one_le_two_pow (n := d); omega
    · have := ih h; omega

/-- The hypothesis on the start configuration: pebble at `a`, nothing beyond `a`. -/
def Hyp (a : ℕ) (s : Finset ℕ) : Prop := a ∈ s ∧ ∀ i ∈ s, i ≤ a

theorem app_up {a d : ℕ} {s : Finset ℕ} (h : Hyp a s) : app (up a d) s = insert (a + 2 ^ d) s := by
  rw [app_eq, eff_up, symmDiff_singleton_of_not_mem]
  intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega

theorem hyp_up {a d : ℕ} {s : Finset ℕ} (h : Hyp a s) : Hyp (a + 2 ^ d) (app (up a d) s) := by
  rw [app_up h]
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  intro i hi
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact le_rfl
  · exact le_trans (h.2 i hi) (Nat.le_add_right _ _)

theorem legal_bnd_up (d : ℕ) : ∀ (a : ℕ) (s : Finset ℕ), Hyp a s →
    Legal (up a d) s ∧ Bnd (up a d) s (s.card + d + 1) := by
  induction d with
  | zero =>
    intro a s h
    refine ⟨⟨by omega, by simpa using h.1, trivial⟩, ?_, ?_⟩
    · omega
    · show (tog s (a + 1)).card ≤ s.card + 0 + 1
      exact (card_symmDiff_singleton_le s _).trans le_rfl
  | succ d ih =>
    intro a s h
    obtain ⟨lA, bA⟩ := ih a s h
    have h1 := hyp_up (d := d) h
    obtain ⟨lB, bB⟩ := ih (a + 2 ^ d) _ h1
    have hAs : app (up a d) s = insert (a + 2 ^ d) s := app_up h
    have hnot : a + 2 ^ d ∉ s := by
      intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega
    have hcard : (app (up a d) s).card = s.card + 1 := by
      rw [hAs, Finset.card_insert_of_notMem hnot]
    have hB : app (up (a + 2 ^ d) d) (app (up a d) s) =
        symmDiff (app (up a d) s) {a + 2 ^ (d + 1)} := by
      rw [app_eq (up (a + 2 ^ d) d), eff_up, pow_succ]; congr 2; ring
    have hx : ∀ j ∈ (up a d).reverse, j - 1 ≠ a + 2 ^ (d + 1) := by
      intro j hj
      have := mem_up (List.mem_reverse.1 hj)
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have := Nat.one_le_two_pow (n := d); omega
    refine ⟨?_, ?_⟩
    · rw [up, legal_append, legal_append]
      refine ⟨⟨lA, lB⟩, ?_⟩
      rw [app_append, hB]
      exact legal_symmDiff hx (legal_reverse _ _ lA)
    · rw [up, bnd_append, bnd_append]
      refine ⟨⟨bnd_mono (by omega) bA, bnd_mono (by omega) bB⟩, ?_⟩
      rw [app_append, hB]
      exact bnd_mono (by omega) (bnd_symmDiff (bnd_reverse _ _ _ bA))

theorem length_up (a d : ℕ) : (up a d).length = 3 ^ d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp [up, ih, pow_succ]; ring

/-- The pebble-count overhead of `sched` on length `L`. -/
def ovh (L : ℕ) : ℕ := if L = 0 then 0 else 2 * Nat.log 2 L + 2

theorem sched_props (L : ℕ) : ∀ (a : ℕ) (s : Finset ℕ), Hyp a s →
    Legal (sched a L) s ∧ Bnd (sched a L) s (s.card + ovh L) ∧ a + L ∈ app (sched a L) s ∧
    (∀ j ∈ sched a L, a < j ∧ j ≤ a + L) ∧ (sched a L).length ≤ 3 * L ^ 2 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a s h
  by_cases hL : L = 0
  · subst hL; rw [sched]; simp only [dite_true]
    refine ⟨trivial, ?_, by simpa [app_nil] using h.1, by simp, by simp⟩
    simp [Bnd, ovh]
  · rw [sched, dif_neg hL]
    set d := Nat.log 2 L with hd
    have hpow : 2 ^ d ≤ L := Nat.pow_log_le_self 2 hL
    have hlt : L < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    set L' := L - 2 ^ d with hL'
    have hL'lt : L' < 2 ^ d := by omega
    have hL'L : L' < L := by have := Nat.one_le_two_pow (n := d); omega
    obtain ⟨lU, bU⟩ := legal_bnd_up d a s h
    have h1 := hyp_up (d := d) h
    obtain ⟨lR, bR, fR, mR, nR⟩ := ih L' hL'L (a + 2 ^ d) _ h1
    have hnot : a + 2 ^ d ∉ s := by
      intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega
    have hcard : (app (up a d) s).card = s.card + 1 := by
      rw [app_up h, Finset.card_insert_of_notMem hnot]
    have hovh : 1 + ovh L' ≤ 2 * d + 2 := by
      unfold ovh; split_ifs with h0
      · omega
      · have : Nat.log 2 L' < d := Nat.log_lt_of_lt_pow h0 hL'lt
        omega
    have hovhL : ovh L = 2 * d + 2 := by simp [ovh, hL, hd]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [legal_append]; exact ⟨lU, lR⟩
    · rw [bnd_append]
      refine ⟨bnd_mono ?_ bU, bnd_mono ?_ bR⟩
      · rw [hovhL]; omega
      · rw [hcard, hovhL]; omega
    · rw [app_append]; have : a + 2 ^ d + L' = a + L := by omega
      rw [← this]; exact fR
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · have := mem_up hj; omega
      · have := mR j hj; omega
    · rw [List.length_append, length_up]
      have h34 : 3 ^ d ≤ (2 ^ d) ^ 2 := by
        rw [← pow_mul, pow_mul']; exact Nat.pow_le_pow_left (by norm_num) d
      have : L = 2 ^ d + L' := by omega
      rw [this]; nlinarith


open Classical

variable {X : Type} (D : Data X)

/-- Hypotheses: the RSVL promise and the schedule properties. -/
structure Data.Good : Prop where
  promise : ∀ i ≤ D.L, D.V (D.S^[i] D.v0) i = true
  init : D.I 0 = {0}
  step : ∀ k < D.T, ∀ j, (j ∈ D.I k ↔ j ∉ D.I (k + 1)) →
    1 ≤ j ∧ j - 1 ∈ D.I k ∧ j - 1 ∈ D.I (k + 1)
  bound : ∀ k ≤ D.T, ∀ i ∈ D.I k, i ≤ D.L
  final : D.L ∈ D.I D.T
  pos : 1 ≤ D.T

theorem lookup_honest (x₀ : X) (f : ℕ → X) (l : List ℕ) (i : ℕ) (hi : i ∈ l) :
    lookup x₀ (l.map (fun j => (f j, j))) i = f i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    by_cases h : a = i
    · subst h; simp [lookup]
    · have hi' : i ∈ l := by simpa [Ne.symm h] using hi
      have := ih hi'
      simpa [lookup, List.find?_cons, h] using this

theorem trans_honest (S : X → X) (x₀ : X) (A B : Finset ℕ)
    (h : ∀ j ∈ B, j ∉ A → 1 ≤ j ∧ j - 1 ∈ A) :
    trans S x₀ A B ((A.sort (· ≤ ·)).map (fun i => (S^[i] x₀, i))) =
      (B.sort (· ≤ ·)).map (fun i => (S^[i] x₀, i)) := by
  unfold trans
  apply List.map_congr_left
  intro i hi
  rw [Finset.mem_sort] at hi
  by_cases hA : i ∈ A
  · simp [hA, lookup_honest x₀ (fun j => S^[j] x₀) _ i ((Finset.mem_sort _).2 hA)]
  · obtain ⟨h1, h2⟩ := h i hi hA
    simp only [hA, if_false, lookup_honest x₀ (fun j => S^[j] x₀) _ (i - 1) ((Finset.mem_sort _).2 h2)]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp [Function.iterate_succ_apply']

variable {D}

theorem honest_valid (hD : D.Good) {k : ℕ} (hk : k ≤ D.T) : D.Valid (D.honest k) := by
  refine ⟨hk, ?_, ?_⟩
  · simp [Data.honest, Function.comp_def]
  · intro p hp
    simp only [Data.honest, List.mem_map, Finset.mem_sort] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact hD.promise i (hD.bound k hk i hi)

theorem succ_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : D.succ (D.honest k) = D.honest (k + 1) := by
  have hv := honest_valid hD hk.le
  unfold Data.succ
  rw [if_pos (show D.Valid (D.honest k) ∧ (D.honest k).1 < D.T from ⟨hv, hk⟩)]
  simp only [Data.honest]
  congr 1
  apply trans_honest
  intro j hj hjA
  have := hD.step k hk j (by constructor <;> intro <;> simp_all)
  exact ⟨this.1, this.2.1⟩

theorem pred_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : D.pred (D.honest (k + 1)) = D.honest k := by
  have hv := honest_valid hD (show k + 1 ≤ D.T by omega)
  unfold Data.pred
  rw [if_pos (show D.Valid (D.honest (k + 1)) ∧ 0 < (D.honest (k + 1)).1 from ⟨hv, Nat.succ_pos k⟩)]
  simp only [Data.honest, Nat.add_sub_cancel]
  congr 1
  apply trans_honest
  intro j hj hjA
  have := hD.step k hk j (by constructor <;> intro <;> simp_all)
  exact ⟨this.1, this.2.2⟩

theorem meter_honest (hD : D.Good) {k : ℕ} (hk : k ≤ D.T) : D.meter (D.honest k) = k + 1 := by
  unfold Data.meter; rw [if_pos (honest_valid hD hk)]; rfl

/-- A valid vertex all of whose pebbles are honest is the honest vertex of its step. -/
theorem eq_honest_of_valid {y : Vtx X} (hv : D.Valid y) (hh : ∀ p ∈ y.2, p.1 = D.S^[p.2] D.v0) :
    y = D.honest y.1 := by
  obtain ⟨k, c⟩ := y
  simp only [Data.honest, Prod.mk.injEq, true_and]
  rw [← hv.2.1, List.map_map]
  conv_lhs => rw [← List.map_id c]
  apply List.map_congr_left
  intro p hp
  exact Prod.ext (hh p hp) rfl

theorem not_sol_of_not_valid {y : Vtx X} (hv : ¬ D.Valid y) : ¬ D.IsSol y := by
  have hs : D.succ y = y := by simp [Data.succ, hv]
  have hp : D.pred y = y := by simp [Data.pred, hv]
  have hm : D.meter y = 0 := by simp [Data.meter, hv]
  simp [Data.IsSol, hs, hp, hm]

theorem honest_ne {k l : ℕ} (h : k ≠ l) : D.honest k ≠ D.honest l := by
  simp [Data.honest, h]

/-- **Guarantee** of the abstract EOML instance. -/
theorem guarantee (hD : D.Good) :
    D.pred D.y0 = D.y0 ∧ D.y0 ≠ D.succ D.y0 ∧ D.meter D.y0 = 1 := by
  refine ⟨by simp [Data.pred, Data.y0, Data.honest], ?_, ?_⟩
  · rw [Data.y0, succ_honest hD hD.pos]; exact honest_ne (by omega)
  · simpa [Data.y0] using meter_honest hD (Nat.zero_le D.T)

theorem pred_zero : D.pred (D.honest 0) = D.honest 0 := by
  simp [Data.pred, Data.honest]

/-- An honest vertex before the last step is not a solution. -/
theorem not_sol_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : ¬ D.IsSol (D.honest k) := by
  have hs := succ_honest hD hk
  have hp := pred_honest hD hk
  have hm := meter_honest hD hk.le
  have hm1 := meter_honest hD (show k + 1 ≤ D.T by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Data.IsSol, hs, hp, pred_zero, hm, hm1, Data.y0]
    simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hp' := pred_honest hD (show k' < D.T by omega)
    have hs' := succ_honest hD (show k' < D.T by omega)
    have hm' := meter_honest hD (show k' ≤ D.T by omega)
    have hne : D.honest (k' + 1) ≠ D.y0 := by rw [Data.y0]; exact honest_ne (by omega)
    simp only [Data.IsSol, hs, hp, hp', hs', hm, hm1, hm']
    push_cast
    simp only [hm', ne_eq, not_true_eq_false, false_and, false_or, or_false]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact h (by ring)
    · exact h (by ring)

/-- **Decoding**: every EOML solution of the abstract line is valid and stores an RSVL solution:
a pebble `(v, i)`, `i ≤ L`, accepted by `V`, that is a sink (`i = L`) or a false positive. -/
theorem decode (hD : D.Good) {y : Vtx X} (hs : D.IsSol y) :
    D.Valid y ∧ ∃ p ∈ y.2, D.V p.1 p.2 = true ∧ p.2 ≤ D.L ∧ (p.2 = D.L ∨ p.1 ≠ D.S^[p.2] D.v0) := by
  by_cases hv : D.Valid y
  swap; · exact absurd hs (not_sol_of_not_valid hv)
  refine ⟨hv, ?_⟩
  have hidx : ∀ p ∈ y.2, p.2 ∈ D.I y.1 := by
    intro p hp
    have : p.2 ∈ y.2.map Prod.snd := List.mem_map_of_mem hp
    rwa [hv.2.1, Finset.mem_sort] at this
  by_contra hno
  have hall : ∀ p ∈ y.2, p.1 = D.S^[p.2] D.v0 ∧ p.2 ≠ D.L := by
    intro p hp
    have hV := hv.2.2 p hp
    have hL := hD.bound y.1 hv.1 p.2 (hidx p hp)
    refine ⟨?_, ?_⟩
    · by_contra h; exact hno ⟨p, hp, hV, hL, Or.inr h⟩
    · intro h; exact hno ⟨p, hp, hV, hL, Or.inl h⟩
  have hy := eq_honest_of_valid hv (fun p hp => (hall p hp).1)
  have hkT : y.1 < D.T := by
    rcases Nat.lt_or_ge y.1 D.T with h | h
    · exact h
    · exfalso
      have hk : y.1 = D.T := le_antisymm hv.1 h
      have hmem : D.L ∈ y.2.map Prod.snd := by rw [hv.2.1, Finset.mem_sort, hk]; exact hD.final
      obtain ⟨p, hp, hpL⟩ := List.mem_map.1 hmem
      exact (hall p hp).2 hpL
  rw [hy] at hs
  exact not_sol_honest hD hkT hs



/-! ### The Bennett line -/

theorem legal_get : ∀ (l : List ℕ) (s : Finset ℕ), Legal l s → ∀ k (hk : k < l.length),
    1 ≤ l[k] ∧ l[k] - 1 ∈ app (l.take k) s
  | [], _, _, k, hk => by simp at hk
  | j :: l, s, h, 0, _ => ⟨h.1, h.2.1⟩
  | j :: l, s, h, k + 1, hk => by
      simpa [app_cons] using legal_get l (tog s j) h.2.2 k (by simpa using hk)

theorem bnd_get : ∀ (l : List ℕ) (s : Finset ℕ) (c : ℕ), Bnd l s c → ∀ k,
    (app (l.take k) s).card ≤ c
  | [], s, c, h, k => by rw [List.take_nil, app_nil]; exact h
  | j :: l, s, c, h, 0 => h.1
  | j :: l, s, c, h, k + 1 => by simpa [app_cons] using bnd_get l (tog s j) c h.2 k

theorem hyp0 : Hyp 0 {0} := ⟨by simp, by simp⟩

theorem step_of_legal (l : List ℕ) (s : Finset ℕ) (lg : Legal l s) (k : ℕ) (j : ℕ)
    (hj : j ∈ app (l.take k) s ↔ j ∉ app (l.take (k + 1)) s) :
    1 ≤ j ∧ j - 1 ∈ app (l.take k) s ∧ j - 1 ∈ app (l.take (k + 1)) s := by
  rcases Nat.lt_or_ge k l.length with hkl | hkl
  · have htake : l.take (k + 1) = l.take k ++ [l[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkl]; rfl
    rw [htake, app_append] at hj ⊢
    obtain ⟨h1, h2⟩ := legal_get l s lg k hkl
    have hjx : j = l[k] := by
      by_contra hne
      simp [app, tog, Finset.mem_symmDiff, hne] at hj
    subst hjx
    refine ⟨h1, h2, ?_⟩
    simp only [app, List.foldl_cons, List.foldl_nil, tog, Finset.mem_symmDiff, Finset.mem_singleton]
    left; exact ⟨h2, by omega⟩
  · rw [List.take_of_length_le hkl, List.take_of_length_le (by omega)] at hj
    exact absurd hj (by tauto)

theorem bennett_good {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) : (bennett S V v0 L).Good := by
  obtain ⟨lg, -, fin, mem, -⟩ := sched_props L 0 {0} hyp0
  refine ⟨hp, by simp [bennett, app_nil], ?_, ?_, ?_, by simp [bennett]⟩
  · intro k _ j hj
    exact step_of_legal _ _ lg k j hj
  · intro k _ i hi
    show i ≤ L
    rcases mem_app hi with hi | hi
    · simp at hi; omega
    · have := mem (i) (List.mem_of_mem_take hi); omega
  · simp only [bennett]
    rw [List.take_of_length_le (by omega)]
    simpa using fin

theorem bennett_card {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ) (k : ℕ) :
    ((bennett S V v0 L).I k).card ≤ 2 * Nat.log 2 L + 3 := by
  obtain ⟨-, bd, -, -, -⟩ := sched_props L 0 {0} hyp0
  have := bnd_get _ _ _ bd k
  simp only [bennett]
  refine this.trans ?_
  simp [ovh]; split_ifs <;> omega

/-- **C1 (combinatorial core of Theorem 3.3).** For every RSVL-like instance `(S, V, v0, L)`
satisfying the promise, the Bennett line satisfies the EOML guarantee, every EOML solution of it is
a valid vertex with at most `2 log L + 3` pebbles one of which is an RSVL solution (a sink or a
false positive), and the line has at most `3 L² + 1` steps. -/
theorem C1 {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) :
    ((bennett S V v0 L).pred (bennett S V v0 L).y0 = (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).y0 ≠ (bennett S V v0 L).succ (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).meter (bennett S V v0 L).y0 = 1) ∧
    (∀ y, (bennett S V v0 L).IsSol y →
      (bennett S V v0 L).Valid y ∧ y.2.length ≤ 2 * Nat.log 2 L + 3 ∧
      ∃ p ∈ y.2, V p.1 p.2 = true ∧ p.2 ≤ L ∧ (p.2 = L ∨ p.1 ≠ S^[p.2] v0)) ∧
    (bennett S V v0 L).T ≤ 3 * L ^ 2 + 1 := by
  have hD := bennett_good S V v0 L hp
  refine ⟨guarantee hD, ?_, ?_⟩
  · intro y hs
    obtain ⟨hv, hdec⟩ := decode hD hs
    refine ⟨hv, ?_, hdec⟩
    have hlen : y.2.length = ((bennett S V v0 L).I y.1).card := by
      rw [← List.length_map (f := Prod.snd), hv.2.1, Finset.length_sort]
    rw [hlen]; exact bennett_card S V v0 L y.1
  · obtain ⟨-, -, -, -, hlen⟩ := sched_props L 0 {0} hyp0
    simp only [bennett]; omega

end PPADSIS.SubexpSIS.Pebble

end


/-! ## Part: Solutions.C2_descent -/
section

namespace PPADSIS.SubexpSIS.Pebble

/-! ### Closed-form descent for `up` -/

/-- The pebbles added by the first `r` moves of `up a d` (as a list). -/
def upCfg : ℕ → ℕ → ℕ → List ℕ
  | 0, a, r => if r = 0 then [] else [a + 1]
  | d + 1, a, r =>
    if r ≤ 3 ^ d then upCfg d a r
    else if r ≤ 2 * 3 ^ d then (a + 2 ^ d) :: upCfg d (a + 2 ^ d) (r - 3 ^ d)
    else (a + 2 ^ (d + 1)) :: upCfg d a (3 * 3 ^ d - r)

/-- The `r`-th move of `up a d`. -/
def upMv : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a + 1
  | d + 1, a, r =>
    if r < 3 ^ d then upMv d a r
    else if r < 2 * 3 ^ d then upMv d (a + 2 ^ d) (r - 3 ^ d)
    else upMv d a (3 * 3 ^ d - 1 - r)

theorem eff_take_drop (l : List ℕ) (m : ℕ) : eff (l.drop m) = symmDiff (eff l) (eff (l.take m)) := by
  have h := eff_append (l.take m) (l.drop m)
  rw [List.take_append_drop] at h
  rw [h, symmDiff_comm (eff (l.take m)) (eff (l.drop m)), symmDiff_assoc, symmDiff_self]
  exact (symmDiff_empty _).symm

theorem toFinset_cons_of_not_mem {x : ℕ} {l : List ℕ} (h : x ∉ l) :
    (x :: l).toFinset = symmDiff {x} l.toFinset := by
  rw [List.toFinset_cons, symmDiff_comm, symmDiff_singleton_of_not_mem (by simpa using h)]

theorem upCfg_spec : ∀ (d a r : ℕ), r ≤ 3 ^ d →
    eff ((up a d).take r) = (upCfg d a r).toFinset ∧ (upCfg d a r).Nodup ∧
      ∀ x ∈ upCfg d a r, a < x ∧ x ≤ a + 2 ^ d
  | 0, a, r, hr => by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp [upCfg, eff, app]
    · have : r = 1 := by simp at hr; omega
      subst this
      simp [upCfg, up, eff, app, tog]
  | d + 1, a, r, hr => by
    have hn : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    have hlen : (up a d).length = 3 ^ d := length_up a d
    have hlen' : (up (a + 2 ^ d) d).length = 3 ^ d := length_up _ d
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    simp only [upCfg, up]
    by_cases h1 : r ≤ 3 ^ d
    · rw [if_pos h1, List.append_assoc, List.take_append, hlen,
        show r - 3 ^ d = 0 by omega, List.take_zero, List.append_nil]
      obtain ⟨e, nd, rg⟩ := upCfg_spec d a r h1
      refine ⟨e, nd, fun x hx => ?_⟩
      have := rg x hx; omega
    rw [if_neg h1]
    by_cases h2' : r ≤ 2 * 3 ^ d
    · rw [if_pos h2']
      obtain ⟨e, nd, rg⟩ := upCfg_spec d (a + 2 ^ d) (r - 3 ^ d) (by omega)
      have hnot : a + 2 ^ d ∉ upCfg d (a + 2 ^ d) (r - 3 ^ d) := fun h => by have := rg _ h; omega
      refine ⟨?_, List.nodup_cons.2 ⟨hnot, nd⟩, fun x hx => ?_⟩
      · rw [List.append_assoc, List.take_append, hlen, List.take_of_length_le (by omega),
          List.take_append, hlen', show r - 3 ^ d - 3 ^ d = 0 by omega, List.take_zero,
          List.append_nil, eff_append, eff_up, e, toFinset_cons_of_not_mem hnot]
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := rg x hx; omega
    · rw [if_neg h2']
      obtain ⟨e, nd, rg⟩ := upCfg_spec d a (3 * 3 ^ d - r) (by omega)
      have hnot : a + 2 ^ (d + 1) ∉ upCfg d a (3 * 3 ^ d - r) := fun h => by have := rg _ h; omega
      refine ⟨?_, List.nodup_cons.2 ⟨hnot, nd⟩, fun x hx => ?_⟩
      · have htake : (up a d ++ up (a + 2 ^ d) d ++ (up a d).reverse).take r =
            up a d ++ up (a + 2 ^ d) d ++ ((up a d).drop (3 * 3 ^ d - r)).reverse := by
          rw [List.take_append, List.length_append, hlen, hlen',
            List.take_of_length_le (by rw [List.length_append, hlen, hlen']; omega), List.take_reverse, hlen]
          rw [show 3 ^ d - (r - (3 ^ d + 3 ^ d)) = 3 * 3 ^ d - r by omega]
        rw [htake, eff_append, eff_append, eff_reverse, eff_take_drop, eff_up, eff_up, e,
          toFinset_cons_of_not_mem hnot]
        rw [show a + 2 ^ d + 2 ^ d = a + 2 ^ (d + 1) by omega]
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        tauto
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := rg x hx; omega

theorem upMv_spec : ∀ (d a r : ℕ), r < 3 ^ d → (up a d)[r]? = some (upMv d a r)
  | 0, a, r, hr => by
    have : r = 0 := by simp at hr; omega
    subst this; rfl
  | d + 1, a, r, hr => by
    have hlen : (up a d).length = 3 ^ d := length_up a d
    have hlen' : (up (a + 2 ^ d) d).length = 3 ^ d := length_up _ d
    have hn : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    simp only [upMv, up]
    by_cases h1 : r < 3 ^ d
    · rw [if_pos h1, List.append_assoc, List.getElem?_append_left (by omega)]
      exact upMv_spec d a r h1
    rw [if_neg h1, List.append_assoc, List.getElem?_append_right (by omega), hlen]
    by_cases h2 : r < 2 * 3 ^ d
    · rw [if_pos h2, List.getElem?_append_left (by omega)]
      exact upMv_spec d (a + 2 ^ d) (r - 3 ^ d) (by omega)
    · rw [if_neg h2, List.getElem?_append_right (by omega), hlen', List.getElem?_reverse (by omega), hlen,
        show 3 ^ d - 1 - (r - 3 ^ d - 3 ^ d) = 3 * 3 ^ d - 1 - r by omega]
      exact upMv_spec d a (3 * 3 ^ d - 1 - r) (by omega)


/-! ### Closed-form descent for `sched` -/

/-- The pebbles added by the first `k` moves of `sched a L`. -/
def schedCfg (a L k : ℕ) : List ℕ :=
  if h : L = 0 then [] else
    if k ≤ 3 ^ Nat.log 2 L then upCfg (Nat.log 2 L) a k
    else (a + 2 ^ Nat.log 2 L) :: schedCfg (a + 2 ^ Nat.log 2 L) (L - 2 ^ Nat.log 2 L) (k - 3 ^ Nat.log 2 L)
termination_by L
decreasing_by have := Nat.pow_log_le_self 2 h; have := Nat.one_le_two_pow (n := Nat.log 2 L); omega

theorem schedCfg_spec (L : ℕ) : ∀ (a k : ℕ),
    eff ((sched a L).take k) = (schedCfg a L k).toFinset ∧ (schedCfg a L k).Nodup ∧
      ∀ x ∈ schedCfg a L k, a < x ∧ x ≤ a + L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a k
  by_cases hL : L = 0
  · subst hL; rw [sched, schedCfg]; simp [eff, app]
  rw [sched, schedCfg, dif_neg hL, dif_neg hL]
  set d := Nat.log 2 L with hd
  have hpow : 2 ^ d ≤ L := Nat.pow_log_le_self 2 hL
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hlen : (up a d).length = 3 ^ d := length_up a d
  by_cases hk : k ≤ 3 ^ d
  · rw [if_pos hk, List.take_append, hlen, show k - 3 ^ d = 0 by omega, List.take_zero, List.append_nil]
    obtain ⟨e, nd, rg⟩ := upCfg_spec d a k hk
    exact ⟨e, nd, fun x hx => by have := rg x hx; omega⟩
  · rw [if_neg hk, List.take_append, hlen, List.take_of_length_le (by omega), eff_append, eff_up]
    obtain ⟨e, nd, rg⟩ := ih (L - 2 ^ d) (by omega) (a + 2 ^ d) (k - 3 ^ d)
    have hnot : a + 2 ^ d ∉ schedCfg (a + 2 ^ d) (L - 2 ^ d) (k - 3 ^ d) := fun h => by have := rg _ h; omega
    refine ⟨by rw [e, toFinset_cons_of_not_mem hnot], List.nodup_cons.2 ⟨hnot, nd⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := rg x hx; omega

/-- **The pebble set at step `k` of the Bennett line**, in closed form. -/
def cfgList (L k : ℕ) : List ℕ := 0 :: schedCfg 0 L k

theorem bennett_I {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L k : ℕ) :
    (bennett S V v0 L).I k = (cfgList L k).toFinset ∧ (cfgList L k).Nodup := by
  obtain ⟨e, nd, rg⟩ := schedCfg_spec L 0 k
  have h0 : 0 ∉ schedCfg 0 L k := fun h => by have := rg 0 h; omega
  refine ⟨?_, List.nodup_cons.2 ⟨h0, nd⟩⟩
  show app ((sched 0 L).take k) {0} = _
  rw [app_eq, e, cfgList, toFinset_cons_of_not_mem h0]


/-! ### The descent as an iterated state machine -/

theorem size_eq_log (n : ℕ) (h : n ≠ 0) : Nat.size n = Nat.log 2 n + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  · exact Nat.lt_size.2 (Nat.pow_log_le_self 2 h)

/-- The state: phase (0 schedule, 1 `up`, 2 done), base `a`, remaining length, the depth as a unary
list, the step counter, and the pebbles found so far. -/
abbrev DS := ℕ × ℕ × ℕ × List Unit × ℕ × List ℕ

/-- One step of the descent. -/
def dstep (s : DS) : DS :=
  if s.1 = 0 then
    if s.2.2.1 = 0 then (2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2)
    else if s.2.2.2.2.1 ≤ 3 ^ (Nat.size s.2.2.1 - 1) then
      (1, s.2.1, s.2.2.1, List.replicate (Nat.size s.2.2.1 - 1) (), s.2.2.2.2.1, s.2.2.2.2.2)
    else (0, s.2.1 + 2 ^ (Nat.size s.2.2.1 - 1), s.2.2.1 - 2 ^ (Nat.size s.2.2.1 - 1), s.2.2.2.1,
      s.2.2.2.2.1 - 3 ^ (Nat.size s.2.2.1 - 1), s.2.2.2.2.2 ++ [s.2.1 + 2 ^ (Nat.size s.2.2.1 - 1)])
  else if s.1 = 1 then
    if s.2.2.2.1.length = 0 then
      (2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2 ++ (if s.2.2.2.2.1 = 0 then [] else [s.2.1 + 1]))
    else if s.2.2.2.2.1 ≤ 3 ^ s.2.2.2.1.tail.length then
      (1, s.2.1, s.2.2.1, s.2.2.2.1.tail, s.2.2.2.2.1, s.2.2.2.2.2)
    else if s.2.2.2.2.1 ≤ 2 * 3 ^ s.2.2.2.1.tail.length then
      (1, s.2.1 + 2 ^ s.2.2.2.1.tail.length, s.2.2.1, s.2.2.2.1.tail, s.2.2.2.2.1 - 3 ^ s.2.2.2.1.tail.length,
        s.2.2.2.2.2 ++ [s.2.1 + 2 ^ s.2.2.2.1.tail.length])
    else (1, s.2.1, s.2.2.1, s.2.2.2.1.tail, 3 * 3 ^ s.2.2.2.1.tail.length - s.2.2.2.2.1,
      s.2.2.2.2.2 ++ [s.2.1 + 2 ^ s.2.2.2.1.length])
  else s

theorem dstep_done (a Lr : ℕ) (dl : List Unit) (r : ℕ) (acc : List ℕ) :
    ∀ j, dstep^[j] (2, a, Lr, dl, r, acc) = (2, a, Lr, dl, r, acc)
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply, show dstep (2, a, Lr, dl, r, acc) = (2, a, Lr, dl, r, acc) from rfl,
      dstep_done a Lr dl r acc j]

/-- In phase 1, `d + 1` steps run the `up` descent. -/
theorem dstep_up : ∀ (d a Lr r : ℕ) (acc : List ℕ) (j : ℕ), d + 1 ≤ j →
    (dstep^[j] (1, a, Lr, List.replicate d (), r, acc)).2.2.2.2.2 = acc ++ upCfg d a r
  | 0, a, Lr, r, acc, j, hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have : dstep (1, a, Lr, List.replicate 0 (), r, acc) =
        (2, a, Lr, [], r, acc ++ (if r = 0 then [] else [a + 1])) := by simp [dstep]
    rw [this, dstep_done]
    simp [upCfg]
  | d + 1, a, Lr, r, acc, j, hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    simp only [upCfg]
    by_cases h1 : r ≤ 3 ^ d
    · have : dstep (1, a, Lr, List.replicate (d + 1) (), r, acc) = (1, a, Lr, List.replicate d (), r, acc) := by
        simp [dstep, h1]
      rw [this, dstep_up d a Lr r acc j' (by omega), if_pos h1]
    by_cases h2 : r ≤ 2 * 3 ^ d
    · have : dstep (1, a, Lr, List.replicate (d + 1) (), r, acc) =
          (1, a + 2 ^ d, Lr, List.replicate d (), r - 3 ^ d, acc ++ [a + 2 ^ d]) := by
        simp [dstep, h1, h2]
      rw [this, dstep_up d _ Lr _ _ j' (by omega), if_neg h1, if_pos h2]; simp
    · have : dstep (1, a, Lr, List.replicate (d + 1) (), r, acc) =
          (1, a, Lr, List.replicate d (), 3 * 3 ^ d - r, acc ++ [a + 2 ^ (d + 1)]) := by
        simp [dstep, h1, h2]
      rw [this, dstep_up d _ Lr _ _ j' (by omega), if_neg h1, if_neg h2]; simp

/-- In phase 0, `2 size(Lr) + 2` steps run the whole schedule descent. -/
theorem dstep_sched (Lr : ℕ) : ∀ (a r : ℕ) (dl : List Unit) (acc : List ℕ) (j : ℕ), 2 * Nat.size Lr + 2 ≤ j →
    (dstep^[j] (0, a, Lr, dl, r, acc)).2.2.2.2.2 = acc ++ schedCfg a Lr r := by
  induction Lr using Nat.strong_induction_on with
  | _ Lr ih =>
  intro a r dl acc j hj
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  by_cases hL : Lr = 0
  · subst hL
    have : dstep (0, a, 0, dl, r, acc) = (2, a, 0, dl, r, acc) := by simp [dstep]
    rw [this, dstep_done, schedCfg]; simp
  have hs := size_eq_log Lr hL
  set d := Nat.log 2 Lr with hd
  have hpow : 2 ^ d ≤ Lr := Nat.pow_log_le_self 2 hL
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [schedCfg, dif_neg hL]
  by_cases hk : r ≤ 3 ^ d
  · have : dstep (0, a, Lr, dl, r, acc) = (1, a, Lr, List.replicate d (), r, acc) := by
      simp [dstep, hL, hs, hk]
    rw [this, dstep_up d a Lr r acc j' (by omega), if_pos hk]
  · have : dstep (0, a, Lr, dl, r, acc) =
        (0, a + 2 ^ d, Lr - 2 ^ d, dl, r - 3 ^ d, acc ++ [a + 2 ^ d]) := by
      simp [dstep, hL, hs, hk]
    have hlt : Lr - 2 ^ d < 2 ^ d := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Lr
      rw [← hd, pow_succ] at this; omega
    have hsz : Nat.size (Lr - 2 ^ d) ≤ d := Nat.size_le.2 hlt
    rw [this, ih (Lr - 2 ^ d) (by omega) _ _ _ _ j' (by omega), if_neg hk]; simp [← hd]

/-- **The pebble set by iteration.** -/
def cfgIt (L k : ℕ) : List ℕ := 0 :: (dstep^[2 * Nat.size L + 2] (0, 0, L, [], k, [])).2.2.2.2.2

theorem cfgIt_eq (L k : ℕ) : cfgIt L k = cfgList L k := by
  unfold cfgIt cfgList
  rw [dstep_sched L 0 k [] [] _ le_rfl]; rfl

end PPADSIS.SubexpSIS.Pebble

end


/-! ## Part: Solutions.C2_poly -/
section

namespace PPADSIS.SubexpSIS.Pebble
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

section PowPoly
variable {α : Type} [Coding α]

theorem size_poly : Poly Nat.size := ⟨PolyProgram.natSize⟩

theorem value_pow2 (n : ℕ) : Word.value (List.replicate n false ++ [true]) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Word.value_cons, ih, pow_succ]; ring

@[fun_prop] theorem pow2len_c {g : α → List Unit} (hg : Poly g) : Poly (fun x => 2 ^ (g x).length) := by
  have e : (fun x => 2 ^ (g x).length) = fun x => Word.value ((g x).map (fun _ => false) ++ [true]) := by
    funext x; rw [← value_pow2]; congr 2; simp [List.map_const']
  rw [e]
  have hv : Poly Word.value := ⟨BooleanLists.valueProgram⟩
  refine Poly.comp hv (app_c ?_ (const_c _))
  exact Poly.list_map (f := fun (_ : α) (_ : Unit) => false) (as := g) (const_c false) hg

@[fun_prop] theorem pow3len_c {g : α → List Unit} (hg : Poly g) : Poly (fun x => 3 ^ (g x).length) := by
  have e : (fun x => 3 ^ (g x).length) = fun x => (g x).foldl (fun acc _ => 3 * acc) 1 := by
    funext x
    have : ∀ (l : List Unit) (c : ℕ), l.foldl (fun acc _ => 3 * acc) c = 3 ^ l.length * c := by
      intro l; induction l with
      | nil => intro c; simp
      | cons u l ih => intro c; simp [List.foldl_cons, ih, pow_succ]; ring
    rw [this]; ring
  rw [e]
  refine FptBridge.poly_foldl_grow (op := fun (_ : α) (acc : ℕ) (_ : Unit) => 3 * acc)
    (Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) (g := fun p : α × (ℕ × Unit) => (3, p.2.1)) Poly.nat_mul
      (Poly.pair (const_c 3) (Poly.comp Poly.fst Poly.snd))) hg (const_c 1) 0 (Polynomial.C 2) ?_
  intro a g b
  change (Nat.bits (3 * g)).length ≤ (Nat.bits g).length + 0 * _ + Polynomial.eval _ (Polynomial.C 2)
  have e1 : ∀ n : ℕ, n.bits.length = Nat.size n := fun n => by rw [Nat.size_eq_bits_len]
  rw [e1, e1, Polynomial.eval_C, Nat.zero_mul, Nat.add_zero]
  rw [Nat.size_le]
  calc 3 * g < 4 * 2 ^ Nat.size g := by have := Nat.lt_size_self g; omega
    _ = 2 ^ (Nat.size g + 2) := by ring

theorem rep_size (n : ℕ) : List.replicate (Nat.size n - 1) () = (Nat.bits n).tail.map (fun _ => ()) := by
  rw [List.map_const', List.length_tail, Nat.size_eq_bits_len]

@[fun_prop] theorem repsz_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => List.replicate (Nat.size (f x) - 1) ()) := by
  have e : (fun x => List.replicate (Nat.size (f x) - 1) ()) = fun x => (Nat.bits (f x)).tail.map (fun _ => ()) := by
    funext x; exact rep_size _
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : Bool) => ()) (as := fun x => (Nat.bits (f x)).tail) (const_c ())
    (Poly.comp Poly.list_tail (Poly.comp bits_poly hf))

@[fun_prop] theorem pow2sz_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => 2 ^ (Nat.size (f x) - 1)) := by
  have := pow2len_c (repsz_c hf); simpa using this
@[fun_prop] theorem pow3sz_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => 3 ^ (Nat.size (f x) - 1)) := by
  have := pow3len_c (repsz_c hf); simpa using this
@[fun_prop] theorem tail_c {β : Type} [Coding β] [Inhabited β] {g : α → List β} (hg : Poly g) :
    Poly (fun x => (g x).tail) := Poly.comp Poly.list_tail hg

end PowPoly

attribute [fun_prop] and_c cons_c min_c max_c fst_c snd_c getD_cc eqtrue_c

theorem dstep_poly : Poly dstep := by
  unfold dstep
  fun_prop


/-! ### The run invariant -/

def DInv (L k j : ℕ) (s : DS) : Prop :=
  s.1 ≤ 2 ∧ s.2.1 ≤ L ∧ s.2.2.1 ≤ L ∧ s.2.2.2.1.length ≤ Nat.size L ∧ s.2.2.2.2.1 ≤ k + 3 ^ Nat.size L ∧
  (∀ x ∈ s.2.2.2.2.2, x ≤ 2 * L + 1) ∧ s.2.2.2.2.2.length ≤ j ∧
  (s.1 = 0 → s.2.1 + s.2.2.1 ≤ L) ∧ (s.1 = 1 → s.2.1 + 2 ^ s.2.2.2.1.length ≤ L)

theorem pow_size_sub_le (n : ℕ) (h : n ≠ 0) : 2 ^ (Nat.size n - 1) ≤ n := by
  rw [size_eq_log n h, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 h

theorem dinv_step {L k j : ℕ} {s : DS} (h : DInv L k j s) : DInv L k (j + 1) (dstep s) := by
  obtain ⟨ph, a, Lr, dl, r, acc⟩ := s
  obtain ⟨hph, ha, hLr, hdl, hr, hacc, hlen, h0, h1⟩ := h
  simp only at hph ha hLr hdl hr hacc hlen h0 h1
  have hsL : Nat.size Lr ≤ Nat.size L := Nat.size_le_size hLr
  have hpow3 : ∀ t, t ≤ Nat.size L → 3 ^ t ≤ 3 ^ Nat.size L := fun t ht => Nat.pow_le_pow_right (by norm_num) ht
  unfold dstep
  simp only
  split_ifs with p0 pL pk p1 pd pr1 pr2 <;> unfold DInv <;> dsimp only
  · exact ⟨by omega, ha, hLr, hdl, hr, hacc, by omega, fun h => by omega, fun h => by omega⟩
  · have hp := pow_size_sub_le Lr pL
    exact ⟨by omega, ha, hLr, by simp; omega, hr, hacc, by omega, fun h => by omega,
      fun _ => by simp; have := h0 p0; omega⟩
  · have hp := pow_size_sub_le Lr pL
    have := h0 p0
    have hs1 : Lr - 2 ^ (Nat.size Lr - 1) ≤ Lr := Nat.sub_le _ _
    have hs2 : r - 3 ^ (Nat.size Lr - 1) ≤ r := Nat.sub_le _ _
    have hs3 : a + 2 ^ (Nat.size Lr - 1) + (Lr - 2 ^ (Nat.size Lr - 1)) = a + Lr := by omega
    refine ⟨by omega, by omega, by omega, hdl, by omega, ?_, by simp; omega, fun _ => by omega, fun h => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · simp at hx; omega
  · have := h1 p1
    refine ⟨by omega, ha, hLr, hdl, hr, ?_, by simp; omega, fun h => by omega, fun h => by omega⟩
    intro x hx
    simp only [List.append_nil] at hx
    exact hacc x hx
  · have := h1 p1
    have h2 : 2 ^ dl.length ≥ 1 := Nat.one_le_two_pow
    refine ⟨by omega, ha, hLr, hdl, hr, ?_, by simp; omega, fun h => by omega, fun h => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx; omega
  · have := h1 p1
    have hl : dl.tail.length + 1 = dl.length := by
      cases dl with
      | nil => simp at pd
      | cons u t => simp
    have hp : 2 ^ dl.tail.length ≤ 2 ^ dl.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨by omega, ha, hLr, by omega, hr, hacc, by omega, fun h => by omega, fun _ => by omega⟩
  · have := h1 p1
    have hl : dl.tail.length + 1 = dl.length := by
      cases dl with
      | nil => simp at pd
      | cons u t => simp
    have e2 : 2 ^ dl.length = 2 ^ dl.tail.length + 2 ^ dl.tail.length := by rw [← hl, pow_succ]; ring
    refine ⟨by omega, by omega, hLr, by omega, by omega, ?_, by simp; omega, fun h => by omega, fun _ => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx; omega
  · have := h1 p1
    have hl : dl.tail.length + 1 = dl.length := by
      cases dl with
      | nil => simp at pd
      | cons u t => simp
    have e3 : 3 * 3 ^ dl.tail.length = 3 ^ dl.length := by rw [← hl, pow_succ]; ring
    have hp2 : 2 ^ dl.tail.length ≤ 2 ^ dl.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hpow3 dl.length hdl
    refine ⟨by omega, ha, hLr, by omega, by omega, ?_, by simp; omega, fun h => by omega, fun _ => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx; omega
  · exact ⟨hph, ha, hLr, hdl, hr, hacc, by omega, h0, h1⟩

theorem dinv_iter (L k : ℕ) : ∀ j, DInv L k j (dstep^[j] (0, 0, L, [], k, []))
  | 0 => ⟨by simp, by simp, le_rfl, by simp, by simp, by simp, by simp, fun _ => by simp, fun h => by simp at h⟩
  | j + 1 => by rw [Function.iterate_succ_apply']; exact dinv_step (dinv_iter L k j)


/-! ### Encoding sizes and the polynomial-time descent -/

theorem bits_len (n : ℕ) : (Nat.bits n).length = Nat.size n := by rw [Nat.size_eq_bits_len]

theorem enc_list_le {β : Type} (e : β → List Bool) (l : List β) (M : ℕ) (h : ∀ x ∈ l, (e x).length ≤ M) :
    (encodeList e l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encodeList]
  | cons x l ih =>
    rw [EncodedList.cons_length]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons]; nlinarith

theorem enc_units (l : List Unit) : (encodeList (fun _ : Unit => ([] : List Bool)) l).length = l.length := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [EncodedList.cons_length, ih]; simp; ring

theorem enc_pair_len {α β : Type} [Coding α] [Coding β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length enc enc x
theorem enc_nat_len (n : ℕ) : (enc n).length = Nat.size n := bits_len n

theorem size_le_of_le {x y : ℕ} (h : x ≤ y) : Nat.size x ≤ Nat.size y := Nat.size_le_size h

theorem dstate_size {L k j : ℕ} {s : DS} (h : DInv L k j s) (hj : j ≤ 2 * Nat.size L + 2) :
    (enc s).length ≤ (2 * (enc (L, k)).length + 6) ^ 2 := by
  obtain ⟨ph, a, Lr, dl, r, acc⟩ := s
  obtain ⟨hph, ha, hLr, hdl, hr, hacc, hlen, -, -⟩ := h
  simp only at hph ha hLr hdl hr hacc hlen
  have hn : (enc (L, k)).length = 2 * (Nat.size L) + 1 + (Nat.size k) := by
    show (encodePair enc enc (L, k)).length = _
    rw [encodePair_length]; show 2 * (Nat.bits L).length + 1 + (Nat.bits k).length = _
    rw [bits_len, bits_len]
  have hph' : Nat.size ph ≤ 2 := Nat.size_le.2 (by omega)
  have ha' : Nat.size a ≤ (Nat.size L) := size_le_of_le ha
  have hLr' : Nat.size Lr ≤ (Nat.size L) := size_le_of_le hLr
  have hr' : Nat.size r ≤ (Nat.size k) + 2 * (Nat.size L) + 1 := by
    rw [Nat.size_le]
    have h1 : k < 2 ^ (Nat.size k) := Nat.lt_size_self k
    have h2 : 3 ^ (Nat.size L) ≤ 2 ^ (2 * (Nat.size L)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) (Nat.size L)
    have h3 : 2 ^ (Nat.size k) ≤ 2 ^ ((Nat.size k) + 2 * (Nat.size L)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (2 * (Nat.size L)) ≤ 2 ^ ((Nat.size k) + 2 * (Nat.size L)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : r < 2 ^ ((Nat.size k) + 2 * (Nat.size L)) + 2 ^ ((Nat.size k) + 2 * (Nat.size L)) := by omega
    rw [pow_succ]; omega
  have hx' : ∀ x ∈ acc, (enc x).length ≤ (Nat.size L) + 1 := by
    intro x hx
    show (Nat.bits x).length ≤ _
    rw [bits_len, Nat.size_le]
    have := hacc x hx
    have := Nat.lt_size_self L
    rw [pow_succ]; omega
  have hacc' : (enc acc).length ≤ acc.length * (2 * ((Nat.size L) + 1) + 1) := enc_list_le Nat.bits acc ((Nat.size L) + 1) hx'
  have hdl' : (enc dl).length = dl.length := enc_units dl
  have hs : (enc (ph, a, Lr, dl, r, acc)).length =
      2 * Nat.size ph + 1 + (2 * Nat.size a + 1 + (2 * Nat.size Lr + 1 + (2 * (enc dl).length + 1 +
        (2 * Nat.size r + 1 + (enc acc).length)))) := by
    simp only [enc_pair_len, enc_nat_len]
  rw [hs, hn]
  have : acc.length * (2 * ((Nat.size L) + 1) + 1) ≤ (2 * (Nat.size L) + 2) * (2 * (Nat.size L) + 3) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem foldl_rep (n : ℕ) (s : DS) : (List.replicate n ()).foldl (fun s _ => dstep s) s = dstep^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

/-- **The closed-form pebble set is polynomial-time.** -/
theorem cfgIt_poly : Poly (fun x : ℕ × ℕ => cfgIt x.1 x.2) := by
  have hxs : Poly (fun x : ℕ × ℕ => List.replicate (2 * Nat.size x.1 + 2) ()) := by
    have e : (fun x : ℕ × ℕ => List.replicate (2 * Nat.size x.1 + 2) ()) =
        fun x => (Nat.bits x.1 ++ Nat.bits x.1).map (fun _ => ()) ++ [(), ()] := by
      funext x
      rw [unit_list_eq ((Nat.bits x.1 ++ Nat.bits x.1).map (fun _ => ()) ++ [(), ()])]
      congr 1; simp [bits_len]; ring
    rw [e]
    refine app_c ?_ (const_c _)
    exact Poly.list_map (f := fun (_ : ℕ × ℕ) (_ : Bool) => ()) (as := fun x => Nat.bits x.1 ++ Nat.bits x.1)
      (const_c ()) (app_c (Poly.comp bits_poly Poly.fst) (Poly.comp bits_poly Poly.fst))
  have hfold : Poly (fun x : ℕ × ℕ => (List.replicate (2 * Nat.size x.1 + 2) ()).foldl (fun s _ => dstep s)
      ((0, 0, x.1, [], x.2, []) : DS)) := by
    refine FptBridge.poly_foldl (op := fun (_ : ℕ × ℕ) (s : DS) (_ : Unit) => dstep s)
      (Poly.comp dstep_poly (Poly.comp Poly.fst Poly.snd)) hxs (by fun_prop)
      ((2 * Polynomial.X + Polynomial.C 6) ^ 2) ?_
    intro x pre suf hps
    have hpre : pre = List.replicate pre.length () := unit_list_eq pre
    have hlen : pre.length ≤ 2 * Nat.size x.1 + 2 := by
      have := congrArg List.length hps; simp at this; omega
    rw [hpre, foldl_rep]
    have := dstate_size (dinv_iter x.1 x.2 pre.length) hlen
    simpa [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul] using this
  have e : (fun x : ℕ × ℕ => cfgIt x.1 x.2) = fun x => 0 :: ((List.replicate (2 * Nat.size x.1 + 2) ()).foldl
      (fun s _ => dstep s) ((0, 0, x.1, [], x.2, []) : DS)).2.2.2.2.2 := by
    funext x; rw [foldl_rep]; rfl
  rw [e]
  fun_prop

end PPADSIS.SubexpSIS.Pebble

end


/-! ## Part: Solutions.C3_parse -/
section

/-! # Parsing the self-delimiting codes `encNat` and `encStr` in polynomial time -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

/-- Number of `(true, b)` pairs before the terminating `false`. -/
def pCnt (w : List Bool) : ℕ := (List.range (w.length + 1)).findIdx (fun j => !(w[2 * j]?.getD false))
/-- The bits carried by those pairs. -/
def pBits (w : List Bool) : List Bool := (List.range (pCnt w)).map (fun j => w[2 * j + 1]?.getD false)
/-- Length of the leading code. -/
def pLen (w : List Bool) : ℕ := 2 * pCnt w + 1
def natVal (w : List Bool) : ℕ := Word.value (pBits w)

theorem pair_get (x rest : List Bool) :
    (∀ j < x.length, (x.flatMap (fun b => [true, b]) ++ rest)[2 * j]? = some true ∧
      (x.flatMap (fun b => [true, b]) ++ rest)[2 * j + 1]? = x[j]?) ∧
    ∀ i, (x.flatMap (fun b => [true, b]) ++ rest)[2 * x.length + i]? = rest[i]? := by
  induction x with
  | nil => simp
  | cons b x ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun j hj => ?_, fun i => ?_⟩
    · cases j with
      | zero => simp
      | succ j =>
        have := h1 j (by simpa using hj)
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 1 + 1 + 1 = 2 * j + 1 + 2 by ring]
        simp only [List.getElem?_cons_succ, List.length_cons, List.getElem?_cons_succ] at *
        simpa [List.append_assoc] using this
    · have := h2 i
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc, List.length_cons] at this ⊢
      rw [show 2 * (x.length + 1) + i = 2 * x.length + i + 1 + 1 by ring]
      simpa [List.append_assoc] using this

theorem enc_get (x rest : List Bool) :
    (∀ j < x.length, (encStr x ++ rest)[2 * j]? = some true ∧ (encStr x ++ rest)[2 * j + 1]? = x[j]?) ∧
    (encStr x ++ rest)[2 * x.length]? = some false ∧
    ∀ i, (encStr x ++ rest)[2 * x.length + 1 + i]? = rest[i]? := by
  obtain ⟨h1, h2⟩ := pair_get x (false :: rest)
  unfold encStr
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨h1, by simpa using h2 0, fun i => by rw [show 2 * x.length + 1 + i = 2 * x.length + (i + 1) by ring, h2]; simp⟩

theorem pCnt_enc (x rest : List Bool) : pCnt (encStr x ++ rest) = x.length := by
  obtain ⟨h1, h2, -⟩ := enc_get x rest
  unfold pCnt
  have hlen : x.length < (List.range ((encStr x ++ rest).length + 1)).length := by
    simp [encStr]; omega
  rw [List.findIdx_eq hlen]
  refine ⟨by simp [h2], fun j hj => ?_⟩
  have := (h1 j (by simpa using hj)).1
  simp [this]

theorem pBits_enc (x rest : List Bool) : pBits (encStr x ++ rest) = x := by
  obtain ⟨h1, -, -⟩ := enc_get x rest
  unfold pBits; rw [pCnt_enc]
  apply List.ext_getElem (by simp)
  intro j hj _
  simp at hj
  simp [(h1 j hj).2, hj]

theorem drop_enc (x rest : List Bool) : (encStr x ++ rest).drop (pLen (encStr x ++ rest)) = rest := by
  unfold pLen; rw [pCnt_enc]
  have : (encStr x).length = 2 * x.length + 1 := by simp [encStr]; ring
  rw [← this, List.drop_left]

theorem encNat_eq (a : ℕ) : encNat a = encStr (Nat.bits a) := rfl

theorem natVal_enc (a : ℕ) (rest : List Bool) : natVal (encNat a ++ rest) = a := by
  rw [encNat_eq, natVal, pBits_enc, Word.value_bits]

attribute [fun_prop] range_c

section P
variable {α : Type} [Coding α]

theorem range_succ_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => List.range ((w x).length + 1)) := by
  have e : (fun x => List.range ((w x).length + 1)) = fun x => List.range ((w x) ++ [false]).length := by
    funext x; simp
  rw [e]; exact range_c (app_c hw (const_c _))

theorem take_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => (l x).take (n x)) := Poly.comp QMCNumericRuntime.parser_take_poly (Poly.pair hl hn)

theorem drop_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => (l x).drop (n x)) := Poly.comp QMCNumericRuntime.parser_drop_poly (Poly.pair hl hn)

@[fun_prop] theorem pCnt_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pCnt (w x)) := by
  unfold pCnt
  exact Poly.list_findIdx (f := fun x (j : ℕ) => !((w x)[2 * j]?.getD false)) (by fun_prop) (range_succ_c hw)

theorem pCnt_le (w : List Bool) : pCnt w ≤ w.length + 1 := by
  unfold pCnt
  have := List.findIdx_le_length (p := fun j => !(w[2 * j]?.getD false)) (xs := List.range (w.length + 1))
  simpa using this

@[fun_prop] theorem pBits_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pBits (w x)) := by
  have e : (fun x => pBits (w x)) = fun x =>
      ((List.range ((w x).length + 1)).take (pCnt (w x))).map (fun j => (w x)[2 * j + 1]?.getD false) := by
    funext x; unfold pBits; rw [List.take_range, min_eq_left (pCnt_le _)]
  rw [e]
  exact Poly.list_map (f := fun x (j : ℕ) => (w x)[2 * j + 1]?.getD false) (by fun_prop)
    (take_c (range_succ_c hw) (pCnt_c hw))

@[fun_prop] theorem pLen_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pLen (w x)) := by
  unfold pLen; fun_prop

@[fun_prop] theorem natVal_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => natVal (w x)) := by
  unfold natVal
  exact Poly.comp ⟨BooleanLists.valueProgram⟩ (pBits_c hw)

end P

/-! ### Sequences of tokens -/

/-- One step of the token scan: record the current position and jump over the token there
(positions are capped at the length of the word). -/
def seqStep (tl : List Bool → ℕ) (w : List Bool) (s : ℕ × List ℕ) : ℕ × List ℕ :=
  (min (s.1 + tl (w.drop s.1)) w.length, s.2 ++ [s.1])

/-- The start positions of `k` consecutive tokens beginning at `p0` (at most `|w|` of them). -/
def seqPos (tl : List Bool → ℕ) (w : List Bool) (p0 k : ℕ) : ℕ × List ℕ :=
  ((w.take k).map (fun _ => ())).foldl (fun s _ => seqStep tl w s) (min p0 w.length, [])

theorem seq_fold {β : Type} (tl : List Bool → ℕ) (dec : List Bool → β) :
    ∀ (ts : List (List Bool)) (pre rest : List Bool) (acc : List ℕ),
      (∀ t ∈ ts, ∀ r, dec (t ++ r) = dec t ∧ tl (t ++ r) = t.length) →
      let w := pre ++ ts.flatten ++ rest
      let s := (List.replicate ts.length ()).foldl (fun s _ => seqStep tl w s) (pre.length, acc)
      s.1 = pre.length + ts.flatten.length ∧
        s.2.map (fun p => dec (w.drop p)) = acc.map (fun p => dec (w.drop p)) ++ ts.map dec
  | [], pre, rest, acc, _ => by simp
  | t :: ts, pre, rest, acc, hts => by
    intro w s
    have ht := hts t (by simp)
    have hw : w = (pre ++ t) ++ ts.flatten ++ rest := by simp [w]
    have hd : w.drop pre.length = t ++ (ts.flatten ++ rest) := by simp [w]
    have hstep : seqStep tl w (pre.length, acc) = ((pre ++ t).length, acc ++ [pre.length]) := by
      unfold seqStep
      rw [hd, (ht _).2]; simp [w]
    have ih := seq_fold tl dec ts (pre ++ t) rest (acc ++ [pre.length]) (fun t' h' => hts t' (by simp [h']))
    simp only at ih
    rw [← hw] at ih
    have hs : s = (List.replicate ts.length ()).foldl (fun s _ => seqStep tl w s)
        ((pre ++ t).length, acc ++ [pre.length]) := by
      simp only [s, List.length_cons, List.replicate_succ, List.foldl_cons, hstep]
    rw [hs]
    refine ⟨by rw [ih.1]; simp; ring, ?_⟩
    rw [ih.2]
    simp [hd, (ht _).1]

theorem seqPos_spec {β : Type} (tl : List Bool → ℕ) (dec : List Bool → β)
    (ts : List (List Bool)) (hts : ∀ t ∈ ts, ∀ r, dec (t ++ r) = dec t ∧ tl (t ++ r) = t.length)
    (hne : ∀ t ∈ ts, t ≠ []) (pre rest : List Bool) :
    let w := pre ++ ts.flatten ++ rest
    (seqPos tl w pre.length ts.length).1 = pre.length + ts.flatten.length ∧
      (seqPos tl w pre.length ts.length).2.map (fun p => dec (w.drop p)) = ts.map dec := by
  intro w
  have hk : ts.length ≤ ts.flatten.length := by
    clear hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have := List.length_pos_iff.2 (hne t (by simp))
      have := ih (fun t' ht' => hne t' (by simp [ht']))
      simp only [List.flatten_cons, List.length_append, List.length_cons]; omega
  have hrep : (w.take ts.length).map (fun _ => ()) = List.replicate ts.length () := by
    rw [List.map_const', List.length_take]; congr 1; simp only [w, List.length_append]; omega
  have hmin : min pre.length w.length = pre.length := by simp only [w, List.length_append]; omega
  unfold seqPos; rw [hrep, hmin]
  have := seq_fold tl dec ts pre rest [] hts
  simp only at this
  have hw : w = pre ++ (ts.flatten ++ rest) := by simp [w]
  rw [hw]
  simpa using this

section SP
variable {α : Type} [Coding α]

theorem enc_bool_list (l : List Bool) : (enc l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (encodeList enc (b :: l)).length = _
    rw [EncodedList.cons_length]; change _ + (enc l).length = _; rw [ih]; simp [enc, Coding.encode, encodeBool]; ring

theorem seqPos_poly (tl : List Bool → ℕ) (htl : Poly tl) :
    Poly (fun a : List Bool × ℕ × ℕ => seqPos tl a.1 a.2.1 a.2.2) := by
  unfold seqPos
  have hst : Poly (fun p : (List Bool × ℕ × ℕ) × ((ℕ × List ℕ) × Unit) => seqStep tl p.1.1 p.2.1) := by
    unfold seqStep
    have h1 : Poly (fun p : (List Bool × ℕ × ℕ) × ((ℕ × List ℕ) × Unit) => tl (p.1.1.drop p.2.1.1)) :=
      Poly.comp htl (drop_c (by fun_prop) (by fun_prop))
    refine Poly.pair (min_c (add_c (by fun_prop) h1) (len_c (by fun_prop))) (app_c (by fun_prop) (cons_c (by fun_prop) (const_c [])))
  refine FptBridge.poly_foldl (op := fun (a : List Bool × ℕ × ℕ) s (_ : Unit) => seqStep tl a.1 s) hst
    (Poly.list_map (f := fun (_ : List Bool × ℕ × ℕ) (_ : Bool) => ()) (const_c ())
      (take_c (by fun_prop) (by fun_prop))) (by fun_prop) ((Polynomial.X + 2) ^ 3) ?_
  intro a pre suf hps
  -- invariant: position ≤ |w|, all recorded positions ≤ |w|, at most |pre| of them
  have inv : ∀ (l : List Unit), l.length ≤ a.1.length →
      let s := l.foldl (fun s _ => seqStep tl a.1 s) (min a.2.1 a.1.length, [])
      s.1 ≤ a.1.length ∧ (∀ p ∈ s.2, p ≤ a.1.length) ∧ s.2.length = l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton l u ih =>
      intro hl
      simp only [List.length_append, List.length_singleton] at hl
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set s0 := List.foldl (fun s x => seqStep tl a.1 s) (min a.2.1 a.1.length, []) l
      have e : seqStep tl a.1 s0 = (min (s0.1 + tl (a.1.drop s0.1)) a.1.length, s0.2 ++ [s0.1]) := rfl
      rw [e]
      refine ⟨min_le_right _ _, fun p hp => ?_, by simp [h3]⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact h2 p hp
      · simp at hp; omega
  have hlen : pre.length ≤ a.1.length := by
    have := congrArg List.length hps; simp at this; omega
  obtain ⟨h1, h2, h3⟩ := inv pre hlen
  set s := pre.foldl (fun s _ => seqStep tl a.1 s) (min a.2.1 a.1.length, [])
  have hw : a.1.length ≤ (enc a).length := by
    have e1 : (enc a).length = 2 * (enc a.1).length + 1 + (enc a.2).length := Pebble.enc_pair_len a
    have e2 := enc_bool_list a.1
    omega
  have hsz : Nat.size a.1.length ≤ a.1.length := by
    rw [Nat.size_le]; exact Nat.lt_two_pow_self
  have hp : ∀ p ∈ s.2, (enc p).length ≤ a.1.length := fun p hp =>
    (Pebble.enc_nat_len p).trans_le ((Nat.size_le_size (h2 p hp)).trans hsz)
  have hl := Pebble.enc_list_le Nat.bits s.2 a.1.length hp
  have e : (enc s).length = 2 * Nat.size s.1 + 1 + (encodeList Nat.bits s.2).length := by
    rw [Pebble.enc_pair_len, Pebble.enc_nat_len]; rfl
  have hs1 : Nat.size s.1 ≤ a.1.length := (Nat.size_le_size h1).trans hsz
  rw [e]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  set n := (enc a).length
  have : s.2.length * (2 * a.1.length + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end SP
end PPADSIS.SubexpSIS.Parse

end


/-! ## Part: Solutions.C3_circ -/
section

/-! # Parsing and evaluating circuit descriptions in polynomial time -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

theorem pLen_enc (a : ℕ) (r : List Bool) : pLen (encNat a ++ r) = (encNat a).length := by
  rw [encNat_eq, pLen, pCnt_enc]; simp [encStr]; ring

theorem natVal_enc' (a : ℕ) (r : List Bool) : natVal (encNat a ++ r) = a := natVal_enc a r

theorem encNat_ne (a : ℕ) : encNat a ≠ [] := by simp [encNat]

/-- A gate as a triple `(tag, i, j)`. -/
def gRep : Gate → ℕ × ℕ × ℕ
  | .const b => (0, if b then 1 else 0, 0)
  | .not i => (1, i, 0)
  | .and i j => (2, i, j)
  | .or i j => (3, i, j)

def gTag (w : List Bool) : ℕ :=
  if w[0]?.getD false then (if w[1]?.getD false then 3 else 2) else (if w[1]?.getD false then 1 else 0)

def gTok (w : List Bool) : ℕ × ℕ × ℕ :=
  if gTag w = 0 then (0, if w[2]?.getD false then 1 else 0, 0)
  else (gTag w, natVal (w.drop 2), if gTag w = 1 then 0 else natVal (w.drop (2 + pLen (w.drop 2))))

def gLen (w : List Bool) : ℕ :=
  if gTag w = 0 then 3 else if gTag w = 1 then 2 + pLen (w.drop 2)
  else 2 + pLen (w.drop 2) + pLen (w.drop (2 + pLen (w.drop 2)))

theorem gate_tok (g : Gate) (r : List Bool) :
    gTok (g.enc ++ r) = gRep g ∧ gLen (g.enc ++ r) = g.enc.length := by
  cases g with
  | const b => cases b <;> simp [gTok, gLen, gTag, Gate.enc, gRep]
  | not i =>
    have e : (Gate.not i).enc ++ r = [false, true] ++ (encNat i ++ r) := by simp [Gate.enc]
    rw [e]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc']; ring
  | and i j =>
    have e : (Gate.and i j).enc ++ r = [true, false] ++ (encNat i ++ (encNat j ++ r)) := by simp [Gate.enc]
    rw [e]
    have hd : ∀ (c d : Bool), List.drop (2 + (encNat i).length) (c :: d :: (encNat i ++ (encNat j ++ r))) = encNat j ++ r := by
      intro c d
      rw [show c :: d :: (encNat i ++ (encNat j ++ r)) = ([c, d] ++ encNat i) ++ (encNat j ++ r) by simp,
        show 2 + (encNat i).length = ([c, d] ++ encNat i).length by simp; ring, List.drop_left]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc', hd]; ring
  | or i j =>
    have e : (Gate.or i j).enc ++ r = [true, true] ++ (encNat i ++ (encNat j ++ r)) := by simp [Gate.enc]
    rw [e]
    have hd : ∀ (c d : Bool), List.drop (2 + (encNat i).length) (c :: d :: (encNat i ++ (encNat j ++ r))) = encNat j ++ r := by
      intro c d
      rw [show c :: d :: (encNat i ++ (encNat j ++ r)) = ([c, d] ++ encNat i) ++ (encNat j ++ r) by simp,
        show 2 + (encNat i).length = ([c, d] ++ encNat i).length by simp; ring, List.drop_left]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc', hd]; ring

theorem gate_ne (g : Gate) : g.enc ≠ [] := by cases g <;> simp [Gate.enc]

/-- A parsed circuit: inputs, gates as triples, outputs. -/
abbrev CR := ℕ × List (ℕ × ℕ × ℕ) × List ℕ

def cRep (C : Circuit) : CR := (C.nIn, C.gates.map gRep, C.outs)

/-- Parse a circuit description at the front of `w`; also return the length read. -/
def parseC (w : List Bool) : CR × ℕ :=
  let p1 := pLen w
  let p2 := p1 + pLen (w.drop p1)
  let sg := seqPos gLen w p2 (natVal (w.drop p1))
  let p4 := sg.1 + pLen (w.drop sg.1)
  let so := seqPos pLen w p4 (natVal (w.drop sg.1))
  ((natVal w, sg.2.map (fun p => gTok (w.drop p)), so.2.map (fun p => natVal (w.drop p))), so.1)

theorem parseC_enc (C : Circuit) (r : List Bool) : parseC (C.enc ++ r) = (cRep C, C.enc.length) := by
  set ng := C.gates.length
  set gs := C.gates.map Gate.enc
  set os := C.outs.map encNat
  have hgs : C.gates.flatMap Gate.enc = gs.flatten := by simp [gs, List.flatMap]
  have hos : C.outs.flatMap encNat = os.flatten := by simp [os, List.flatMap]
  set w := C.enc ++ r with hw
  have hw1 : w = encNat C.nIn ++ (encNat ng ++ (gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r)))) := by
    simp [w, Circuit.enc, hgs, hos, ng]
  -- gate tokens
  have hG := seqPos_spec gLen gTok gs
    (by intro t ht r'; simp only [gs, List.mem_map] at ht; obtain ⟨g, -, rfl⟩ := ht
        exact ⟨by rw [(gate_tok g r').1, ← (gate_tok g []).1, List.append_nil], (gate_tok g r').2⟩)
    (by intro t ht; simp only [gs, List.mem_map] at ht; obtain ⟨g, -, rfl⟩ := ht; exact gate_ne g)
    (encNat C.nIn ++ encNat ng) (encNat C.outs.length ++ (os.flatten ++ r))
  have hO := seqPos_spec pLen natVal os
    (by intro t ht r'; simp only [os, List.mem_map] at ht; obtain ⟨o, -, rfl⟩ := ht
        exact ⟨by rw [natVal_enc', ← List.append_nil (encNat o), natVal_enc'], by rw [pLen_enc]⟩)
    (by intro t ht; simp only [os, List.mem_map] at ht; obtain ⟨o, -, rfl⟩ := ht; exact encNat_ne o)
    (encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length) r
  simp only at hG hO
  have ew1 : encNat C.nIn ++ encNat ng ++ gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r)) = w := by
    rw [hw1]; simp
  have ew2 : encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length ++ os.flatten ++ r = w := by
    rw [hw1]; simp
  rw [ew1] at hG; rw [ew2] at hO
  have hgl : gs.length = ng := by simp [gs, ng]
  have hol : os.length = C.outs.length := by simp [os]
  rw [hgl] at hG; rw [hol] at hO
  -- the reads
  have d1 : pLen w = (encNat C.nIn).length := by rw [hw1, pLen_enc]
  have d1' : w.drop (encNat C.nIn).length = encNat ng ++ (gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r))) := by
    rw [hw1, List.drop_left]
  have d2 : pLen (w.drop (encNat C.nIn).length) = (encNat ng).length := by rw [d1', pLen_enc]
  have v2 : natVal (w.drop (encNat C.nIn).length) = ng := by rw [d1', natVal_enc']
  have hp3 : (encNat C.nIn ++ encNat ng).length + gs.flatten.length =
      (encNat C.nIn ++ encNat ng ++ gs.flatten).length := by simp only [List.length_append]
  have d3 : w.drop (encNat C.nIn ++ encNat ng ++ gs.flatten).length = encNat C.outs.length ++ (os.flatten ++ r) := by
    rw [← ew1, List.drop_left]
  have hp5 : (encNat C.nIn ++ encNat ng ++ gs.flatten).length + (encNat C.outs.length).length =
      (encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length).length := by simp only [List.length_append]
  unfold parseC
  simp only [d1, d2, v2]
  rw [show (encNat C.nIn).length + (encNat ng).length = (encNat C.nIn ++ encNat ng).length by simp]
  rw [hG.1, hp3, d3, pLen_enc, natVal_enc', hp5, hO.1, hG.2, hO.2]
  simp only [cRep, gs, os, List.map_map, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hw1, natVal_enc']
  · apply List.map_congr_left; intro g _
    simp only [Function.comp]; rw [← (gate_tok g []).1, List.append_nil]
  · conv_rhs => rw [← List.map_id C.outs]
    apply List.map_congr_left; intro o _
    simp only [Function.comp, id]; rw [← List.append_nil (encNat o), natVal_enc']
  · simp [Circuit.enc, hgs, hos, gs, os, ng]; ring


/-! ### Polynomial time of the parser -/

section PC
variable {α : Type} [Coding α]

@[fun_prop] theorem gTag_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gTag (w x)) := by
  unfold gTag; fun_prop

@[fun_prop] theorem gTok_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gTok (w x)) := by
  unfold gTok
  have h2 : Poly (fun x => (w x).drop 2) := drop_c hw (const_c 2)
  have h3 : Poly (fun x => (w x).drop (2 + pLen ((w x).drop 2))) := drop_c hw (by fun_prop)
  fun_prop

@[fun_prop] theorem gLen_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gLen (w x)) := by
  unfold gLen
  have h2 : Poly (fun x => (w x).drop 2) := drop_c hw (const_c 2)
  have h3 : Poly (fun x => (w x).drop (2 + pLen ((w x).drop 2))) := drop_c hw (by fun_prop)
  fun_prop

theorem seqPos_c (tl : List Bool → ℕ) (htl : Poly tl) {w : α → List Bool} {p k : α → ℕ}
    (hw : Poly w) (hp : Poly p) (hk : Poly k) : Poly (fun x => seqPos tl (w x) (p x) (k x)) :=
  Poly.comp (f := fun a : List Bool × ℕ × ℕ => seqPos tl a.1 a.2.1 a.2.2) (seqPos_poly tl htl)
    (Poly.pair hw (Poly.pair hp hk))

end PC

def gStart (w : List Bool) : ℕ := pLen w + pLen (w.drop (pLen w))
def sgOf (w : List Bool) : ℕ × List ℕ := seqPos gLen w (gStart w) (natVal (w.drop (pLen w)))
def oStart (w : List Bool) : ℕ := (sgOf w).1 + pLen (w.drop (sgOf w).1)
def soOf (w : List Bool) : ℕ × List ℕ := seqPos pLen w (oStart w) (natVal (w.drop (sgOf w).1))

theorem parseC_eq (w : List Bool) : parseC w =
    ((natVal w, (sgOf w).2.map (fun p => gTok (w.drop p)), (soOf w).2.map (fun p => natVal (w.drop p))), (soOf w).1) :=
  rfl

theorem dropPL_poly : Poly (fun w : List Bool => w.drop (pLen w)) := drop_c Poly.identity (pLen_c Poly.identity)
theorem gStart_poly : Poly gStart := by
  unfold gStart; exact add_c (pLen_c Poly.identity) (pLen_c dropPL_poly)
theorem sgOf_poly : Poly sgOf := by
  unfold sgOf; exact seqPos_c gLen (gLen_c Poly.identity) Poly.identity gStart_poly (natVal_c dropPL_poly)
theorem dropSG_poly : Poly (fun w : List Bool => w.drop (sgOf w).1) :=
  drop_c Poly.identity (Poly.comp Poly.fst sgOf_poly)
theorem oStart_poly : Poly oStart := by
  unfold oStart; exact add_c (Poly.comp Poly.fst sgOf_poly) (pLen_c dropSG_poly)
theorem soOf_poly : Poly soOf := by
  unfold soOf; exact seqPos_c pLen (pLen_c Poly.identity) Poly.identity oStart_poly (natVal_c dropSG_poly)

theorem mapTok_poly : Poly (fun a : List Bool × List ℕ => a.2.map (fun p => gTok (a.1.drop p))) := by
  refine Poly.list_map (f := fun (a : List Bool × List ℕ) (p : ℕ) => gTok (a.1.drop p)) ?_ Poly.snd
  exact gTok_c (drop_c (Poly.comp Poly.fst Poly.fst) Poly.snd)

theorem mapNat_poly : Poly (fun a : List Bool × List ℕ => a.2.map (fun p => natVal (a.1.drop p))) := by
  refine Poly.list_map (f := fun (a : List Bool × List ℕ) (p : ℕ) => natVal (a.1.drop p)) ?_ Poly.snd
  exact natVal_c (drop_c (Poly.comp Poly.fst Poly.fst) Poly.snd)

attribute [irreducible] gStart sgOf oStart soOf

set_option maxHeartbeats 1000000 in
theorem mapG_poly : Poly (fun w : List Bool => (sgOf w).2.map (fun p => gTok (w.drop p))) :=
  Poly.comp (f := fun a : List Bool × List ℕ => a.2.map (fun p => gTok (a.1.drop p)))
    (g := fun w => (w, (sgOf w).2)) mapTok_poly (Poly.pair Poly.identity (Poly.comp Poly.snd sgOf_poly))

set_option maxHeartbeats 1000000 in
theorem mapO_poly : Poly (fun w : List Bool => (soOf w).2.map (fun p => natVal (w.drop p))) :=
  Poly.comp (f := fun a : List Bool × List ℕ => a.2.map (fun p => natVal (a.1.drop p)))
    (g := fun w => (w, (soOf w).2)) mapNat_poly (Poly.pair Poly.identity (Poly.comp Poly.snd soOf_poly))

set_option maxHeartbeats 1000000 in
theorem parseC_poly : Poly parseC := by
  have e : parseC = (fun w : List Bool => ((natVal w, (sgOf w).2.map (fun p => gTok (w.drop p)),
      (soOf w).2.map (fun p => natVal (w.drop p))), (soOf w).1)) := funext parseC_eq
  rw [e]
  exact Poly.pair (Poly.pair (natVal_c Poly.identity) (Poly.pair mapG_poly mapO_poly)) (Poly.comp Poly.fst soOf_poly)


/-! ### Evaluating a parsed circuit -/

def gVal (ws : List Bool) (g : ℕ × ℕ × ℕ) : Bool :=
  if g.1 = 0 then decide (g.2.1 = 1)
  else if g.1 = 1 then !(ws[g.2.1]?.getD false)
  else if g.1 = 2 then (ws[g.2.1]?.getD false && ws[g.2.2]?.getD false)
  else (ws[g.2.1]?.getD false || ws[g.2.2]?.getD false)

def wires (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) : List Bool := gs.foldl (fun ws g => ws ++ [gVal ws g]) x

def evalR (c : CR) (x : List Bool) : List Bool := c.2.2.map (fun o => (wires c.2.1 x)[o]?.getD false)

theorem gVal_rep (ws : List Bool) (g : Gate) : gVal ws (gRep g) = g.value ws := by
  cases g with
  | const b => cases b <;> simp [gVal, gRep, Gate.value]
  | not i => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]
  | and i j => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]
  | or i j => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]

theorem evalR_rep (C : Circuit) (x : List Bool) : evalR (cRep C) x = C.eval x := by
  unfold evalR cRep wires Circuit.eval
  simp only [List.foldl_map, gVal_rep, List.getD_eq_getElem?_getD]

theorem len_le_enc {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    show _ ≤ (encodeList enc (x :: l)).length
    rw [EncodedList.cons_length]; change _ ≤ _ + (enc l).length; simp; omega

theorem wires_len (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) : (wires gs x).length = x.length + gs.length := by
  unfold wires
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; ring

theorem gVal_poly : Poly (fun p : List Bool × (ℕ × ℕ × ℕ) => gVal p.1 p.2) := by
  unfold gVal; fun_prop

theorem wires_poly : Poly (fun a : List (ℕ × ℕ × ℕ) × List Bool => wires a.1 a.2) := by
  unfold wires
  refine FptBridge.poly_foldl (op := fun (_ : List (ℕ × ℕ × ℕ) × List Bool) ws g => ws ++ [gVal ws g])
    ?_ Poly.fst Poly.snd (Polynomial.C 3 * Polynomial.X) ?_
  · have := gVal_poly
    refine app_c (Poly.comp Poly.fst Poly.snd) (cons_c ?_ (const_c []))
    exact Poly.comp (f := fun p : List Bool × (ℕ × ℕ × ℕ) => gVal p.1 p.2) (g := fun p : (List (ℕ × ℕ × ℕ) × List Bool) × (List Bool × (ℕ × ℕ × ℕ)) => p.2) this Poly.snd
  · intro a pre suf hps
    have h1 := wires_len pre a.2
    unfold wires at h1
    rw [enc_bool_list, h1]
    have hp : pre.length ≤ a.1.length := by rw [hps]; simp
    have h2 := len_le_enc a.1
    have h3 := enc_bool_list a.2
    have h4 := Pebble.enc_pair_len a
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

theorem evalR_poly : Poly (fun a : CR × List Bool => evalR a.1 a.2) := by
  unfold evalR
  have hw : Poly (fun a : CR × List Bool => wires a.1.2.1 a.2) :=
    Poly.comp (f := fun a : List (ℕ × ℕ × ℕ) × List Bool => wires a.1 a.2) wires_poly
      (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)) Poly.snd)
  exact Poly.list_map (f := fun (a : CR × List Bool) (o : ℕ) => (wires a.1.2.1 a.2)[o]?.getD false)
    (Poly.list_getD_comp false (Poly.comp hw Poly.fst) Poly.snd) (by fun_prop)


/-! ### Parsing an RSVL instance -/

/-- A parsed RSVL instance: `m`, `S`, `V`, `L`, `v0`. -/
abbrev IR := ℕ × CR × CR × ℕ × List Bool

def iRep (I : RSVLInstance) : IR := (I.m, cRep I.S, cRep I.V, I.L, I.v0)

def q1 (w : List Bool) : ℕ := pLen w
def q2 (w : List Bool) : ℕ := q1 w + (parseC (w.drop (q1 w))).2
def q3 (w : List Bool) : ℕ := q2 w + (parseC (w.drop (q2 w))).2
def q4 (w : List Bool) : ℕ := q3 w + pLen (w.drop (q3 w))

def parseI (w : List Bool) : IR :=
  (natVal w, (parseC (w.drop (q1 w))).1, (parseC (w.drop (q2 w))).1, natVal (w.drop (q3 w)), pBits (w.drop (q4 w)))

theorem parseI_enc (I : RSVLInstance) : parseI I.enc = iRep I := by
  have hw : I.enc = encNat I.m ++ (I.S.enc ++ (I.V.enc ++ (encNat I.L ++ (encStr I.v0 ++ [])))) := by
    simp [RSVLInstance.enc]
  have e1 : q1 I.enc = (encNat I.m).length := by unfold q1; rw [hw, pLen_enc]
  have d1 : I.enc.drop (q1 I.enc) = I.S.enc ++ (I.V.enc ++ (encNat I.L ++ (encStr I.v0 ++ []))) := by
    rw [e1, hw, List.drop_left]
  have e2 : q2 I.enc = (encNat I.m ++ I.S.enc).length := by
    unfold q2; rw [d1, parseC_enc, e1]; simp only [List.length_append]
  have d2 : I.enc.drop (q2 I.enc) = I.V.enc ++ (encNat I.L ++ (encStr I.v0 ++ [])) := by
    rw [e2, hw, ← List.append_assoc, List.drop_left]
  have e3 : q3 I.enc = (encNat I.m ++ I.S.enc ++ I.V.enc).length := by
    unfold q3; rw [d2, parseC_enc, e2]; simp only [List.length_append, Nat.add_assoc]
  have d3 : I.enc.drop (q3 I.enc) = encNat I.L ++ (encStr I.v0 ++ []) := by
    rw [e3, hw]; simp only [← List.append_assoc]; rw [List.append_assoc _ (encNat I.L), List.append_assoc _ (encNat I.L ++ _)]
    rw [List.drop_left]
  have e4 : q4 I.enc = (encNat I.m ++ I.S.enc ++ I.V.enc ++ encNat I.L).length := by
    unfold q4; rw [d3, pLen_enc, e3]; simp only [List.length_append, Nat.add_assoc]
  have d4 : I.enc.drop (q4 I.enc) = encStr I.v0 ++ [] := by
    rw [e4, hw]; simp only [← List.append_assoc]; rw [List.append_assoc _ (encStr I.v0), List.drop_left]
  unfold parseI iRep
  rw [d1, d2, d3, d4, parseC_enc, parseC_enc, natVal_enc', pBits_enc, hw, natVal_enc']

theorem q1_poly : Poly q1 := pLen_c Poly.identity
theorem q2_poly : Poly q2 := by
  unfold q2; exact add_c q1_poly (Poly.comp Poly.snd (Poly.comp parseC_poly (drop_c Poly.identity q1_poly)))
theorem q3_poly : Poly q3 := by
  unfold q3; exact add_c q2_poly (Poly.comp Poly.snd (Poly.comp parseC_poly (drop_c Poly.identity q2_poly)))
theorem q4_poly : Poly q4 := by
  unfold q4; exact add_c q3_poly (pLen_c (drop_c Poly.identity q3_poly))

attribute [irreducible] q1 q2 q3 q4

set_option maxHeartbeats 1000000 in
theorem parseI_poly : Poly parseI := by
  unfold parseI
  exact Poly.pair (natVal_c Poly.identity)
    (Poly.pair (Poly.comp Poly.fst (Poly.comp parseC_poly (drop_c Poly.identity q1_poly)))
      (Poly.pair (Poly.comp Poly.fst (Poly.comp parseC_poly (drop_c Poly.identity q2_poly)))
        (Poly.pair (natVal_c (drop_c Poly.identity q3_poly)) (pBits_c (drop_c Poly.identity q4_poly)))))

end PPADSIS.SubexpSIS.Parse

end


/-! ## Part: Solutions.C3_vertex -/
section

/-! # Bit encoding of line vertices -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble

/-! ### Big-endian bits -/

theorem valBE_cons (b : Bool) (l : List Bool) : valBE (b :: l) = (if b then 1 else 0) * 2 ^ l.length + valBE l := by
  have key : ∀ (l : List Bool) (c : ℕ), l.foldl (fun acc b => 2 * acc + if b then 1 else 0) c =
      c * 2 ^ l.length + l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
    intro l; induction l with
    | nil => intro c; simp
    | cons x l ih => intro c; simp only [List.foldl_cons]; rw [ih, ih (2 * 0 + _)]; split_ifs <;> simp [pow_succ] <;> ring
  unfold valBE; simp only [List.foldl_cons]; rw [key]; simp

theorem valBE_bitsBE : ∀ (w a : ℕ), valBE (bitsBE w a) = a % 2 ^ w
  | 0, a => by simp [bitsBE, valBE, Nat.mod_one]
  | w + 1, a => by
    rw [bitsBE, valBE_cons, valBE_bitsBE w a, length_bitsBE, Nat.pow_succ, Nat.mod_mul]
    have : a / 2 ^ w % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : a / 2 ^ w % 2 = 1
    · simp [h]; ring
    · have h0 : a / 2 ^ w % 2 = 0 := by omega
      simp [h, h0]
where length_bitsBE : ∀ w a, (bitsBE w a).length = w
  | 0, _ => rfl
  | w + 1, a => by simp [bitsBE, length_bitsBE w a]

theorem bitsBE_len (w a : ℕ) : (bitsBE w a).length = w := valBE_bitsBE.length_bitsBE w a

theorem bitsBE_eq : ∀ (w a : ℕ), bitsBE w a = (List.range w).reverse.map (fun t => (Nat.bits a)[t]?.getD false)
  | 0, a => rfl
  | w + 1, a => by
    rw [bitsBE, bitsBE_eq w a, List.range_succ, List.reverse_append, List.map_append]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]; rfl

/-! ### The layout -/

def wC (n : ℕ) : ℕ := 2 * n + 2
def wS (n : ℕ) : ℕ := 2 * n + 1
def nS (n : ℕ) : ℕ := 2 * n + 3
/-- Length of a vertex code. -/
def vLen (n : ℕ) : ℕ := wC n + nS n * wS n

abbrev V := Vtx (List Bool)

def slotEnc (n : ℕ) (y : V) (j : ℕ) : List Bool :=
  if j < y.2.length then true :: ((y.2.getD j ([], 0)).1 ++ bitsBE n (y.2.getD j ([], 0)).2)
  else List.replicate (wS n) false

def encV (n : ℕ) (y : V) : List Bool := bitsBE (wC n) y.1 ++ (List.range (nS n)).flatMap (slotEnc n y)

def slotAt (n : ℕ) (z : List Bool) (j : ℕ) : List Bool := (z.drop (wC n + j * wS n)).take (wS n)

def decV (n : ℕ) (z : List Bool) : V :=
  (valBE (z.take (wC n)),
    ((List.range (nS n)).filter (fun j => (slotAt n z j).head?.getD false)).map
      (fun j => ((slotAt n z j).tail.take n, valBE ((slotAt n z j).tail.drop n))))

/-- `y` fits the layout. -/
def Rep (n : ℕ) (y : V) : Prop :=
  y.1 < 2 ^ wC n ∧ y.2.length ≤ nS n ∧ ∀ p ∈ y.2, p.1.length = n ∧ p.2 < 2 ^ n

theorem slotEnc_len (n : ℕ) (y : V) (hy : Rep n y) (j : ℕ) : (slotEnc n y j).length = wS n := by
  unfold slotEnc
  split_ifs with h
  · have hm : y.2.getD j ([], 0) ∈ y.2 := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    have hl := (hy.2.2 _ hm).1
    simp only [List.length_cons, List.length_append, hl, bitsBE_len, wS]; ring
  · simp

theorem drop_app_len {β : Type} {A R : List β} {k : ℕ} (h : A.length = k) (i : ℕ) :
    (A ++ R).drop (k + i) = R.drop i := by subst h; simp [List.drop_append]
theorem take_app_len {β : Type} {A R : List β} {k : ℕ} (h : A.length = k) : (A ++ R).take k = A := by
  subst h; exact List.take_left

theorem block_get {β : Type} (B : ℕ) : ∀ (bs : List (List β)), (∀ b ∈ bs, b.length = B) →
    ∀ j (hj : j < bs.length), (bs.flatten.drop (j * B)).take B = bs[j]
  | [], _, j, hj => by simp at hj
  | b :: bs, hb, j, hj => by
    have hb0 := hb b (by simp)
    cases j with
    | zero => simp [← hb0]
    | succ j =>
      have ih := block_get B bs (fun b' h' => hb b' (by simp [h'])) j (by simpa using hj)
      rw [List.flatten_cons, show (j + 1) * B = b.length + j * B by rw [hb0]; ring, ← List.drop_drop,
        List.drop_left]
      simpa using ih

theorem encV_len (n : ℕ) (y : V) (hy : Rep n y) : (encV n y).length = vLen n := by
  unfold encV vLen
  rw [List.length_append, bitsBE_len, List.length_flatMap]
  rw [List.map_congr_left (fun j _ => slotEnc_len n y hy j)]
  simp [List.sum_replicate]

theorem slotAt_enc (n : ℕ) (y : V) (hy : Rep n y) (j : ℕ) (hj : j < nS n) :
    slotAt n (encV n y) j = slotEnc n y j := by
  unfold slotAt encV
  rw [drop_app_len (bitsBE_len _ _), List.flatMap_def]
  have := block_get (wS n) ((List.range (nS n)).map (slotEnc n y))
    (by intro b hb; simp only [List.mem_map] at hb; obtain ⟨j, -, rfl⟩ := hb; exact slotEnc_len n y hy j)
    j (by simpa using hj)
  rw [this]; simp

theorem range_filter_lt : ∀ (K a : ℕ), a ≤ K → (List.range K).filter (fun j => decide (j < a)) = List.range a
  | 0, a, h => by simp at h; subst h; simp
  | K + 1, a, h => by
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge K a with hK | hK
    · have ha : a = K + 1 := by omega
      subst ha
      rw [List.filter_eq_self.2 (by intro x hx; simp at hx; simp; omega)]
      simp [List.range_succ]
    · rw [range_filter_lt K a hK]; simp; omega

theorem decV_enc (n : ℕ) (y : V) (hy : Rep n y) : decV n (encV n y) = y := by
  obtain ⟨y1, ps⟩ := y
  obtain ⟨h1, h2, h3⟩ := hy
  have hy : Rep n (y1, ps) := ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  unfold decV
  have hc : (encV n (y1, ps)).take (wC n) = bitsBE (wC n) y1 := by
    unfold encV; rw [take_app_len (bitsBE_len _ _)]
  have hfilt : (List.range (nS n)).filter (fun j => (slotAt n (encV n (y1, ps)) j).head?.getD false) =
      List.range ps.length := by
    rw [← range_filter_lt (nS n) ps.length h2]
    apply List.filter_congr; intro j hj
    rw [slotAt_enc n _ hy j (List.mem_range.1 hj)]
    unfold slotEnc; split_ifs with h
    · simp [h]
    · simp only [wS, List.replicate_succ, List.head?_cons, Option.getD_some]; simp [h]
  rw [hc, valBE_bitsBE, Nat.mod_eq_of_lt h1, hfilt]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range]
  rw [slotAt_enc n _ hy j (by omega)]
  unfold slotEnc
  rw [if_pos (by simpa using hj)]
  have hgd : ps.getD j ([], 0) = ps[j] := by simp [List.getD_eq_getElem?_getD, hj]
  simp only [hgd, List.tail_cons]
  have hl := (h3 ps[j] (List.getElem_mem hj)).1
  have hi := (h3 ps[j] (List.getElem_mem hj)).2
  rw [take_app_len hl, show n = ps[j].1.length from hl.symm, List.drop_left, ← show n = ps[j].1.length from hl.symm,
    valBE_bitsBE, Nat.mod_eq_of_lt hi]


/-! ### Polynomial time of the vertex code (the width parameter is the length of a list) -/

theorem valBE_eq (l : List Bool) : valBE l = Word.value l.reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    unfold valBE at *; rw [List.foldl_append, ih]; simp [Word.value_append]; cases b <;> simp; ring

theorem valBE_poly : Poly valBE := by
  rw [show valBE = fun l => Word.value l.reverse from funext valBE_eq]
  exact Poly.comp ⟨BooleanLists.valueProgram⟩ QMCNumericRuntime.parser_reverse_poly

section VP
variable {α : Type} [Coding α]

@[fun_prop] theorem valBE_c {l : α → List Bool} (hl : Poly l) : Poly (fun x => valBE (l x)) := Poly.comp valBE_poly hl

/-- A unary list of length `c₁ |u| + c₀`. -/
def uLin (c1 c0 : ℕ) (u : List Bool) : List Unit :=
  ((List.replicate c1 ()).flatMap (fun _ => u.map (fun _ => ()))) ++ List.replicate c0 ()

theorem uLin_len (c1 c0 : ℕ) (u : List Bool) : (uLin c1 c0 u).length = c1 * u.length + c0 := by
  simp [uLin, List.length_flatMap, List.sum_replicate]

theorem uLin_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) : Poly (fun x => uLin c1 c0 (u x)) := by
  unfold uLin
  refine app_c ?_ (const_c _)
  refine Poly.list_flatMap (f := fun x (_ : Unit) => (u x).map (fun _ => ())) ?_ (const_c _)
  exact Poly.list_map (f := fun (_ : α × Unit) (_ : Bool) => ()) (const_c ()) (Poly.comp hu Poly.fst)

variable [Inhabited α]

/-- `List.range` of a linear function of a list length. -/
theorem rangeLin_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => List.range (c1 * (u x).length + c0)) := by
  have e : (fun x => List.range (c1 * (u x).length + c0)) = fun x => List.range (uLin c1 c0 (u x)).length := by
    funext x; rw [uLin_len]
  rw [e]; exact range_c (uLin_c c1 c0 hu)

theorem bitsBE_c (c1 c0 : ℕ) {u : α → List Bool} {a : α → ℕ} (hu : Poly u) (ha : Poly a) :
    Poly (fun x => bitsBE (c1 * (u x).length + c0) (a x)) := by
  have e : (fun x => bitsBE (c1 * (u x).length + c0) (a x)) =
      fun x => (List.range (c1 * (u x).length + c0)).reverse.map (fun t => (Nat.bits (a x))[t]?.getD false) := by
    funext x; rw [bitsBE_eq]
  rw [e]
  refine Poly.list_map (f := fun x (t : ℕ) => (Nat.bits (a x))[t]?.getD false) ?_
    (Poly.comp QMCNumericRuntime.parser_reverse_poly (rangeLin_c c1 c0 hu))
  exact Poly.list_getD_comp false (Poly.comp bits_poly (Poly.comp ha Poly.fst)) Poly.snd

theorem bitsBE1_c {u : α → List Bool} {a : α → ℕ} (hu : Poly u) (ha : Poly a) :
    Poly (fun x => bitsBE (u x).length (a x)) := by simpa using bitsBE_c 1 0 hu ha

theorem rep_c (c1 c0 : ℕ) (b : Bool) {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => List.replicate (c1 * (u x).length + c0) b) := by
  have e : (fun x => List.replicate (c1 * (u x).length + c0) b) = fun x => (uLin c1 c0 (u x)).map (fun _ => b) := by
    funext x; rw [List.map_const', uLin_len]
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : Unit) => b) (const_c b) (uLin_c c1 c0 hu)

theorem encV_c {u : α → List Bool} {y : α → V} (hu : Poly u) (hy : Poly y) :
    Poly (fun x => encV (u x).length (y x)) := by
  unfold encV wC nS slotEnc wS
  refine app_c (bitsBE_c 2 2 hu (Poly.comp Poly.fst hy)) ?_
  refine Poly.list_flatMap (f := fun x j => if j < (y x).2.length then true :: (((y x).2.getD j ([], 0)).1 ++
      bitsBE (u x).length ((y x).2.getD j ([], 0)).2) else List.replicate (2 * (u x).length + 1) false) ?_
    (rangeLin_c 2 3 hu)
  have hg : Poly (fun p : α × ℕ => (y p.1).2.getD p.2 ([], 0)) := by
    have : (fun p : α × ℕ => (y p.1).2.getD p.2 ([], 0)) = fun p => (y p.1).2[p.2]?.getD ([], 0) := by
      funext p; rw [List.getD_eq_getElem?_getD]
    rw [this]; exact Poly.list_getD_comp _ (Poly.comp Poly.snd (Poly.comp hy Poly.fst)) Poly.snd
  have hb : Poly (fun p : α × ℕ => bitsBE (u p.1).length ((y p.1).2.getD p.2 ([], 0)).2) :=
    bitsBE1_c (Poly.comp hu Poly.fst) (Poly.comp Poly.snd hg)
  have hr : Poly (fun p : α × ℕ => List.replicate (2 * (u p.1).length + 1) false) := rep_c 2 1 false (Poly.comp hu Poly.fst)
  have : (fun p : α × ℕ => if p.2 < (y p.1).2.length then true :: (((y p.1).2.getD p.2 ([], 0)).1 ++
      bitsBE (u p.1).length ((y p.1).2.getD p.2 ([], 0)).2) else List.replicate (2 * (u p.1).length + 1) false) =
      fun p => if decide (p.2 < (y p.1).2.length) then true :: (((y p.1).2.getD p.2 ([], 0)).1 ++
      bitsBE (u p.1).length ((y p.1).2.getD p.2 ([], 0)).2) else List.replicate (2 * (u p.1).length + 1) false := by
    funext p; simp
  rw [this]
  refine Poly.ite (by fun_prop) (cons_c (const_c true) (app_c (Poly.comp Poly.fst hg) hb)) hr

theorem slotAt_c {u : α → List Bool} {z : α → List Bool} {k : α → ℕ} (hu : Poly u) (hz : Poly z) (hk : Poly k) :
    Poly (fun x => slotAt (u x).length (z x) (k x)) := by
  unfold slotAt wC wS
  have hn : Poly (fun x => (u x).length) := len_c hu
  exact take_c (drop_c hz (add_c (add_c (mul_c (const_c 2) hn) (const_c 2)) (mul_c hk (add_c (mul_c (const_c 2) hn) (const_c 1)))))
    (add_c (mul_c (const_c 2) hn) (const_c 1))

theorem decV_c {u : α → List Bool} {z : α → List Bool} (hu : Poly u) (hz : Poly z) :
    Poly (fun x => decV (u x).length (z x)) := by
  unfold decV
  have hn : Poly (fun x => (u x).length) := len_c hu
  refine Poly.pair (valBE_c (take_c hz (by unfold wC; exact add_c (mul_c (const_c 2) hn) (const_c 2)))) ?_
  have hs : Poly (fun p : α × ℕ => slotAt (u p.1).length (z p.1) p.2) :=
    slotAt_c (Poly.comp hu Poly.fst) (Poly.comp hz Poly.fst) Poly.snd
  have hf : Poly (fun x => (List.range (nS (u x).length)).filter (fun j => (slotAt (u x).length (z x) j).head?.getD false)) := by
    refine Poly.list_filter (f := fun x j => (slotAt (u x).length (z x) j).head?.getD false) ?_ ?_
    · exact Poly.list_head_comp false hs
    · unfold nS; exact rangeLin_c 2 3 hu
  refine Poly.list_map (f := fun x j => ((slotAt (u x).length (z x) j).tail.take (u x).length,
    valBE ((slotAt (u x).length (z x) j).tail.drop (u x).length))) ?_ hf
  have ht : Poly (fun p : α × ℕ => (slotAt (u p.1).length (z p.1) p.2).tail) := tail_c hs
  have hn' : Poly (fun p : α × ℕ => (u p.1).length) := len_c (Poly.comp hu Poly.fst)
  exact Poly.pair (take_c ht hn') (valBE_c (drop_c ht hn'))

end VP
end PPADSIS.SubexpSIS.Parse

end


/-! ## Part: Solutions.C3_line -/
section

/-! # The Bennett line, computably -/

namespace PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse

/-! ### Sorting a configuration -/

def ins (x : ℕ) (l : List ℕ) : List ℕ := l.filter (fun y => decide (y < x)) ++ x :: l.filter (fun y => decide (x < y))
def srt (c : List ℕ) : List ℕ := c.foldl (fun l x => ins x l) []

theorem ins_spec (x : ℕ) (l : List ℕ) (h : l.Pairwise (· < ·)) :
    (ins x l).Pairwise (· < ·) ∧ ∀ y, y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  unfold ins
  refine ⟨?_, fun y => ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨h.filter _, ⟨fun a ha => by simp at ha; exact ha.2, h.filter _⟩, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hb
    rcases hb with rfl | hb
    · exact ha.2
    · exact ha.2.trans hb.2
  · simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h | h | h) <;> tauto
    · rintro (h | h)
      · tauto
      · rcases lt_trichotomy y x with hy | hy | hy <;> tauto

theorem srt_spec (c : List ℕ) : (srt c).Pairwise (· < ·) ∧ ∀ y, y ∈ srt c ↔ y ∈ c := by
  have key : ∀ (c : List ℕ) (l : List ℕ), l.Pairwise (· < ·) →
      (c.foldl (fun l x => ins x l) l).Pairwise (· < ·) ∧
        ∀ y, y ∈ c.foldl (fun l x => ins x l) l ↔ y ∈ c ∨ y ∈ l := by
    intro c
    induction c with
    | nil => intro l h; simpa using h
    | cons x c ih =>
      intro l h
      obtain ⟨h1, h2⟩ := ins_spec x l h
      obtain ⟨h3, h4⟩ := ih (ins x l) h1
      refine ⟨h3, fun y => ?_⟩
      simp only [List.foldl_cons, h4, h2, List.mem_cons]; tauto
  obtain ⟨h1, h2⟩ := key c [] List.Pairwise.nil
  unfold srt; exact ⟨h1, fun y => by simpa using h2 y⟩

theorem sort_eq_srt (c : List ℕ) : (c.toFinset).sort (· ≤ ·) = srt c := by
  obtain ⟨h1, h2⟩ := srt_spec c
  have hn : (srt c).Nodup := h1.imp ne_of_lt
  have ht : (srt c).toFinset = c.toFinset := by ext y; simp [h2]
  rw [← ht]
  exact (List.toFinset_sort (r := (· ≤ ·)) hn).2 (h1.imp le_of_lt)

/-- The sorted index set of step `k`. -/
def sI (L k : ℕ) : List ℕ := srt (cfgIt L k)

theorem I_eq {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L k : ℕ) :
    (bennett S V v0 L).I k = (cfgIt L k).toFinset := by
  rw [cfgIt_eq]; exact (bennett_I S V v0 L k).1

theorem sort_I {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L k : ℕ) :
    ((bennett S V v0 L).I k).sort (· ≤ ·) = sI L k := by
  rw [I_eq, sort_eq_srt]; rfl

/-! ### The number of steps -/

def tern (n : ℕ) : ℕ := (Nat.bits n).foldr (fun b acc => (if b then 1 else 0) + 3 * acc) 0

theorem tern_bit (b : Bool) (n : ℕ) : tern (Nat.bit b n) = (if b then 1 else 0) + 3 * tern n := by
  by_cases h : n = 0 → b = true
  · unfold tern; rw [Nat.bits_append_bit n b h]; rfl
  · push Not at h; obtain ⟨rfl, hb⟩ := h; simp at hb; subst hb; simp [tern]

theorem tern_pow_add : ∀ (d r : ℕ), r < 2 ^ d → tern (2 ^ d + r) = 3 ^ d + tern r
  | 0, r, h => by
    have : r = 0 := by simpa using h
    subst this; simp [tern]
  | d + 1, r, h => by
    have e1 : 2 ^ (d + 1) + r = Nat.bit (decide (r % 2 = 1)) (2 ^ d + r / 2) := by
      rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;> simp [h', pow_succ] <;> omega
    have e2 : r = Nat.bit (decide (r % 2 = 1)) (r / 2) := by
      rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;> simp [h'] <;> omega
    rw [e1, tern_bit, tern_pow_add d (r / 2) (by rw [pow_succ] at h; omega)]
    conv_rhs => rw [e2, tern_bit]
    ring

theorem sched_len : ∀ (L a : ℕ), (sched a L).length = tern L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a
  by_cases hL : L = 0
  · subst hL; rw [sched]; simp [tern]
  rw [sched, dif_neg hL, List.length_append, length_up, ih _ (by
    have := Nat.pow_log_le_self 2 hL; have := Nat.one_le_two_pow (n := Nat.log 2 L); omega)]
  have h1 := Nat.pow_log_le_self 2 hL
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
  have := tern_pow_add (Nat.log 2 L) (L - 2 ^ Nat.log 2 L) (by rw [pow_succ] at h2; omega)
  rw [show 2 ^ Nat.log 2 L + (L - 2 ^ Nat.log 2 L) = L by omega] at this
  rw [this]

theorem T_eq {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ) :
    (bennett S V v0 L).T = tern L + 1 := by
  simp only [bennett]; rw [sched_len]


/-! ### Computable successor, predecessor and meter -/

def memB (x : ℕ) (l : List ℕ) : Bool := !(l.filter (fun y => decide (y = x))).isEmpty
def eqN (a b : List ℕ) : Bool :=
  decide (a.length = b.length) && ((a.zip b).filter (fun p => !decide (p.1 = p.2))).isEmpty

section M
variable (Sf : List Bool → List Bool) (Vf : List Bool → ℕ → Bool) (v0 : List Bool) (L : ℕ)

def allV (c : List (List Bool × ℕ)) : Bool := (c.filter (fun p => !Vf p.1 p.2)).isEmpty
def validC (y : V) : Bool := decide (y.1 ≤ tern L + 1) && eqN (y.2.map Prod.snd) (sI L y.1) && allV Vf y.2
def lookC (c : List (List Bool × ℕ)) (i : ℕ) : List Bool :=
  ((c.filter (fun p => decide (p.2 = i))).map Prod.fst).head?.getD v0
def transC (A B : List ℕ) (c : List (List Bool × ℕ)) : List (List Bool × ℕ) :=
  B.map (fun i => (if memB i A then lookC v0 c i else Sf (lookC v0 c (i - 1)), i))
def succC (y : V) : V :=
  if validC Vf L y && decide (y.1 < tern L + 1) then (y.1 + 1, transC Sf v0 (cfgIt L y.1) (sI L (y.1 + 1)) y.2) else y
def predC (y : V) : V :=
  if validC Vf L y && decide (0 < y.1) then (y.1 - 1, transC Sf v0 (cfgIt L y.1) (sI L (y.1 - 1)) y.2) else y
def meterC (y : V) : ℕ := if validC Vf L y then y.1 + 1 else 0

end M

theorem memB_iff (x : ℕ) (l : List ℕ) : memB x l = true ↔ x ∈ l := by
  unfold memB; simp [List.isEmpty_iff, List.filter_eq_nil_iff]

theorem eqN_iff (a b : List ℕ) : eqN a b = true ↔ a = b := by
  unfold eqN
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, not_not]
  constructor
  · rintro ⟨hl, hz⟩
    apply List.ext_getElem hl
    intro i h1 h2
    exact hz (a[i], b[i]) (by rw [List.mem_iff_getElem]; exact ⟨i, by simp [h1, h2], by simp⟩)
  · rintro rfl
    refine ⟨rfl, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp

theorem lookC_eq (v0 : List Bool) (c : List (List Bool × ℕ)) (i : ℕ) : lookC v0 c i = lookup v0 c i := by
  unfold lookC lookup
  rw [← List.head?_filter, List.head?_map]

section C
variable (Sf : List Bool → List Bool) (Vf : List Bool → ℕ → Bool) (v0 : List Bool) (L : ℕ)

theorem validC_iff (y : V) : validC Vf L y = true ↔ (bennett Sf Vf v0 L).Valid y := by
  unfold validC allV Data.Valid
  rw [T_eq, sort_I]
  simp only [Bool.and_eq_true, decide_eq_true_eq, eqN_iff, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.not_eq_false]
  simp only [bennett]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun p hp => by simpa using h3 p hp⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun p hp => by simpa using h3 p hp⟩

theorem transC_eq (k k' : ℕ) (c : List (List Bool × ℕ)) :
    transC Sf v0 (cfgIt L k) (sI L k') c = Pebble.trans Sf v0 ((bennett Sf Vf v0 L).I k) ((bennett Sf Vf v0 L).I k') c := by
  unfold transC Pebble.trans
  rw [sort_I]
  apply List.map_congr_left
  intro i _
  rw [I_eq Sf Vf v0 L k]
  simp only [lookC_eq]
  congr 1
  by_cases h : i ∈ cfgIt L k
  · rw [if_pos ((memB_iff _ _).2 h), if_pos (List.mem_toFinset.2 h)]
  · rw [if_neg (fun h' => h ((memB_iff _ _).1 h')), if_neg (fun h' => h (List.mem_toFinset.1 h'))]

theorem succC_eq (y : V) : succC Sf Vf v0 L y = (bennett Sf Vf v0 L).succ y := by
  unfold succC Data.succ
  have hv := validC_iff Sf Vf v0 L y
  have hT := T_eq Sf Vf v0 L
  by_cases h : (bennett Sf Vf v0 L).Valid y ∧ y.1 < (bennett Sf Vf v0 L).T
  · rw [if_pos h, if_pos (by simp [hv.2 h.1, ← hT, h.2]), transC_eq Sf Vf]; rfl
  · rw [if_neg h, if_neg]
    intro h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h ⟨hv.1 h'.1, hT ▸ h'.2⟩

theorem predC_eq (y : V) : predC Sf Vf v0 L y = (bennett Sf Vf v0 L).pred y := by
  unfold predC Data.pred
  have hv := validC_iff Sf Vf v0 L y
  by_cases h : (bennett Sf Vf v0 L).Valid y ∧ 0 < y.1
  · rw [if_pos h, if_pos (by simp [hv.2 h.1, h.2]), transC_eq Sf Vf]; rfl
  · rw [if_neg h, if_neg]
    intro h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h ⟨hv.1 h'.1, h'.2⟩

theorem meterC_eq (y : V) : meterC Vf L y = (bennett Sf Vf v0 L).meter y := by
  unfold meterC Data.meter
  have hv := validC_iff Sf Vf v0 L y
  by_cases h : (bennett Sf Vf v0 L).Valid y
  · rw [if_pos h, if_pos (hv.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hv.1 h'))]

end C
end PPADSIS.SubexpSIS.Line

end


/-! ## Part: Solutions.C3_linepoly -/
section

/-! # The computable line maps are polynomial-time -/

namespace PPADSIS.SubexpSIS.Line
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse

/-! ### Sorting -/

theorem srt_fold (pre : List ℕ) : (pre.foldl (fun l x => ins x l) []).Pairwise (· < ·) ∧
    ∀ y ∈ pre.foldl (fun l x => ins x l) [], y ∈ pre := by
  have := srt_spec pre
  exact ⟨this.1, fun y hy => (this.2 y).1 hy⟩

theorem enc_mem_le {β : Type} [Coding β] {l : List β} {x : β} (h : x ∈ l) : (enc x).length ≤ (enc l).length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    show _ ≤ (encodeList enc (y :: l)).length
    rw [EncodedList.cons_length]; change _ ≤ _ + (enc l).length
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem ins_poly : Poly (fun p : List ℕ × (List ℕ × ℕ) => ins p.2.2 p.2.1) := by
  unfold ins
  refine app_c ?_ (cons_c (by fun_prop) ?_)
  · exact Poly.list_filter (f := fun (p : List ℕ × (List ℕ × ℕ)) (y : ℕ) => decide (y < p.2.2)) (by fun_prop) (by fun_prop)
  · exact Poly.list_filter (f := fun (p : List ℕ × (List ℕ × ℕ)) (y : ℕ) => decide (p.2.2 < y)) (by fun_prop) (by fun_prop)

theorem srt_poly : Poly srt := by
  unfold srt
  refine FptBridge.poly_foldl (op := fun (_ : List ℕ) l x => ins x l) ins_poly Poly.identity (const_c [])
    (2 * Polynomial.X ^ 2 + Polynomial.X) ?_
  intro c pre suf hps
  obtain ⟨h1, h2⟩ := srt_fold pre
  set s := pre.foldl (fun l x => ins x l) []
  have hsub : ∀ y ∈ s, y ∈ c := fun y hy => by have := h2 y hy; rw [show c = pre ++ suf from hps]; simp [this]
  have hn : s.Nodup := h1.imp ne_of_lt
  have hlen : s.length ≤ c.length := by
    rw [← List.toFinset_card_of_nodup hn]
    exact (Finset.card_le_card (fun y hy => List.mem_toFinset.2 (hsub y (List.mem_toFinset.1 hy)))).trans
      (List.toFinset_card_le c)
  have hel : ∀ y ∈ s, (enc y).length ≤ (enc c).length := fun y hy => enc_mem_le (hsub y hy)
  have hb := Pebble.enc_list_le Nat.bits s (enc c).length hel
  have hc := len_le_enc c
  change (encodeList Nat.bits s).length ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have : s.length * (2 * (enc c).length + 1) ≤ (enc c).length * (2 * (enc c).length + 1) :=
    Nat.mul_le_mul_right _ (hlen.trans hc)
  nlinarith

/-! ### The step count -/

theorem tern_eq (n : ℕ) : tern n = (Nat.bits n).reverse.foldl (fun acc b => (if b then 1 else 0) + 3 * acc) 0 := by
  unfold tern; rw [List.foldl_reverse]

theorem tern_poly : Poly tern := by
  rw [show tern = fun n => (Nat.bits n).reverse.foldl (fun acc b => (if b then 1 else 0) + 3 * acc) 0 from funext tern_eq]
  refine FptBridge.poly_foldl_grow (op := fun (_ : ℕ) (acc : ℕ) (b : Bool) => (if b then 1 else 0) + 3 * acc)
    (by fun_prop) (Poly.comp QMCNumericRuntime.parser_reverse_poly bits_poly) (const_c 0) 0 (Polynomial.C 3) ?_
  intro a g b
  change (Nat.bits _).length ≤ (Nat.bits g).length + 0 * _ + Polynomial.eval _ (Polynomial.C 3)
  rw [Pebble.bits_len, Pebble.bits_len, Polynomial.eval_C, Nat.zero_mul, Nat.add_zero, Nat.size_le]
  have := Nat.lt_size_self g
  calc (if b then 1 else 0) + 3 * g < 8 * 2 ^ Nat.size g := by split_ifs <;> omega
    _ = 2 ^ (Nat.size g + 3) := by ring

/-! ### Building blocks -/

attribute [local irreducible] cfgIt srt tern evalR

section B
variable {α : Type} [Coding α] [Inhabited α]

theorem memB_c {x : α → ℕ} {l : α → List ℕ} (hx : Poly x) (hl : Poly l) : Poly (fun a => memB (x a) (l a)) := by
  unfold memB
  exact Poly.comp Poly.bool_not (Poly.comp Poly.list_empty
    (Poly.list_filter (f := fun a (y : ℕ) => decide (y = x a)) (by fun_prop) hl))

theorem eqN_c {u v : α → List ℕ} (hu : Poly u) (hv : Poly v) : Poly (fun a => eqN (u a) (v a)) := by
  unfold eqN
  refine Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c hu) (len_c hv)) ?_)
  exact Poly.comp Poly.list_empty (Poly.list_filter (f := fun (_ : α) (p : ℕ × ℕ) => !decide (p.1 = p.2)) (by fun_prop)
    (Poly.comp Poly.list_zip (Poly.pair hu hv)))

theorem cfgIt_c {L k : α → ℕ} (hL : Poly L) (hk : Poly k) : Poly (fun a => cfgIt (L a) (k a)) :=
  Poly.comp (f := fun x : ℕ × ℕ => cfgIt x.1 x.2) cfgIt_poly (Poly.pair hL hk)

theorem sI_c {L k : α → ℕ} (hL : Poly L) (hk : Poly k) : Poly (fun a => sI (L a) (k a)) := by
  unfold sI; exact Poly.comp srt_poly (cfgIt_c hL hk)

theorem tern_c {L : α → ℕ} (hL : Poly L) : Poly (fun a => tern (L a)) := Poly.comp tern_poly hL

theorem evalR_c {c : α → CR} {x : α → List Bool} (hc : Poly c) (hx : Poly x) : Poly (fun a => evalR (c a) (x a)) :=
  Poly.comp (f := fun a : CR × List Bool => evalR a.1 a.2) evalR_poly (Poly.pair hc hx)

theorem lookC_c {v0 : α → List Bool} {c : α → List (List Bool × ℕ)} {i : α → ℕ} (hv : Poly v0) (hc : Poly c)
    (hi : Poly i) : Poly (fun a => lookC (v0 a) (c a) (i a)) := by
  unfold lookC
  have hf : Poly (fun a => (c a).filter (fun p => decide (p.2 = i a))) :=
    Poly.list_filter (f := fun a (p : List Bool × ℕ) => decide (p.2 = i a)) (by fun_prop) hc
  have hm : Poly (fun a => ((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst) :=
    Poly.list_map (f := fun (_ : α) (p : List Bool × ℕ) => p.1) (by fun_prop) hf
  -- `head?.getD d` with a varying default
  have e : (fun a => (((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst).head?.getD (v0 a)) =
      fun a => if (((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst).isEmpty then v0 a
        else (((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst).head?.getD [] := by
    funext a; cases ((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst <;> simp
  rw [e]
  exact Poly.ite (Poly.comp Poly.list_empty hm) hv (Poly.list_head_comp [] hm)

/-- The verifier of a parsed instance: `V(v, i) = 1` with `i` written in `|v0|` bits. -/
def acc1 (o : List Bool) : Bool := decide (o.length = 1) && o.head?.getD false
def vF (ir : IR) (v : List Bool) (i : ℕ) : Bool := acc1 (evalR ir.2.2.1 (v ++ bitsBE ir.2.2.2.2.length i))

theorem acc1_iff (o : List Bool) : acc1 o = true ↔ o = [true] := by
  unfold acc1
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    match o, h1 with
    | [b], _ => simp at h2; simp [h2]
  · rintro rfl; rfl

theorem vF_c {ir : α → IR} {v : α → List Bool} {i : α → ℕ} (hir : Poly ir) (hv : Poly v) (hi : Poly i) :
    Poly (fun a => vF (ir a) (v a) (i a)) := by
  unfold vF acc1
  have ho : Poly (fun a => evalR (ir a).2.2.1 (v a ++ bitsBE (ir a).2.2.2.2.length (i a))) :=
    evalR_c (by fun_prop) (app_c hv (bitsBE1_c (by fun_prop) hi))
  exact Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c ho) (const_c 1)) (Poly.list_head_comp false ho))

end B


/-! ### The maps of a parsed instance -/

def sF (ir : IR) : List Bool → List Bool := evalR ir.2.1
def succP (a : IR × V) : V := succC (sF a.1) (vF a.1) a.1.2.2.2.2 a.1.2.2.2.1 a.2
def predP (a : IR × V) : V := predC (sF a.1) (vF a.1) a.1.2.2.2.2 a.1.2.2.2.1 a.2
def meterP (a : IR × V) : ℕ := meterC (vF a.1) a.1.2.2.2.1 a.2

section Q
variable {α : Type} [Coding α] [Inhabited α]

theorem allV_c {ir : α → IR} {c : α → List (List Bool × ℕ)} (hir : Poly ir) (hc : Poly c) :
    Poly (fun a => allV (vF (ir a)) (c a)) := by
  unfold allV
  refine Poly.comp Poly.list_empty (Poly.list_filter (f := fun a (p : List Bool × ℕ) => !vF (ir a) p.1 p.2) ?_ hc)
  exact Poly.comp Poly.bool_not (vF_c (Poly.comp hir Poly.fst) (by fun_prop) (by fun_prop))

theorem validC_c {ir : α → IR} {y : α → V} (hir : Poly ir) (hy : Poly y) :
    Poly (fun a => validC (vF (ir a)) (ir a).2.2.2.1 (y a)) := by
  unfold validC
  have hL : Poly (fun a => (ir a).2.2.2.1) := by fun_prop
  have hk : Poly (fun a => (y a).1) := by fun_prop
  refine Poly.comp Poly.bool_and (Poly.pair (Poly.comp Poly.bool_and (Poly.pair ?_ ?_)) (allV_c hir (by fun_prop)))
  · exact Poly.nat_le_comp hk (add_c (tern_c hL) (const_c 1))
  · exact eqN_c (Poly.list_map (f := fun (_ : α) (p : List Bool × ℕ) => p.2) (by fun_prop) (by fun_prop)) (sI_c hL hk)

theorem transC_c {ir : α → IR} {A B : α → List ℕ} {c : α → List (List Bool × ℕ)} (hir : Poly ir) (hA : Poly A)
    (hB : Poly B) (hc : Poly c) :
    Poly (fun a => transC (sF (ir a)) (ir a).2.2.2.2 (A a) (B a) (c a)) := by
  unfold transC sF
  refine Poly.list_map (f := fun a (i : ℕ) => (if memB i (A a) then lookC (ir a).2.2.2.2 (c a) i
    else evalR (ir a).2.1 (lookC (ir a).2.2.2.2 (c a) (i - 1)), i)) ?_ hB
  have hv : Poly (fun p : α × ℕ => (ir p.1).2.2.2.2) := by fun_prop
  have hc' : Poly (fun p : α × ℕ => c p.1) := Poly.comp hc Poly.fst
  refine Poly.pair (Poly.ite (memB_c Poly.snd (Poly.comp hA Poly.fst)) (lookC_c hv hc' Poly.snd) ?_) Poly.snd
  exact evalR_c (by fun_prop) (lookC_c hv hc' (by fun_prop))

end Q

attribute [local irreducible] sI validC transC

theorem succP_poly : Poly succP := by
  unfold succP succC
  have hv := validC_c (Poly.fst (α := IR) (β := V)) Poly.snd
  have ht := transC_c (ir := fun a : IR × V => a.1) (A := fun a : IR × V => cfgIt a.1.2.2.2.1 a.2.1)
    (B := fun a : IR × V => sI a.1.2.2.2.1 (a.2.1 + 1)) (c := fun a : IR × V => a.2.2) Poly.fst
    (cfgIt_c (by fun_prop) (by fun_prop)) (sI_c (by fun_prop) (by fun_prop)) (by fun_prop)
  exact Poly.ite (Poly.comp Poly.bool_and (Poly.pair hv (Poly.nat_lt_comp (by fun_prop)
    (add_c (tern_c (by fun_prop)) (const_c 1))))) (Poly.pair (by fun_prop) ht) Poly.snd

theorem predP_poly : Poly predP := by
  unfold predP predC
  have hv := validC_c (Poly.fst (α := IR) (β := V)) Poly.snd
  have ht := transC_c (ir := fun a : IR × V => a.1) (A := fun a : IR × V => cfgIt a.1.2.2.2.1 a.2.1)
    (B := fun a : IR × V => sI a.1.2.2.2.1 (a.2.1 - 1)) (c := fun a : IR × V => a.2.2) Poly.fst
    (cfgIt_c (by fun_prop) (by fun_prop)) (sI_c (by fun_prop) (by fun_prop)) (by fun_prop)
  exact Poly.ite (Poly.comp Poly.bool_and (Poly.pair hv (Poly.nat_lt_comp (const_c 0) (by fun_prop))))
    (Poly.pair (by fun_prop) ht) Poly.snd

theorem meterP_poly : Poly meterP := by
  unfold meterP meterC
  exact Poly.ite (validC_c (Poly.fst (α := IR) (β := V)) Poly.snd) (by fun_prop) (const_c 0)

end PPADSIS.SubexpSIS.Line

end


/-! ## Part: Solutions.Sim_step -/
section

/-! # Clocked simulation of a `FinTM2` machine: the encoded step -/

namespace PPADSIS.SubexpSIS.Sim
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.GC PPADSIS.SubexpSIS.Line

/-- Length-prefixed list. -/
def lp (l : List ℕ) : List ℕ := l.length :: l

theorem flat_lp_inj : ∀ (A B : List (List ℕ)), A.length = B.length → A.flatMap lp = B.flatMap lp → A = B
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: A, b :: B, h, he => by
    simp only [List.flatMap_cons, lp, List.cons_append, List.cons.injEq] at he
    obtain ⟨hl, he⟩ := he
    have := List.append_inj he hl
    rw [this.1, flat_lp_inj A B (by simpa using h) this.2]

theorem pref_ofFn {α : Type} : ∀ (D : ℕ) (l : List α), pref (List.ofFn fun j : Fin D => l[j.val]?) = l.take D
  | 0, l => by simp [pref]
  | D + 1, [] => by simp [List.ofFn_succ, pref]
  | D + 1, a :: l => by
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ, pref, List.take_succ_cons]
    rw [pref_ofFn D l]

variable (N : TM2ComputableAux Bool Bool)

noncomputable def KL : List N.tm.K := Finset.univ.toList
noncomputable def SL (k : N.tm.K) : List (N.tm.Γ k) := (Finset.univ : Finset (Sym N k)).toList.map Subtype.val
noncomputable def HL : List (Option N.tm.Λ × N.tm.σ) := Finset.univ.toList

/-- The index of a symbol. -/
noncomputable def ix (k : N.tm.K) (a : N.tm.Γ k) : ℕ := (SL N k).idxOf a

/-- **The encoding of a configuration**: head index and the stacks as symbol indices. -/
noncomputable def encC (c : N.tm.Cfg) : ℕ × List (List ℕ) :=
  ((HL N).idxOf (c.l, c.var), (KL N).map (fun k => (c.stk k).map (ix N k)))

/-- The key of an encoded configuration: head index and length-prefixed tops. -/
def keyOf (D : ℕ) (E : ℕ × List (List ℕ)) : ℕ × List ℕ := (E.1, (E.2.map (List.take D)).flatMap lp)

/-- Cases with allowed symbols. -/
abbrev GCase : Type := Option N.tm.Λ × N.tm.σ × (∀ k : N.tm.K, Fin (dep N) → Option (Sym N k))

noncomputable instance : Fintype (GCase N) := inferInstance

def toCase (γ : GCase N) : Case N := (γ.1, γ.2.1, fun k j => (γ.2.2 k j).map Subtype.val)

noncomputable def keyCase (γ : GCase N) : ℕ × List ℕ :=
  ((HL N).idxOf (γ.1, γ.2.1),
    ((KL N).map (fun k => (pref (List.ofFn ((toCase N γ).2.2 k))).map (ix N k))).flatMap lp)

noncomputable def valCase (γ : GCase N) : ℕ × List (List ℕ) := encC N (nxt N (toCase N γ))

/-- **The transition table.** -/
noncomputable def tbl : List ((ℕ × List ℕ) × (ℕ × List (List ℕ))) :=
  (Finset.univ : Finset (GCase N)).toList.map (fun γ => (keyCase N γ, valCase N γ))

def look (T : List ((ℕ × List ℕ) × (ℕ × List (List ℕ)))) (key : ℕ × List ℕ) : List (ℕ × List (List ℕ)) :=
  (T.filter (fun e => decide (e.1.1 = key.1) && eqN e.1.2 key.2)).map Prod.snd

/-- **One encoded step.** -/
def stepT (T : List ((ℕ × List ℕ) × (ℕ × List (List ℕ)))) (D : ℕ) (E : ℕ × List (List ℕ)) :
    ℕ × List (List ℕ) :=
  if (look T (keyOf D E)).isEmpty then E
  else (((look T (keyOf D E)).head?.getD E).1,
    (((look T (keyOf D E)).head?.getD E).2.zip E.2).map (fun p => p.1 ++ p.2.drop D))

noncomputable def stepE : ℕ × List (List ℕ) → ℕ × List (List ℕ) := stepT (tbl N) (dep N)

/-! ### Correctness of one step -/

theorem HL_mem (x : Option N.tm.Λ × N.tm.σ) : x ∈ HL N := by simp [HL]
theorem KL_mem (k : N.tm.K) : k ∈ KL N := by simp [KL]
theorem HL_nodup : (HL N).Nodup := Finset.nodup_toList _

theorem SL_mem (k : N.tm.K) (a : N.tm.Γ k) (h : (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N) : a ∈ SL N k := by
  exact List.mem_map.2 ⟨⟨a, h⟩, Finset.mem_toList.2 (@Finset.mem_univ (Sym N k) inferInstance ⟨a, h⟩), rfl⟩

theorem SL_nodup (k : N.tm.K) : (SL N k).Nodup :=
  (Finset.nodup_toList _).map Subtype.val_injective

theorem idx_inj {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x y : α) (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  have := congrArg (fun i => l[i]?) h
  simp only [List.getElem?_idxOf hx, List.getElem?_idxOf hy, Option.some.injEq] at this
  exact this

theorem ix_inj (k : N.tm.K) : ∀ (l l' : List (N.tm.Γ k)), (∀ a ∈ l, a ∈ SL N k) → (∀ a ∈ l', a ∈ SL N k) →
    l.map (ix N k) = l'.map (ix N k) → l = l' := by
  intro l
  induction l with
  | nil => intro l' _ _ he; cases l' <;> simp_all
  | cons a l ih =>
    intro l' h h' he
    cases l' with
    | nil => simp at he
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨hab, he⟩ := he
      have ha := h a (by simp); have hb := h' b (by simp)
      have : a = b := idx_inj _ _ _ ha hb hab
      rw [this, ih l' (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) he]

theorem prefSub (k : N.tm.K) : ∀ (L : List (Option (Sym N k))) (a : N.tm.Γ k),
    a ∈ pref (L.map (Option.map (fun s : Sym N k => s.val))) → (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N
  | [], a, h => by simp [pref] at h
  | none :: L, a, h => by simp [pref] at h
  | some s :: L, a, h => by
    simp only [List.map_cons, Option.map_some, pref, List.mem_cons] at h
    rcases h with rfl | h
    · exact s.2
    · exact prefSub k L a h

/-- The good case of a good configuration. -/
noncomputable def gcOf (c : N.tm.Cfg) (hc : Good N c) : GCase N :=
  (c.l, c.var, fun k j => ((c.stk k)[j.val]?).pmap (fun a ha => ⟨a, ha⟩)
    (fun a ha => hc k a (List.mem_of_getElem? ha)))

theorem toCase_gcOf (c : N.tm.Cfg) (hc : Good N c) : toCase N (gcOf N c hc) = caseOf N c := by
  have key : ∀ {α : Type} {P : α → Prop} (o : Option α) (H : ∀ a ∈ o, P a),
      Option.map Subtype.val (Option.pmap (fun a ha => (⟨a, ha⟩ : Subtype P)) o H) = o := by
    intro α P o H; cases o <;> rfl
  simp only [toCase, gcOf, caseOf]
  congr 2
  funext k j
  exact key _ _

theorem nxt_congr (γ γ' : GCase N) (h : keyCase N γ = keyCase N γ') : nxt N (toCase N γ) = nxt N (toCase N γ') := by
  simp only [keyCase, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hh := idx_inj _ _ _ (HL_mem N _) (HL_mem N _) h1
  simp only [Prod.mk.injEq] at hh
  have hS := flat_lp_inj _ _ (by simp) h2
  have hk : ∀ k, pref (List.ofFn ((toCase N γ).2.2 k)) = pref (List.ofFn ((toCase N γ').2.2 k)) := by
    intro k
    have := congrArg (fun L => L[(KL N).idxOf k]?) hS
    simp only [List.getElem?_map, List.getElem?_idxOf (KL_mem N k), Option.map_some, Option.some.injEq] at this
    have hmem : ∀ (γ : GCase N), ∀ a ∈ pref (List.ofFn ((toCase N γ).2.2 k)), a ∈ SL N k := by
      intro γ a ha
      have e : List.ofFn ((toCase N γ).2.2 k) =
          (List.ofFn (γ.2.2 k)).map (Option.map (fun s : Sym N k => s.val)) := by
        rw [List.map_ofFn]; rfl
      rw [e] at ha
      exact SL_mem N k a (prefSub N k _ a ha)
    exact ix_inj N k _ _ (hmem γ) (hmem γ') this
  simp only [nxt, toCase] at hk ⊢
  rw [hh.1, hh.2]
  have hk' : (fun k => pref (List.ofFn fun j => (γ.2.2 k j).map Subtype.val)) =
      (fun k => pref (List.ofFn fun j => (γ'.2.2 k j).map Subtype.val)) := funext hk
  rw [hk']


theorem keyOf_encC (c : N.tm.Cfg) (hc : Good N c) : keyOf (dep N) (encC N c) = keyCase N (gcOf N c hc) := by
  simp only [keyOf, encC, keyCase]
  rw [toCase_gcOf]
  simp only [gcOf]
  congr 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  have : (caseOf N c).2.2 k = fun j : Fin (dep N) => (c.stk k)[j.val]? := rfl
  simp only [Function.comp, this]
  rw [pref_ofFn, List.map_take]

theorem look_tbl (c : N.tm.Cfg) (hc : Good N c) :
    look (tbl N) (keyOf (dep N) (encC N c)) ≠ [] ∧
    ∀ v ∈ look (tbl N) (keyOf (dep N) (encC N c)), v = encC N (nxt N (caseOf N c)) := by
  rw [keyOf_encC N c hc]
  constructor
  · intro h
    have hm : (keyCase N (gcOf N c hc), valCase N (gcOf N c hc)) ∈ tbl N :=
      List.mem_map.2 ⟨gcOf N c hc, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    have : valCase N (gcOf N c hc) ∈ look (tbl N) (keyCase N (gcOf N c hc)) := by
      unfold look
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, by simp [(eqN_iff _ _).2 rfl]⟩, rfl⟩
    rw [h] at this; simp at this
  · intro v hv
    unfold look at hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    obtain ⟨he1, he2⟩ := List.mem_filter.1 he
    obtain ⟨γ, -, rfl⟩ := List.mem_map.1 he1
    simp only [Bool.and_eq_true, decide_eq_true_eq, eqN_iff] at he2
    have hk : keyCase N γ = keyCase N (gcOf N c hc) := Prod.ext he2.1 he2.2
    show valCase N γ = _
    unfold valCase
    rw [nxt_congr N γ _ hk, toCase_gcOf]

/-- **The encoded step agrees with the machine step** on configurations with allowed symbols. -/
theorem stepE_encC (c : N.tm.Cfg) (hc : Good N c) : stepE N (encC N c) = encC N (stay N c) := by
  obtain ⟨hne, hv⟩ := look_tbl N c hc
  unfold stepE stepT
  rw [if_neg (by simpa using hne)]
  have hhead : (look (tbl N) (keyOf (dep N) (encC N c))).head?.getD (encC N c) = encC N (nxt N (caseOf N c)) := by
    obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl]; exact hv v (by rw [hl]; simp)
  rw [hhead, stay_eq]
  simp only [encC]
  congr 1
  rw [List.zip_map', List.map_map]
  · apply List.map_congr_left; intro k _; simp [List.map_drop]

end PPADSIS.SubexpSIS.Sim

end


/-! ## Part: Solutions.Sim_poly -/
section

/-! # Clocked simulation of a `FinTM2` machine is polynomial time -/

namespace PPADSIS.SubexpSIS.Sim
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.GC PPADSIS.SubexpSIS.Line
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse

/-! ### Code lengths -/

theorem encL_len {α : Type} [Coding α] : ∀ l : List α,
    (enc l).length = (l.map (fun a => 2 * (enc a).length + 1)).sum
  | [] => rfl
  | a :: l => by
    show (encodeList enc (a :: l)).length = _
    simp only [encodeList, List.length_append, quote_length, List.map_cons, List.sum_cons]
    rw [show encodeList enc l = enc l from rfl, encL_len l]

theorem encP_len {α β : Type} [Coding α] [Coding β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length _ _ _

theorem encL_append {α : Type} [Coding α] (l l' : List α) : (enc (l ++ l')).length = (enc l).length + (enc l').length := by
  rw [encL_len, encL_len, encL_len, List.map_append, List.sum_append]

theorem encL_drop {α : Type} [Coding α] (l : List α) (D : ℕ) : (enc (l.drop D)).length ≤ (enc l).length := by
  conv_rhs => rw [← List.take_append_drop D l]
  rw [encL_append]; omega

theorem zip_sum_le {α β : Type} (f : α → ℕ) (g : β → ℕ) : ∀ (A : List α) (B : List β),
    ((A.zip B).map (fun p => f p.1 + g p.2)).sum ≤ (A.map f).sum + (B.map g).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: A, b :: B => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    have := zip_sum_le f g A B; omega

/-! ### The generic encoded step -/

abbrev Tbl : Type := List ((ℕ × List ℕ) × (ℕ × List (List ℕ)))

/-- A bound on the codes of the table's values. -/
def tblC (T : Tbl) : ℕ := (T.map (fun e => 2 * (enc e.2).length + 2)).sum

theorem look_mem (T : Tbl) (key : ℕ × List ℕ) : ∀ v ∈ look T key, ∃ e ∈ T, e.2 = v := by
  intro v hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
  exact ⟨e, (List.mem_filter.1 he).1, rfl⟩

theorem le_tblC (T : Tbl) (e) (he : e ∈ T) : 2 * (enc e.2).length + 2 ≤ tblC T := by
  unfold tblC
  exact List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)

theorem stepT_grow (T : Tbl) (D : ℕ) (E : ℕ × List (List ℕ)) :
    (enc (stepT T D E)).length ≤ (enc E).length + tblC T := by
  unfold stepT
  split_ifs with h
  · omega
  · obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil (by simpa using h)
    have hhead : (look T (keyOf D E)).head?.getD E = v := by rw [hl]; rfl
    rw [hhead]
    obtain ⟨e, he, hev⟩ := look_mem T _ v (by rw [hl]; simp)
    have hC := le_tblC T e he
    rw [hev] at hC
    rw [encP_len, encP_len]
    dsimp only
    rw [encL_len (List.map _ _), encL_len E.2, List.map_map]
    rw [encP_len] at hC
    have h1 : ((v.2.zip E.2).map ((fun a => 2 * (enc a).length + 1) ∘ fun p => p.1 ++ p.2.drop D)).sum ≤
        ((v.2.zip E.2).map (fun p => (2 * (enc p.1).length) + (2 * (enc p.2).length + 1))).sum := by
      apply List.sum_le_sum; intro p _
      simp only [Function.comp, encL_append]
      have := encL_drop p.2 D; omega
    have h2 := zip_sum_le (fun a : List ℕ => 2 * (enc a).length) (fun a : List ℕ => 2 * (enc a).length + 1) v.2 E.2
    have h3 : (v.2.map (fun a : List ℕ => 2 * (enc a).length)).sum ≤ (enc v.2).length := by
      rw [encL_len]
      apply List.sum_le_sum; intro a _; omega
    omega


/-! ### Polynomial time of the encoded step -/

section P
variable {α : Type} [Coding α] [Inhabited α]

theorem lp_c {l : α → List ℕ} (hl : Poly l) : Poly (fun x => lp (l x)) := by
  unfold lp; exact cons_c (len_c hl) hl

theorem keyOf_c (D : ℕ) {E : α → ℕ × List (List ℕ)} (hE : Poly E) : Poly (fun x => keyOf D (E x)) := by
  unfold keyOf
  refine Poly.pair (Poly.comp Poly.fst hE) ?_
  refine Poly.list_flatMap (f := fun (_ : α) (l : List ℕ) => lp l) (lp_c Poly.snd) ?_
  exact Poly.list_map (f := fun (_ : α) (l : List ℕ) => l.take D)
    (take_c Poly.snd (const_c D)) (Poly.comp Poly.snd hE)

theorem look_c (T : Tbl) {key : α → ℕ × List ℕ} (hk : Poly key) : Poly (fun x => look T (key x)) := by
  unfold look
  refine Poly.list_map (f := fun (_ : α) (e : (ℕ × List ℕ) × (ℕ × List (List ℕ))) => e.2)
    (Poly.comp Poly.snd Poly.snd) ?_
  refine Poly.list_filter (f := fun x (e : (ℕ × List ℕ) × (ℕ × List (List ℕ))) =>
    decide (e.1.1 = (key x).1) && eqN e.1.2 (key x).2) ?_ (const_c T)
  refine Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) (by fun_prop) (Poly.pair ?_ ?_)
  · exact Poly.nat_eq_comp (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.snd))
      (Poly.comp Poly.fst (Poly.comp hk Poly.fst))
  · exact eqN_c (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.snd)) (Poly.comp Poly.snd (Poly.comp hk Poly.fst))

end P

theorem stepT_eq (T : Tbl) (D : ℕ) : stepT T D = fun E =>
    if (look T (keyOf D E)).isEmpty then E
    else (((look T (keyOf D E)).head?.getD (0, [])).1,
      (((look T (keyOf D E)).head?.getD (0, [])).2.zip E.2).map (fun p => p.1 ++ p.2.drop D)) := by
  funext E
  unfold stepT
  split_ifs with h
  · rfl
  · obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil (by simpa using h)
    rw [hl]; rfl

theorem stepT_poly (T : Tbl) (D : ℕ) : Poly (stepT T D) := by
  rw [stepT_eq]
  have hl : Poly (fun E : ℕ × List (List ℕ) => look T (keyOf D E)) := look_c T (keyOf_c D Poly.identity)
  have hh : Poly (fun E : ℕ × List (List ℕ) => (look T (keyOf D E)).head?.getD (0, [])) := Poly.list_head_comp _ hl
  refine Poly.ite (Poly.comp Poly.list_empty hl) Poly.identity (Poly.pair (Poly.comp Poly.fst hh) ?_)
  refine Poly.list_map (f := fun (_ : ℕ × List (List ℕ)) (p : List ℕ × List ℕ) => p.1 ++ p.2.drop D)
    (app_c (Poly.comp Poly.fst Poly.snd) (drop_c (Poly.comp Poly.snd Poly.snd) (const_c D))) ?_
  exact Poly.comp Poly.list_zip (Poly.pair (Poly.comp Poly.snd hh) Poly.snd)


/-! ### The simulator -/

variable (N : TM2ComputableAux Bool Bool)

theorem stepE_grow (E : ℕ × List (List ℕ)) : (enc (stepE N E)).length ≤ (enc E).length + tblC (tbl N) :=
  stepT_grow _ _ E

theorem stepE_poly : Poly (stepE N) := stepT_poly _ _

noncomputable def cIn (b : Bool) : ℕ := ix N N.tm.k₀ (N.inputAlphabet.symm b)

/-- The encoded initial configuration. -/
noncomputable def initE (w : List Bool) : ℕ × List (List ℕ) :=
  ((HL N).idxOf (some N.tm.main, N.tm.initialState),
    (List.range (KL N).length).map (fun i => if i = (KL N).idxOf N.tm.k₀ then
      w.map (fun b => if b then cIn N true else cIn N false) else []))

noncomputable def OB : List Bool := (SL N N.tm.k₁).map N.outputAlphabet

/-- Reading the output stack. -/
noncomputable def decOut (E : ℕ × List (List ℕ)) : List Bool :=
  ((E.2)[(KL N).idxOf N.tm.k₁]?.getD []).map (fun j => (OB N)[j]?.getD false)

/-- **The clocked simulator**: run the machine for `|u|` steps on `w` and read the output stack. -/
noncomputable def sim (x : List Unit × List Bool) : List Bool :=
  decOut N (x.1.foldl (fun g _ => stepE N g) (initE N x.2))

theorem KL_nodup : (KL N).Nodup := Finset.nodup_toList _

theorem initE_eq (w : List Bool) : initE N w = encC N (initList N.tm (w.map N.inputAlphabet.invFun)) := by
  unfold initE encC
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hlt : i < (KL N).length := by simpa using h2
  have hmem0 : (KL N).idxOf N.tm.k₀ < (KL N).length := List.idxOf_lt_length_of_mem (KL_mem N _)
  have hinit0 : (initList N.tm (w.map N.inputAlphabet.invFun)).stk N.tm.k₀ = w.map N.inputAlphabet.invFun := by
    simp [initList]
  by_cases hi : i = (KL N).idxOf N.tm.k₀
  · rw [if_pos hi]
    have hk : (KL N)[i] = N.tm.k₀ := by simp only [hi]; exact List.getElem_idxOf hmem0
    rw [hk, hinit0, List.map_map]
    apply List.map_congr_left; intro b _
    cases b <;> rfl
  · rw [if_neg hi]
    have hk : (KL N)[i] ≠ N.tm.k₀ := by
      intro hk; apply hi
      have : (KL N)[(KL N).idxOf N.tm.k₀] = (KL N)[i] := by rw [List.getElem_idxOf hmem0, hk]
      exact ((List.Nodup.getElem_inj_iff (KL_nodup N)).1 this).symm
    simp [initList, hk]

theorem fold_stepE : ∀ (u : List Unit) (E : ℕ × List (List ℕ)),
    u.foldl (fun g _ => stepE N g) E = (stepE N)^[u.length] E
  | [], _ => rfl
  | _ :: u, E => by
    rw [List.foldl_cons, fold_stepE u, List.length_cons, Function.iterate_succ_apply]

theorem iter_enc : ∀ (n : ℕ) (c : N.tm.Cfg), Good N c → (stepE N)^[n] (encC N c) = encC N ((stay N)^[n] c)
  | 0, _, _ => rfl
  | n + 1, c, hc => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepE_encC N c hc,
      iter_enc n _ (stay_good N c hc)]

theorem decOut_halt (s : List (N.tm.Γ N.tm.k₁)) (hg : Good N (haltList N.tm s)) :
    decOut N (encC N (haltList N.tm s)) = s.map N.outputAlphabet := by
  unfold decOut encC
  simp only
  rw [List.getElem?_map, List.getElem?_idxOf (KL_mem N _)]
  simp only [Option.map_some, Option.getD_some]
  have hs : (haltList N.tm s).stk N.tm.k₁ = s := by simp [haltList]
  rw [hs, List.map_map]
  apply List.map_congr_left
  intro a ha
  have hmem : a ∈ SL N N.tm.k₁ := SL_mem N _ a (hg N.tm.k₁ a (by rw [hs]; exact ha))
  simp only [Function.comp, ix, OB, List.getElem?_map, List.getElem?_idxOf hmem, Option.map_some,
    Option.getD_some]

theorem sim_eq (u : List Unit) (w y : List Bool) (T : ℕ)
    (h : TM2OutputsInTime N.tm (w.map N.inputAlphabet.invFun) (some (y.map N.outputAlphabet.invFun)) T)
    (hT : T ≤ u.length) : sim N (u, w) = y := by
  have h0 := iter_of_evalsTo (N := N) h rfl
  unfold sim
  simp only
  rw [fold_stepE, initE_eq, iter_enc _ _ _ (init_good N _)]
  have : (stay N)^[u.length] (initList N.tm (w.map N.inputAlphabet.invFun)) =
      haltList N.tm (y.map N.outputAlphabet.invFun) := by
    rw [show u.length = (u.length - T) + T by omega, Function.iterate_add_apply, h0, GC.iter_halted _ rfl]
  rw [this, decOut_halt]
  · rw [List.map_map]; simp
  · rw [← this]; exact iter_good N _ (init_good N _) _

/-- **The clocked simulator is polynomial time.** -/
theorem sim_poly : Poly (sim N) := by
  unfold sim
  have hfold : Poly (fun x : List Unit × List Bool => x.1.foldl (fun g _ => stepE N g) (initE N x.2)) := by
    refine FptBridge.poly_foldl_grow (op := fun (_ : List Unit × List Bool) g (_ : Unit) => stepE N g)
      (Poly.comp (stepE_poly N) (Poly.comp Poly.fst Poly.snd)) Poly.fst ?_ (tblC (tbl N)) 0 ?_
    · unfold initE
      refine Poly.pair (const_c _) ?_
      refine Poly.list_map (f := fun (x : List Unit × List Bool) (i : ℕ) => if i = (KL N).idxOf N.tm.k₀ then
        x.2.map (fun b => if b then cIn N true else cIn N false) else []) ?_ (const_c _)
      refine Poly.ite_prop (Poly.nat_eq_comp Poly.snd (const_c _)) ?_ (const_c _)
      exact Poly.list_map (f := fun (_ : (List Unit × List Bool) × ℕ) (b : Bool) => if b then cIn N true else cIn N false)
        (Poly.ite Poly.snd (const_c _) (const_c _)) (Poly.comp Poly.snd Poly.fst)
    · intro a g b
      have := stepE_grow N g
      have hb : (enc b).length = 0 := rfl
      simp only [hb, Polynomial.eval_zero]; omega
  unfold decOut
  refine Poly.list_map (f := fun (_ : List Unit × List Bool) (j : ℕ) => (OB N)[j]?.getD false)
    (Poly.list_getD_comp false (const_c _) Poly.snd) ?_
  exact Poly.list_getD_comp [] (Poly.comp Poly.snd hfold) (const_c _)

end PPADSIS.SubexpSIS.Sim

end


/-! ## Part: Solutions.Sim_bridge -/
section

/-! # From Mathlib polynomial time to `Automatic.Poly` -/

namespace PPADSIS.SubexpSIS.Sim
open Turing OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile

/-- **Mathlib polynomial-time functions are `Automatic.Poly`.** -/
theorem poly_of_ptc {f : List Bool → List Bool} (h : QAlgorithms.Complexity.PolyTimeComputable f) : Poly f := by
  obtain ⟨M⟩ := h
  have e : f = fun w => sim M.toTM2ComputableAux (List.replicate (M.time.eval (id w).length) (), w) := by
    funext w
    exact (sim_eq M.toTM2ComputableAux _ w (f w) _ (M.outputsFun w) (by simp)).symm
  rw [e]
  exact Poly.comp (sim_poly M.toTM2ComputableAux) (Poly.pair (rep_peval_c M.time Poly.identity) Poly.identity)

theorem poly_of_polyTimeOn {ι : Type} {code out : ι → List Bool} (h : PPSLattice.PolyTimeOn code out) :
    ∃ g : List Bool → List Bool, Poly g ∧ ∀ a, g (code a) = out a := by
  obtain ⟨M, hM, he⟩ := h
  exact ⟨M, poly_of_ptc hM, he⟩

/-- A probabilistic polynomial-time algorithm is `Automatic.Poly` on `encStr (code a) ++ coins`. -/
theorem poly_of_ppt {ι : Type} {code : ι → List Bool} (A : PPADSIS.SubexpSIS.CoinAlg code) (h : A.IsPPT) :
    ∃ g : List Bool → List Bool, Poly g ∧ ∀ a c, c.length = A.numCoins a → g (PPADSIS.SubexpSIS.encStr (code a) ++ c) = A.run a c := by
  obtain ⟨M, hM, he⟩ := h
  exact ⟨M, poly_of_ptc hM, he⟩

/-- A time-bounded computation is the clocked simulation of one machine. -/
theorem sim_of_timeBounded {ι : Type} {code out : ι → List Bool} {T : ι → ℕ}
    (h : PPADSIS.SubexpSIS.TimeBoundedOn code out T) :
    ∃ N : TM2ComputableAux Bool Bool, ∀ a (u : List Unit), T a ≤ u.length → sim N (u, code a) = out a := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun a u hu => sim_eq M u (code a) (out a) (T a) (hM a).some hu⟩

end PPADSIS.SubexpSIS.Sim

end


/-! ## Part: Solutions.C3_transfer -/
section

/-! # Transferring the abstract line to bit strings -/

namespace PPADSIS.SubexpSIS.Transfer
open PPADSIS.SubexpSIS.Pebble

section T
variable {Y : Type} (D : Data Y) (e : Vtx Y → List Bool) (d : List Bool → Vtx Y) (Rep : Vtx Y → Prop) (N : ℕ)

/-- A canonical code: the right length, and re-encoding its decoding gives it back. -/
def Canon (z : List Bool) : Prop := z.length = N ∧ e (d z) = z

open Classical in
noncomputable def Sb (z : List Bool) : List Bool := if Canon e d N z then e (D.succ (d z)) else z
open Classical in
noncomputable def Pb (z : List Bool) : List Bool := if Canon e d N z then e (D.pred (d z)) else z
open Classical in
noncomputable def Mb (z : List Bool) : ℕ := if Canon e d N z then D.meter (d z) else 0

/-- The EOML solution predicate on bit strings. -/
def IsSolB (S P : List Bool → List Bool) (M : List Bool → ℕ) (v0 : List Bool) (z : List Bool) : Prop :=
  z.length = N ∧
  ((P (S z) ≠ z ∨ (S (P z) ≠ z ∧ z ≠ v0)) ∨ (z ≠ v0 ∧ M z = 1) ∨
   ((0 < M z ∧ (M (S z) : ℤ) - M z ≠ 1) ∨ (1 < M z ∧ (M z : ℤ) - M (P z) ≠ 1)))

variable (hde : ∀ y, Rep y → d (e y) = y) (hlen : ∀ y, Rep y → (e y).length = N)
  (hrep : ∀ z, z.length = N → Rep (d z)) (hs : ∀ y, Rep y → Rep (D.succ y)) (hp : ∀ y, Rep y → Rep (D.pred y))
include hde hlen

theorem canon_e (y : Vtx Y) (hy : Rep y) : Canon e d N (e y) := ⟨hlen y hy, by rw [hde y hy]⟩

include hrep hs hp

theorem transfer (z : List Bool) (h : IsSolB N (Sb D e d N) (Pb D e d N) (Mb D e d N) (e D.y0) z) : D.IsSol (d z) := by
  obtain ⟨hz, hsol⟩ := h
  by_cases hc : Canon e d N z
  · set y := d z
    have hy : Rep y := hrep z hz
    have hS : Sb D e d N z = e (D.succ y) := by unfold Sb; rw [if_pos hc]
    have hP : Pb D e d N z = e (D.pred y) := by unfold Pb; rw [if_pos hc]
    have hM : Mb D e d N z = D.meter y := by unfold Mb; rw [if_pos hc]
    have hSc := canon_e e d Rep N hde hlen _ (hs y hy)
    have hPc := canon_e e d Rep N hde hlen _ (hp y hy)
    have hMS : Mb D e d N (Sb D e d N z) = D.meter (D.succ y) := by
      unfold Mb; rw [hS, if_pos hSc, hde _ (hs y hy)]
    have hMP : Mb D e d N (Pb D e d N z) = D.meter (D.pred y) := by
      unfold Mb; rw [hP, if_pos hPc, hde _ (hp y hy)]
    have hPS : Pb D e d N (Sb D e d N z) = e (D.pred (D.succ y)) := by
      unfold Pb; rw [hS, if_pos hSc, hde _ (hs y hy)]
    have hSP : Sb D e d N (Pb D e d N z) = e (D.succ (D.pred y)) := by
      unfold Sb; rw [hP, if_pos hPc, hde _ (hp y hy)]
    have hz' : z = e y := hc.2.symm
    have hne : z ≠ e D.y0 → y ≠ D.y0 := fun h h' => h (by rw [hz', h'])
    rw [hPS, hSP, hM, hMS, hMP] at hsol
    unfold Data.IsSol
    rcases hsol with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩ | (h1 | h1)
    · left; left; intro h'; exact h1 (by rw [h', hz'])
    · left; right; exact ⟨fun h' => h1 (by rw [h', hz']), hne h2⟩
    · right; left; exact ⟨hne h1, h2⟩
    · right; right; left; exact h1
    · right; right; right; exact h1
  · have hS : Sb D e d N z = z := by unfold Sb; rw [if_neg hc]
    have hP : Pb D e d N z = z := by unfold Pb; rw [if_neg hc]
    have hM : Mb D e d N z = 0 := by unfold Mb; rw [if_neg hc]
    simp only [hS, hP, hM] at hsol
    rcases hsol with (h1 | ⟨h1, -⟩) | ⟨-, h1⟩ | (⟨h1, -⟩ | ⟨h1, -⟩)
    all_goals first | exact absurd rfl h1 | omega | simp at h1

/-- The bit-level guarantee, from the abstract one. -/
theorem guarantee_b (h0 : Rep D.y0) (hg : D.pred D.y0 = D.y0 ∧ D.y0 ≠ D.succ D.y0 ∧ D.meter D.y0 = 1) :
    Pb D e d N (e D.y0) = e D.y0 ∧ e D.y0 ≠ Sb D e d N (e D.y0) ∧ Mb D e d N (e D.y0) = 1 := by
  have hc := canon_e e d Rep N hde hlen _ h0
  refine ⟨?_, ?_, ?_⟩
  · unfold Pb; rw [if_pos hc, hde _ h0, hg.1]
  · unfold Sb; rw [if_pos hc, hde _ h0]
    intro h'
    apply hg.2.1
    have := congrArg d h'
    rwa [hde _ h0, hde _ (hs _ h0)] at this
  · unfold Mb; rw [if_pos hc, hde _ h0, hg.2.2]

end T
end PPADSIS.SubexpSIS.Transfer

end


/-! ## Part: Solutions.C3_concrete -/
section

/-! # The line of an RSVL instance on bit strings -/

namespace PPADSIS.SubexpSIS.Concrete
open PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open OAI.MetricKMedian.Binary

/-- `V(v, i) = 1`, as a Boolean. -/
def accB (I : RSVLInstance) (v : List Bool) (i : ℕ) : Bool := decide (I.V.eval (v ++ bitsBE I.m i) = [true])

theorem accB_iff (I : RSVLInstance) (v : List Bool) (i : ℕ) : accB I v i = true ↔ I.accepts v i := by
  simp [accB, RSVLInstance.accepts]

/-- The abstract Bennett line of an RSVL instance. -/
noncomputable def DI (I : RSVLInstance) : Data (List Bool) :=
  bennett I.S.eval (accB I) I.v0 I.L

theorem valBE_lt (l : List Bool) : valBE l < 2 ^ l.length := by
  rw [valBE_eq, ← List.length_reverse]; exact Word.value_lt _

theorem decV_rep (n : ℕ) (z : List Bool) (hz : z.length = vLen n) : Rep n (decV n z) := by
  unfold decV
  refine ⟨?_, ?_, ?_⟩
  · refine (valBE_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    simp
  · simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · intro p hp
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨j, ⟨hj, -⟩, rfl⟩ := hp
    have hs : (slotAt n z j).length = wS n := by
      unfold slotAt
      simp only [List.length_take, List.length_drop, hz]
      have : wC n + j * wS n + wS n ≤ vLen n := by
        unfold vLen; have : (j + 1) * wS n ≤ nS n * wS n := Nat.mul_le_mul_right _ hj; nlinarith
      omega
    have ht : (slotAt n z j).tail.length = 2 * n := by simp [hs, wS]
    refine ⟨by simp only [List.length_take, ht]; omega, ?_⟩
    refine (valBE_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [List.length_drop, ht]; omega

section W
variable (I : RSVLInstance) (hW : I.WF)
include hW

theorem n_eq : I.v0.length = I.m := hW.2.2.2.2.2.2.2

theorem S_len (x : List Bool) : (I.S.eval x).length = I.v0.length := by
  rw [n_eq I hW]; unfold Circuit.eval; simp [hW.2.2.1]

theorem log_le : 2 * Nat.log 2 I.L + 3 ≤ nS I.v0.length := by
  unfold nS; rw [n_eq I hW]
  have hL := hW.2.2.2.2.2.2.1
  rcases Nat.eq_zero_or_pos I.L with h | h
  · simp [h]
  · have := Nat.log_lt_of_lt_pow (by omega) hL; omega

theorem T_lt (hp : I.Promise) : (DI I).T < 2 ^ wC I.v0.length := by
  have hT := (C1 I.S.eval (accB I) I.v0 I.L
    (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))).2.2
  have hL := hW.2.2.2.2.2.2.1
  rw [← n_eq I hW] at hL
  unfold wC
  have h1 : I.L ^ 2 < (2 ^ I.v0.length) ^ 2 := Nat.pow_lt_pow_left hL (by norm_num)
  have h2 : 2 ^ (2 * I.v0.length + 2) = 4 * (2 ^ I.v0.length) ^ 2 := by ring
  simp only [DI] at *
  omega

theorem trans_rep (hp : I.Promise) (y : V) (hy : Rep I.v0.length y) (k' : ℕ) (hk : k' ≤ (DI I).T) (A : Finset ℕ) :
    Rep I.v0.length (k', Pebble.trans I.S.eval I.v0 A ((DI I).I k') y.2) := by
  have hG := bennett_good I.S.eval (accB I) I.v0 I.L (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))
  refine ⟨(lt_of_le_of_lt hk (T_lt I hW hp)), ?_, ?_⟩
  · simp only [Pebble.trans, List.length_map, Finset.length_sort]
    exact (bennett_card _ _ _ _ k').trans (log_le I hW)
  · intro p hp'
    simp only [Pebble.trans, List.mem_map, Finset.mem_sort] at hp'
    obtain ⟨i, hi, rfl⟩ := hp'
    have hiL : i ≤ I.L := hG.bound k' hk i hi
    have hL := hW.2.2.2.2.2.2.1
    rw [← n_eq I hW] at hL
    refine ⟨?_, by omega⟩
    split_ifs
    · unfold lookup
      cases h : y.2.find? (fun p => p.2 = i) with
      | none => simp
      | some q => simpa using (hy.2.2 q (List.mem_of_find?_eq_some h)).1
    · exact S_len I hW _

theorem succ_rep (hp : I.Promise) (y : V) (hy : Rep I.v0.length y) : Rep I.v0.length ((DI I).succ y) := by
  unfold Data.succ
  split_ifs with h
  · exact trans_rep I hW hp y hy _ (by omega) _
  · exact hy

theorem pred_rep (hp : I.Promise) (y : V) (hy : Rep I.v0.length y) : Rep I.v0.length ((DI I).pred y) := by
  unfold Data.pred
  split_ifs with h
  · exact trans_rep I hW hp y hy _ (by have := h.1.1; omega) _
  · exact hy

theorem y0_rep (hp : I.Promise) : Rep I.v0.length (DI I).y0 := by
  have hG := bennett_good I.S.eval (accB I) I.v0 I.L (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))
  have h0 : (DI I).I 0 = {0} := hG.init
  refine ⟨by simp [Data.y0, Data.honest], ?_, ?_⟩
  · simp [Data.y0, Data.honest, h0, nS]
  · intro p hp'
    simp only [Data.y0, Data.honest, h0, Finset.sort_singleton, List.map_cons, List.map_nil, List.mem_singleton] at hp'
    subst hp'
    simp [DI, bennett]

/-! ### The parsed maps are the abstract ones -/

theorem sF_eq : sF (iRep I) = I.S.eval := by
  funext x; unfold sF iRep; exact evalR_rep I.S x

theorem vF_eq : vF (iRep I) = accB I := by
  funext v i
  unfold vF iRep accB
  simp only
  rw [evalR_rep, n_eq I hW]
  cases h : acc1 (I.V.eval (v ++ bitsBE I.m i))
  · symm; simp only [decide_eq_false_iff_not]; intro h'; rw [(acc1_iff _).2 h'] at h; simp at h
  · symm; simp only [decide_eq_true_eq]; exact (acc1_iff _).1 h

theorem succP_eq (y : V) : succP (iRep I, y) = (DI I).succ y := by
  unfold succP; rw [sF_eq I hW, vF_eq I hW]; exact succC_eq _ _ _ _ y

theorem predP_eq (y : V) : predP (iRep I, y) = (DI I).pred y := by
  unfold predP; rw [sF_eq I hW, vF_eq I hW]; exact predC_eq _ _ _ _ y

theorem meterP_eq (y : V) : meterP (iRep I, y) = (DI I).meter y := by
  unfold meterP; rw [vF_eq I hW]; exact meterC_eq I.S.eval _ I.v0 _ y

end W
end PPADSIS.SubexpSIS.Concrete

end


/-! ## Part: Solutions.C3_bits -/
section

/-! # The bit-string maps of the reduction -/

namespace PPADSIS.SubexpSIS.Concrete
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Transfer

def eqB (a b : List Bool) : Bool := decide (a.length = b.length) && ((a.zip b).filter (fun p => p.1 != p.2)).isEmpty

theorem eqB_iff (a b : List Bool) : eqB a b = true ↔ a = b := by
  unfold eqB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff, bne_iff_ne, ne_eq,
    Bool.not_eq_true, not_not]
  constructor
  · rintro ⟨hl, hz⟩
    apply List.ext_getElem hl
    intro i h1 h2
    have := hz (a[i], b[i]) (by rw [List.mem_iff_getElem]; exact ⟨i, by simp [h1, h2], by simp⟩)
    simpa using this
  · rintro rfl
    refine ⟨rfl, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp

def nOf (ir : IR) : ℕ := ir.2.2.2.2.length
def canonB (a : IR × List Bool) : Bool :=
  decide (a.2.length = vLen (nOf a.1)) && eqB (encV (nOf a.1) (decV (nOf a.1) a.2)) a.2
def Sbit (a : IR × List Bool) : List Bool :=
  if canonB a then encV (nOf a.1) (succP (a.1, decV (nOf a.1) a.2)) else a.2
def Pbit (a : IR × List Bool) : List Bool :=
  if canonB a then encV (nOf a.1) (predP (a.1, decV (nOf a.1) a.2)) else a.2
def Mval (a : IR × List Bool) : ℕ := if canonB a then meterP (a.1, decV (nOf a.1) a.2) else 0
def Mbit (a : IR × List Bool) : List Bool := bitsBE (vLen (nOf a.1) + 1) (Mval a)

/-! ### Agreement with the transferred line -/

section A
variable (I : RSVLInstance) (hW : I.WF)
include hW

theorem canonB_iff (z : List Bool) :
    canonB (iRep I, z) = true ↔ Canon (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z := by
  unfold canonB Canon nOf iRep
  simp only [Bool.and_eq_true, decide_eq_true_eq, eqB_iff]

theorem Sbit_eq (z : List Bool) :
    Sbit (iRep I, z) = Sb (DI I) (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z := by
  unfold Sbit Sb
  by_cases h : Canon (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z
  · rw [if_pos ((canonB_iff I hW z).2 h), if_pos h]
    show encV I.v0.length (succP (iRep I, _)) = _
    rw [succP_eq I hW]; rfl
  · rw [if_neg (fun h' => h ((canonB_iff I hW z).1 h')), if_neg h]

theorem Pbit_eq (z : List Bool) :
    Pbit (iRep I, z) = Pb (DI I) (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z := by
  unfold Pbit Pb
  by_cases h : Canon (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z
  · rw [if_pos ((canonB_iff I hW z).2 h), if_pos h]
    show encV I.v0.length (predP (iRep I, _)) = _
    rw [predP_eq I hW]; rfl
  · rw [if_neg (fun h' => h ((canonB_iff I hW z).1 h')), if_neg h]

theorem Mval_eq (z : List Bool) :
    Mval (iRep I, z) = Mb (DI I) (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z := by
  unfold Mval Mb
  by_cases h : Canon (encV I.v0.length) (decV I.v0.length) (vLen I.v0.length) z
  · rw [if_pos ((canonB_iff I hW z).2 h), if_pos h]
    show meterP (iRep I, _) = _
    rw [meterP_eq I hW]; rfl
  · rw [if_neg (fun h' => h ((canonB_iff I hW z).1 h')), if_neg h]

end A

/-! ### Polynomial time -/

section P
variable {α : Type} [Coding α] [Inhabited α]

theorem bitsBEL_c {β : Type} [Coding β] [Inhabited β] {w : α → List β} {a : α → ℕ} (hw : Poly w) (ha : Poly a) :
    Poly (fun x => bitsBE (w x).length (a x)) := by
  have e : (fun x => bitsBE (w x).length (a x)) =
      fun x => (List.range (w x).length).reverse.map (fun t => (Nat.bits (a x))[t]?.getD false) := by
    funext x; rw [bitsBE_eq]
  rw [e]
  refine Poly.list_map (f := fun x (t : ℕ) => (Nat.bits (a x))[t]?.getD false) ?_
    (Poly.comp QMCNumericRuntime.parser_reverse_poly (range_c hw))
  exact Poly.list_getD_comp false (Poly.comp bits_poly (Poly.comp ha Poly.fst)) Poly.snd

/-- A unary list of length `vLen |u| + 1`. -/
def uV (u : List Bool) : List Unit :=
  (List.range (nS u.length)).flatMap (fun _ => List.replicate (wS u.length) ()) ++ List.replicate (wC u.length + 1) ()

theorem uV_len (u : List Bool) : (uV u).length = vLen u.length + 1 := by
  simp [uV, vLen, List.length_flatMap, List.sum_replicate]; ring

theorem repU_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => List.replicate (c1 * (u x).length + c0) ()) := by
  have e : (fun x => List.replicate (c1 * (u x).length + c0) ()) = fun x => uLin c1 c0 (u x) := by
    funext x; rw [unit_list_eq (uLin c1 c0 (u x)), uLin_len]
  rw [e]; exact uLin_c c1 c0 hu

theorem uV_c {u : α → List Bool} (hu : Poly u) : Poly (fun x => uV (u x)) := by
  unfold uV nS wS wC
  refine app_c (Poly.list_flatMap (f := fun x (_ : ℕ) => List.replicate (2 * (u x).length + 1) ()) ?_ ?_) ?_
  · exact repU_c 2 1 (Poly.comp hu Poly.fst)
  · exact rangeLin_c 2 3 hu
  · have := repU_c 2 3 hu; simpa [Nat.add_assoc] using this

end P

theorem nOfV_c {α : Type} [Coding α] [Inhabited α] {a : α → IR × List Bool} (ha : Poly a) :
    Poly (fun x => (a x).1.2.2.2.2) := by fun_prop

attribute [local irreducible] encV decV succP predP meterP

theorem vLen_c {α : Type} [Coding α] {n : α → ℕ} (hn : Poly n) : Poly (fun x => vLen (n x)) := by
  unfold vLen wC nS wS
  exact add_c (add_c (mul_c (const_c 2) hn) (const_c 2))
    (mul_c (add_c (mul_c (const_c 2) hn) (const_c 3)) (add_c (mul_c (const_c 2) hn) (const_c 1)))

theorem eqB_c {α : Type} [Coding α] [Inhabited α] {u v : α → List Bool} (hu : Poly u) (hv : Poly v) :
    Poly (fun a => eqB (u a) (v a)) := by
  have e : (fun a => eqB (u a) (v a)) = fun a => (decide ((u a).length = (v a).length) &&
      (((u a).zip (v a)).filter (fun p => p.1 != p.2)).isEmpty) := rfl
  rw [e]
  refine Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c hu) (len_c hv)) ?_)
  have hb : Poly (fun x : α × (Bool × Bool) => x.2.1 != x.2.2) := by
    have e : (fun x : α × (Bool × Bool) => x.2.1 != x.2.2) =
        fun x => (x.2.1 && !x.2.2) || (!x.2.1 && x.2.2) := by
      funext x; cases x.2.1 <;> cases x.2.2 <;> rfl
    rw [e]; fun_prop
  exact Poly.comp Poly.list_empty (Poly.list_filter (f := fun (_ : α) (p : Bool × Bool) => p.1 != p.2)
    hb (Poly.comp Poly.list_zip (Poly.pair hu hv)))

theorem canonB_poly : Poly canonB := by
  have hv : Poly (fun a : IR × List Bool => a.1.2.2.2.2) := by fun_prop
  have e : canonB = fun a => (decide (a.2.length = vLen a.1.2.2.2.2.length) &&
      eqB (encV a.1.2.2.2.2.length (decV a.1.2.2.2.2.length a.2)) a.2) := rfl
  rw [e]
  exact Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c Poly.snd) (vLen_c (len_c hv)))
    (eqB_c (encV_c hv (decV_c hv Poly.snd)) Poly.snd))

attribute [local irreducible] canonB

theorem Sbit_poly : Poly Sbit := by
  unfold Sbit nOf
  have hv : Poly (fun a : IR × List Bool => a.1.2.2.2.2) := by fun_prop
  have hs : Poly (fun a : IR × List Bool => succP (a.1, decV a.1.2.2.2.2.length a.2)) :=
    Poly.comp succP_poly (Poly.pair Poly.fst (decV_c hv Poly.snd))
  exact Poly.ite canonB_poly (encV_c hv hs) Poly.snd

theorem Pbit_poly : Poly Pbit := by
  unfold Pbit nOf
  have hv : Poly (fun a : IR × List Bool => a.1.2.2.2.2) := by fun_prop
  have hs : Poly (fun a : IR × List Bool => predP (a.1, decV a.1.2.2.2.2.length a.2)) :=
    Poly.comp predP_poly (Poly.pair Poly.fst (decV_c hv Poly.snd))
  exact Poly.ite canonB_poly (encV_c hv hs) Poly.snd

theorem Mbit_poly : Poly Mbit := by
  unfold Mbit Mval nOf
  have hv : Poly (fun a : IR × List Bool => a.1.2.2.2.2) := by fun_prop
  have hm : Poly (fun a : IR × List Bool => if canonB a then meterP (a.1, decV a.1.2.2.2.2.length a.2) else 0) :=
    Poly.ite canonB_poly (Poly.comp meterP_poly (Poly.pair Poly.fst (decV_c hv Poly.snd))) (const_c 0)
  have := bitsBEL_c (uV_c hv) hm
  simpa only [uV_len] using this

end PPADSIS.SubexpSIS.Concrete

end


/-! ## Part: Solutions.C3_R1 -/
section

/-! # The instance map `R1` -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Transfer

/-! ### Bridges (as in the proof of `searchRTC_polyTime_sized`) -/

noncomputable def wordProgram {f : List Bool → List Bool} (h : Poly f) : PolyProgram id id f :=
  ((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).congr _ (fun _ => rfl)

theorem ptc_of_poly {M : List Bool → List Bool} (h : Poly M) : QAlgorithms.Complexity.PolyTimeComputable M :=
  ⟨(wordProgram h).stock⟩

/-! ### Hard-wiring a suffix of the input -/

/-- Fix the last `|T|` inputs of `C` to `T` by constant gates (wire numbers are unchanged). -/
def hw (N : ℕ) (T : List Bool) (C : Circuit) : Circuit := ⟨N, T.map Gate.const ++ C.gates, C.outs⟩

theorem const_fold (T z : List Bool) : T.foldl (fun x y => x ++ [y]) z = z ++ T := by
  induction T generalizing z with
  | nil => simp
  | cons b T ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem hw_eval (N : ℕ) (T : List Bool) (C : Circuit) (z : List Bool) : (hw N T C).eval z = C.eval (z ++ T) := by
  unfold hw Circuit.eval
  simp only [List.foldl_append, List.foldl_map, Gate.value, const_fold]

theorem hw_WF (N : ℕ) (T : List Bool) (C : Circuit) (hC : C.WF) (hn : C.nIn = N + T.length) : (hw N T C).WF := by
  obtain ⟨h1, h2, h3⟩ := hC
  refine ⟨fun k hk => ?_, fun o ho => ?_, h3⟩
  · simp only [hw, List.length_append, List.length_map] at hk ⊢
    rcases Nat.lt_or_ge k T.length with h | h
    · rw [List.getElem_append_left (by simpa using h)]; simp [Gate.WF]
    · rw [List.getElem_append_right (by simpa using h)]
      have := h1 (k - T.length) (by simp at h ⊢; omega)
      simp only [List.length_map] at this ⊢
      rw [hn, show N + T.length + (k - T.length) = N + k by omega] at this
      exact this
  · have := h2 o ho; simp [hw]; omega

theorem hw_enc (N : ℕ) (T : List Bool) (C : Circuit) :
    (hw N T C).enc = encNat N ++ encNat (T.length + natVal (C.enc.drop (pLen C.enc))) ++
      T.flatMap (fun b => [false, false, b]) ++ C.enc.drop (pLen C.enc + pLen (C.enc.drop (pLen C.enc))) := by
  have e1 : C.enc = encNat C.nIn ++ (encNat C.gates.length ++ (C.gates.flatMap Gate.enc ++
      encNat C.outs.length ++ C.outs.flatMap encNat)) := by simp [Circuit.enc]
  have p1 : pLen C.enc = (encNat C.nIn).length := by rw [e1, pLen_enc]
  have d1 : C.enc.drop (pLen C.enc) = encNat C.gates.length ++ (C.gates.flatMap Gate.enc ++
      encNat C.outs.length ++ C.outs.flatMap encNat) := by rw [p1]; conv_lhs => rw [e1]; rw [List.drop_left]
  have p2 : pLen (C.enc.drop (pLen C.enc)) = (encNat C.gates.length).length := by rw [d1, pLen_enc]
  rw [p2, d1, natVal_enc', p1]
  conv_rhs => rw [e1, ← List.drop_drop, List.drop_left, List.drop_left]
  simp [hw, Circuit.enc, Gate.enc, List.flatMap_append, List.flatMap_map]

/-! ### The word maps -/

/-- Split `z ++ reverse (encStr d)` into `(d, z)`. -/
def splitW (w : List Bool) : List Bool × List Bool := (pBits w.reverse, (w.reverse.drop (pLen w.reverse)).reverse)

theorem splitW_eq (d z : List Bool) : splitW (z ++ (encStr d).reverse) = (d, z) := by
  unfold splitW
  rw [List.reverse_append, List.reverse_reverse, pBits_enc, drop_enc, List.reverse_reverse]

def fS (w : List Bool) : List Bool := Sbit (parseI (splitW w).1, (splitW w).2)
def fP (w : List Bool) : List Bool := Pbit (parseI (splitW w).1, (splitW w).2)
def fM (w : List Bool) : List Bool := Mbit (parseI (splitW w).1, (splitW w).2)

theorem splitW_poly : Poly splitW := by
  unfold splitW
  have hr : Poly (fun w : List Bool => w.reverse) := QMCNumericRuntime.parser_reverse_poly
  exact Poly.pair (pBits_c hr) (Poly.comp QMCNumericRuntime.parser_reverse_poly (drop_c hr (pLen_c hr)))

theorem arg_poly : Poly (fun w : List Bool => (parseI (splitW w).1, (splitW w).2)) :=
  Poly.pair (Poly.comp parseI_poly (Poly.comp Poly.fst splitW_poly)) (Poly.comp Poly.snd splitW_poly)

theorem fS_poly : Poly fS := Poly.comp (f := Sbit) (g := fun w => (parseI (splitW w).1, (splitW w).2)) Sbit_poly arg_poly
theorem fP_poly : Poly fP := Poly.comp (f := Pbit) (g := fun w => (parseI (splitW w).1, (splitW w).2)) Pbit_poly arg_poly
theorem fM_poly : Poly fM := Poly.comp (f := Mbit) (g := fun w => (parseI (splitW w).1, (splitW w).2)) Mbit_poly arg_poly

/-! ### The circuit families -/

noncomputable def CS : ℕ → ℕ → Circuit := Classical.choose (uniform_circuits (wordProgram fS_poly))
noncomputable def CP : ℕ → ℕ → Circuit := Classical.choose (uniform_circuits (wordProgram fP_poly))
noncomputable def CM : ℕ → ℕ → Circuit := Classical.choose (uniform_circuits (wordProgram fM_poly))


/-! ### The reduction -/

def tail (I : RSVLInstance) : List Bool := (encStr I.enc).reverse
def nI (I : RSVLInstance) : ℕ := I.v0.length
def NI (I : RSVLInstance) : ℕ := vLen (nI I)

/-- **The instance map.** -/
noncomputable def R1 (I : RSVLInstance) : EOMLInstance where
  m := NI I
  S := hw (NI I) (tail I) (CS (NI I + (tail I).length) (NI I))
  P := hw (NI I) (tail I) (CP (NI I + (tail I).length) (NI I))
  M := hw (NI I) (tail I) (CM (NI I + (tail I).length) (NI I + 1))
  v0 := encV (nI I) (0, [(I.v0, 0)])

end PPADSIS.SubexpSIS.Reduction

end


/-! ## Part: Solutions.C3_R1ok -/
section

/-! # Correctness of `R1` -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Transfer

theorem fam_spec {f : List Bool → List Bool} (hf : Poly f) :
    let C := Classical.choose (uniform_circuits (wordProgram hf))
    Poly (fun u : List Unit × List Unit => (C u.1.length u.2.length).enc) ∧
    ∀ n m : ℕ, (C n m).WF ∧ (C n m).nIn = n ∧ (C n m).outs.length = m ∧
      ∀ x : List Bool, x.length = n → (f x).length = m → (C n m).eval x = f x := by
  intro C
  obtain ⟨h1, c, h2⟩ := Classical.choose_spec (uniform_circuits (wordProgram hf))
  exact ⟨h1, fun n m => ⟨(h2 n m).1, (h2 n m).2.1, (h2 n m).2.2.1, (h2 n m).2.2.2.2⟩⟩

section I
variable (I : RSVLInstance) (hp : I.Promise)
include hp

local notation "n" => I.v0.length
local notation "N" => vLen I.v0.length
local notation "e" => encV I.v0.length
local notation "d" => decV I.v0.length

theorem hW : I.WF := hp.1

theorem Sb_len (z : List Bool) (hz : z.length = N) : (Sb (DI I) e d N z).length = N := by
  unfold Sb
  split_ifs
  · exact encV_len _ _ (succ_rep I hp.1 hp _ (decV_rep _ z hz))
  · exact hz

theorem Pb_len (z : List Bool) (hz : z.length = N) : (Pb (DI I) e d N z).length = N := by
  unfold Pb
  split_ifs
  · exact encV_len _ _ (pred_rep I hp.1 hp _ (decV_rep _ z hz))
  · exact hz

theorem split_I (z : List Bool) : (parseI (splitW (z ++ tail I)).1, (splitW (z ++ tail I)).2) = (iRep I, z) := by
  unfold tail; rw [splitW_eq, parseI_enc]

theorem S_eval (z : List Bool) (hz : z.length = N) : (R1 I).S.eval z = Sb (DI I) e d N z := by
  have := (fam_spec fS_poly).2 (NI I + (tail I).length) (NI I)
  show (hw (NI I) (tail I) (CS _ _)).eval z = _
  rw [hw_eval]
  have hf : fS (z ++ tail I) = Sb (DI I) e d N z := by
    unfold fS; rw [split_I I hp, Sbit_eq I hp.1]
  rw [← hf]
  exact this.2.2.2 _ (by simp [hz, NI, nI]) (by rw [hf]; exact Sb_len I hp z hz)

theorem P_eval (z : List Bool) (hz : z.length = N) : (R1 I).P.eval z = Pb (DI I) e d N z := by
  have := (fam_spec fP_poly).2 (NI I + (tail I).length) (NI I)
  show (hw (NI I) (tail I) (CP _ _)).eval z = _
  rw [hw_eval]
  have hf : fP (z ++ tail I) = Pb (DI I) e d N z := by
    unfold fP; rw [split_I I hp, Pbit_eq I hp.1]
  rw [← hf]
  exact this.2.2.2 _ (by simp [hz, NI, nI]) (by rw [hf]; exact Pb_len I hp z hz)

theorem Mb_le (z : List Bool) : Mb (DI I) e d N z ≤ 2 ^ N := by
  unfold Mb Data.meter
  have hT := T_lt I hp.1 hp
  have hw : 2 ^ wC n ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by unfold vLen; omega)
  split_ifs with h1 h2
  · have := h2.1; omega
  · omega
  · omega

theorem meter_eval (z : List Bool) (hz : z.length = N) : (R1 I).meter z = Mb (DI I) e d N z := by
  have := (fam_spec fM_poly).2 (NI I + (tail I).length) (NI I + 1)
  have hf : fM (z ++ tail I) = bitsBE (N + 1) (Mb (DI I) e d N z) := by
    unfold fM; rw [split_I I hp]; unfold Mbit; rw [Mval_eq I hp.1]; rfl
  have hev : (R1 I).M.eval z = bitsBE (N + 1) (Mb (DI I) e d N z) := by
    show (hw (NI I) (tail I) (CM _ _)).eval z = _
    rw [hw_eval, ← hf]
    exact this.2.2.2 _ (by simp [hz, NI, nI]) (by rw [hf, bitsBE_len]; rfl)
  unfold EOMLInstance.meter
  rw [hev, valBE_bitsBE]
  have h := Mb_le I hp z
  have : Mb (DI I) e d N z < 2 ^ (N + 1) := by have h2 : 1 ≤ 2 ^ (vLen I.v0.length) := Nat.one_le_two_pow; rw [pow_succ]; omega
  rw [Nat.mod_eq_of_lt this]
  exact min_eq_left h

theorem y0_eq : (DI I).y0 = (0, [(I.v0, 0)]) := by
  have hG := bennett_good I.S.eval (accB I) I.v0 I.L (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))
  have h0 : (DI I).I 0 = {0} := hG.init
  simp [Data.y0, Data.honest, h0]
  rfl

theorem v0_eq : (R1 I).v0 = e (DI I).y0 := by rw [y0_eq I hp]; rfl

theorem R1_WF : (R1 I).WF := by
  have hS := (fam_spec fS_poly).2 (NI I + (tail I).length) (NI I)
  have hP := (fam_spec fP_poly).2 (NI I + (tail I).length) (NI I)
  have hM := (fam_spec fM_poly).2 (NI I + (tail I).length) (NI I + 1)
  refine ⟨hw_WF _ _ _ hS.1 hS.2.1, rfl, hS.2.2.1, hw_WF _ _ _ hP.1 hP.2.1, rfl, hP.2.2.1,
    hw_WF _ _ _ hM.1 hM.2.1, rfl, hM.2.2.1, ?_⟩
  rw [v0_eq I hp]; exact encV_len _ _ (y0_rep I hp.1 hp)

theorem hyps :
    (∀ y, Parse.Rep n y → d (e y) = y) ∧ (∀ y, Parse.Rep n y → (e y).length = N) ∧
    (∀ z : List Bool, z.length = N → Parse.Rep n (d z)) ∧ (∀ y, Parse.Rep n y → Parse.Rep n ((DI I).succ y)) ∧
    (∀ y, Parse.Rep n y → Parse.Rep n ((DI I).pred y)) :=
  ⟨fun y hy => decV_enc _ y hy, fun y hy => encV_len _ y hy, fun z hz => decV_rep _ z hz,
    fun y hy => succ_rep I hp.1 hp y hy, fun y hy => pred_rep I hp.1 hp y hy⟩

theorem R1_guarantee : (R1 I).Guarantee := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hyps I hp
  have hg := (C1 I.S.eval (accB I) I.v0 I.L (fun i hi => (accB_iff I _ _).2 (hp.2 i hi))).1
  have gb := guarantee_b (DI I) e d (Parse.Rep n) N h1 h2 h3 h4 h5 (y0_rep I hp.1 hp) hg
  have hl : (e (DI I).y0).length = N := h2 _ (y0_rep I hp.1 hp)
  refine ⟨R1_WF I hp, ?_, ?_, ?_⟩
  · rw [v0_eq I hp, P_eval I hp _ hl]; exact gb.1
  · rw [v0_eq I hp, S_eval I hp _ hl]; exact gb.2.1
  · rw [v0_eq I hp, meter_eval I hp _ hl]; exact gb.2.2

/-- An EOML solution of `R1 I` decodes to a solution of the abstract line. -/
theorem R1_solution (z : List Bool) (hz : (R1 I).IsSolution z) : (DI I).IsSol (d z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hyps I hp
  obtain ⟨hl, hs⟩ := hz
  have hl' : z.length = N := hl
  have hSl := Sb_len I hp z hl'
  have hPl := Pb_len I hp z hl'
  apply transfer (DI I) e d (Parse.Rep n) N h1 h2 h3 h4 h5 z
  refine ⟨hl', ?_⟩
  rw [← v0_eq I hp]
  rw [S_eval I hp z hl', P_eval I hp z hl', meter_eval I hp z hl', P_eval I hp _ hSl, S_eval I hp _ hPl,
    meter_eval I hp _ hSl, meter_eval I hp _ hPl] at hs
  exact hs

end I
end PPADSIS.SubexpSIS.Reduction

end


/-! ## Part: Solutions.C3_R1poly -/
section

/-! # `R1` is polynomial-time on descriptions -/

namespace PPADSIS.SubexpSIS.Reduction
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Transfer

/-- The description of `hw N T C`, computed from that of `C`. -/
def hwE (N : ℕ) (T ce : List Bool) : List Bool :=
  encNat N ++ encNat (T.length + natVal (ce.drop (pLen ce))) ++ T.flatMap (fun b => [false, false, b]) ++
    ce.drop (pLen ce + pLen (ce.drop (pLen ce)))

theorem hwE_eq (N : ℕ) (T : List Bool) (C : Circuit) : (hw N T C).enc = hwE N T C.enc := hw_enc N T C

def v0of (w : List Bool) : List Bool := (parseI w).2.2.2.2
def Tof (w : List Bool) : List Bool := (encStr w).reverse
def uN (v : List Bool) : List Unit := (uV v).tail
def uNT (w : List Bool) : List Unit := uN (v0of w) ++ (Tof w).map (fun _ => ())

noncomputable def R1w (w : List Bool) : List Bool :=
  encNat (vLen (v0of w).length) ++
    hwE (vLen (v0of w).length) (Tof w) (CS (uNT w).length (uN (v0of w)).length).enc ++
    hwE (vLen (v0of w).length) (Tof w) (CP (uNT w).length (uN (v0of w)).length).enc ++
    hwE (vLen (v0of w).length) (Tof w) (CM (uNT w).length (uV (v0of w)).length).enc ++
    encStr (encV (v0of w).length (0, [((v0of w), 0)]))

theorem uN_len (v : List Bool) : (uN v).length = vLen v.length := by
  unfold uN; rw [List.length_tail, uV_len]; rfl

theorem R1w_eq (I : RSVLInstance) : R1w I.enc = (R1 I).enc := by
  have hv : v0of I.enc = I.v0 := by unfold v0of; rw [parseI_enc]; rfl
  have hT : Tof I.enc = tail I := rfl
  have h1 : (uNT I.enc).length = NI I + (tail I).length := by
    unfold uNT; rw [hv, hT, List.length_append, uN_len, List.length_map]; rfl
  have h2 : (uN (v0of I.enc)).length = NI I := by rw [hv, uN_len]; rfl
  have h3 : (uV (v0of I.enc)).length = NI I + 1 := by rw [hv, uV_len]; rfl
  unfold R1w
  rw [h1, h2, h3, hT, hv]
  simp only [EOMLInstance.enc, R1, hwE_eq, NI, nI]

/-! ### Polynomial time -/

section S
variable {α : Type} [Coding α] [Inhabited α]

theorem encStr_c {x : α → List Bool} (hx : Poly x) : Poly (fun a => encStr (x a)) := by
  unfold encStr
  refine app_c (Poly.list_flatMap (f := fun (_ : α) (b : Bool) => [true, b]) ?_ hx) (const_c _)
  exact cons_c (const_c true) (cons_c Poly.snd (const_c []))

theorem hwE_c {N : α → ℕ} {T ce : α → List Bool} (hN : Poly N) (hT : Poly T) (hce : Poly ce) :
    Poly (fun a => hwE (N a) (T a) (ce a)) := by
  unfold hwE
  have d1 : Poly (fun a => (ce a).drop (pLen (ce a))) := drop_c hce (pLen_c hce)
  refine app_c (app_c (app_c (encNat_c hN) (encNat_c (add_c (len_c hT) (natVal_c d1)))) ?_)
    (drop_c hce (add_c (pLen_c hce) (pLen_c d1)))
  exact Poly.list_flatMap (f := fun (_ : α) (b : Bool) => [false, false, b])
    (cons_c (const_c false) (cons_c (const_c false) (cons_c Poly.snd (const_c [])))) hT

end S

theorem v0of_poly : Poly v0of := by
  unfold v0of
  exact Poly.comp (f := fun x : IR => x.2.2.2.2) (by fun_prop) parseI_poly
theorem Tof_poly : Poly Tof := by
  unfold Tof; exact Poly.comp QMCNumericRuntime.parser_reverse_poly (encStr_c Poly.identity)
theorem uN_poly : Poly (fun w => uN (v0of w)) := by unfold uN; exact tail_c (uV_c v0of_poly)
theorem uNT_poly : Poly uNT := by
  unfold uNT
  exact app_c uN_poly (Poly.list_map (f := fun (_ : List Bool) (_ : Bool) => ()) (const_c ()) Tof_poly)

attribute [local irreducible] v0of Tof uN uNT hwE

theorem fam_c {f : List Bool → List Bool} (hf : Poly f) {u1 u2 : List Bool → List Unit} (h1 : Poly u1) (h2 : Poly u2) :
    Poly (fun w => (Classical.choose (uniform_circuits (wordProgram hf)) (u1 w).length (u2 w).length).enc) :=
  Poly.comp (f := fun u : List Unit × List Unit =>
      (Classical.choose (uniform_circuits (wordProgram hf)) u.1.length u.2.length).enc)
    (g := fun w => (u1 w, u2 w)) (fam_spec hf).1 (Poly.pair h1 h2)

set_option maxHeartbeats 1000000 in
theorem R1w_poly : Poly R1w := by
  unfold R1w
  have hn : Poly (fun w => (v0of w).length) := len_c v0of_poly
  have hN : Poly (fun w => vLen (v0of w).length) := vLen_c hn
  have hS := hwE_c hN Tof_poly (fam_c fS_poly uNT_poly uN_poly)
  have hP := hwE_c hN Tof_poly (fam_c fP_poly uNT_poly uN_poly)
  have hM := hwE_c hN Tof_poly (fam_c fM_poly uNT_poly (uV_c v0of_poly))
  have hv : Poly (fun w => encStr (encV (v0of w).length (0, [((v0of w), 0)]))) :=
    encStr_c (encV_c v0of_poly (Poly.pair (const_c 0) (cons_c (Poly.pair v0of_poly (const_c 0)) (const_c []))))
  exact app_c (app_c (app_c (app_c (encNat_c hN) hS) hP) hM) hv

theorem R1_polyTime : PPSLattice.PolyTimeOn RSVLInstance.enc (fun I => (R1 I).enc) :=
  ⟨R1w, ptc_of_poly R1w_poly, R1w_eq⟩

end PPADSIS.SubexpSIS.Reduction

end


/-! ## Part: Solutions.R4_dat -/
section

/-! # Corollary 4.8: the successor and verifier word maps -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS.Pebble

/-- `1^n`. -/
def un (n : ℕ) : List Bool := List.replicate n true

/-- The hard-wired data: `H, m, Tu` in unary, then `crs` and `pp`. -/
def datE (H m Tu : ℕ) (crs pp : List Bool) : List Bool :=
  encStr (un H) ++ encStr (un m) ++ encStr (un Tu) ++ encStr crs ++ encStr pp

/-- The hard-wired suffix: the data, padded to `B` bits, reversed. -/
def sufT (d : List Bool) (B : ℕ) : List Bool := (encStr d ++ List.replicate (B - (encStr d).length) false).reverse

def r1 (d : List Bool) : List Bool := d.drop (pLen d)
def dOf (w : List Bool) : List Bool := pBits w.reverse
def gH (w : List Bool) : ℕ := (pBits (dOf w)).length
def gM (w : List Bool) : ℕ := (pBits (r1 (dOf w))).length
def gT (w : List Bool) : ℕ := (pBits (r1 (r1 (dOf w)))).length
def gCrs (w : List Bool) : List Bool := pBits (r1 (r1 (r1 (dOf w))))
def gPP (w : List Bool) : List Bool := pBits (r1 (r1 (r1 (r1 (dOf w)))))

/-- The clock of a vertex. -/
def clk (H : ℕ) (v : List Bool) : ℕ := valBE (v.take (H + 1))

variable (NU NV : Turing.TM2ComputableAux Bool Bool)

/-- **Successor word map** on `v ++ T`. -/
noncomputable def fS (w : List Bool) : List Bool :=
  if clk (gH w) (w.take (gM w)) < 2 ^ gH w then
    bitsBE (gH w + 1) (clk (gH w) (w.take (gM w)) + 1) ++
      Sim.sim NU (List.replicate (gT w) (), encPair (gCrs w) (encPair (gPP w) ((w.take (gM w)).drop (gH w + 1))))
  else w.take (gM w)

/-- **Verifier word map** on `v ++ bitsBE m i ++ T`. -/
noncomputable def fV (w : List Bool) : List Bool :=
  [decide (clk (gH w) (w.take (gM w)) = valBE ((w.drop (gM w)).take (gM w)) ∧
      valBE ((w.drop (gM w)).take (gM w)) ≤ 2 ^ gH w) &&
    (Sim.sim NV (List.replicate (gT w) (), encPair (gCrs w) (encPair (gPP w)
      (encNat (valBE ((w.drop (gM w)).take (gM w))) ++ (w.take (gM w)).drop (gH w + 1))))).headD false]

/-! ### Parsing -/

theorem parse (H m Tu B : ℕ) (crs pp v : List Bool) (z : List Bool) :
    let w := v ++ z ++ sufT (datE H m Tu crs pp) B
    gH w = H ∧ gM w = m ∧ gT w = Tu ∧ gCrs w = crs ∧ gPP w = pp := by
  intro w
  have hd : dOf w = datE H m Tu crs pp := by
    unfold dOf; simp only [w, sufT, List.reverse_append, List.reverse_reverse, List.append_assoc]
    exact pBits_enc _ _
  unfold gH gM gT gCrs gPP
  rw [hd]
  unfold datE r1
  simp only [List.append_assoc, pBits_enc, drop_enc, un, List.length_replicate, true_and]
  simpa using pBits_enc pp []


theorem fS_spec (H m Tu B : ℕ) (crs pp v : List Bool) (hv : v.length = m) :
    fS NU (v ++ sufT (datE H m Tu crs pp) B) =
      if clk H v < 2 ^ H then bitsBE (H + 1) (clk H v + 1) ++
        Sim.sim NU (List.replicate Tu (), encPair crs (encPair pp (v.drop (H + 1))))
      else v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := parse H m Tu B crs pp v []
  simp only [List.append_nil] at h1 h2 h3 h4 h5
  have ht : (v ++ sufT (datE H m Tu crs pp) B).take m = v := by
    rw [← hv, List.take_left]
  unfold fS
  rw [h1, h2, h3, h4, h5, ht]

theorem fV_spec (H m Tu B : ℕ) (crs pp v : List Bool) (hv : v.length = m) (i : ℕ) (hi : i < 2 ^ m) :
    fV NV (v ++ bitsBE m i ++ sufT (datE H m Tu crs pp) B) =
      [decide (clk H v = i ∧ i ≤ 2 ^ H) &&
        (Sim.sim NV (List.replicate Tu (), encPair crs (encPair pp (encNat i ++ v.drop (H + 1))))).headD false] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := parse H m Tu B crs pp v (bitsBE m i)
  have ht : (v ++ bitsBE m i ++ sufT (datE H m Tu crs pp) B).take m = v := by
    rw [List.append_assoc, ← hv, List.take_left]
  have hi' : valBE (((v ++ bitsBE m i ++ sufT (datE H m Tu crs pp) B).drop m).take m) = i := by
    rw [List.append_assoc, ← hv, List.drop_left, hv, List.take_left' (bitsBE_len m i), valBE_bitsBE,
      Nat.mod_eq_of_lt hi]
  unfold fV
  rw [h1, h2, h3, h4, h5, ht, hi']

/-! ### Polynomial time -/

theorem r1_c {α : Type} [Coding α] [Inhabited α] {d : α → List Bool} (hd : Poly d) : Poly (fun x => r1 (d x)) := by
  unfold r1; exact drop_c hd (pLen_c hd)

theorem dOf_poly : Poly dOf := by
  unfold dOf; exact pBits_c (Poly.comp QMCNumericRuntime.parser_reverse_poly Poly.identity)

theorem uL_c {α : Type} [Coding α] [Inhabited α] {l : α → List Bool} (hl : Poly l) :
    Poly (fun x => (l x).map (fun _ => ())) :=
  Poly.list_map (f := fun (_ : α) (_ : Bool) => ()) (const_c ()) hl

theorem gH_poly : Poly gH := by unfold gH; exact len_c (pBits_c dOf_poly)
theorem gM_poly : Poly gM := by unfold gM; exact len_c (pBits_c (r1_c dOf_poly))
theorem gT_poly : Poly gT := by unfold gT; exact len_c (pBits_c (r1_c (r1_c dOf_poly)))
theorem gCrs_poly : Poly gCrs := by unfold gCrs; exact pBits_c (r1_c (r1_c (r1_c dOf_poly)))
theorem gPP_poly : Poly gPP := by unfold gPP; exact pBits_c (r1_c (r1_c (r1_c (r1_c dOf_poly))))

/-- `2^{H}` and `1^{H}` lists from the unary field. -/
theorem pow2H_poly : Poly (fun w => 2 ^ gH w) := by
  have e : (fun w => 2 ^ gH w) = fun w => 2 ^ ((pBits (dOf w)).map (fun _ => ())).length := by
    funext w; simp [gH]
  rw [e]; exact pow2len_c (uL_c (pBits_c dOf_poly))

theorem repT_poly : Poly (fun w => List.replicate (gT w) ()) := by
  have e : (fun w => List.replicate (gT w) ()) = fun w => (pBits (r1 (r1 (dOf w)))).map (fun _ => ()) := by
    funext w; simp [gT, List.map_const']
  rw [e]; exact uL_c (pBits_c (r1_c (r1_c dOf_poly)))

theorem vOf_poly : Poly (fun w : List Bool => w.take (gM w)) := take_c Poly.identity gM_poly

theorem clk_c {α : Type} [Coding α] [Inhabited α] {H : α → ℕ} {v : α → List Bool} (hH : Poly H) (hv : Poly v) :
    Poly (fun x => clk (H x) (v x)) := by
  unfold clk; exact valBE_c (take_c hv (add_c hH (const_c 1)))

theorem fS_poly : Poly (fS NU) := by
  unfold fS
  have hc := clk_c gH_poly vOf_poly
  refine Poly.ite_prop (Poly.nat_lt_comp hc pow2H_poly) (app_c ?_ ?_) vOf_poly
  · have e : (fun w => bitsBE (gH w + 1) (clk (gH w) (w.take (gM w)) + 1)) =
        fun w => bitsBE (() :: (pBits (dOf w)).map (fun _ => ())).length (clk (gH w) (w.take (gM w)) + 1) := by
      funext w; simp [gH]
    rw [e]
    exact bitsBEL_c (cons_c (const_c ()) (uL_c (pBits_c dOf_poly))) (add_c hc (const_c 1))
  · exact Poly.comp (Sim.sim_poly NU) (Poly.pair repT_poly (encStr_c gCrs_poly |> fun h => app_c h
      (app_c (encStr_c gPP_poly) (drop_c vOf_poly (add_c gH_poly (const_c 1))))))

def iOf (w : List Bool) : ℕ := valBE ((w.drop (gM w)).take (gM w))
def vB (w : List Bool) : Bool := decide (clk (gH w) (w.take (gM w)) = iOf w ∧ iOf w ≤ 2 ^ gH w)
def vIn (w : List Bool) : List Bool :=
  encPair (gCrs w) (encPair (gPP w) (encNat (iOf w) ++ (w.take (gM w)).drop (gH w + 1)))

theorem iOf_poly : Poly iOf := by unfold iOf; exact valBE_c (take_c (drop_c Poly.identity gM_poly) gM_poly)
theorem vB_poly : Poly vB := by
  unfold vB; exact and_c (Poly.nat_eq_comp (clk_c gH_poly vOf_poly) iOf_poly) (Poly.nat_le_comp iOf_poly pow2H_poly)
theorem vIn_poly : Poly vIn := by
  unfold vIn
  exact app_c (encStr_c gCrs_poly) (app_c (encStr_c gPP_poly)
    (app_c (encNat_c iOf_poly) (drop_c vOf_poly (add_c gH_poly (const_c 1)))))

theorem fV_eq : fV NV = fun w => [vB w && (Sim.sim NV (List.replicate (gT w) (), vIn w)).head?.getD false] := by
  funext w; unfold fV; rw [List.headD_eq_head?_getD]; rfl

attribute [local irreducible] iOf vB vIn gH gM gT gCrs gPP in
theorem fV_poly : Poly (fV NV) := by
  rw [fV_eq]
  refine cons_c ?_ (const_c [])
  refine Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) (by fun_prop) (Poly.pair vB_poly ?_)
  exact Poly.list_head_comp false (Poly.comp (Sim.sim_poly NV) (Poly.pair repT_poly vIn_poly))

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_inst -/
section

/-! # Corollary 4.8: the RSVL instance -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS Polynomial

/-- Uniform circuits for a polynomial-time word map. -/
noncomputable def fam {f : List Bool → List Bool} (hf : Poly f) : ℕ → ℕ → Circuit :=
  Classical.choose (uniform_circuits (wordProgram hf))

theorem fam_spec {f : List Bool → List Bool} (hf : Poly f) :
    Poly (fun u : List Unit × List Unit => (fam hf u.1.length u.2.length).enc) ∧
    ∃ c : ℕ, ∀ n m : ℕ, (fam hf n m).WF ∧ (fam hf n m).nIn = n ∧ (fam hf n m).outs.length = m ∧
      (fam hf n m).size ≤ (n + m + 2) ^ c ∧
      ∀ x : List Bool, x.length = n → (f x).length = m → (fam hf n m).eval x = f x :=
  Classical.choose_spec (uniform_circuits (wordProgram hf))

/-- **What the proof uses about `U` and `(F, D)`**, with the algorithms as clocked simulations. -/
structure Kit (U : UUSNARG) (Z : TreePuzzle) where
  G : ℕ → List Bool → RTC
  G_spec : ∀ p x, (G p x).WF ∧ (G p x).p = p ∧ (G p x).output = Z.F (2 ^ p) x
  N : ℕ[X]
  N_spec : ∀ lam z, Z.D.InSupport (2 ^ U.H lam, lam) z → (G (U.H lam) z).size ≤ N.eval lam
  k : ℕ
  ℓ : ℕ → ℕ → ℕ
  NP : Turing.TM2ComputableAux Bool Bool
  NI : Turing.TM2ComputableAux Bool Bool
  NU : Turing.TM2ComputableAux Bool Bool
  NV : Turing.TM2ComputableAux Bool Bool
  NO : Turing.TM2ComputableAux Bool Bool
  sP : ∀ a, U.Honest a → ∀ u : List Unit, (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NP (u, encPair a.2.2.2 a.2.2.1.enc) = U.preprocess a.2.2.2 a.2.2.1
  sI : ∀ a, U.Honest a → ∀ u : List Unit, (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NI (u, encPair a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1)) = U.init a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1)
  sU : ∀ a st, U.Honest a → st.length = ℓ a.1 a.2.1 → ∀ u : List Unit, (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NU (u, encPair a.2.2.2 (encPair (U.preprocess a.2.2.2 a.2.2.1) st)) =
      U.update a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1) st
  sV : ∀ a t st, U.Honest a → t ≤ 2 ^ a.2.2.1.p → st.length = ℓ a.1 a.2.1 → ∀ u : List Unit,
    (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NV (u, encPair a.2.2.2 (encPair (U.preprocess a.2.2.2 a.2.2.1) (encNat t ++ st))) =
      [U.verify a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1) t st]
  sO : ∀ a st, U.Honest a → st.length = ℓ a.1 a.2.1 → ∀ u : List Unit, (a.1 + a.2.1 + 2) ^ k ≤ u.length →
    Sim.sim NO (u, encPair a.2.2.2 (encPair (U.preprocess a.2.2.2 a.2.2.1) st)) =
      UUSNARG.encOpt (U.output a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1) st)
  lenI : ∀ a, U.Honest a → (U.init a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1)).length = ℓ a.1 a.2.1
  lenU : ∀ a st, U.Honest a → st.length = ℓ a.1 a.2.1 →
    (U.update a.2.2.2 (U.preprocess a.2.2.2 a.2.2.1) st).length = ℓ a.1 a.2.1

variable {U : UUSNARG} {Z : TreePuzzle} (K : Kit U Z)

/-! ### The instance determined by `λ`, `crs`, a puzzle `z` and a padding length `B` -/

section Inst
variable (lam : ℕ) (crs z : List Bool) (B : ℕ)

noncomputable def Cz : RTC := K.G (U.H lam) z
noncomputable def ppz : List Bool := U.preprocess crs (Cz K lam z)
noncomputable def st0 : List Bool := U.init crs (ppz K lam crs z)
noncomputable def ellz : ℕ := K.ℓ lam (K.N.eval lam)
noncomputable def mz : ℕ := U.H lam + 1 + ellz K lam
noncomputable def Tu : ℕ := (lam + K.N.eval lam + 2) ^ K.k
noncomputable def Tz : List Bool := sufT (datE (U.H lam) (mz K lam) (Tu K lam) crs (ppz K lam crs z)) B
noncomputable def Sz : Circuit := hw (mz K lam) (Tz K lam crs z B) (fam (fS_poly K.NU) (mz K lam + (Tz K lam crs z B).length) (mz K lam))
noncomputable def Vz : Circuit :=
  hw (2 * mz K lam) (Tz K lam crs z B) (fam (fV_poly K.NV) (2 * mz K lam + (Tz K lam crs z B).length) 1)
noncomputable def v0z : List Bool := bitsBE (U.H lam + 1) 0 ++ st0 K lam crs z

/-- **The RSVL instance** `RSVL[U, F, D]` (single component, difficulty `L = 2^H`). -/
noncomputable def instz : RSVLInstance :=
  ⟨mz K lam, Sz K lam crs z B, Vz K lam crs z B, 2 ^ U.H lam, v0z K lam crs z⟩

@[simp] theorem instz_m : (instz K lam crs z B).m = mz K lam := rfl
@[simp] theorem instz_L : (instz K lam crs z B).L = 2 ^ U.H lam := rfl
@[simp] theorem instz_S : (instz K lam crs z B).S = Sz K lam crs z B := rfl
@[simp] theorem instz_V : (instz K lam crs z B).V = Vz K lam crs z B := rfl
@[simp] theorem instz_v0 : (instz K lam crs z B).v0 = v0z K lam crs z := rfl

end Inst


/-! ### The honest path and acceptance -/

theorem clk_bits (H j : ℕ) (st : List Bool) (hj : j < 2 ^ (H + 1)) : clk H (bitsBE (H + 1) j ++ st) = j := by
  unfold clk
  rw [List.take_left' (bitsBE_len _ _), valBE_bitsBE, Nat.mod_eq_of_lt hj]

section P
variable (lam : ℕ) (crs z : List Bool) (B : ℕ)
variable (hon : U.Honest (lam, K.N.eval lam, Cz K lam z, crs))
include hon

theorem canon_len : ∀ j, (U.canon crs (ppz K lam crs z) j).length = ellz K lam
  | 0 => K.lenI _ hon
  | j + 1 => by
    unfold UUSNARG.canon; rw [Function.iterate_succ_apply']
    exact K.lenU _ _ hon (canon_len j)

theorem pH : (Cz K lam z).p = U.H lam := (K.G_spec _ _).2.1

theorem S_step (j : ℕ) (hj : j < 2 ^ U.H lam) :
    (Sz K lam crs z B).eval (bitsBE (U.H lam + 1) j ++ U.canon crs (ppz K lam crs z) j) =
      bitsBE (U.H lam + 1) (j + 1) ++ U.canon crs (ppz K lam crs z) (j + 1) := by
  obtain ⟨-, c, hc⟩ := fam_spec (fS_poly K.NU)
  have hvl : (bitsBE (U.H lam + 1) j ++ U.canon crs (ppz K lam crs z) j).length = mz K lam := by
    rw [List.length_append, bitsBE_len, canon_len K lam crs z hon]; unfold mz; ring
  have hclk : clk (U.H lam) (bitsBE (U.H lam + 1) j ++ U.canon crs (ppz K lam crs z) j) = j :=
    clk_bits _ _ _ (by rw [pow_succ]; omega)
  have hf := fS_spec K.NU (U.H lam) (mz K lam) (Tu K lam) B crs (ppz K lam crs z) _ hvl
  rw [hclk, if_pos hj, List.drop_left' (bitsBE_len _ _)] at hf
  have hsim : Sim.sim K.NU (List.replicate (Tu K lam) (), encPair crs (encPair (ppz K lam crs z)
      (U.canon crs (ppz K lam crs z) j))) = U.update crs (ppz K lam crs z) (U.canon crs (ppz K lam crs z) j) :=
    K.sU _ _ hon (canon_len K lam crs z hon j) _ (by simp [Tu])
  rw [hsim] at hf
  have hcan : U.update crs (ppz K lam crs z) (U.canon crs (ppz K lam crs z) j) = U.canon crs (ppz K lam crs z) (j + 1) := by
    unfold UUSNARG.canon; rw [Function.iterate_succ_apply']
  rw [hcan] at hf
  unfold Sz Tz
  rw [hw_eval]
  rw [(hc _ _).2.2.2.2 _ (by rw [List.length_append, hvl]) (by
    rw [hf, List.length_append, bitsBE_len, canon_len K lam crs z hon]; unfold mz; ring)]
  exact hf

theorem iter_eq : ∀ j, j ≤ 2 ^ U.H lam →
    (instz K lam crs z B).iter j = bitsBE (U.H lam + 1) j ++ U.canon crs (ppz K lam crs z) j
  | 0, _ => rfl
  | j + 1, hj => by
    unfold RSVLInstance.iter
    rw [Function.iterate_succ_apply']
    have := iter_eq j (by omega)
    unfold RSVLInstance.iter at this
    rw [this]
    exact S_step K lam crs z B hon j (by omega)

theorem accepts_iff (v : List Bool) (hv : v.length = mz K lam) (i : ℕ) (hi : i < 2 ^ mz K lam) :
    (instz K lam crs z B).accepts v i ↔
      clk (U.H lam) v = i ∧ i ≤ 2 ^ U.H lam ∧ U.verify crs (ppz K lam crs z) i (v.drop (U.H lam + 1)) = true := by
  obtain ⟨-, c, hc⟩ := fam_spec (fV_poly K.NV)
  have hf := fV_spec K.NV (U.H lam) (mz K lam) (Tu K lam) B crs (ppz K lam crs z) v hv i hi
  unfold RSVLInstance.accepts
  show (Vz K lam crs z B).eval (v ++ bitsBE (mz K lam) i) = [true] ↔ _
  unfold Vz Tz
  rw [hw_eval, (hc _ _).2.2.2.2 _ (by rw [List.length_append, List.length_append, hv, bitsBE_len]; ring) (by rw [hf]; rfl), hf]
  by_cases h : clk (U.H lam) v = i ∧ i ≤ 2 ^ U.H lam
  · have hst : (v.drop (U.H lam + 1)).length = ellz K lam := by
      rw [List.length_drop, hv]; unfold mz; omega
    have hsim := K.sV _ i _ hon (by rw [pH K lam crs z hon]; exact h.2) hst (List.replicate (Tu K lam) ()) (by simp [Tu])
    have hsim' : Sim.sim K.NV (List.replicate (Tu K lam) (), encPair crs (encPair (ppz K lam crs z)
        (encNat i ++ List.drop (U.H lam + 1) v))) = [U.verify crs (ppz K lam crs z) i (List.drop (U.H lam + 1) v)] := hsim
    simp only [h, and_self, decide_true, Bool.true_and, List.cons.injEq, and_true]
    rw [hsim']; simp
  · simp only [h, decide_false, Bool.false_and, List.cons.injEq, Bool.false_eq_true, and_true, false_iff]
    intro h'; exact h ⟨h'.1, h'.2.1⟩

end P


/-! ### The promise and the solutions -/

theorem bitsBE_valBE' : ∀ l : List Bool, bitsBE l.length (valBE l) = l
  | [] => rfl
  | b :: l => by
    rw [List.length_cons, valBE_cons]
    simp only [bitsBE]
    have hv := valBE_lt l
    have hadd : ∀ (n a c : ℕ), bitsBE n (a + c * 2 ^ n) = bitsBE n a := by
      intro n; induction n with
      | zero => intro a c; rfl
      | succ n ih =>
        intro a c; simp only [bitsBE]
        have h1 : (a + c * 2 ^ (n + 1)) / 2 ^ n = a / 2 ^ n + 2 * c := by
          rw [show c * 2 ^ (n + 1) = (2 * c) * 2 ^ n by ring, Nat.add_mul_div_right _ _ (by positivity)]
        rw [h1, show a + c * 2 ^ (n + 1) = a + (2 * c) * 2 ^ n by ring, ih a (2 * c), Nat.add_mul_mod_self_left]
    rw [show (if b then 1 else 0) * 2 ^ l.length + valBE l = valBE l + (if b then 1 else 0) * 2 ^ l.length by ring,
      hadd, bitsBE_valBE' l, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hv]
    cases b <;> simp

theorem split_vertex (H : ℕ) (v : List Bool) (hv : H + 1 ≤ v.length) :
    v = bitsBE (H + 1) (clk H v) ++ v.drop (H + 1) := by
  have this : (v.take (H + 1)).length = H + 1 := by simp; omega
  have h := bitsBE_valBE' (v.take (H + 1))
  rw [this] at h
  unfold clk; rw [h]; exact (List.take_append_drop _ _).symm

section Q
variable (lam : ℕ) (crs z : List Bool) (B : ℕ)
variable (hon : U.Honest (lam, K.N.eval lam, Cz K lam z, crs)) (hC : U.Complete)
include hon hC

theorem verify_canon (j : ℕ) (hj : j ≤ 2 ^ U.H lam) :
    U.verify crs (ppz K lam crs z) j (U.canon crs (ppz K lam crs z) j) = true :=
  (hC _ _ _ hon.1 j (by rw [pH K lam crs z hon]; exact hj) crs hon.2).1

theorem output_canon :
    U.output crs (ppz K lam crs z) (U.canon crs (ppz K lam crs z) (2 ^ U.H lam)) = some (Z.F (2 ^ U.H lam) z) := by
  have := (hC _ _ _ hon.1 _ le_rfl crs hon.2).2
  rw [pH K lam crs z hon] at this
  rw [← (K.G_spec (U.H lam) z).2.2]; exact this

theorem promise : (instz K lam crs z B).Promise := by
  obtain ⟨-, c, hc⟩ := fam_spec (fS_poly K.NU)
  obtain ⟨-, c', hc'⟩ := fam_spec (fV_poly K.NV)
  have hm : U.H lam + 1 ≤ mz K lam := by unfold mz; omega
  refine ⟨⟨?_, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩, fun i hi => ?_⟩
  all_goals simp only [instz_m, instz_L, instz_S, instz_V, instz_v0] at *
  · exact hw_WF _ _ _ (hc _ _).1 (hc _ _).2.1
  · exact (hc _ _).2.2.1
  · exact hw_WF _ _ _ (hc' _ _).1 (hc' _ _).2.1
  · exact (hc' _ _).2.2.1
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · show (v0z K lam crs z).length = mz K lam
    have h0 : (U.init crs (ppz K lam crs z)).length = ellz K lam := canon_len K lam crs z hon 0
    unfold v0z st0; rw [List.length_append, bitsBE_len, h0]; unfold mz; ring
  · rw [iter_eq K lam crs z B hon i hi]
    have hlen : (bitsBE (U.H lam + 1) i ++ U.canon crs (ppz K lam crs z) i).length = mz K lam := by
      rw [List.length_append, bitsBE_len, canon_len K lam crs z hon]; unfold mz; ring
    have hlt : i < 2 ^ (U.H lam + 1) := by have := Nat.one_le_two_pow (n := U.H lam); rw [pow_succ]; omega
    refine (accepts_iff K lam crs z B hon _ hlen i (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hm))).2
      ⟨clk_bits _ _ _ hlt, hi, ?_⟩
    rw [List.drop_left' (bitsBE_len _ _)]
    exact verify_canon K lam crs z hon hC i hi

/-- The vertex and time a solution string points to. -/
def exV (m : ℕ) (y : List Bool) : List Bool := if y.headD false then y.tail.take m else y.tail
def exT (m L : ℕ) (y : List Bool) : ℕ := if y.headD false then valBE (y.tail.drop m) else L

/-- **Every solution is an accepted vertex at its time `t ≤ L`, whose state is non-canonical unless
`t = L`.** -/
theorem sol_cases (y : List Bool) (hy : (instz K lam crs z B).IsSolution y) :
    let v := exV (mz K lam) y
    let t := exT (mz K lam) (2 ^ U.H lam) y
    v.length = mz K lam ∧ clk (U.H lam) v = t ∧ t ≤ 2 ^ U.H lam ∧
      U.verify crs (ppz K lam crs z) t (v.drop (U.H lam + 1)) = true ∧
      (v.drop (U.H lam + 1) ≠ U.canon crs (ppz K lam crs z) t ∨ t = 2 ^ U.H lam) := by
  intro v t
  have hm : U.H lam + 1 ≤ mz K lam := by unfold mz; omega
  have hL : 2 ^ U.H lam < 2 ^ mz K lam := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rcases hy with ⟨w, rfl, hw, hacc⟩ | ⟨w, i, rfl, hw, hi, hacc, hne⟩
  all_goals simp only [instz_m, instz_L] at *
  · have hv : v = w := by simp [v, exV]
    have ht : t = 2 ^ U.H lam := by simp [t, exT]
    rw [hv, ht]
    obtain ⟨h1, h2, h3⟩ := (accepts_iff K lam crs z B hon w hw _ hL).1 hacc
    exact ⟨hw, h1, h2, h3, Or.inr rfl⟩
  · have hv : v = w := by simp [v, exV, List.take_left' hw]
    have ht : t = i := by
      simp only [t, exT, List.headD_cons, if_true, List.tail_cons]
      rw [← hw, List.drop_left, valBE_bitsBE, Nat.mod_eq_of_lt (by simpa [hw] using hi)]
    rw [hv, ht]
    obtain ⟨h1, h2, h3⟩ := (accepts_iff K lam crs z B hon w hw i (by simpa [hw] using hi)).1 hacc
    refine ⟨hw, h1, h2, h3, Or.inl fun he => hne ?_⟩
    rw [iter_eq K lam crs z B hon i h2, split_vertex (U.H lam) w (by omega), h1, he]

end Q

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_samp -/
section

/-! # Corollary 4.8: the instance description, computed in polynomial time -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Pebble Polynomial

/-- The kit with polynomial-time forms of `H`, `Setup`, `D` and `G`. -/
structure KitP (U : UUSNARG) (Z : TreePuzzle) extends Kit U Z where
  gHh : List Bool → List Bool
  gHh_poly : Poly gHh
  gHh_eq : ∀ lam, gHh (unary lam) = unary (U.H lam)
  gG : List Bool → List Bool
  gG_poly : Poly gG
  gG_eq : ∀ p x, gG (encNat (2 ^ p) ++ x) = (G p x).enc
  gSet : List Bool → List Bool
  gSet_poly : Poly gSet
  gSet_eq : ∀ a c, c.length = U.setup.numCoins a → gSet (encStr (setupCode a) ++ c) = U.setup.run a c
  gD : List Bool → List Bool
  gD_poly : Poly gD
  gD_eq : ∀ a c, c.length = Z.D.numCoins a → gD (encStr (puzzleCode a) ++ c) = Z.D.run a c

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z)

/-! ### The core map `(1^λ, crs, z) ↦ desc(RSVL[U, F, D])` -/

section Core
variable (Bp : ℕ[X])

def hL (x : List Bool × List Bool × List Bool) : ℕ := (KP.gHh x.1).length
def p2L (x : List Bool × List Bool × List Bool) : List Bool := encNat (2 ^ hL KP x)
def ccE (x : List Bool × List Bool × List Bool) : List Bool := KP.gG (p2L KP x ++ x.2.2)
noncomputable def tuL (x : List Bool × List Bool × List Bool) : ℕ := (x.1.length + KP.N.eval x.1.length + 2) ^ KP.k
noncomputable def ppL (x : List Bool × List Bool × List Bool) : List Bool :=
  Sim.sim KP.NP (List.replicate (tuL KP x) (), encPair x.2.1 (ccE KP x))
noncomputable def s0L (x : List Bool × List Bool × List Bool) : List Bool :=
  Sim.sim KP.NI (List.replicate (tuL KP x) (), encPair x.2.1 (ppL KP x))
noncomputable def mL (x : List Bool × List Bool × List Bool) : ℕ := hL KP x + 1 + (s0L KP x).length
noncomputable def datL (x : List Bool × List Bool × List Bool) : List Bool :=
  datE (hL KP x) (mL KP x) (tuL KP x) x.2.1 (ppL KP x)
noncomputable def TL (x : List Bool × List Bool × List Bool) : List Bool := sufT (datL KP x) (Bp.eval x.1.length)

/-- **The instance description.** -/
noncomputable def coreE (x : List Bool × List Bool × List Bool) : List Bool :=
  encNat (mL KP x) ++
    hwE (mL KP x) (TL KP Bp x) (fam (fS_poly KP.NU) (mL KP x + (TL KP Bp x).length) (mL KP x)).enc ++
    hwE (2 * mL KP x) (TL KP Bp x) (fam (fV_poly KP.NV) (2 * mL KP x + (TL KP Bp x).length) 1).enc ++
    encNat (2 ^ hL KP x) ++ encStr (bitsBE (hL KP x + 1) 0 ++ s0L KP x)

/-- On honest inputs the core map describes `RSVL[U, F, D]`. -/
theorem coreE_eq (lam : ℕ) (crs z : List Bool)
    (hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, crs)) :
    coreE KP Bp (unary lam, crs, z) = (instz KP.toKit lam crs z (Bp.eval lam)).enc := by
  have hH : hL KP (unary lam, crs, z) = U.H lam := by
    show (KP.gHh (unary lam)).length = U.H lam
    rw [KP.gHh_eq]; simp [unary]
  have hC : ccE KP (unary lam, crs, z) = (Cz KP.toKit lam z).enc := by
    simp only [ccE, p2L, hH]; exact KP.gG_eq _ _
  have hlam : (unary lam).length = lam := by simp [unary]
  have hpp : ppL KP (unary lam, crs, z) = ppz KP.toKit lam crs z := by
    simp only [ppL, hC]
    exact KP.sP _ hon _ (by simp [tuL, hlam])
  have hs0 : s0L KP (unary lam, crs, z) = st0 KP.toKit lam crs z := by
    simp only [s0L, hpp]
    exact KP.sI _ hon _ (by simp [tuL, hlam])
  have hm : mL KP (unary lam, crs, z) = mz KP.toKit lam := by
    simp only [mL, hH, hs0]
    unfold st0 mz ellz
    rw [show U.init crs (ppz KP.toKit lam crs z) = U.canon crs (ppz KP.toKit lam crs z) 0 from rfl,
      canon_len KP.toKit lam crs z hon 0]
    rfl
  have htu : tuL KP (unary lam, crs, z) = Tu KP.toKit lam := by simp [tuL, Tu, hlam]
  have hT : TL KP Bp (unary lam, crs, z) = Tz KP.toKit lam crs z (Bp.eval lam) := by
    simp only [TL, datL, Tz, hH, hm, htu, hpp, hlam]
  unfold coreE
  rw [hm, hT, hH, hs0]
  simp only [RSVLInstance.enc, instz_m, instz_S, instz_V, instz_L, instz_v0, Sz, Vz, hwE_eq, v0z, List.append_assoc]

theorem datL_eq (lam : ℕ) (crs z : List Bool)
    (hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, crs)) :
    datL KP (unary lam, crs, z) = datE (U.H lam) (mz KP.toKit lam) (Tu KP.toKit lam) crs (ppz KP.toKit lam crs z) := by
  have hH : hL KP (unary lam, crs, z) = U.H lam := by
    show (KP.gHh (unary lam)).length = U.H lam
    rw [KP.gHh_eq]; simp [unary]
  have hC : ccE KP (unary lam, crs, z) = (Cz KP.toKit lam z).enc := by
    simp only [ccE, p2L, hH]; exact KP.gG_eq _ _
  have hlam : (unary lam).length = lam := by simp [unary]
  have hpp : ppL KP (unary lam, crs, z) = ppz KP.toKit lam crs z := by
    simp only [ppL, hC]
    exact KP.sP _ hon _ (by simp [tuL, hlam])
  have hs0 : s0L KP (unary lam, crs, z) = st0 KP.toKit lam crs z := by
    simp only [s0L, hpp]
    exact KP.sI _ hon _ (by simp [tuL, hlam])
  have hm : mL KP (unary lam, crs, z) = mz KP.toKit lam := by
    simp only [mL, hH, hs0]
    unfold st0 mz ellz
    rw [show U.init crs (ppz KP.toKit lam crs z) = U.canon crs (ppz KP.toKit lam crs z) 0 from rfl,
      canon_len KP.toKit lam crs z hon 0]
    rfl
  have htu : tuL KP (unary lam, crs, z) = Tu KP.toKit lam := by simp [tuL, Tu, hlam]
  simp only [datL, hH, hm, htu, hpp]

end Core


/-! ### Polynomial time of the core map -/

section CoreP
variable (Bp : ℕ[X])
abbrev X3 := List Bool × List Bool × List Bool

theorem famE_c {f : List Bool → List Bool} (hf : Poly f) {α : Type} [Coding α] [Inhabited α]
    {n m : α → ℕ} (hn : Poly (fun x => List.replicate (n x) ())) (hm : Poly (fun x => List.replicate (m x) ())) :
    Poly (fun x => (fam hf (n x) (m x)).enc) := by
  have := Poly.comp (fam_spec hf).1 (Poly.pair hn hm)
  simpa using this

theorem repN_c {α : Type} [Coding α] [Inhabited α] {l : α → List Bool} (hl : Poly l) :
    Poly (fun x => List.replicate (l x).length ()) := rep_len_c hl

theorem hL_rep : Poly (fun x : X3 => List.replicate (hL KP x) ()) := by
  unfold hL; exact rep_len_c (Poly.comp KP.gHh_poly Poly.fst)
theorem hL_poly : Poly (hL KP) := by unfold hL; exact len_c (Poly.comp KP.gHh_poly Poly.fst)
theorem p2L_poly : Poly (p2L KP) := by
  unfold p2L
  have : Poly (fun x : X3 => 2 ^ (List.replicate (hL KP x) ()).length) := pow2len_c (hL_rep KP)
  simp only [List.length_replicate] at this
  exact encNat_c this
theorem ccE_poly : Poly (ccE KP) := by
  unfold ccE; exact Poly.comp KP.gG_poly (app_c (p2L_poly KP) (Poly.comp Poly.snd Poly.snd))
theorem tu_rep : Poly (fun x : X3 => List.replicate (tuL KP x) ()) := by
  unfold tuL
  have := rep_peval_c ((X + KP.N + 2) ^ KP.k) (f := fun x : X3 => x.1) Poly.fst
  simpa using this
theorem ppL_poly : Poly (ppL KP) := by
  unfold ppL
  exact Poly.comp (Sim.sim_poly KP.NP) (Poly.pair (tu_rep KP)
    (app_c (encStr_c (Poly.comp Poly.fst Poly.snd)) (ccE_poly KP)))
theorem s0L_poly : Poly (s0L KP) := by
  unfold s0L
  exact Poly.comp (Sim.sim_poly KP.NI) (Poly.pair (tu_rep KP)
    (app_c (encStr_c (Poly.comp Poly.fst Poly.snd)) (ppL_poly KP)))
theorem mL_rep : Poly (fun x : X3 => List.replicate (mL KP x) ()) := by
  have e : (fun x : X3 => List.replicate (mL KP x) ()) =
      fun x => List.replicate (hL KP x) () ++ [()] ++ (s0L KP x).map (fun _ => ()) := by
    funext x; simp [mL, List.replicate_add, List.map_const']
  rw [e]
  exact app_c (app_c (hL_rep KP) (const_c _)) (Poly.list_map (f := fun (_ : X3) (_ : Bool) => ()) (const_c ()) (s0L_poly KP))
theorem mL_poly : Poly (mL KP) := by
  have := len_c (mL_rep KP); simpa using this
theorem unE_c {α : Type} [Coding α] [Inhabited α] {n : α → ℕ} (hn : Poly (fun x => List.replicate (n x) ())) :
    Poly (fun x => encStr (un (n x))) := by
  have e : (fun x => un (n x)) = fun x => (List.replicate (n x) ()).map (fun _ => true) := by
    funext x; simp [un, List.map_const']
  apply encStr_c; rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : Unit) => true) (const_c true) hn
theorem datL_poly : Poly (datL KP) := by
  unfold datL datE
  exact app_c (app_c (app_c (app_c (unE_c (hL_rep KP)) (unE_c (mL_rep KP))) (unE_c (tu_rep KP)))
    (encStr_c (Poly.comp Poly.fst Poly.snd))) (encStr_c (ppL_poly KP))
theorem TL_poly : Poly (TL KP Bp) := by
  unfold TL sufT
  refine Poly.comp QMCNumericRuntime.parser_reverse_poly (app_c (encStr_c (datL_poly KP)) ?_)
  have e : (fun x : X3 => List.replicate (Bp.eval x.1.length - (encStr (datL KP x)).length) false) =
      fun x => ((List.replicate (Bp.eval x.1.length) ()).map (fun _ => false)).drop (encStr (datL KP x)).length := by
    funext x; simp [List.map_const', List.drop_replicate]
  rw [e]
  exact drop_c (Poly.list_map (f := fun (_ : X3) (_ : Unit) => false) (const_c false)
    (rep_peval_c Bp (f := fun x : X3 => x.1) Poly.fst)) (len_c (encStr_c (datL_poly KP)))

attribute [local irreducible] mL TL hL s0L in
theorem coreE_poly : Poly (coreE KP Bp) := by
  unfold coreE
  have hT := TL_poly KP Bp
  have hTr := rep_len_c hT
  have hm := mL_rep KP
  have hmT : Poly (fun x : X3 => List.replicate (mL KP x + (TL KP Bp x).length) ()) := by
    have e : (fun x : X3 => List.replicate (mL KP x + (TL KP Bp x).length) ()) =
        fun x => List.replicate (mL KP x) () ++ List.replicate (TL KP Bp x).length () := by
      funext x; rw [List.replicate_add]
    rw [e]; exact app_c hm hTr
  have h2mT : Poly (fun x : X3 => List.replicate (2 * mL KP x + (TL KP Bp x).length) ()) := by
    have e : (fun x : X3 => List.replicate (2 * mL KP x + (TL KP Bp x).length) ()) =
        fun x => List.replicate (mL KP x) () ++ List.replicate (mL KP x) () ++ List.replicate (TL KP Bp x).length () := by
      funext x; rw [two_mul, List.replicate_add, List.replicate_add]
    rw [e]; exact app_c (app_c hm hm) hTr
  have h2m : Poly (fun x : X3 => 2 * mL KP x) := mul_c (const_c 2) (mL_poly KP)
  refine app_c (app_c (app_c (app_c (encNat_c (mL_poly KP)) ?_) ?_) (p2L_poly KP)) ?_
  · exact hwE_c (mL_poly KP) hT (famE_c (fS_poly KP.NU) hmT hm)
  · exact hwE_c h2m hT (famE_c (fV_poly KP.NV) h2mT (const_c [()]))
  · refine encStr_c (app_c ?_ (s0L_poly KP))
    have e : (fun x : X3 => bitsBE (hL KP x + 1) 0) = fun x => (() :: List.replicate (hL KP x) ()).map (fun _ => false) := by
      funext x
      have : ∀ n, bitsBE n 0 = List.replicate n false := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [bitsBE, ih, List.replicate_succ]
      rw [this]; simp [List.map_const', List.replicate_succ]
    rw [e]
    exact Poly.list_map (f := fun (_ : X3) (_ : Unit) => false) (const_c false) (cons_c (const_c ()) (hL_rep KP))

end CoreP


/-! ### Length bounds of polynomial-time maps -/

theorem poly_len {f : List Bool → List Bool} (hf : Poly f) : ∃ c : ℕ, ∀ x, (f x).length ≤ (x.length + 2) ^ c := by
  obtain ⟨c, hc⟩ := poly_bound hf.program.sizeBound
  refine ⟨2 * c, fun x => ?_⟩
  have h1 := hf.program.length_bound x
  rw [enc_bool_list, enc_bool_list] at h1
  have h2 := hc (3 * x.length)
  have h3 : 3 * x.length + 2 + 2 ≤ (x.length + 2) ^ 2 := by nlinarith
  calc (f x).length ≤ 3 * (f x).length := by omega
    _ ≤ (3 * x.length + 2) ^ c := h1.trans h2
    _ ≤ ((x.length + 2) ^ 2) ^ c := Nat.pow_le_pow_left (by omega) c
    _ = _ := by rw [← pow_mul]

/-! ### The sampler -/

section Samp
variable (Bp : ℕ[X])

def luS (u : List Bool) : List Bool := pBits u
def csS (u : List Bool) : List Bool := u.drop (pLen u)
noncomputable def nN (u : List Bool) : ℕ := KP.N.eval (luS u).length
noncomputable def n1S (u : List Bool) : ℕ := U.setup.coins.eval ((luS u).length + 1 + nN KP u)
noncomputable def crsS (u : List Bool) : List Bool :=
  KP.gSet (encStr (luS u ++ false :: List.replicate (nN KP u) true) ++ (csS u).take (n1S KP u))
noncomputable def n2S (u : List Bool) : ℕ :=
  Z.D.coins.eval ((p2L KP (luS u, [], [])).length + (luS u).length)
noncomputable def zS (u : List Bool) : List Bool :=
  KP.gD (encStr (p2L KP (luS u, [], []) ++ luS u) ++ ((csS u).drop (n1S KP u)).take (n2S KP u))
noncomputable def sampF (u : List Bool) : List Bool := coreE KP Bp (luS u, crsS KP u, zS KP u)

theorem p2L_eq (lam : ℕ) (a b : List Bool) : p2L KP (unary lam, a, b) = encNat (2 ^ U.H lam) := by
  simp only [p2L, hL]; rw [KP.gHh_eq]; simp [unary]

section E
variable (lam : ℕ) (c : List Bool)
  (hc : U.setup.numCoins (lam, KP.N.eval lam) + Z.D.numCoins (2 ^ U.H lam, lam) ≤ c.length)

theorem luS_eq : luS (encStr (unary lam) ++ c) = unary lam := pBits_enc _ _
theorem csS_eq : csS (encStr (unary lam) ++ c) = c := drop_enc _ _

include hc in
theorem crsS_eq : crsS KP (encStr (unary lam) ++ c) =
    U.setup.run (lam, KP.N.eval lam) (c.take (U.setup.numCoins (lam, KP.N.eval lam))) := by
  have hlam : (unary lam).length = lam := by simp [unary]
  have hNN : nN KP (encStr (unary lam) ++ c) = KP.N.eval lam := by unfold nN; rw [luS_eq, hlam]
  have hn1 : n1S KP (encStr (unary lam) ++ c) = U.setup.numCoins (lam, KP.N.eval lam) := by
    unfold n1S; rw [hNN, luS_eq, hlam]
    simp only [CoinAlg.numCoins, setupCode, unary, List.length_append, List.length_cons, List.length_replicate]
    ring_nf
  unfold crsS; rw [luS_eq, csS_eq, hn1, hNN]
  have h := KP.gSet_eq (lam, KP.N.eval lam) (c.take (U.setup.numCoins (lam, KP.N.eval lam)))
    (by rw [List.length_take]; omega)
  exact h

include hc in
theorem zS_eq : zS KP (encStr (unary lam) ++ c) = Z.D.run (2 ^ U.H lam, lam)
    ((c.drop (U.setup.numCoins (lam, KP.N.eval lam))).take (Z.D.numCoins (2 ^ U.H lam, lam))) := by
  have hlam : (unary lam).length = lam := by simp [unary]
  have hNN : nN KP (encStr (unary lam) ++ c) = KP.N.eval lam := by unfold nN; rw [luS_eq, hlam]
  have hn1 : n1S KP (encStr (unary lam) ++ c) = U.setup.numCoins (lam, KP.N.eval lam) := by
    unfold n1S; rw [hNN, luS_eq, hlam]
    simp only [CoinAlg.numCoins, setupCode, unary, List.length_append, List.length_cons, List.length_replicate]
    ring_nf
  have hn2 : n2S KP (encStr (unary lam) ++ c) = Z.D.numCoins (2 ^ U.H lam, lam) := by
    simp only [n2S, luS_eq, p2L_eq, CoinAlg.numCoins, puzzleCode, List.length_append, hlam]
  unfold zS; rw [luS_eq, csS_eq, hn1, hn2, p2L_eq]
  have h := KP.gD_eq (2 ^ U.H lam, lam)
    ((c.drop (U.setup.numCoins (lam, KP.N.eval lam))).take (Z.D.numCoins (2 ^ U.H lam, lam)))
    (by rw [List.length_take, List.length_drop]; omega)
  exact h

include hc in
/-- The sampler reads `Setup`'s coins first, then `D`'s. -/
theorem sampF_eq : sampF KP Bp (encStr (unary lam) ++ c) =
    coreE KP Bp (unary lam, U.setup.run (lam, KP.N.eval lam) (c.take (U.setup.numCoins (lam, KP.N.eval lam))),
      Z.D.run (2 ^ U.H lam, lam) ((c.drop (U.setup.numCoins (lam, KP.N.eval lam))).take (Z.D.numCoins (2 ^ U.H lam, lam)))) := by
  unfold sampF; rw [luS_eq, crsS_eq KP lam c hc, zS_eq KP lam c hc]

end E

theorem luS_poly : Poly luS := by unfold luS; exact pBits_c Poly.identity
theorem csS_poly : Poly csS := by unfold csS; exact drop_c Poly.identity (pLen_c Poly.identity)
theorem nNr_poly : Poly (fun u : List Bool => List.replicate (nN KP u) ()) := by
  unfold nN; exact rep_peval_c KP.N luS_poly
theorem n1S_poly : Poly (n1S KP) := by
  have hN : Poly (nN KP) := by have := len_c (nNr_poly KP); simpa using this
  unfold n1S; exact peval_c _ (add_c (add_c (len_c luS_poly) (const_c 1)) hN)
theorem p2S_poly : Poly (fun u : List Bool => p2L KP (luS u, [], [])) :=
  Poly.comp (p2L_poly KP) (Poly.pair luS_poly (const_c _))
theorem n2S_poly : Poly (n2S KP) := by unfold n2S; exact peval_c _ (add_c (len_c (p2S_poly KP)) (len_c luS_poly))
theorem crsS_poly : Poly (crsS KP) := by
  unfold crsS
  refine Poly.comp KP.gSet_poly (app_c (encStr_c (app_c luS_poly (cons_c (const_c false) ?_)))
    (take_c csS_poly (n1S_poly KP)))
  have := Poly.list_map (f := fun (_ : List Bool) (_ : Unit) => true) (const_c true) (nNr_poly KP)
  simpa [List.map_const'] using this
theorem zS_poly : Poly (zS KP) := by
  unfold zS
  exact Poly.comp KP.gD_poly (app_c (encStr_c (app_c (p2S_poly KP) luS_poly))
    (take_c (drop_c csS_poly (n1S_poly KP)) (n2S_poly KP)))

attribute [local irreducible] coreE in
theorem sampF_poly : Poly (sampF KP Bp) := by
  unfold sampF
  exact Poly.comp (coreE_poly KP Bp) (Poly.pair luS_poly (Poly.pair (crsS_poly KP) (zS_poly KP)))

end Samp

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_dist -/
section

/-! # Corollary 4.8: the RSVL distribution -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Concrete PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Pebble Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z)

/-- The sampler with `P(λ)` coins and padding `Bp(λ)`. -/
noncomputable def DR (P Bp : ℕ[X]) : CoinAlg unary := ⟨P, fun lam c => sampF KP Bp (encStr (unary lam) ++ c)⟩

theorem DR_ppt (P Bp : ℕ[X]) : (DR KP P Bp).IsPPT :=
  ⟨sampF KP Bp, ptc_of_poly (sampF_poly KP Bp), fun _ _ _ => rfl⟩

/-- The coins of `Setup` and of `D`, read from the sampler's coins. -/
def coinS (nS1 : ℕ) (c : List Bool) : List Bool := c.take nS1
def coinD (nS1 nD2 : ℕ) (c : List Bool) : List Bool := (c.drop nS1).take nD2

noncomputable def nS1 (lam : ℕ) : ℕ := U.setup.numCoins (lam, KP.N.eval lam)
noncomputable def nD2 (_K : KitP U Z) (lam : ℕ) : ℕ := Z.D.numCoins (2 ^ U.H lam, lam)

/-- Every sampled context is honest. -/
theorem honest_of (lam : ℕ) (crs z : List Bool) (hcrs : U.setup.InSupport (lam, KP.N.eval lam) crs)
    (hz : Z.D.InSupport (2 ^ U.H lam, lam) z) : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, crs) :=
  ⟨⟨(KP.G_spec _ _).1, le_of_eq (KP.G_spec _ _).2.1, KP.N_spec lam z hz⟩, hcrs⟩

theorem supp1 (lam : ℕ) (c : List Bool) (hc : nS1 KP lam ≤ c.length) :
    U.setup.InSupport (lam, KP.N.eval lam) (U.setup.run (lam, KP.N.eval lam) (coinS (nS1 KP lam) c)) :=
  ⟨_, by unfold coinS nS1 at *; rw [List.length_take]; omega, rfl⟩

theorem supp2 (lam : ℕ) (c : List Bool) (hc : nS1 KP lam + nD2 KP lam ≤ c.length) :
    Z.D.InSupport (2 ^ U.H lam, lam) (Z.D.run (2 ^ U.H lam, lam) (coinD (nS1 KP lam) (nD2 KP lam) c)) :=
  ⟨_, by unfold coinD nD2 nS1 at *; rw [List.length_take, List.length_drop]; omega, rfl⟩


/-! ### The coin and padding polynomials -/

theorem pw_mono (X i j : ℕ) (hX : 2 ≤ X) (h : i ≤ j) : X ^ i ≤ X ^ j := Nat.pow_le_pow_right (by omega) h

theorem two_pw (X i : ℕ) (hX : 2 ≤ X) : 2 * X ^ i ≤ X ^ (i + 1) := by
  rw [pow_succ]; exact Nat.mul_le_mul_left _ hX |>.trans_eq' (by ring)

theorem encNat_len' (a : ℕ) : (encNat a).length = 2 * Nat.size a + 1 := by
  rw [encNat_eq]; simp [encStr, List.length_flatMap, Nat.size_eq_bits_len]; ring

theorem P_exists (hHt : PolyBounded U.H) : ∃ P : ℕ[X], ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam := by
  obtain ⟨a, ha⟩ := poly_bound U.setup.coins
  obtain ⟨b, hb⟩ := poly_bound KP.N
  obtain ⟨d, hd⟩ := poly_bound Z.D.coins
  obtain ⟨h, hh⟩ := hHt
  refine ⟨(X + 2) ^ ((b + 2) * a + (h + 3) * d + 1), fun lam => ?_⟩
  simp only [eval_pow, eval_add, eval_X, eval_ofNat]
  set Y := lam + 2 with hY
  have hY2 : 2 ≤ Y := by omega
  have h1 : nS1 KP lam ≤ Y ^ ((b + 2) * a) := by
    unfold nS1 CoinAlg.numCoins
    simp only [setupCode, unary, List.length_append, List.length_cons, List.length_replicate]
    refine (ha _).trans ?_
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have := hb lam
    rw [← hY] at this
    have e1 : 2 * Y ^ b ≤ Y ^ (b + 1) := two_pw Y b hY2
    have e2 : 2 * Y ^ (b + 1) ≤ Y ^ (b + 2) := two_pw Y (b + 1) hY2
    have e3 : Y ≤ Y ^ (b + 1) := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ (b + 1) := pw_mono Y 1 (b + 1) hY2 (by omega)
    have e4 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : nD2 KP lam ≤ Y ^ ((h + 3) * d) := by
    unfold nD2 CoinAlg.numCoins
    simp only [puzzleCode, unary, List.length_append, List.length_replicate, encNat_len', Nat.size_pow]
    refine (hd _).trans ?_
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have := hh lam
    rw [← hY] at this
    have e1 : 2 * Y ^ h ≤ Y ^ (h + 1) := two_pw Y h hY2
    have e2 : 2 * Y ^ (h + 1) ≤ Y ^ (h + 2) := two_pw Y (h + 1) hY2
    have e2' : 2 * Y ^ (h + 2) ≤ Y ^ (h + 3) := two_pw Y (h + 2) hY2
    have e3 : Y ≤ Y ^ (h + 1) := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ (h + 1) := pw_mono Y 1 (h + 1) hY2 (by omega)
    have e4 : 1 ≤ Y ^ h := Nat.one_le_pow _ _ (by omega)
    have e5 : Y ^ h ≤ Y ^ (h + 1) := pw_mono Y h (h + 1) hY2 (by omega)
    omega
  have h3 : Y ^ ((b + 2) * a) ≤ Y ^ ((b + 2) * a + (h + 3) * d) := pw_mono Y _ _ hY2 (by omega)
  have h4 : Y ^ ((h + 3) * d) ≤ Y ^ ((b + 2) * a + (h + 3) * d) := pw_mono Y _ _ hY2 (by omega)
  have h5 := two_pw Y ((b + 2) * a + (h + 3) * d) hY2
  omega


section B
variable (P : ℕ[X]) (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)

noncomputable def crsC (lam : ℕ) (c : List Bool) : List Bool := U.setup.run (lam, KP.N.eval lam) (coinS (nS1 KP lam) c)
noncomputable def zC (lam : ℕ) (c : List Bool) : List Bool := Z.D.run (2 ^ U.H lam, lam) (coinD (nS1 KP lam) (nD2 KP lam) c)

include hP in
theorem crsC_eq (lam : ℕ) (c : List Bool) (hc : c.length = P.eval lam) :
    crsS KP (encStr (unary lam) ++ c) = crsC KP lam c := by
  rw [crsS_eq KP lam c (by have := hP lam; unfold nS1 nD2 at this; omega)]; rfl

include hP in
theorem zC_eq (lam : ℕ) (c : List Bool) (hc : c.length = P.eval lam) :
    zS KP (encStr (unary lam) ++ c) = zC KP lam c := by
  rw [zS_eq KP lam c (by have := hP lam; unfold nS1 nD2 at this; omega)]; rfl

include hP in
theorem Bp_exists : ∃ Bp : ℕ[X], ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam := by
  have hf : Poly (fun u : List Bool => encStr (datL KP (luS u, crsS KP u, zS KP u))) :=
    encStr_c (Poly.comp (datL_poly KP) (Poly.pair luS_poly (Poly.pair (crsS_poly KP) (zS_poly KP))))
  obtain ⟨e, he⟩ := poly_len hf
  refine ⟨(2 * X + 3 + P) ^ e, fun lam c hc => ?_⟩
  have := he (encStr (unary lam) ++ c)
  rw [luS_eq, crsC_eq KP P hP lam c hc, zC_eq KP P hP lam c hc] at this
  refine this.trans (le_of_eq ?_)
  simp [encStr, unary, List.length_flatMap, hc]; ring

include hP in
/-- The sampler outputs the description of `RSVL[U, F, D]`. -/
theorem run_eq (Bp : ℕ[X]) (lam : ℕ) (c : List Bool) (hc : c.length = P.eval lam) :
    (DR KP P Bp).run lam c = (instz KP.toKit lam (crsC KP lam c) (zC KP lam c) (Bp.eval lam)).enc := by
  have hc' : nS1 KP lam + nD2 KP lam ≤ c.length := by rw [hc]; exact hP lam
  show sampF KP Bp (encStr (unary lam) ++ c) = _
  unfold sampF
  rw [luS_eq, crsC_eq KP P hP lam c hc, zC_eq KP P hP lam c hc]
  exact coreE_eq KP Bp lam _ _ (honest_of KP lam _ _ (supp1 KP lam c (by omega)) (supp2 KP lam c hc'))

include hP in
theorem honest_C (lam : ℕ) (c : List Bool) (hc : c.length = P.eval lam) :
    U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam (zC KP lam c), crsC KP lam c) := by
  have hc' : nS1 KP lam + nD2 KP lam ≤ c.length := by rw [hc]; exact hP lam
  exact honest_of KP lam _ _ (supp1 KP lam c (by omega)) (supp2 KP lam c hc')

end B


/-! ### Fixed description length and the promise -/

theorem hwE_len (N : ℕ) (T T' ce : List Bool) (h : T.length = T'.length) :
    (hwE N T ce).length = (hwE N T' ce).length := by
  unfold hwE
  simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil, h]
  simp [List.sum_replicate, List.map_const', h]

theorem sufT_len (d : List Bool) (B : ℕ) (h : (encStr d).length ≤ B) : (sufT d B).length = B := by
  simp [sufT]; omega

/-- The description length at `λ` does not depend on the coins. -/
theorem enc_len_eq (lam B : ℕ) (crs z crs' z' : List Bool)
    (hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, crs))
    (hon' : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z', crs'))
    (hb : (encStr (datL KP (unary lam, crs, z))).length ≤ B)
    (hb' : (encStr (datL KP (unary lam, crs', z'))).length ≤ B) :
    (instz KP.toKit lam crs z B).enc.length = (instz KP.toKit lam crs' z' B).enc.length := by
  rw [datL_eq KP lam crs z hon] at hb
  rw [datL_eq KP lam crs' z' hon'] at hb'
  have hT : (Tz KP.toKit lam crs z B).length = (Tz KP.toKit lam crs' z' B).length := by
    unfold Tz; rw [sufT_len _ _ hb, sufT_len _ _ hb']
  have hv : (v0z KP.toKit lam crs z).length = (v0z KP.toKit lam crs' z').length := by
    unfold v0z st0
    rw [List.length_append, List.length_append,
      show U.init crs (ppz KP.toKit lam crs z) = U.canon crs (ppz KP.toKit lam crs z) 0 from rfl,
      show U.init crs' (ppz KP.toKit lam crs' z') = U.canon crs' (ppz KP.toKit lam crs' z') 0 from rfl,
      canon_len KP.toKit lam crs z hon 0, canon_len KP.toKit lam crs' z' hon' 0]
  simp only [RSVLInstance.enc, instz_m, instz_S, instz_V, instz_L, instz_v0, List.length_append, Sz, Vz,
    hwE_eq, encStr]
  rw [hwE_len _ _ _ _ hT, hwE_len _ (Tz KP.toKit lam crs z B) (Tz KP.toKit lam crs' z' B) _ hT, hT]
  simp only [List.length_flatMap, List.length_cons, List.length_nil] at hv ⊢
  simp [List.sum_replicate, List.map_const'] at hv ⊢
  omega

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_inj -/
section

/-! # Descriptions of RSVL instances are injective -/

namespace PPADSIS.SubexpSIS.R4
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Line PPADSIS.SubexpSIS.Parse

theorem gRep_inj : Function.Injective gRep := by
  intro a b h
  cases a <;> cases b <;> simp only [gRep, Prod.mk.injEq] at h
  all_goals first
    | (obtain ⟨h1, h2, h3⟩ := h; first | omega | (subst h2; subst h3; rfl) | (subst h2; rfl))
    | skip
  all_goals (rename_i x y; cases x <;> cases y <;> simp_all)

theorem cRep_inj : Function.Injective cRep := by
  rintro ⟨n, g, o⟩ ⟨n', g', o'⟩ h
  simp only [cRep, Prod.mk.injEq] at h
  obtain ⟨rfl, hg, rfl⟩ := h
  rw [List.map_injective_iff.2 gRep_inj hg]

theorem enc_inj {I I' : RSVLInstance} (h : I.enc = I'.enc) : I = I' := by
  have := congrArg parseI h
  rw [parseI_enc, parseI_enc] at this
  simp only [iRep, Prod.mk.injEq] at this
  obtain ⟨h1, h2, h3, h4, h5⟩ := this
  have e2 := cRep_inj h2
  have e3 := cRep_inj h3
  cases I; cases I'
  simp only at h1 h4 h5 e2 e3
  subst h1 h4 h5 e2 e3; rfl

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.Compile_uniform -/
section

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

end


/-! ## Part: Solutions.GC_comp -/
section

/-! # Composing circuits by relabelling -/

namespace PPADSIS.SubexpSIS.GC
open PPADSIS.SubexpSIS.Compile

/-- Wire map for attaching a circuit with `b` inputs on wires `ws` after `L` existing wires. -/
def attMap (ws : List ℕ) (b L : ℕ) (i : ℕ) : ℕ := if i < b then ws.getD i 0 else i - b + L

theorem value_relab (g : Gate) (k : ℕ) (hg : g.WF k) (ρ : ℕ → ℕ) (W V : List Bool)
    (h : ∀ i < k, W.getD (ρ i) false = V.getD i false) : (Gate.relab ρ g).value W = g.value V := by
  cases g with
  | const b => rfl
  | not i => simp only [Gate.relab, Gate.value]; rw [h i hg]
  | and i j => simp only [Gate.relab, Gate.value]; rw [h i hg.1, h j hg.2]
  | or i j => simp only [Gate.relab, Gate.value]; rw [h i hg.1, h j hg.2]

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.value (run gs x)] := by
  rw [run_append]; rfl

theorem attach_run (b : ℕ) (ws : List ℕ) (W : List Bool) (hws : ws.length = b) (hlt : ∀ w ∈ ws, w < W.length) :
    ∀ gs : List Gate, GWF gs b →
      run (gs.map (Gate.relab (attMap ws b W.length))) W = W ++ (run gs (ws.map (fun w => W.getD w false))).drop b := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _; simp [run_nil, hws]
  | append_singleton gs g ih =>
    intro hw
    have hw' : GWF gs b := fun k hk => by
      have := hw k (by simp; omega); rwa [List.getElem_append_left hk] at this
    have hg : g.WF (b + gs.length) := by
      have := hw gs.length (by simp); simpa using this
    set v := ws.map (fun w => W.getD w false) with hv
    have hvl : v.length = b := by simp [hv, hws]
    have hrl : (run gs v).length = b + gs.length := by rw [run_length, hvl]
    rw [List.map_append, List.map_singleton, run_snoc, ih hw', run_snoc]
    rw [List.drop_append_of_le_length (by omega), List.append_assoc]
    congr 2
    congr 1
    apply value_relab g _ hg
    intro i hi
    unfold attMap
    split_ifs with hib
    · have hwi : ws.getD i 0 < W.length := hlt _ (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      rw [getD_append_lt hwi, run_getD_lt _ _ (by omega)]
      simp [hv, List.getD_eq_getElem?_getD, List.getElem?_map, hws, hib, List.getElem?_eq_getElem (show i < ws.length by omega)]
    · have hr : (run gs v).drop b = (run gs v).drop b := rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_drop,
        show b + (i - b + W.length - W.length) = i by omega, ← List.getD_eq_getElem?_getD]

/-- Make every output its own gate (`or o o`), so outputs never name inputs. -/
def fresh (B : Circuit) : Circuit :=
  ⟨B.nIn, B.gates ++ B.outs.map (fun o => Gate.or o o), (List.range B.outs.length).map (fun j => B.nIn + B.gates.length + j)⟩

theorem fresh_spec (B : Circuit) (hB : B.WF) :
    (fresh B).WF ∧ (fresh B).nIn = B.nIn ∧ (fresh B).outs.length = B.outs.length ∧
    (fresh B).gates.length = B.gates.length + B.outs.length ∧
    (∀ o ∈ (fresh B).outs, B.nIn ≤ o) ∧ ∀ x, x.length = B.nIn → (fresh B).eval x = B.eval x := by
  obtain ⟨h1, h2, h3⟩ := hB
  refine ⟨⟨?_, ?_, ?_⟩, rfl, by simp [fresh], by simp [fresh], ?_, ?_⟩
  · intro k hk
    simp only [fresh, List.length_append, List.length_map] at hk ⊢
    by_cases hk1 : k < B.gates.length
    · rw [List.getElem_append_left hk1]; exact h1 k hk1
    · rw [List.getElem_append_right (by omega), List.getElem_map]
      have := h2 _ (List.getElem_mem (show k - B.gates.length < B.outs.length by omega))
      simp only [Gate.WF]; omega
  · intro o ho; simp [fresh] at ho; obtain ⟨j, hj, rfl⟩ := ho; simp [fresh]; omega
  · simp only [fresh]; exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  · intro o ho; simp [fresh] at ho; obtain ⟨j, hj, rfl⟩ := ho; omega
  · intro x hx
    rw [eval_eq_run, eval_eq_run]
    simp only [fresh]
    rw [run_append]
    set W := run B.gates x
    have hW : W.length = B.nIn + B.gates.length := by rw [run_length, hx]
    have key : ∀ (os : List ℕ), (∀ o ∈ os, o < W.length) → ∀ (W' : List Bool), W.length ≤ W'.length →
        (∀ i < W.length, W'.getD i false = W.getD i false) →
        run (os.map (fun o => Gate.or o o)) W' = W' ++ os.map (fun o => W.getD o false) := by
      intro os
      induction os with
      | nil => intros; simp [run_nil]
      | cons o os ih =>
        intro hos W' hl hW'
        simp only [List.map_cons, run_cons, Gate.value, Bool.or_self]
        rw [ih (fun o' h => hos o' (by simp [h])) _ (by simp; omega) (fun i hi => by
          rw [getD_append_lt (by omega)]; exact hW' i hi)]
        rw [hW' o (hos o (by simp))]; simp
    rw [key B.outs (fun o ho => by rw [hW]; exact h2 o ho) W le_rfl (fun _ _ => rfl)]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at hj1 ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show B.nIn + B.gates.length + j - W.length = j by omega]
    simp [hj1]


/-- Attach `B` to `A`, reading `B`'s inputs from the wires `ws` of `A`; the outputs are `A`'s
(if `keep`) followed by `B`'s. -/
def attach (keep : Bool) (A B : Circuit) (ws : List ℕ) : Circuit :=
  ⟨A.nIn, A.gates ++ (fresh B).gates.map (Gate.relab (attMap ws B.nIn (A.nIn + A.gates.length))),
    (if keep then A.outs else []) ++ (fresh B).outs.map (attMap ws B.nIn (A.nIn + A.gates.length))⟩

theorem attach_spec (keep : Bool) (A B : Circuit) (ws : List ℕ) (hA : A.WF) (hB : B.WF)
    (hws : ws.length = B.nIn) (hlt : ∀ w ∈ ws, w < A.nIn + A.gates.length) :
    (attach keep A B ws).WF ∧ (attach keep A B ws).nIn = A.nIn ∧
    (attach keep A B ws).outs.length = (if keep then A.outs.length else 0) + B.outs.length ∧
    (attach keep A B ws).size = A.size + B.gates.length + B.outs.length ∧
    ∀ x, x.length = A.nIn → (attach keep A B ws).eval x =
      (if keep then A.eval x else []) ++ B.eval (ws.map (fun w => (run A.gates x).getD w false)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fresh_spec B hB
  obtain ⟨a1, a2, a3⟩ := hA
  obtain ⟨g1, g2, g3⟩ := f1
  generalize hL : A.nIn + A.gates.length = L at hlt
  generalize hρ : attMap ws B.nIn L = ρ
  have hdef : attach keep A B ws = ⟨A.nIn, A.gates ++ (fresh B).gates.map (Gate.relab ρ),
      (if keep then A.outs else []) ++ (fresh B).outs.map ρ⟩ := by rw [← hρ, ← hL]; rfl
  rw [hdef]
  have hgw : GWF (fresh B).gates B.nIn := fun k hk => by rw [← f2]; exact g1 k hk
  have hρo : ∀ o ∈ (fresh B).outs, ρ o = o - B.nIn + L := fun o ho => by
    have := f5 o ho
    rw [← hρ]; simp only [attMap]; rw [if_neg (by omega)]
  have hρlt' : ∀ i, i < B.nIn → ρ i < L := fun i hi => by
    rw [← hρ]; simp only [attMap, if_pos hi]
    exact hlt _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  refine ⟨⟨?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : k < A.gates.length + (fresh B).gates.length := by simpa using hk
    show ((A.gates ++ (fresh B).gates.map (Gate.relab ρ))[k]'hk).WF (A.nIn + k)
    by_cases hk1 : k < A.gates.length
    · rw [List.getElem_append_left (by simpa using hk1)]; exact a1 k hk1
    · rw [List.getElem_append_right (by omega), List.getElem_map]
      have hwf := hgw (k - A.gates.length) (by omega)
      generalize (fresh B).gates[k - A.gates.length]'_ = g at hwf ⊢
      have hρlt : ∀ i < B.nIn + (k - A.gates.length), ρ i < A.nIn + k := by
        intro i hi
        by_cases h : i < B.nIn
        · have := hρlt' i h; omega
        · rw [← hρ]; simp only [attMap, if_neg h]; omega
      cases g with
      | const b => trivial
      | not i => exact hρlt i hwf
      | and i j => exact ⟨hρlt i hwf.1, hρlt j hwf.2⟩
      | or i j => exact ⟨hρlt i hwf.1, hρlt j hwf.2⟩
  · intro o ho
    simp only [List.mem_append, List.mem_map, List.length_append, List.length_map] at ho ⊢
    rcases ho with ho | ⟨o', ho', rfl⟩
    · split_ifs at ho with hk
      · have := a2 o ho; omega
      · simp at ho
    · rw [hρo o' ho']; have := g2 o' ho'; rw [f2] at this; have := f5 o' ho'; omega
  · rw [List.nodup_append]
    refine ⟨by split_ifs <;> simp [a3], ?_, ?_⟩
    · apply List.Nodup.map_on _ g3
      intro a ha b hb h
      rw [hρo a ha, hρo b hb] at h
      have := f5 a ha; have := f5 b hb; omega
    · intro a ha b hb
      split_ifs at ha with hk
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hb
        have := a2 a ha; rw [hρo o' ho']; intro h; omega
      · simp at ha
  · split_ifs <;> simp [f3]
  · simp only [Circuit.size, List.length_append, List.length_map, f4]; ring
  · intro x hx
    rw [eval_eq_run, eval_eq_run]
    dsimp only
    have hW : (run A.gates x).length = L := by rw [run_length, hx, hL]
    have hr := attach_run B.nIn ws (run A.gates x) hws (fun w hw => by rw [hW]; exact hlt w hw) (fresh B).gates hgw
    rw [hW, hρ] at hr
    rw [run_append, hr, List.map_append]
    congr 1
    · split_ifs
      · apply List.map_congr_left; intro o ho
        exact getD_append_lt (by rw [hW]; have := a2 o ho; omega)
      · rfl
    · rw [← f6 _ (by simp [hws]), eval_eq_run, List.map_map]
      apply List.map_congr_left; intro o ho
      simp only [Function.comp]
      rw [hρo o ho]
      have h5 := f5 o ho
      have hlo : o < B.nIn + (fresh B).gates.length := by have := g2 o ho; rwa [f2] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_drop,
        show B.nIn + (o - B.nIn + L - (run A.gates x).length) = o by omega, ← List.getD_eq_getElem?_getD]

end PPADSIS.SubexpSIS.GC

end


/-! ## Part: Solutions.R4_pipe -/
section

/-! # Pipelines: a polynomial-time map, a given circuit, and a polynomial-time map -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Reduction

/-- Reading wires `ws` of a run whose first `|x|` wires are the input `x`. -/
theorem read_inputs (gs : List Gate) (x : List Bool) (ws : List ℕ) (h : ∀ w ∈ ws, w < x.length) :
    ws.map (fun w => (run gs x).getD w false) = ws.map (fun w => x.getD w false) :=
  List.map_congr_left (fun w hw => run_getD_lt gs x (h w hw))

theorem range_getD (x : List Bool) (n : ℕ) (h : n ≤ x.length) :
    (List.range n).map (fun w => x.getD w false) = x.take n := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [List.getD_eq_getElem]

theorem rangeOff_getD (x : List Bool) (n k : ℕ) (h : n + k ≤ x.length) :
    ((List.range k).map (n + ·)).map (fun w => x.getD w false) = (x.drop n).take k := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.map_map, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
    Function.comp]
  rw [List.getD_eq_getElem]

def Z0 (n kA : ℕ) : Circuit := ⟨n + kA, [], []⟩

theorem Z0_WF (n kA : ℕ) : (Z0 n kA).WF :=
  ⟨fun k hk => by simp [Z0] at hk, fun o ho => by simp [Z0] at ho, List.nodup_nil⟩

theorem stage1 (n kA : ℕ) (F : Circuit) (hF : F.WF) (hFn : F.nIn = n) :
    (GC.attach true (Z0 n kA) F (List.range n)).WF ∧ (GC.attach true (Z0 n kA) F (List.range n)).nIn = n + kA ∧
    (GC.attach true (Z0 n kA) F (List.range n)).outs.length = F.outs.length ∧
    (GC.attach true (Z0 n kA) F (List.range n)).size = n + kA + F.gates.length + F.outs.length ∧
    ∀ x : List Bool, x.length = n + kA → (GC.attach true (Z0 n kA) F (List.range n)).eval x = F.eval (x.take n) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := GC.attach_spec true (Z0 n kA) F (List.range n) (Z0_WF n kA) hF (by simp [hFn])
    (by intro w hw; simp [Z0] at hw ⊢; omega)
  refine ⟨a1, a2, by rw [a3]; simp [Z0], by rw [a4]; simp [Z0, Circuit.size], fun x hx => ?_⟩
  rw [a5 x (by simpa [Z0] using hx)]
  simp only [if_true]
  have : (Z0 n kA).eval x = [] := by simp [Z0, Circuit.eval]
  rw [this, List.nil_append]
  congr 1
  simp only [Z0, run, List.foldl_nil]
  exact range_getD _ _ (by omega)

theorem stage2 (n kA : ℕ) (Z1 A : Circuit) (hZ1 : Z1.WF) (hA : A.WF) (hZn : Z1.nIn = n + kA)
    (hAn : A.nIn = Z1.outs.length + kA) :
    let Z2 := GC.attach true Z1 A (Z1.outs ++ (List.range kA).map (n + ·))
    Z2.WF ∧ Z2.nIn = n + kA ∧ Z2.outs.length = Z1.outs.length + A.outs.length ∧
    Z2.size = Z1.size + A.gates.length + A.outs.length ∧
    ∀ x : List Bool, x.length = n + kA → Z2.eval x = Z1.eval x ++ A.eval (Z1.eval x ++ (x.drop n).take kA) := by
  intro Z2
  obtain ⟨b1, b2, b3, b4, b5⟩ := GC.attach_spec true Z1 A (Z1.outs ++ (List.range kA).map (n + ·)) hZ1 hA
    (by simp [hAn])
    (by
      intro w hw
      simp only [List.mem_append, List.mem_map, List.mem_range] at hw
      rcases hw with hw | ⟨i, hi, rfl⟩
      · exact hZ1.2.1 w hw
      · rw [hZn]; omega)
  refine ⟨b1, by rw [b2, hZn], by rw [b3]; simp, b4, fun x hx => ?_⟩
  rw [b5 x (by rw [hZn, hx])]
  simp only [if_true, List.map_append]
  rw [← eval_eq_run, read_inputs _ _ _ (by intro w hw; simp at hw; obtain ⟨i, hi, rfl⟩ := hw; omega),
    rangeOff_getD _ _ _ (by omega)]

theorem stage3 (n kA e : ℕ) (Z2 F2 : Circuit) (hZ2 : Z2.WF) (hF2 : F2.WF) (hZn : Z2.nIn = n + kA)
    (he : e ≤ Z2.outs.length) (hF2n : F2.nIn = Z2.outs.length - e + n) :
    let K := GC.attach false Z2 F2 (Z2.outs.drop e ++ List.range n)
    K.WF ∧ K.nIn = n + kA ∧ K.outs.length = F2.outs.length ∧ K.size = Z2.size + F2.gates.length + F2.outs.length ∧
    ∀ x : List Bool, x.length = n + kA → K.eval x = F2.eval ((Z2.eval x).drop e ++ x.take n) := by
  intro K
  obtain ⟨d1, d2, d3, d4, d5⟩ := GC.attach_spec false Z2 F2 (Z2.outs.drop e ++ List.range n) hZ2 hF2
    (by simp [hF2n])
    (by
      intro w hw
      simp only [List.mem_append, List.mem_range] at hw
      rcases hw with hw | hw
      · exact hZ2.2.1 w (List.mem_of_mem_drop hw)
      · rw [hZn]; omega)
  refine ⟨d1, by rw [d2, hZn], by rw [d3]; simp, d4, fun x hx => ?_⟩
  rw [d5 x (by rw [hZn, hx])]
  simp only [Bool.false_eq_true, if_false, List.nil_append, List.map_append, List.map_drop]
  rw [← eval_eq_run, read_inputs _ _ _ (by intro w hw; simp at hw; omega), range_getD _ _ (by omega)]

/-- **The pipeline circuit.** -/
noncomputable def pipeK {f1 f2 : List Bool → List Bool} (hf1 : Poly f1) (hf2 : Poly f2)
    (A : Circuit) (n e kA rA r : ℕ) (T1 T2 : List Bool) : Circuit :=
  GC.attach false
    (GC.attach true (GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n)) A
      ((GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n)).outs ++
        (List.range kA).map (n + ·)))
    (hw (rA + n) T2 (fam hf2 (rA + n + T2.length) r))
    ((GC.attach true (GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n)) A
      ((GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n)).outs ++
        (List.range kA).map (n + ·))).outs.drop e ++ List.range n)

set_option maxHeartbeats 1000000 in
theorem pipe_spec {f1 f2 : List Bool → List Bool} (hf1 : Poly f1) (hf2 : Poly f2) :
    ∃ c : ℕ, ∀ (A : Circuit) (n e kA rA r : ℕ) (T1 T2 : List Bool), A.WF → A.nIn = e + kA → A.outs.length = rA →
      (pipeK hf1 hf2 A n e kA rA r T1 T2).WF ∧ (pipeK hf1 hf2 A n e kA rA r T1 T2).nIn = n + kA ∧
      (pipeK hf1 hf2 A n e kA rA r T1 T2).outs.length = r ∧
      (pipeK hf1 hf2 A n e kA rA r T1 T2).size ≤ A.size + (n + kA + e + rA + r + T1.length + T2.length + 2) ^ c ∧
      ∀ X cA : List Bool, X.length = n → cA.length = kA → (f1 (X ++ T1)).length = e →
        (f2 (A.eval (f1 (X ++ T1) ++ cA) ++ X ++ T2)).length = r →
        (pipeK hf1 hf2 A n e kA rA r T1 T2).eval (X ++ cA) = f2 (A.eval (f1 (X ++ T1) ++ cA) ++ X ++ T2) := by
  obtain ⟨-, c1, h1⟩ := fam_spec hf1
  obtain ⟨-, c2, h2⟩ := fam_spec hf2
  refine ⟨c1 + c2 + 3, fun A n e kA rA r T1 T2 hA hAn hAo => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h1 (n + T1.length) e
  obtain ⟨k1, k2, k3, k4, k5⟩ := h2 (rA + n + T2.length) r
  have hF1w := hw_WF _ _ _ g1 g2
  have hF2w := hw_WF _ _ _ k1 k2
  obtain ⟨a1, a2, a3, a4, a5⟩ := stage1 n kA (hw n T1 (fam hf1 (n + T1.length) e)) hF1w rfl
  generalize hZ1 : GC.attach true (Z0 n kA) (hw n T1 (fam hf1 (n + T1.length) e)) (List.range n) = Z1 at *
  have hZ1o : Z1.outs.length = e := by rw [a3]; simp [hw, g3]
  obtain ⟨b1, b2, b3, b4, b5⟩ := stage2 n kA Z1 A a1 hA a2 (by rw [hAn, hZ1o])
  generalize hZ2 : GC.attach true Z1 A (Z1.outs ++ (List.range kA).map (n + ·)) = Z2 at *
  have hZ2o : Z2.outs.length = e + rA := by rw [b3, hZ1o, hAo]
  obtain ⟨d1, d2, d3, d4, d5⟩ := stage3 n kA e Z2 _ b1 hF2w b2 (by omega) (by show rA + n = Z2.outs.length - e + n; omega)
  unfold pipeK
  rw [hZ1, hZ2]
  refine ⟨d1, d2, by rw [d3]; simp [hw, k3], ?_, ?_⟩
  · rw [d4, b4, a4]
    have sF1 : (hw n T1 (fam hf1 (n + T1.length) e)).gates.length + (hw n T1 (fam hf1 (n + T1.length) e)).outs.length
        ≤ T1.length + (n + T1.length + e + 2) ^ c1 + e := by
      simp only [hw, List.length_append, List.length_map, g3]
      have : (fam hf1 (n + T1.length) e).gates.length ≤ (fam hf1 (n + T1.length) e).size := by
        unfold Circuit.size; omega
      omega
    have sF2 : (hw (rA + n) T2 (fam hf2 (rA + n + T2.length) r)).gates.length +
        (hw (rA + n) T2 (fam hf2 (rA + n + T2.length) r)).outs.length ≤ T2.length + (rA + n + T2.length + r + 2) ^ c2 + r := by
      simp only [hw, List.length_append, List.length_map, k3]
      have : (fam hf2 (rA + n + T2.length) r).gates.length ≤ (fam hf2 (rA + n + T2.length) r).size := by
        unfold Circuit.size; omega
      omega
    generalize hY : n + kA + e + rA + r + T1.length + T2.length + 2 = Y
    have hY2 : 2 ≤ Y := by omega
    have p1 : (n + T1.length + e + 2) ^ c1 ≤ Y ^ (c1 + c2 + 1) :=
      (Nat.pow_le_pow_left (by omega) c1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have p2 : (rA + n + T2.length + r + 2) ^ c2 ≤ Y ^ (c1 + c2 + 1) :=
      (Nat.pow_le_pow_left (by omega) c2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have p3 : Y ≤ Y ^ (c1 + c2 + 1) := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ (c1 + c2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have p4 : 4 * Y ^ (c1 + c2 + 1) ≤ Y ^ (c1 + c2 + 3) := by
      have e5 : Y ^ (c1 + c2 + 3) = Y ^ (c1 + c2 + 1) * Y ^ 2 := by rw [← pow_add]
      have : 4 ≤ Y ^ 2 := by have := Nat.pow_le_pow_left hY2 2; simpa using this
      rw [e5]
      calc 4 * Y ^ (c1 + c2 + 1) = Y ^ (c1 + c2 + 1) * 4 := by ring
        _ ≤ Y ^ (c1 + c2 + 1) * Y ^ 2 := Nat.mul_le_mul_left _ this
    have hAs : A.gates.length + A.outs.length ≤ A.size + rA := by unfold Circuit.size; omega
    omega
  · intro X cA hX hcA hf1l hf2l
    have hx : (X ++ cA).length = n + kA := by simp [hX, hcA]
    have htake : (X ++ cA).take n = X := List.take_left' hX
    have hF1e : (hw n T1 (fam hf1 (n + T1.length) e)).eval X = f1 (X ++ T1) := by
      rw [hw_eval]; exact g5 _ (by simp [hX]) hf1l
    have hZ1v : Z1.eval (X ++ cA) = f1 (X ++ T1) := by rw [a5 _ hx, htake, hF1e]
    have hcA' : ((X ++ cA).drop n).take kA = cA := by rw [List.drop_left' hX, List.take_of_length_le (by omega)]
    have hZ2v : Z2.eval (X ++ cA) = f1 (X ++ T1) ++ A.eval (f1 (X ++ T1) ++ cA) := by
      rw [b5 _ hx, hZ1v, hcA']
    rw [d5 _ hx, hZ2v, List.drop_left' hf1l, htake, hw_eval]
    refine k5 _ ?_ (by simpa [List.append_assoc] using hf2l)
    have hAe : (A.eval (f1 (X ++ T1) ++ cA)).length = rA := by rw [← hAo]; simp [Circuit.eval]
    simp [hAe, hX]; ring

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_pprob -/
section

/-! # Probabilities of pipelines -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Reduction

theorem sum_split' (L R : ℕ) (f : (Fin (L + R) → Bool) → ℝ) :
    ∑ c, f c = ∑ a : Fin L → Bool, ∑ b : Fin R → Bool, f (Fin.append a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv L R) _ _ (fun _ => rfl)).symm

theorem coinAvg_split (L R : ℕ) (f : (Fin (L + R) → Bool) → ℝ) :
    coinAvg (L + R) f = coinAvg L (fun a => coinAvg R (fun b => f (Fin.append a b))) := by
  unfold coinAvg
  rw [sum_split', ← Finset.sum_div, div_div, pow_add, mul_comm]

open Classical in
/-- The success probability of a circuit, when it runs. -/
theorem prob_run (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) (h : B.circ.nIn = x.length + B.coins) :
    B.prob x E = coinAvg B.coins (fun c => if E (B.circ.eval (x ++ List.ofFn c)) then 1 else 0) := by
  unfold ProbCircuit.prob ProbCircuit.out
  congr 1; funext c
  rw [if_pos h]

open Classical in
theorem prob_fail (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) (h : ¬ B.circ.nIn = x.length + B.coins) :
    B.prob x E = 0 := by
  unfold ProbCircuit.prob ProbCircuit.out coinAvg
  simp [h]

/-- The probabilistic pipeline: challenge `X0`, own coins `d`, then `A`'s coins. -/
noncomputable def pipeP {f1 f2 : List Bool → List Bool} (hf1 : Poly f1) (hf2 : Poly f2) (A : ProbCircuit)
    (n0 d e r : ℕ) (T1 T2 : List Bool) : ProbCircuit :=
  ⟨pipeK hf1 hf2 A.circ (n0 + d) e A.coins A.circ.outs.length r T1 T2, d + A.coins⟩

open Classical in
theorem pipeP_prob {f1 f2 : List Bool → List Bool} (hf1 : Poly f1) (hf2 : Poly f2) (A : ProbCircuit)
    (hA : A.circ.WF) (n0 d e r : ℕ) (T1 T2 : List Bool) (hAn : A.circ.nIn = e + A.coins)
    (X0 : List Bool) (hX0 : X0.length = n0)
    (h1 : ∀ own : List Bool, own.length = d → (f1 (X0 ++ own ++ T1)).length = e)
    (h2 : ∀ own cA : List Bool, own.length = d → cA.length = A.coins →
      (f2 (A.circ.eval (f1 (X0 ++ own ++ T1) ++ cA) ++ (X0 ++ own) ++ T2)).length = r) (Ev : List Bool → Prop) :
    (pipeP hf1 hf2 A n0 d e r T1 T2).prob X0 Ev =
      coinAvg d (fun own => coinAvg A.coins (fun cA =>
        if Ev (f2 (A.circ.eval (f1 (X0 ++ List.ofFn own ++ T1) ++ List.ofFn cA) ++ (X0 ++ List.ofFn own) ++ T2))
        then 1 else 0)) := by
  obtain ⟨c, hc⟩ := pipe_spec hf1 hf2
  obtain ⟨k1, k2, k3, k4, k5⟩ := hc A.circ (n0 + d) e A.coins A.circ.outs.length r T1 T2 hA hAn rfl
  rw [prob_run _ _ _ (by simp only [pipeP]; rw [k2, hX0]; ring)]
  simp only [pipeP]
  rw [coinAvg_split]
  apply congrArg (coinAvg d); funext own
  apply congrArg (coinAvg A.coins); funext cA
  have heval : (pipeK hf1 hf2 A.circ (n0 + d) e A.coins A.circ.outs.length r T1 T2).eval
      (X0 ++ List.ofFn (Fin.append own cA)) =
      f2 (A.circ.eval (f1 (X0 ++ List.ofFn own ++ T1) ++ List.ofFn cA) ++ (X0 ++ List.ofFn own) ++ T2) := by
    rw [List.ofFn_fin_append, ← List.append_assoc,
      k5 _ _ (by simp [hX0]) (by simp) (h1 _ (by simp)) (h2 _ _ (by simp) (by simp))]
  simp only [heval]

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_words -/
section

/-! # Corollary 4.8: hard-wired parameters and dummy triples -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction
open PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Concrete

/-- Hard-wired natural parameters, in unary, read from the end. -/
def parT (fs : List ℕ) : List Bool := (fs.flatMap (fun a => encStr (un a))).reverse

def fld (w : List Bool) (i : ℕ) : ℕ := (pBits (r1^[i] w.reverse)).length

theorem r1_enc (x rest : List Bool) : r1 (encStr x ++ rest) = rest := drop_enc x rest

theorem fld_parT (x : List Bool) : ∀ (fs : List ℕ) (i : ℕ), i < fs.length → fld (x ++ parT fs) i = fs[i]!
  | [], i, h => absurd h (by simp)
  | a :: fs, 0, _ => by
    simp only [fld, parT, List.reverse_append, List.reverse_reverse, Function.iterate_zero, id,
      List.flatMap_cons, List.append_assoc]
    rw [pBits_enc]; simp [un]
  | a :: fs, i + 1, h => by
    have ih := fld_parT x fs i (by simpa using h)
    simp only [fld, parT, List.reverse_append, List.reverse_reverse, List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [Function.iterate_succ_apply, r1_enc]
    simpa using ih

theorem iter_r1_c {α : Type} [Coding α] [Inhabited α] {w : α → List Bool} (hw : Poly w) :
    ∀ i, Poly (fun x => r1^[i] (w x))
  | 0 => by simpa using hw
  | i + 1 => by
    have := iter_r1_c hw i
    have e : (fun x => r1^[i + 1] (w x)) = fun x => r1 (r1^[i] (w x)) := by
      funext x; rw [Function.iterate_succ_apply']
    rw [e]; exact r1_c this

theorem fld_c {α : Type} [Coding α] [Inhabited α] {w : α → List Bool} (hw : Poly w) (i : ℕ) :
    Poly (fun x => fld (w x) i) := by
  unfold fld
  exact len_c (pBits_c (iter_r1_c (Poly.comp QMCNumericRuntime.parser_reverse_poly hw) i))

theorem fldU_c {α : Type} [Coding α] [Inhabited α] {w : α → List Bool} (hw : Poly w) (i : ℕ) :
    Poly (fun x => un (fld (w x) i)) := by
  have e : (fun x => un (fld (w x) i)) = fun x => (pBits (r1^[i] (w x).reverse)).map (fun _ => true) := by
    funext x; simp [un, fld, List.map_const']
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : Bool) => true) (const_c true)
    (pBits_c (iter_r1_c (Poly.comp QMCNumericRuntime.parser_reverse_poly hw) i))

/-! ### Dummy triples -/

def rtcA : RTC := ⟨0, Circuit.empty, []⟩
def rtcB : RTC := ⟨0, ⟨0, [Gate.const false], []⟩, []⟩

theorem rtcA_len : rtcA.enc.length = 5 := by decide
theorem rtcB_len : rtcB.enc.length = 10 := by decide

/-- A triple `(C', 0, 0^s)` of length exactly `r` (for `r ≥ 12`). -/
def dummyT (r : ℕ) : List Bool :=
  if r % 2 = 1 then UUSNARG.encTriple rtcA 0 (List.replicate ((r - 7) / 2) false)
  else UUSNARG.encTriple rtcB 0 (List.replicate ((r - 12) / 2) false)

theorem dummyT_len (r : ℕ) (hr : 12 ≤ r) : (dummyT r).length = r := by
  unfold dummyT UUSNARG.encTriple
  split_ifs with h
  · simp [rtcA_len, encStr, List.length_flatMap, encNat, Nat.bits]; omega
  · simp [rtcB_len, encStr, List.length_flatMap, encNat, Nat.bits]; omega

theorem dummyT_triple (r : ℕ) : ∃ C st, dummyT r = UUSNARG.encTriple C 0 st := by
  unfold dummyT; split_ifs
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem dummyU_poly : Poly (fun u : List Bool => dummyT u.length) := by
  have e : (fun u : List Bool => dummyT u.length) = fun u =>
      if u.length % 2 = 1 then rtcA.enc ++ encNat 0 ++ encStr ((u.map (fun _ => false)).take ((u.length - 7) / 2))
      else rtcB.enc ++ encNat 0 ++ encStr ((u.map (fun _ => false)).take ((u.length - 12) / 2)) := by
    funext u; unfold dummyT UUSNARG.encTriple
    have h1 : (u.map (fun _ => false)).take ((u.length - 7) / 2) = List.replicate ((u.length - 7) / 2) false := by
      rw [List.map_const', List.take_replicate]; congr 1; omega
    have h2 : (u.map (fun _ => false)).take ((u.length - 12) / 2) = List.replicate ((u.length - 12) / 2) false := by
      rw [List.map_const', List.take_replicate]; congr 1; omega
    rw [h1, h2]
  rw [e]
  have hm : Poly (fun u : List Bool => u.map (fun _ => false)) :=
    Poly.list_map (f := fun (_ : List Bool) (_ : Bool) => false) (const_c false) Poly.identity
  refine Poly.ite_prop (Poly.nat_eq_comp (mod_c (len_c Poly.identity) (const_c 2)) (const_c 1)) ?_ ?_
  · exact app_c (const_c _) (encStr_c (take_c hm (div_c (sub_c (len_c Poly.identity) (const_c 7)) (const_c 2))))
  · exact app_c (const_c _) (encStr_c (take_c hm (div_c (sub_c (len_c Poly.identity) (const_c 12)) (const_c 2))))


/-! ### The four word maps of the reduction -/

section W
variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (Bp : Polynomial ℕ)

/-- The puzzle sampled from `D`'s coins. -/
noncomputable def zOf (lu cD : List Bool) : List Bool := KP.gD (encStr (p2L KP (lu, [], []) ++ lu) ++ cD)
/-- The `crs` sampled from `Setup`'s coins. -/
noncomputable def crsOf (lu c1 : List Bool) : List Bool :=
  KP.gSet (encStr (lu ++ false :: List.replicate (KP.N.eval lu.length) true) ++ c1)

theorem zOf_poly : Poly (fun x : List Bool × List Bool => zOf KP x.1 x.2) := by
  unfold zOf
  exact Poly.comp KP.gD_poly (app_c (encStr_c (app_c (Poly.comp (p2L_poly KP) (Poly.pair Poly.fst (const_c _)))
    Poly.fst)) Poly.snd)

theorem crsOf_poly : Poly (fun x : List Bool × List Bool => crsOf KP x.1 x.2) := by
  unfold crsOf
  refine Poly.comp KP.gSet_poly (app_c (encStr_c (app_c Poly.fst (cons_c (const_c false) ?_))) Poly.snd)
  have := Poly.list_map (f := fun (_ : List Bool × List Bool) (_ : Unit) => true) (const_c true)
    (rep_peval_c KP.N (f := fun x : List Bool × List Bool => x.1) Poly.fst)
  simpa [List.map_const'] using this

/-- The triple `(C, t, st)` read from an RSVL output `y`. -/
noncomputable def tripOf (x3 : List Bool × List Bool × List Bool) (y : List Bool) : List Bool :=
  ccE KP x3 ++ encNat (exT (mL KP x3) (2 ^ hL KP x3) y) ++
    encStr ((exV (mL KP x3) y).drop (hL KP x3 + 1))

/-- **Soundness adversary, input map**: `crs ++ cD ++ T1 ↦ desc(RSVL)`. -/
noncomputable def f1A (w : List Bool) : List Bool :=
  coreE KP Bp (un (fld w 0), w.take (fld w 1), zOf KP (un (fld w 0)) ((w.drop (fld w 1)).take (fld w 2)))

/-- The context `(1^λ, crs, z)` of the soundness adversary's output map. -/
noncomputable def x3A (w : List Bool) : List Bool × List Bool × List Bool :=
  (un (fld w 0), (w.drop (fld w 4)).take (fld w 1),
    zOf KP (un (fld w 0)) (((w.drop (fld w 4)).drop (fld w 1)).take (fld w 2)))

/-- **Soundness adversary, output map**: `y ++ crs ++ cD ++ T2 ↦` a triple of length `r` with `t ≤ L`. -/
noncomputable def f2A (w : List Bool) : List Bool :=
  if exT (mL KP (x3A KP w)) (2 ^ hL KP (x3A KP w)) (w.take (fld w 4)) ≤ 2 ^ hL KP (x3A KP w) ∧
      (tripOf KP (x3A KP w) (w.take (fld w 4))).length = fld w 3
  then tripOf KP (x3A KP w) (w.take (fld w 4)) else dummyT (un (fld w 3)).length

/-- **Puzzle solver, input map**: `z ++ c1 ++ T1 ↦ desc(RSVL)`. -/
noncomputable def f1B (w : List Bool) : List Bool :=
  coreE KP Bp (un (fld w 0), crsOf KP (un (fld w 0)) ((w.drop (fld w 1)).take (fld w 2)), w.take (fld w 1))

noncomputable def x3B (w : List Bool) : List Bool × List Bool × List Bool :=
  (un (fld w 0), crsOf KP (un (fld w 0)) (((w.drop (fld w 4)).drop (fld w 1)).take (fld w 2)),
    (w.drop (fld w 4)).take (fld w 1))

/-- The flag `accepted at time L`, and `Output` on the state of the vertex. -/
noncomputable def accB (x3 : List Bool × List Bool × List Bool) (y : List Bool) : Bool :=
  decide ((exV (mL KP x3) y).length = mL KP x3 ∧
      clk (hL KP x3) (exV (mL KP x3) y) = exT (mL KP x3) (2 ^ hL KP x3) y ∧
      exT (mL KP x3) (2 ^ hL KP x3) y = 2 ^ hL KP x3) &&
    (Sim.sim KP.NV (List.replicate (tuL KP x3) (), encPair x3.2.1 (encPair (ppL KP x3)
      (encNat (exT (mL KP x3) (2 ^ hL KP x3) y) ++ (exV (mL KP x3) y).drop (hL KP x3 + 1))))).headD false
noncomputable def outB (x3 : List Bool × List Bool × List Bool) (y : List Bool) : List Bool :=
  Sim.sim KP.NO (List.replicate (tuL KP x3) (), encPair x3.2.1 (encPair (ppL KP x3)
    ((exV (mL KP x3) y).drop (hL KP x3 + 1))))

/-- **Puzzle solver, output map**: `true :: answer` or `false :: 0^r`. -/
noncomputable def f2B (w : List Bool) : List Bool :=
  if accB KP (x3B KP w) (w.take (fld w 4)) && (outB KP (x3B KP w) (w.take (fld w 4))).headD false &&
      decide ((outB KP (x3B KP w) (w.take (fld w 4))).tail.length = fld w 3)
  then true :: (outB KP (x3B KP w) (w.take (fld w 4))).tail
  else false :: (un (fld w 3)).map (fun _ => false)

end W


section WP
variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (Bp : Polynomial ℕ)
variable {α : Type} [Coding α] [Inhabited α]

theorem headD_poly : Poly (fun l : List Bool => l.headD false) := by
  have e : (fun l : List Bool => l.headD false) = fun l => l.head?.getD false := by
    funext l; cases l <;> rfl
  rw [e]; exact Poly.list_head false

theorem exV_c {m : α → ℕ} {y : α → List Bool} (hm : Poly m) (hy : Poly y) : Poly (fun x => exV (m x) (y x)) := by
  unfold exV
  have ht : Poly (fun x => (y x).tail) := Poly.comp Poly.list_tail hy
  have hh : Poly (fun x => (y x).headD false) := by
    have := Poly.list_head_comp false hy; simpa [List.headD_eq_head?_getD] using this
  exact Poly.ite hh (take_c ht hm) ht

theorem exT_c {m L : α → ℕ} {y : α → List Bool} (hm : Poly m) (hL : Poly L) (hy : Poly y) :
    Poly (fun x => exT (m x) (L x) (y x)) := by
  unfold exT
  have ht : Poly (fun x => (y x).tail) := Poly.comp Poly.list_tail hy
  have hh : Poly (fun x => (y x).headD false) := by
    have := Poly.list_head_comp false hy; simpa [List.headD_eq_head?_getD] using this
  exact Poly.ite hh (valBE_c (drop_c ht hm)) hL

theorem pow2hL_poly : Poly (fun x : X3 => 2 ^ hL KP x) := by
  have := pow2len_c (hL_rep KP); simpa using this

theorem tripOf_poly : Poly (fun p : X3 × List Bool => tripOf KP p.1 p.2) := by
  unfold tripOf
  have hm : Poly (fun p : X3 × List Bool => mL KP p.1) := Poly.comp (f := fun x : X3 => mL KP x) (mL_poly KP) Poly.fst
  have hLL : Poly (fun p : X3 × List Bool => 2 ^ hL KP p.1) := Poly.comp (f := fun x : X3 => 2 ^ hL KP x) (pow2hL_poly KP) Poly.fst
  have hH : Poly (fun p : X3 × List Bool => hL KP p.1) := Poly.comp (f := fun x : X3 => hL KP x) (hL_poly KP) Poly.fst
  have hc : Poly (fun p : X3 × List Bool => ccE KP p.1) := Poly.comp (f := fun x : X3 => ccE KP x) (ccE_poly KP) Poly.fst
  exact app_c (app_c hc (encNat_c (exT_c hm hLL Poly.snd)))
    (encStr_c (drop_c (exV_c hm Poly.snd) (add_c hH (const_c 1))))

attribute [local irreducible] zOf crsOf in
theorem zOf_c {lu cD : α → List Bool} (h1 : Poly lu) (h2 : Poly cD) : Poly (fun x => zOf KP (lu x) (cD x)) :=
  Poly.comp (f := fun x : List Bool × List Bool => zOf KP x.1 x.2) (zOf_poly KP) (Poly.pair h1 h2)
attribute [local irreducible] zOf crsOf in
theorem crsOf_c {lu c1 : α → List Bool} (h1 : Poly lu) (h2 : Poly c1) : Poly (fun x => crsOf KP (lu x) (c1 x)) :=
  Poly.comp (f := fun x : List Bool × List Bool => crsOf KP x.1 x.2) (crsOf_poly KP) (Poly.pair h1 h2)

theorem f1A_poly : Poly (f1A KP Bp) := by
  unfold f1A
  have hl := fldU_c Poly.identity 0
  exact Poly.comp (f := fun x : X3 => coreE KP Bp x) (coreE_poly KP Bp) (Poly.pair hl (Poly.pair (take_c Poly.identity (fld_c Poly.identity 1))
    (zOf_c KP hl (take_c (drop_c Poly.identity (fld_c Poly.identity 1)) (fld_c Poly.identity 2)))))

theorem x3A_poly : Poly (x3A KP) := by
  unfold x3A
  have hl := fldU_c Poly.identity 0
  have hX := drop_c Poly.identity (fld_c Poly.identity 4)
  exact Poly.pair hl (Poly.pair (take_c hX (fld_c Poly.identity 1))
    (zOf_c KP hl (take_c (drop_c hX (fld_c Poly.identity 1)) (fld_c Poly.identity 2))))

attribute [local irreducible] x3A tripOf in
theorem f2A_poly : Poly (f2A KP) := by
  unfold f2A
  have hx := x3A_poly KP
  have hy := take_c Poly.identity (fld_c Poly.identity 4)
  have hm := Poly.comp (f := fun x : X3 => mL KP x) (mL_poly KP) hx
  have hLL := Poly.comp (f := fun x : X3 => 2 ^ hL KP x) (pow2hL_poly KP) hx
  have htr := Poly.comp (f := fun p : X3 × List Bool => tripOf KP p.1 p.2) (tripOf_poly KP) (Poly.pair hx hy)
  refine Poly.ite_prop (and_c (Poly.nat_le_comp (exT_c hm hLL hy) hLL) (Poly.nat_eq_comp (len_c htr) (fld_c Poly.identity 3)))
    htr (Poly.comp (f := fun u : List Bool => dummyT u.length) dummyU_poly (fldU_c Poly.identity 3))

theorem f1B_poly : Poly (f1B KP Bp) := by
  unfold f1B
  have hl := fldU_c Poly.identity 0
  exact Poly.comp (f := fun x : X3 => coreE KP Bp x) (coreE_poly KP Bp) (Poly.pair hl (Poly.pair
    (crsOf_c KP hl (take_c (drop_c Poly.identity (fld_c Poly.identity 1)) (fld_c Poly.identity 2)))
    (take_c Poly.identity (fld_c Poly.identity 1))))

theorem x3B_poly : Poly (x3B KP) := by
  unfold x3B
  have hl := fldU_c Poly.identity 0
  have hX := drop_c Poly.identity (fld_c Poly.identity 4)
  exact Poly.pair hl (Poly.pair (crsOf_c KP hl (take_c (drop_c hX (fld_c Poly.identity 1)) (fld_c Poly.identity 2)))
    (take_c hX (fld_c Poly.identity 1)))

theorem accB_poly : Poly (fun p : X3 × List Bool => accB KP p.1 p.2) := by
  unfold accB
  have hm : Poly (fun p : X3 × List Bool => mL KP p.1) := Poly.comp (f := fun x : X3 => mL KP x) (mL_poly KP) Poly.fst
  have hLL : Poly (fun p : X3 × List Bool => 2 ^ hL KP p.1) := Poly.comp (f := fun x : X3 => 2 ^ hL KP x) (pow2hL_poly KP) Poly.fst
  have hH : Poly (fun p : X3 × List Bool => hL KP p.1) := Poly.comp (f := fun x : X3 => hL KP x) (hL_poly KP) Poly.fst
  have hv := exV_c hm Poly.snd
  have ht := exT_c hm hLL Poly.snd
  refine Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) (by fun_prop) (Poly.pair ?_ ?_)
  · exact and_c (Poly.nat_eq_comp (len_c hv) hm) (and_c (Poly.nat_eq_comp (clk_c hH hv) ht) (Poly.nat_eq_comp ht hLL))
  · have hs := Poly.comp (Sim.sim_poly KP.NV) (Poly.pair (Poly.comp (f := fun x : X3 => List.replicate (tuL KP x) ()) (tu_rep KP) Poly.fst)
      (app_c (encStr_c (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)))
        (app_c (encStr_c (Poly.comp (f := fun x : X3 => ppL KP x) (ppL_poly KP) Poly.fst)) (app_c (encNat_c ht) (drop_c hv (add_c hH (const_c 1)))))))
    exact Poly.comp (f := fun l : List Bool => l.headD false) headD_poly hs

theorem outB_poly : Poly (fun p : X3 × List Bool => outB KP p.1 p.2) := by
  unfold outB
  have hm : Poly (fun p : X3 × List Bool => mL KP p.1) := Poly.comp (f := fun x : X3 => mL KP x) (mL_poly KP) Poly.fst
  have hH : Poly (fun p : X3 × List Bool => hL KP p.1) := Poly.comp (f := fun x : X3 => hL KP x) (hL_poly KP) Poly.fst
  exact Poly.comp (Sim.sim_poly KP.NO) (Poly.pair (Poly.comp (f := fun x : X3 => List.replicate (tuL KP x) ()) (tu_rep KP) Poly.fst)
    (app_c (encStr_c (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)))
      (app_c (encStr_c (Poly.comp (f := fun x : X3 => ppL KP x) (ppL_poly KP) Poly.fst)) (drop_c (exV_c hm Poly.snd) (add_c hH (const_c 1))))))

attribute [local irreducible] x3B accB outB in
theorem f2B_poly : Poly (f2B KP) := by
  unfold f2B
  have hx := x3B_poly KP
  have hy := take_c Poly.identity (fld_c Poly.identity 4)
  have ha := Poly.comp (f := fun p : X3 × List Bool => accB KP p.1 p.2) (accB_poly KP) (Poly.pair hx hy)
  have ho := Poly.comp (f := fun p : X3 × List Bool => outB KP p.1 p.2) (outB_poly KP) (Poly.pair hx hy)
  have hoh : Poly (fun w : List Bool => (outB KP (x3B KP w) (w.take (fld w 4))).headD false) := by
    have := Poly.list_head_comp false ho; simpa only [List.headD_eq_head?_getD, id] using this
  have hot := Poly.comp Poly.list_tail ho
  refine Poly.ite ?_ (cons_c (const_c true) hot) (cons_c (const_c false)
    (Poly.list_map (f := fun (_ : List Bool) (_ : Bool) => false) (const_c false) (fldU_c Poly.identity 3)))
  refine Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) (by fun_prop) (Poly.pair ?_ ?_)
  · exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) (by fun_prop) (Poly.pair ha hoh)
  · exact Poly.nat_eq_comp (len_c hot) (fld_c Poly.identity 3)

end WP

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_eval -/
section

/-! # Corollary 4.8: the word maps on honest inputs -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (Bp : Polynomial ℕ)

section H
variable (lam : ℕ) (crs z : List Bool)

theorem un_eq (n : ℕ) : un n = unary n := rfl

theorem hL_eq : hL KP (un lam, crs, z) = U.H lam := by
  show (KP.gHh (unary lam)).length = U.H lam
  rw [KP.gHh_eq]; simp [unary]

theorem ccE_eq : ccE KP (un lam, crs, z) = (Cz KP.toKit lam z).enc := by
  simp only [ccE, p2L, hL_eq]; exact KP.gG_eq _ _

theorem tuL_eq : tuL KP (un lam, crs, z) = Tu KP.toKit lam := by simp [tuL, Tu, un]

variable (hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, crs))
include hon

theorem ppL_eq : ppL KP (un lam, crs, z) = ppz KP.toKit lam crs z := by
  simp only [ppL, ccE_eq, tuL_eq]
  exact KP.sP _ hon _ (by simp [Tu])

theorem mL_eq : mL KP (un lam, crs, z) = mz KP.toKit lam := by
  have hs0 : s0L KP (un lam, crs, z) = st0 KP.toKit lam crs z := by
    simp only [s0L, ppL_eq KP lam crs z hon, tuL_eq]
    exact KP.sI _ hon _ (by simp [Tu])
  simp only [mL, hL_eq, hs0]
  unfold st0 mz ellz
  rw [show U.init crs (ppz KP.toKit lam crs z) = U.canon crs (ppz KP.toKit lam crs z) 0 from rfl,
    canon_len KP.toKit lam crs z hon 0]
  rfl

end H

/-! ### The input maps -/

theorem zOf_eq (lam : ℕ) (cD : List Bool) (h : cD.length = Z.D.numCoins (2 ^ U.H lam, lam)) :
    zOf KP (un lam) cD = Z.D.run (2 ^ U.H lam, lam) cD := by
  unfold zOf
  rw [un_eq, p2L_eq]
  exact KP.gD_eq (2 ^ U.H lam, lam) cD h

theorem crsOf_eq (lam : ℕ) (c1 : List Bool) (h : c1.length = U.setup.numCoins (lam, KP.N.eval lam)) :
    crsOf KP (un lam) c1 = U.setup.run (lam, KP.N.eval lam) c1 := by
  unfold crsOf
  have := KP.gSet_eq (lam, KP.N.eval lam) c1 h
  simpa [un, setupCode, unary] using this

theorem fld3 (x : List Bool) (a b c : ℕ) : fld (x ++ parT [a, b, c]) 0 = a ∧ fld (x ++ parT [a, b, c]) 1 = b ∧
    fld (x ++ parT [a, b, c]) 2 = c :=
  ⟨fld_parT x [a, b, c] 0 (by simp), fld_parT x [a, b, c] 1 (by simp), fld_parT x [a, b, c] 2 (by simp)⟩

theorem fld5 (x : List Bool) (a b c d e : ℕ) : fld (x ++ parT [a, b, c, d, e]) 0 = a ∧
    fld (x ++ parT [a, b, c, d, e]) 1 = b ∧ fld (x ++ parT [a, b, c, d, e]) 2 = c ∧
    fld (x ++ parT [a, b, c, d, e]) 3 = d ∧ fld (x ++ parT [a, b, c, d, e]) 4 = e :=
  ⟨fld_parT x _ 0 (by simp), fld_parT x _ 1 (by simp), fld_parT x _ 2 (by simp), fld_parT x _ 3 (by simp),
    fld_parT x _ 4 (by simp)⟩

theorem f1A_eq (lam : ℕ) (crs cD : List Bool) (hcD : cD.length = Z.D.numCoins (2 ^ U.H lam, lam))
    (hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam (Z.D.run (2 ^ U.H lam, lam) cD), crs)) :
    f1A KP Bp (crs ++ cD ++ parT [lam, crs.length, Z.D.numCoins (2 ^ U.H lam, lam)]) =
      (instz KP.toKit lam crs (Z.D.run (2 ^ U.H lam, lam) cD) (Bp.eval lam)).enc := by
  obtain ⟨h0, h1, h2⟩ := fld3 (crs ++ cD) lam crs.length (Z.D.numCoins (2 ^ U.H lam, lam))
  unfold f1A
  rw [h0, h1, h2, List.append_assoc, List.take_left, List.drop_left, List.take_left' hcD, zOf_eq KP lam cD hcD]
  exact coreE_eq KP Bp lam _ _ hon

theorem f1B_eq (lam : ℕ) (z c1 : List Bool) (hc1 : c1.length = U.setup.numCoins (lam, KP.N.eval lam))
    (hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, U.setup.run (lam, KP.N.eval lam) c1)) :
    f1B KP Bp (z ++ c1 ++ parT [lam, z.length, U.setup.numCoins (lam, KP.N.eval lam)]) =
      (instz KP.toKit lam (U.setup.run (lam, KP.N.eval lam) c1) z (Bp.eval lam)).enc := by
  obtain ⟨h0, h1, h2⟩ := fld3 (z ++ c1) lam z.length (U.setup.numCoins (lam, KP.N.eval lam))
  unfold f1B
  rw [h0, h1, h2, List.append_assoc, List.take_left, List.drop_left, List.take_left' hc1, crsOf_eq KP lam c1 hc1]
  exact coreE_eq KP Bp lam _ _ hon


/-! ### The output maps -/

theorem x3A_eq (lam : ℕ) (crs cD y : List Bool) (r rA : ℕ) (hy : y.length = rA)
    (hcD : cD.length = Z.D.numCoins (2 ^ U.H lam, lam)) :
    let w := y ++ (crs ++ cD) ++ parT [lam, crs.length, Z.D.numCoins (2 ^ U.H lam, lam), r, rA]
    x3A KP w = (un lam, crs, Z.D.run (2 ^ U.H lam, lam) cD) ∧ w.take (fld w 4) = y ∧ fld w 3 = r := by
  intro w
  obtain ⟨h0, h1, h2, h3, h4⟩ := fld5 (y ++ (crs ++ cD)) lam crs.length (Z.D.numCoins (2 ^ U.H lam, lam)) r rA
  have hw : w = y ++ ((crs ++ cD) ++ parT [lam, crs.length, Z.D.numCoins (2 ^ U.H lam, lam), r, rA]) := by
    simp [w, List.append_assoc]
  refine ⟨?_, ?_, h3⟩
  · unfold x3A
    rw [h0, h1, h2, h4, hw, ← hy, List.drop_left, List.append_assoc, List.take_left, List.drop_left,
      List.take_left' hcD, zOf_eq KP lam cD hcD]
  · rw [h4, hw, ← hy, List.take_left]

theorem x3B_eq (lam : ℕ) (z c1 y : List Bool) (r rA : ℕ) (hy : y.length = rA)
    (hc1 : c1.length = U.setup.numCoins (lam, KP.N.eval lam)) :
    let w := y ++ (z ++ c1) ++ parT [lam, z.length, U.setup.numCoins (lam, KP.N.eval lam), r, rA]
    x3B KP w = (un lam, U.setup.run (lam, KP.N.eval lam) c1, z) ∧ w.take (fld w 4) = y ∧ fld w 3 = r := by
  intro w
  obtain ⟨h0, h1, h2, h3, h4⟩ := fld5 (y ++ (z ++ c1)) lam z.length (U.setup.numCoins (lam, KP.N.eval lam)) r rA
  have hw : w = y ++ ((z ++ c1) ++ parT [lam, z.length, U.setup.numCoins (lam, KP.N.eval lam), r, rA]) := by
    simp [w, List.append_assoc]
  refine ⟨?_, ?_, h3⟩
  · unfold x3B
    rw [h0, h1, h2, h4, hw, ← hy, List.drop_left, List.append_assoc, List.drop_left, List.take_left' hc1,
      List.take_left, crsOf_eq KP lam c1 hc1]
  · rw [h4, hw, ← hy, List.take_left]

section O
variable (lam : ℕ) (crs z : List Bool) (hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, crs))
include hon

theorem tripOf_eq (y : List Bool) : tripOf KP (un lam, crs, z) y =
    UUSNARG.encTriple (Cz KP.toKit lam z) (exT (mz KP.toKit lam) (2 ^ U.H lam) y)
      ((exV (mz KP.toKit lam) y).drop (U.H lam + 1)) := by
  unfold tripOf UUSNARG.encTriple
  rw [ccE_eq, mL_eq KP lam crs z hon, hL_eq]

theorem accB_true (y : List Bool) : accB KP (un lam, crs, z) y = true ↔
    ((exV (mz KP.toKit lam) y).length = mz KP.toKit lam ∧
      clk (U.H lam) (exV (mz KP.toKit lam) y) = exT (mz KP.toKit lam) (2 ^ U.H lam) y ∧
      exT (mz KP.toKit lam) (2 ^ U.H lam) y = 2 ^ U.H lam ∧
      U.verify crs (ppz KP.toKit lam crs z) (2 ^ U.H lam) ((exV (mz KP.toKit lam) y).drop (U.H lam + 1)) = true) := by
  have key : ∀ (hA : (exV (mz KP.toKit lam) y).length = mz KP.toKit lam)
      (hC : exT (mz KP.toKit lam) (2 ^ U.H lam) y = 2 ^ U.H lam),
      (Sim.sim KP.NV (List.replicate (Tu KP.toKit lam) (), encPair crs (encPair (ppz KP.toKit lam crs z)
        (encNat (exT (mz KP.toKit lam) (2 ^ U.H lam) y) ++ List.drop (U.H lam + 1) (exV (mz KP.toKit lam) y))))).headD false =
      U.verify crs (ppz KP.toKit lam crs z) (2 ^ U.H lam) (List.drop (U.H lam + 1) (exV (mz KP.toKit lam) y)) := by
    intro hA hC
    rw [hC]
    have hst : ((exV (mz KP.toKit lam) y).drop (U.H lam + 1)).length = ellz KP.toKit lam := by
      rw [List.length_drop, hA]; unfold mz; omega
    have := KP.sV _ (2 ^ U.H lam) _ hon (by rw [pH KP.toKit lam crs z hon]) hst (List.replicate (Tu KP.toKit lam) ())
      (by simp [Tu])
    have this' : Sim.sim KP.NV (List.replicate (Tu KP.toKit lam) (), encPair crs (encPair (ppz KP.toKit lam crs z)
        (encNat (2 ^ U.H lam) ++ List.drop (U.H lam + 1) (exV (mz KP.toKit lam) y)))) =
        [U.verify crs (ppz KP.toKit lam crs z) (2 ^ U.H lam) (List.drop (U.H lam + 1) (exV (mz KP.toKit lam) y))] := this
    rw [this']; rfl
  unfold accB
  rw [mL_eq KP lam crs z hon, hL_eq, ppL_eq KP lam crs z hon, tuL_eq]
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · intro h
    obtain ⟨⟨hA, hB, hC⟩, hv⟩ := h
    exact ⟨hA, hB, hC, by rw [← key hA hC]; exact hv⟩
  · intro h
    obtain ⟨hA, hB, hC, hv⟩ := h
    exact ⟨⟨hA, hB, hC⟩, by rw [key hA hC]; exact hv⟩

theorem outB_eq (y : List Bool) (hv : (exV (mz KP.toKit lam) y).length = mz KP.toKit lam) :
    outB KP (un lam, crs, z) y =
      UUSNARG.encOpt (U.output crs (ppz KP.toKit lam crs z) ((exV (mz KP.toKit lam) y).drop (U.H lam + 1))) := by
  unfold outB
  rw [mL_eq KP lam crs z hon, hL_eq, ppL_eq KP lam crs z hon, tuL_eq]
  have hst : ((exV (mz KP.toKit lam) y).drop (U.H lam + 1)).length = ellz KP.toKit lam := by
    rw [List.length_drop, hv]; unfold mz; omega
  exact KP.sO _ _ hon hst _ (by simp [Tu])

end O

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_pw -/
section

/-! # Corollary 4.8: pointwise events -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z)

/-- Success in the soundness experiment of Lemma 4.2, for an output string. -/
def succS (lam N : ℕ) (crs out : List Bool) : Prop :=
  ∃ (C : RTC) (t : ℕ) (st : List Bool), out = UUSNARG.encTriple C t st ∧
    U.Admissible lam N C ∧ t ≤ 2 ^ C.p ∧ U.verify crs (U.preprocess crs C) t st = true ∧
    st ≠ U.canon crs (U.preprocess crs C) t

noncomputable def trT (lam : ℕ) (z y : List Bool) : List Bool :=
  UUSNARG.encTriple (Cz KP.toKit lam z) (exT (mz KP.toKit lam) (2 ^ U.H lam) y)
    ((exV (mz KP.toKit lam) y).drop (U.H lam + 1))

theorem encOpt_true (o : Option (List Bool)) (w : List Bool) (h : UUSNARG.encOpt o = true :: w) : o = some w := by
  cases o <;> simp_all [UUSNARG.encOpt]

section P
variable (lam : ℕ) (crs z : List Bool) (B : ℕ) (hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, crs))
  (hC : U.Complete)
include hon

/-- A non-canonical accepted state at a time `t ≤ L` is a soundness break. -/
theorem succS_of (y : List Bool) (ht : exT (mz KP.toKit lam) (2 ^ U.H lam) y ≤ 2 ^ U.H lam)
    (hv : U.verify crs (ppz KP.toKit lam crs z) (exT (mz KP.toKit lam) (2 ^ U.H lam) y)
      ((exV (mz KP.toKit lam) y).drop (U.H lam + 1)) = true)
    (hne : (exV (mz KP.toKit lam) y).drop (U.H lam + 1) ≠
      U.canon crs (ppz KP.toKit lam crs z) (exT (mz KP.toKit lam) (2 ^ U.H lam) y)) :
    succS (U := U) lam (KP.N.eval lam) crs (trT KP lam z y) :=
  ⟨_, _, _, rfl, hon.1, by rw [pH KP.toKit lam crs z hon]; exact ht, hv, hne⟩

include hC in
/-- **Every solution is a soundness break or the canonical sink.** -/
theorem sol_split (y : List Bool) (hy : (instz KP.toKit lam crs z B).IsSolution y) :
    succS (U := U) lam (KP.N.eval lam) crs (trT KP lam z y) ∨
      ((exV (mz KP.toKit lam) y).length = mz KP.toKit lam ∧
        clk (U.H lam) (exV (mz KP.toKit lam) y) = exT (mz KP.toKit lam) (2 ^ U.H lam) y ∧
        exT (mz KP.toKit lam) (2 ^ U.H lam) y = 2 ^ U.H lam ∧
        U.verify crs (ppz KP.toKit lam crs z) (2 ^ U.H lam) ((exV (mz KP.toKit lam) y).drop (U.H lam + 1)) = true ∧
        (exV (mz KP.toKit lam) y).drop (U.H lam + 1) = U.canon crs (ppz KP.toKit lam crs z) (2 ^ U.H lam)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sol_cases KP.toKit lam crs z B hon hC y hy
  by_cases hne : (exV (mz KP.toKit lam) y).drop (U.H lam + 1) =
      U.canon crs (ppz KP.toKit lam crs z) (exT (mz KP.toKit lam) (2 ^ U.H lam) y)
  · rcases h5 with h5 | h5
    · exact absurd hne h5
    · right; rw [h5] at h4 hne; exact ⟨h1, h2, h5, h4, hne⟩
  · left; exact succS_of KP lam crs z hon y h3 h4 hne

include hC in
/-- **A wrong flagged answer of the solver is a soundness break.** -/
theorem nf_succ (y w : List Bool) (hacc : accB KP (un lam, crs, z) y = true)
    (hout : outB KP (un lam, crs, z) y = true :: w) (hw : w ≠ Z.F (2 ^ U.H lam) z) :
    succS (U := U) lam (KP.N.eval lam) crs (trT KP lam z y) := by
  obtain ⟨hA, hB, hT, hV⟩ := (accB_true KP lam crs z hon y).1 hacc
  rw [outB_eq KP lam crs z hon y hA] at hout
  have ho := encOpt_true _ _ hout
  refine succS_of KP lam crs z hon y (by rw [hT]) (by rw [hT]; exact hV) ?_
  intro he
  rw [hT] at he
  rw [he, output_canon KP.toKit lam crs z hon hC] at ho
  exact hw (Option.some.inj ho).symm

include hC in
/-- On the canonical sink the solver answers `F(L, z)`. -/
theorem good_out (y : List Bool)
    (h : (exV (mz KP.toKit lam) y).length = mz KP.toKit lam ∧
        clk (U.H lam) (exV (mz KP.toKit lam) y) = exT (mz KP.toKit lam) (2 ^ U.H lam) y ∧
        exT (mz KP.toKit lam) (2 ^ U.H lam) y = 2 ^ U.H lam ∧
        U.verify crs (ppz KP.toKit lam crs z) (2 ^ U.H lam) ((exV (mz KP.toKit lam) y).drop (U.H lam + 1)) = true ∧
        (exV (mz KP.toKit lam) y).drop (U.H lam + 1) = U.canon crs (ppz KP.toKit lam crs z) (2 ^ U.H lam)) :
    accB KP (un lam, crs, z) y = true ∧ outB KP (un lam, crs, z) y = true :: Z.F (2 ^ U.H lam) z := by
  obtain ⟨hA, hB, hT, hV, hS⟩ := h
  refine ⟨(accB_true KP lam crs z hon y).2 ⟨hA, hB, hT, hV⟩, ?_⟩
  rw [outB_eq KP lam crs z hon y hA, hS, output_canon KP.toKit lam crs z hon hC]
  rfl

end P

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_bnd -/
section

/-! # Corollary 4.8: polynomial bounds -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (P : ℕ[X])

/-- A polynomial-time map on the sampler's input is polynomially bounded in `λ`. -/
theorem boundU {f : List Bool → List Bool} (hf : Poly f) :
    ∃ c : ℕ, ∀ lam (cs : List Bool), cs.length = P.eval lam → (f (encStr (unary lam) ++ cs)).length ≤ (lam + 2) ^ c := by
  obtain ⟨d, hd⟩ := poly_len hf
  obtain ⟨p, hp⟩ := poly_bound P
  refine ⟨(p + 3) * d, fun lam cs hcs => ?_⟩
  have hu : (encStr (unary lam) ++ cs).length = 2 * lam + 1 + P.eval lam := by
    simp [encStr, unary, List.length_flatMap, hcs]; ring
  have hd' := hd (encStr (unary lam) ++ cs)
  rw [hu] at hd'
  refine hd'.trans ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h1 := hp lam
  have h2 : 2 * (lam + 2) ^ (p + 1) ≤ (lam + 2) ^ (p + 1 + 1) := two_pw (lam + 2) (p + 1) (by omega)
  have h3 : (lam + 2) ^ p ≤ (lam + 2) ^ (p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : lam + 2 ≤ (lam + 2) ^ (p + 1) := by
    calc lam + 2 = (lam + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 2 * (lam + 2) ^ (p + 2) ≤ (lam + 2) ^ (p + 3) := two_pw (lam + 2) (p + 2) (by omega)
  have h6 : (lam + 2) ^ (p + 1 + 1) = (lam + 2) ^ (p + 2) := rfl
  omega

/-- Coins of the sampler from coins of `Setup` and `D`. -/
def joinC (c1 c2 : List Bool) (n : ℕ) : List Bool := c1 ++ c2 ++ List.replicate (n - c1.length - c2.length) false

section J
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
include hP

theorem joinC_len (lam : ℕ) (c1 c2 : List Bool) (h1 : c1.length = nS1 KP lam) (h2 : c2.length = nD2 KP lam) :
    (joinC c1 c2 (P.eval lam)).length = P.eval lam := by
  have := hP lam; simp [joinC]; omega

theorem crsC_join (lam : ℕ) (c1 c2 : List Bool) (h1 : c1.length = nS1 KP lam) :
    crsC KP lam (joinC c1 c2 (P.eval lam)) = U.setup.run (lam, KP.N.eval lam) c1 := by
  unfold crsC coinS joinC
  rw [List.append_assoc, ← h1, List.take_left]

theorem zC_join (lam : ℕ) (c1 c2 : List Bool) (h1 : c1.length = nS1 KP lam) (h2 : c2.length = nD2 KP lam) :
    zC KP lam (joinC c1 c2 (P.eval lam)) = Z.D.run (2 ^ U.H lam, lam) c2 := by
  unfold zC coinD joinC
  rw [List.append_assoc, ← h1, List.drop_left, ← h2, List.take_left]

/-- Honest `crs` are polynomially long. -/
theorem crs_bound : ∃ c : ℕ, ∀ lam (c1 : List Bool), c1.length = nS1 KP lam →
    (U.setup.run (lam, KP.N.eval lam) c1).length ≤ (lam + 2) ^ c := by
  obtain ⟨c, hc⟩ := boundU P (crsS_poly KP)
  refine ⟨c, fun lam c1 h1 => ?_⟩
  have := hc lam (joinC c1 (List.replicate (nD2 KP lam) false) (P.eval lam))
    (joinC_len KP P hP lam _ _ h1 (by simp))
  rw [crsC_eq KP P hP lam _ (joinC_len KP P hP lam _ _ h1 (by simp)), crsC_join KP P hP lam _ _ h1] at this
  exact this

theorem z_bound : ∃ c : ℕ, ∀ lam (c2 : List Bool), c2.length = nD2 KP lam →
    (Z.D.run (2 ^ U.H lam, lam) c2).length ≤ (lam + 2) ^ c := by
  obtain ⟨c, hc⟩ := boundU P (zS_poly KP)
  refine ⟨c, fun lam c2 h2 => ?_⟩
  have := hc lam (joinC (List.replicate (nS1 KP lam) false) c2 (P.eval lam))
    (joinC_len KP P hP lam _ _ (by simp) h2)
  rw [zC_eq KP P hP lam _ (joinC_len KP P hP lam _ _ (by simp) h2), zC_join KP P hP lam _ _ (by simp) h2] at this
  exact this

attribute [local irreducible] ccE luS crsS zS in
theorem C_bound : ∃ c : ℕ, ∀ lam (c2 : List Bool), c2.length = nD2 KP lam →
    (Cz KP.toKit lam (Z.D.run (2 ^ U.H lam, lam) c2)).enc.length ≤ (lam + 2) ^ c := by
  have hf : Poly (fun u : List Bool => ccE KP (luS u, crsS KP u, zS KP u)) :=
    Poly.comp (f := fun x : X3 => ccE KP x) (ccE_poly KP) (Poly.pair luS_poly (Poly.pair (crsS_poly KP) (zS_poly KP)))
  obtain ⟨c, hc⟩ := boundU P hf
  refine ⟨c, fun lam c2 h2 => ?_⟩
  have hl := joinC_len KP P hP lam (List.replicate (nS1 KP lam) false) c2 (by simp) h2
  have := hc lam _ hl
  rw [luS_eq, crsC_eq KP P hP lam _ hl, zC_eq KP P hP lam _ hl, zC_join KP P hP lam _ _ (by simp) h2,
    show unary lam = un lam from rfl, ccE_eq] at this
  exact this

theorem E_bound (Bp : ℕ[X]) : ∃ c : ℕ, ∀ lam (cs : List Bool), cs.length = P.eval lam →
    ((DR KP P Bp).run lam cs).length ≤ (lam + 2) ^ c := by
  obtain ⟨c, hc⟩ := boundU P (sampF_poly KP Bp)
  exact ⟨c, fun lam cs h => by show (sampF KP Bp (encStr (unary lam) ++ cs)).length ≤ _; exact hc lam cs h⟩

end J

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_adv -/
section

/-! # Corollary 4.8: the reduction's adversaries -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (P Bp : ℕ[X])

/-- The description length at `λ`. -/
noncomputable def Elen (lam : ℕ) : ℕ := ((DR KP P Bp).run lam (List.replicate (P.eval lam) false)).length

section S
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp

/-- Every honest instance has description length `Elen λ`. -/
theorem enc_len_fixed (lam : ℕ) (c1 c2 : List Bool) (h1 : c1.length = nS1 KP lam) (h2 : c2.length = nD2 KP lam) :
    (instz KP.toKit lam (U.setup.run (lam, KP.N.eval lam) c1) (Z.D.run (2 ^ U.H lam, lam) c2) (Bp.eval lam)).enc.length =
      Elen KP P Bp lam := by
  set c := joinC c1 c2 (P.eval lam)
  have hc : c.length = P.eval lam := joinC_len KP P hP lam _ _ h1 h2
  have hc0 : (List.replicate (P.eval lam) false).length = P.eval lam := by simp
  unfold Elen
  rw [run_eq KP P hP Bp lam _ hc0]
  have e1 := crsC_join KP P hP lam c1 c2 h1
  have e2 := zC_join KP P hP lam c1 c2 h1 h2
  rw [← e1, ← e2]
  exact enc_len_eq KP lam _ _ _ _ _ (honest_C KP P hP lam c hc) (honest_C KP P hP lam _ hc0)
    (hBp lam c hc) (hBp lam _ hc0)

end S


/-! ### Coin bookkeeping -/

theorem coinAvg_const (n : ℕ) (a : ℝ) : coinAvg n (fun _ => a) = a := by
  unfold coinAvg; simp [Finset.card_univ, Fintype.card_fun]

theorem coinAvg_congr (n : ℕ) (f g : (Fin n → Bool) → ℝ) (h : ∀ c, f c = g c) : coinAvg n f = coinAvg n g := by
  unfold coinAvg; congr 1; exact Finset.sum_congr rfl (fun c _ => h c)

theorem avg_list (N n1 n2 rest : ℕ) (h : N = n1 + n2 + rest) (g : List Bool → ℝ) (g' : List Bool → List Bool → ℝ)
    (hg : ∀ l : List Bool, l.length = N → g l = g' (l.take n1) ((l.drop n1).take n2)) :
    coinAvg N (fun c => g (List.ofFn c)) = coinAvg n1 (fun a => coinAvg n2 (fun b => g' (List.ofFn a) (List.ofFn b))) := by
  subst h
  rw [coinAvg_split]
  have e1 : ∀ ab : Fin (n1 + n2) → Bool, coinAvg rest (fun r => g (List.ofFn (Fin.append ab r))) =
      g' ((List.ofFn ab).take n1) (((List.ofFn ab).drop n1).take n2) := by
    intro ab
    have hl : (List.ofFn ab).length = n1 + n2 := by simp
    rw [coinAvg_congr _ _ (fun _ => g' ((List.ofFn ab).take n1) (((List.ofFn ab).drop n1).take n2))]
    · exact coinAvg_const _ _
    · intro r
      rw [List.ofFn_fin_append, hg _ (by simp)]
      rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp)]
  rw [coinAvg_congr _ _ _ e1, coinAvg_split]
  apply coinAvg_congr; intro a; apply coinAvg_congr; intro b
  rw [List.ofFn_fin_append, List.take_left' (by simp), List.drop_left' (by simp), List.take_of_length_le (by simp)]


/-! ### The RSVL experiment in normal form -/

/-- The instance from `Setup`'s and `D`'s coins. -/
noncomputable def Iof (lam : ℕ) (c1 c2 : List Bool) : RSVLInstance :=
  instz KP.toKit lam (U.setup.run (lam, KP.N.eval lam) c1) (Z.D.run (2 ^ U.H lam, lam) c2) (Bp.eval lam)

noncomputable def AC (A : Adversary) (lam : ℕ) : ProbCircuit := A lam (Elen KP P Bp lam)

section T
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp

open Classical in
theorem rsvl_nf (A : Adversary) (lam : ℕ) (hok : (AC KP P Bp A lam).circ.nIn = Elen KP P Bp lam + (AC KP P Bp A lam).coins) :
    coinAvg ((DR KP P Bp).numCoins lam) (fun c => A.prob lam ((DR KP P Bp).run lam (List.ofFn c))
      (fun y => ∃ I : RSVLInstance, (DR KP P Bp).run lam (List.ofFn c) = I.enc ∧ I.IsSolution y)) =
    coinAvg (nS1 KP lam) (fun c1 => coinAvg (nD2 KP lam) (fun c2 => coinAvg (AC KP P Bp A lam).coins (fun cA =>
      if (Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).IsSolution
        ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA))
      then 1 else 0))) := by
  have hN : (DR KP P Bp).numCoins lam = P.eval lam := by
    show P.eval (unary lam).length = P.eval lam; simp [unary]
  rw [hN]
  refine (avg_list (P.eval lam) (nS1 KP lam) (nD2 KP lam) (P.eval lam - nS1 KP lam - nD2 KP lam)
    (by have := hP lam; omega)
    (fun l => A.prob lam ((DR KP P Bp).run lam l) (fun y => ∃ I : RSVLInstance, (DR KP P Bp).run lam l = I.enc ∧ I.IsSolution y))
    (fun l1 l2 => A.prob lam (Iof KP Bp lam l1 l2).enc (fun y => (Iof KP Bp lam l1 l2).IsSolution y)) ?_).trans ?_
  rotate_left
  · apply coinAvg_congr; intro c1; apply coinAvg_congr; intro c2
    have hl := enc_len_fixed KP P Bp hP hBp lam (List.ofFn c1) (List.ofFn c2) (by simp) (by simp)
    unfold Adversary.prob
    rw [show (Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc.length = Elen KP P Bp lam from hl]
    have hl' : (Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc.length = Elen KP P Bp lam := hl
    have hok' : (A lam (Elen KP P Bp lam)).circ.nIn = Elen KP P Bp lam + (A lam (Elen KP P Bp lam)).coins := hok
    exact prob_run _ _ _ (by rw [hl']; exact hok')
  · intro l hl
    have hr := run_eq KP P hP Bp lam l hl
    rw [hr]
    have e : instz KP.toKit lam (crsC KP lam l) (zC KP lam l) (Bp.eval lam) =
        Iof KP Bp lam (l.take (nS1 KP lam)) ((l.drop (nS1 KP lam)).take (nD2 KP lam)) := rfl
    rw [e]
    congr 1
    funext y
    apply propext
    constructor
    · rintro ⟨I, hI, hs⟩; rw [enc_inj hI]; exact hs
    · intro hs; exact ⟨_, rfl, hs⟩

end T

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_sadv -/
section

/-! # Corollary 4.8: the soundness adversaries `As_r` -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (P Bp : ℕ[X])

theorem f2A_len (w : List Bool) (h : 12 ≤ fld w 3) : (f2A KP w).length = fld w 3 := by
  unfold f2A
  split_ifs with h'
  · exact h'.2
  · rw [dummyT_len _ (by simp [un]; exact h)]; simp [un]

/-- The trivial probabilistic circuit (no inputs, gates or outputs). -/
def trivPC : ProbCircuit := ⟨⟨0, [], []⟩, 0⟩

open Classical in
/-- **The soundness adversary `As_r`**: sample a puzzle, build `RSVL[U, F, D]` from the challenge `crs`,
run `A`, and output the triple it points to (if it has length `r` and time `≤ L`). -/
noncomputable def AsAdv (A : Adversary) (LC Rb : ℕ → ℕ) (r : ℕ) : Adversary := fun lam ℓ =>
  if (AC KP P Bp A lam).circ.WF ∧ (AC KP P Bp A lam).circ.nIn = Elen KP P Bp lam + (AC KP P Bp A lam).coins ∧
      12 ≤ r ∧ r ≤ Rb lam ∧ ℓ ≤ LC lam then
    pipeP (f1A_poly KP Bp) (f2A_poly KP) (AC KP P Bp A lam) ℓ (nD2 KP lam) (Elen KP P Bp lam) r
      (parT [lam, ℓ, nD2 KP lam]) (parT [lam, ℓ, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length])
  else trivPC

section T
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp

theorem honest_c12 (lam : ℕ) (c1 c2 : List Bool) (h1 : c1.length = nS1 KP lam) (h2 : c2.length = nD2 KP lam) :
    U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam (Z.D.run (2 ^ U.H lam, lam) c2), U.setup.run (lam, KP.N.eval lam) c1) :=
  honest_of KP lam _ _ ⟨c1, h1, rfl⟩ ⟨c2, h2, rfl⟩

open Classical in
theorem As_nf (A : Adversary) (LC Rb : ℕ → ℕ) (r lam : ℕ) (c1 : List Bool) (h1 : c1.length = nS1 KP lam)
    (hcond : (AC KP P Bp A lam).circ.WF ∧ (AC KP P Bp A lam).circ.nIn = Elen KP P Bp lam + (AC KP P Bp A lam).coins ∧
      12 ≤ r ∧ r ≤ Rb lam ∧ (U.setup.run (lam, KP.N.eval lam) c1).length ≤ LC lam) (E : List Bool → Prop) :
    (AsAdv KP P Bp A LC Rb r).prob lam (U.setup.run (lam, KP.N.eval lam) c1) E =
      coinAvg (nD2 KP lam) (fun c2 => coinAvg (AC KP P Bp A lam).coins (fun cA =>
        if E (f2A KP ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam c1 (List.ofFn c2)).enc ++ List.ofFn cA) ++
          (U.setup.run (lam, KP.N.eval lam) c1 ++ List.ofFn c2) ++
          parT [lam, (U.setup.run (lam, KP.N.eval lam) c1).length, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length]))
        then 1 else 0)) := by
  set crs := U.setup.run (lam, KP.N.eval lam) c1 with hcrs
  unfold Adversary.prob
  rw [show AsAdv KP P Bp A LC Rb r lam crs.length = pipeP (f1A_poly KP Bp) (f2A_poly KP) (AC KP P Bp A lam) crs.length
      (nD2 KP lam) (Elen KP P Bp lam) r (parT [lam, crs.length, nD2 KP lam])
      (parT [lam, crs.length, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length]) by
    unfold AsAdv; rw [if_pos hcond]]
  have hf1 : ∀ own : List Bool, own.length = nD2 KP lam →
      f1A KP Bp (crs ++ own ++ parT [lam, crs.length, nD2 KP lam]) = (Iof KP Bp lam c1 own).enc := by
    intro own ho
    exact f1A_eq KP Bp lam crs own ho (honest_c12 KP P Bp hP hBp lam c1 own h1 ho)
  rw [pipeP_prob (f1A_poly KP Bp) (f2A_poly KP) _ hcond.1 crs.length (nD2 KP lam) (Elen KP P Bp lam) r _ _ hcond.2.1
    crs rfl
    (fun own ho => by rw [hf1 own ho]; exact enc_len_fixed KP P Bp hP hBp lam c1 own h1 ho)
    (fun own cA ho hcA => by
      have hf := (fld5 ((AC KP P Bp A lam).circ.eval (f1A KP Bp (crs ++ own ++ parT [lam, crs.length, nD2 KP lam]) ++ cA) ++
        (crs ++ own)) lam crs.length (nD2 KP lam) r (AC KP P Bp A lam).circ.outs.length).2.2.2.1
      rw [f2A_len KP _ (by rw [hf]; exact hcond.2.2.1), hf]) E]
  apply coinAvg_congr; intro c2; apply coinAvg_congr; intro cA
  rw [hf1 _ (by simp)]

end T


/-! ### The puzzle solvers `B_r` -/

theorem f2B_len (w : List Bool) : (f2B KP w).length = fld w 3 + 1 := by
  unfold f2B
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.2]
  · simp [un]

open Classical in
/-- **The puzzle solver `B_r`**: sample `crs`, build `RSVL[U, F, D]` around the challenge `z`, run `A`, and
answer `Output` of the vertex it returns if that vertex is accepted at time `L` (flag bit first). -/
noncomputable def BsAdv (A : Adversary) (LZ RF : ℕ → ℕ) (r : ℕ) : Adversary := fun lam ℓ =>
  if (AC KP P Bp A lam).circ.WF ∧ (AC KP P Bp A lam).circ.nIn = Elen KP P Bp lam + (AC KP P Bp A lam).coins ∧
      r ≤ RF lam ∧ ℓ ≤ LZ lam then
    pipeP (f1B_poly KP Bp) (f2B_poly KP) (AC KP P Bp A lam) ℓ (nS1 KP lam) (Elen KP P Bp lam) (r + 1)
      (parT [lam, ℓ, nS1 KP lam]) (parT [lam, ℓ, nS1 KP lam, r, (AC KP P Bp A lam).circ.outs.length])
  else trivPC

section T2
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp

open Classical in
theorem Bs_nf (A : Adversary) (LZ RF : ℕ → ℕ) (r lam : ℕ) (c2 : List Bool) (h2 : c2.length = nD2 KP lam)
    (hcond : (AC KP P Bp A lam).circ.WF ∧ (AC KP P Bp A lam).circ.nIn = Elen KP P Bp lam + (AC KP P Bp A lam).coins ∧
      r ≤ RF lam ∧ (Z.D.run (2 ^ U.H lam, lam) c2).length ≤ LZ lam) (E : List Bool → Prop) :
    (BsAdv KP P Bp A LZ RF r).prob lam (Z.D.run (2 ^ U.H lam, lam) c2) E =
      coinAvg (nS1 KP lam) (fun c1 => coinAvg (AC KP P Bp A lam).coins (fun cA =>
        if E (f2B KP ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) c2).enc ++ List.ofFn cA) ++
          (Z.D.run (2 ^ U.H lam, lam) c2 ++ List.ofFn c1) ++
          parT [lam, (Z.D.run (2 ^ U.H lam, lam) c2).length, nS1 KP lam, r, (AC KP P Bp A lam).circ.outs.length]))
        then 1 else 0)) := by
  set z := Z.D.run (2 ^ U.H lam, lam) c2 with hz
  unfold Adversary.prob
  rw [show BsAdv KP P Bp A LZ RF r lam z.length = pipeP (f1B_poly KP Bp) (f2B_poly KP) (AC KP P Bp A lam) z.length
      (nS1 KP lam) (Elen KP P Bp lam) (r + 1) (parT [lam, z.length, nS1 KP lam])
      (parT [lam, z.length, nS1 KP lam, r, (AC KP P Bp A lam).circ.outs.length]) by
    unfold BsAdv; rw [if_pos hcond]]
  have hf1 : ∀ own : List Bool, own.length = nS1 KP lam →
      f1B KP Bp (z ++ own ++ parT [lam, z.length, nS1 KP lam]) = (Iof KP Bp lam own c2).enc := by
    intro own ho
    exact f1B_eq KP Bp lam z own ho (honest_c12 KP P Bp hP hBp lam own c2 ho h2)
  rw [pipeP_prob (f1B_poly KP Bp) (f2B_poly KP) _ hcond.1 z.length (nS1 KP lam) (Elen KP P Bp lam) (r + 1) _ _ hcond.2.1
    z rfl
    (fun own ho => by rw [hf1 own ho]; exact enc_len_fixed KP P Bp hP hBp lam own c2 ho h2)
    (fun own cA ho hcA => by
      have hf := (fld5 ((AC KP P Bp A lam).circ.eval (f1B KP Bp (z ++ own ++ parT [lam, z.length, nS1 KP lam]) ++ cA) ++
        (z ++ own)) lam z.length (nS1 KP lam) r (AC KP P Bp A lam).circ.outs.length).2.2.2.1
      rw [f2B_len KP, hf]) E]
  apply coinAvg_congr; intro c1; apply coinAvg_congr; intro cA
  rw [hf1 _ (by simp)]

end T2

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_pwm -/
section

/-! # Corollary 4.8: the pointwise inequality -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (P Bp : ℕ[X])

theorem encNat_ge (a : ℕ) (h : 1 ≤ a) : 3 ≤ (encNat a).length := by
  rw [encNat_len']
  have : 1 ≤ Nat.size a := Nat.size_pos.2 (by omega)
  omega

theorem circ_enc_ge (C : Circuit) : 3 ≤ C.enc.length := by
  simp only [Circuit.enc, List.length_append]
  have := encNat_len' C.nIn; have := encNat_len' C.gates.length; have := encNat_len' C.outs.length
  omega

theorem rtc_enc_ge (C : RTC) (hC : C.WF) (hp : 1 ≤ C.p) : 10 ≤ C.enc.length := by
  obtain ⟨h1, -, h3, -⟩ := hC
  simp only [RTC.enc, List.length_append]
  have a1 := encNat_ge C.p hp
  have a2 : 5 ≤ C.leaf.enc.length := by
    simp only [Circuit.enc, List.length_append]
    have := encNat_ge C.leaf.nIn (by omega)
    have := encNat_len' C.leaf.gates.length; have := encNat_len' C.leaf.outs.length
    omega
  have a3 := encNat_ge C.comb.length (by omega)
  have a4 : 3 ≤ (C.comb.flatMap Circuit.enc).length := by
    obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil (show C.comb ≠ [] by intro h; rw [h] at h1; simp at h1; omega)
    rw [hl, List.flatMap_cons, List.length_append]
    have := circ_enc_ge c; omega
  omega

open Classical in
/-- **Pointwise**: a solution is caught by one of the `As_r` or one of the `B_r`. -/
theorem pw_main (hC : U.Complete) (lam : ℕ) (hH1 : 1 ≤ U.H lam) (c1 c2 y : List Bool)
    (h1 : c1.length = nS1 KP lam) (h2 : c2.length = nD2 KP lam) (Rb RF : ℕ)
    (hRb : (trT KP lam (Z.D.run (2 ^ U.H lam, lam) c2) y).length ≤ Rb)
    (hRF : (Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) c2)).length ≤ RF) :
    (if (Iof KP Bp lam c1 c2).IsSolution y then (1 : ℝ) else 0) ≤
      ∑ r ∈ Finset.Icc 12 Rb,
        (if succS (U := U) lam (KP.N.eval lam) (U.setup.run (lam, KP.N.eval lam) c1)
            (f2A KP (y ++ (U.setup.run (lam, KP.N.eval lam) c1 ++ c2) ++
              parT [lam, (U.setup.run (lam, KP.N.eval lam) c1).length, nD2 KP lam, r, y.length]))
          then (1 : ℝ) else 0) +
      ∑ r ∈ Finset.range (RF + 1),
        (if f2B KP (y ++ (Z.D.run (2 ^ U.H lam, lam) c2 ++ c1) ++
              parT [lam, (Z.D.run (2 ^ U.H lam, lam) c2).length, nS1 KP lam, r, y.length]) =
            true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) c2)
          then (1 : ℝ) else 0) := by
  set crs := U.setup.run (lam, KP.N.eval lam) c1
  set z := Z.D.run (2 ^ U.H lam, lam) c2
  have hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, crs) := honest_of KP lam _ _ ⟨c1, h1, rfl⟩ ⟨c2, h2, rfl⟩
  have hnn1 : ∀ r ∈ Finset.Icc 12 Rb, 0 ≤ (if succS (U := U) lam (KP.N.eval lam) crs
      (f2A KP (y ++ (crs ++ c2) ++ parT [lam, crs.length, nD2 KP lam, r, y.length])) then (1 : ℝ) else 0) := by
    intro r _; split_ifs <;> norm_num
  have hnn2 : ∀ r ∈ Finset.range (RF + 1), 0 ≤ (if f2B KP (y ++ (z ++ c1) ++ parT [lam, z.length, nS1 KP lam, r, y.length]) =
      true :: Z.F (2 ^ U.H lam) z then (1 : ℝ) else 0) := by
    intro r _; split_ifs <;> norm_num
  have hS1 := Finset.sum_nonneg hnn1
  have hS2 := Finset.sum_nonneg hnn2
  by_cases hs : (Iof KP Bp lam c1 c2).IsSolution y
  swap
  · rw [if_neg hs]; linarith
  rw [if_pos hs]
  obtain ⟨g1, g2, g3, g4, g5⟩ := sol_cases KP.toKit lam crs z (Bp.eval lam) hon hC y hs
  by_cases hne : (exV (mz KP.toKit lam) y).drop (U.H lam + 1) =
      U.canon crs (ppz KP.toKit lam crs z) (exT (mz KP.toKit lam) (2 ^ U.H lam) y)
  · -- the canonical sink: some `B_r` answers
    have hT : exT (mz KP.toKit lam) (2 ^ U.H lam) y = 2 ^ U.H lam := by
      rcases g5 with g5 | g5
      · exact absurd hne g5
      · exact g5
    rw [hT] at g4 hne
    obtain ⟨ha, ho⟩ := good_out KP lam crs z hon hC y ⟨g1, g2, hT, g4, hne⟩
    set r1 := (Z.F (2 ^ U.H lam) z).length
    have hmem : r1 ∈ Finset.range (RF + 1) := Finset.mem_range.2 (by omega)
    have hval : f2B KP (y ++ (z ++ c1) ++ parT [lam, z.length, nS1 KP lam, r1, y.length]) = true :: Z.F (2 ^ U.H lam) z := by
      obtain ⟨e1, e2, e3⟩ := x3B_eq KP lam z c1 y r1 y.length rfl h1
      rw [show nS1 KP lam = U.setup.numCoins (lam, KP.N.eval lam) from rfl]
      unfold f2B
      rw [e1, e2, e3, ha, ho]
      simp [r1]
    have := Finset.single_le_sum hnn2 hmem
    rw [if_pos hval] at this
    linarith
  · -- a soundness break: some `As_r` succeeds
    set r0 := (trT KP lam z y).length
    have hge : 12 ≤ r0 := by
      have hC10 := rtc_enc_ge (Cz KP.toKit lam z) (KP.G_spec _ _).1 (by rw [pH KP.toKit lam crs z hon]; exact hH1)
      simp only [r0, trT, UUSNARG.encTriple, List.length_append]
      have := encNat_len' (exT (mz KP.toKit lam) (2 ^ U.H lam) y)
      simp [encStr, List.length_flatMap]
      omega
    have hmem : r0 ∈ Finset.Icc 12 Rb := Finset.mem_Icc.2 ⟨hge, by omega⟩
    have hval : f2A KP (y ++ (crs ++ c2) ++ parT [lam, crs.length, nD2 KP lam, r0, y.length]) = trT KP lam z y := by
      obtain ⟨e1, e2, e3⟩ := x3A_eq KP lam crs c2 y r0 y.length rfl h2
      rw [show nD2 KP lam = Z.D.numCoins (2 ^ U.H lam, lam) from rfl]
      unfold f2A
      rw [e1, e2, e3, tripOf_eq KP lam crs z hon, if_pos ⟨by rw [mL_eq KP lam crs z hon, hL_eq] at *; exact g3, rfl⟩]
      rfl
    have hsucc := succS_of KP lam crs z hon y g3 g4 hne
    have := Finset.single_le_sum hnn1 hmem
    rw [if_pos (by rw [hval]; exact hsucc)] at this
    linarith


open Classical in
/-- **Pointwise, non-faultiness**: a wrong answer of a `B_r` is caught by one of the `As_r`. -/
theorem pw_nf (hC : U.Complete) (lam : ℕ) (hH1 : 1 ≤ U.H lam) (c1 c2 y : List Bool)
    (h1 : c1.length = nS1 KP lam) (h2 : c2.length = nD2 KP lam) (Rb r : ℕ)
    (hRb : (trT KP lam (Z.D.run (2 ^ U.H lam, lam) c2) y).length ≤ Rb) :
    (if ∃ w, f2B KP (y ++ (Z.D.run (2 ^ U.H lam, lam) c2 ++ c1) ++
          parT [lam, (Z.D.run (2 ^ U.H lam, lam) c2).length, nS1 KP lam, r, y.length]) = true :: w ∧
          w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) c2) then (1 : ℝ) else 0) ≤
      ∑ r' ∈ Finset.Icc 12 Rb,
        (if succS (U := U) lam (KP.N.eval lam) (U.setup.run (lam, KP.N.eval lam) c1)
            (f2A KP (y ++ (U.setup.run (lam, KP.N.eval lam) c1 ++ c2) ++
              parT [lam, (U.setup.run (lam, KP.N.eval lam) c1).length, nD2 KP lam, r', y.length]))
          then (1 : ℝ) else 0) := by
  set crs := U.setup.run (lam, KP.N.eval lam) c1
  set z := Z.D.run (2 ^ U.H lam, lam) c2
  have hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam z, crs) := honest_of KP lam _ _ ⟨c1, h1, rfl⟩ ⟨c2, h2, rfl⟩
  have hnn1 : ∀ r ∈ Finset.Icc 12 Rb, 0 ≤ (if succS (U := U) lam (KP.N.eval lam) crs
      (f2A KP (y ++ (crs ++ c2) ++ parT [lam, crs.length, nD2 KP lam, r, y.length])) then (1 : ℝ) else 0) := by
    intro r _; split_ifs <;> norm_num
  have hS1 := Finset.sum_nonneg hnn1
  by_cases hs : ∃ w, f2B KP (y ++ (z ++ c1) ++ parT [lam, z.length, nS1 KP lam, r, y.length]) = true :: w ∧
      w ≠ Z.F (2 ^ U.H lam) z
  swap
  · rw [if_neg hs]; exact hS1
  rw [if_pos hs]
  obtain ⟨w, hw, hwF⟩ := hs
  obtain ⟨e1, e2, e3⟩ := x3B_eq KP lam z c1 y r y.length rfl h1
  rw [show nS1 KP lam = U.setup.numCoins (lam, KP.N.eval lam) from rfl] at hw
  unfold f2B at hw
  rw [e1, e2, e3] at hw
  split_ifs at hw with hc
  swap
  · simp at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hacc, hhd⟩, -⟩ := hc
  have hout : outB KP (un lam, crs, z) y = true :: w := by
    have ht := (List.cons.inj hw).2
    generalize hO : outB KP (un lam, crs, z) y = O at hhd ht
    cases O with
    | nil => simp at hhd
    | cons b t => simp at hhd; simp at ht; rw [hhd, ht]
  have hsucc := nf_succ KP lam crs z hon hC y w hacc hout hwF
  obtain ⟨-, -, hT, -⟩ := (accB_true KP lam crs z hon y).1 hacc
  set r0 := (trT KP lam z y).length
  have hge : 12 ≤ r0 := by
    have hC10 := rtc_enc_ge (Cz KP.toKit lam z) (KP.G_spec _ _).1 (by rw [pH KP.toKit lam crs z hon]; exact hH1)
    simp only [r0, trT, UUSNARG.encTriple, List.length_append]
    have := encNat_len' (exT (mz KP.toKit lam) (2 ^ U.H lam) y)
    simp [encStr, List.length_flatMap]
    omega
  have hmem : r0 ∈ Finset.Icc 12 Rb := Finset.mem_Icc.2 ⟨hge, by omega⟩
  have hval : f2A KP (y ++ (crs ++ c2) ++ parT [lam, crs.length, nD2 KP lam, r0, y.length]) = trT KP lam z y := by
    obtain ⟨e1, e2, e3⟩ := x3A_eq KP lam crs c2 y r0 y.length rfl h2
    rw [show nD2 KP lam = Z.D.numCoins (2 ^ U.H lam, lam) from rfl]
    unfold f2A
    rw [e1, e2, e3, tripOf_eq KP lam crs z hon, if_pos ⟨by rw [mL_eq KP lam crs z hon, hL_eq, hT], rfl⟩]
    rfl
  have := Finset.single_le_sum hnn1 hmem
  rw [if_pos (by rw [hval]; exact hsucc)] at this
  exact this

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_avg -/
section

/-! # Corollary 4.8: averaging -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

theorem avg_mono (n : ℕ) (f g : (Fin n → Bool) → ℝ) (h : ∀ c, f c ≤ g c) : coinAvg n f ≤ coinAvg n g := by
  unfold coinAvg; exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun c _ => h c)) (by positivity)

theorem avg_add (n : ℕ) (f g : (Fin n → Bool) → ℝ) : coinAvg n (fun c => f c + g c) = coinAvg n f + coinAvg n g := by
  unfold coinAvg; rw [Finset.sum_add_distrib, add_div]

theorem avg_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → (Fin n → Bool) → ℝ) :
    coinAvg n (fun c => ∑ k ∈ s, f k c) = ∑ k ∈ s, coinAvg n (f k) := by
  unfold coinAvg; rw [Finset.sum_comm, Finset.sum_div]

theorem avg_swap (a b : ℕ) (F : (Fin a → Bool) → (Fin b → Bool) → ℝ) :
    coinAvg a (fun x => coinAvg b (fun y => F x y)) = coinAvg b (fun y => coinAvg a (fun x => F x y)) := by
  unfold coinAvg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.sum_div, div_div, mul_comm]

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (P Bp : ℕ[X])

open Classical in
/-- The success probability of a puzzle solver at difficulty `2^H`. -/
noncomputable def PrB (B : Adversary) (lam : ℕ) : ℝ :=
  coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
    B.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
      (fun y => y = true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))))

open Classical in
/-- The wrong-answer probability of a puzzle solver at difficulty `2^H`. -/
noncomputable def PrW (B : Adversary) (lam : ℕ) : ℝ :=
  coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
    B.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
      (fun y => ∃ w, y = true :: w ∧ w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))))


theorem eval_len (C : Circuit) (x : List Bool) : (C.eval x).length = C.outs.length := by simp [Circuit.eval]

section L
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
  (hC : U.Complete)
include hP hBp hC

set_option maxHeartbeats 4000000 in
attribute [local irreducible] f2A f2B Iof trT in
open Classical in
/-- **The RSVL success probability at `λ`** is at most the soundness advantages of the `As_r` plus the
success probabilities of the `B_r`. -/
theorem rsvl_le (A : Adversary) (LC LZ Rb RF : ℕ → ℕ) (lam : ℕ) (hH1 : 1 ≤ U.H lam)
    (hok : (AC KP P Bp A lam).circ.WF ∧ (AC KP P Bp A lam).circ.nIn = Elen KP P Bp lam + (AC KP P Bp A lam).coins)
    (hLC : ∀ c1 : List Bool, c1.length = nS1 KP lam → (U.setup.run (lam, KP.N.eval lam) c1).length ≤ LC lam)
    (hLZ : ∀ c2 : List Bool, c2.length = nD2 KP lam → (Z.D.run (2 ^ U.H lam, lam) c2).length ≤ LZ lam)
    (hRb : ∀ c2 y : List Bool, c2.length = nD2 KP lam → y.length = (AC KP P Bp A lam).circ.outs.length →
      (trT KP lam (Z.D.run (2 ^ U.H lam, lam) c2) y).length ≤ Rb lam)
    (hRF : ∀ c2 : List Bool, c2.length = nD2 KP lam →
      (Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) c2)).length ≤ RF lam) :
    coinAvg ((DR KP P Bp).numCoins lam) (fun c => A.prob lam ((DR KP P Bp).run lam (List.ofFn c))
      (fun y => ∃ I : RSVLInstance, (DR KP P Bp).run lam (List.ofFn c) = I.enc ∧ I.IsSolution y)) ≤
    ∑ r ∈ Finset.Icc 12 (Rb lam), U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r) lam +
      ∑ r ∈ Finset.range (RF lam + 1), PrB (Z := Z) (U := U) (BsAdv KP P Bp A LZ RF r) lam := by
  rw [rsvl_nf KP P Bp hP hBp A lam hok.2]
  set kA := (AC KP P Bp A lam).coins
  set rA := (AC KP P Bp A lam).circ.outs.length
  -- the soundness advantages in normal form
  have hA : ∀ r ∈ Finset.Icc 12 (Rb lam), U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r) lam =
      coinAvg (nS1 KP lam) (fun c1 => coinAvg (nD2 KP lam) (fun c2 => coinAvg kA (fun cA =>
        if succS (U := U) lam (KP.N.eval lam) (U.setup.run (lam, KP.N.eval lam) (List.ofFn c1))
          (f2A KP ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA) ++
            (U.setup.run (lam, KP.N.eval lam) (List.ofFn c1) ++ List.ofFn c2) ++
            parT [lam, (U.setup.run (lam, KP.N.eval lam) (List.ofFn c1)).length, nD2 KP lam, r, rA]))
        then 1 else 0))) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
    unfold UUSNARG.soundAdv
    apply coinAvg_congr; intro c1
    exact As_nf KP P Bp hP hBp A LC Rb r lam (List.ofFn c1) (by rw [List.length_ofFn]; try rfl)
      ⟨hok.1, hok.2, hr1, hr2, hLC _ (by rw [List.length_ofFn]; try rfl)⟩ _
  have hB : ∀ r ∈ Finset.range (RF lam + 1), PrB (Z := Z) (U := U) (BsAdv KP P Bp A LZ RF r) lam =
      coinAvg (nS1 KP lam) (fun c1 => coinAvg (nD2 KP lam) (fun c2 => coinAvg kA (fun cA =>
        if f2B KP ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA) ++
            (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2) ++ List.ofFn c1) ++
            parT [lam, (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2)).length, nS1 KP lam, r, rA]) =
          true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2))
        then 1 else 0))) := by
    intro r hr
    have hr' : r ≤ RF lam := by simpa [Nat.lt_succ_iff] using hr
    unfold PrB
    rw [show Z.D.numCoins (2 ^ U.H lam, lam) = nD2 KP lam from rfl]
    rw [coinAvg_congr _ _ (fun c2 => coinAvg (nS1 KP lam) (fun c1 => coinAvg kA (fun cA =>
        if f2B KP ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA) ++
            (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2) ++ List.ofFn c1) ++
            parT [lam, (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2)).length, nS1 KP lam, r, rA]) =
          true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2))
        then 1 else 0)))]
    · exact avg_swap _ _ _
    · intro c2
      refine (Bs_nf KP P Bp hP hBp A LZ RF r lam (List.ofFn c2) (by rw [List.length_ofFn]; try rfl)
        ⟨hok.1, hok.2, hr', hLZ _ (by rw [List.length_ofFn]; try rfl)⟩
        (fun y => y = true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2)))).trans ?_
      apply coinAvg_congr; intro c1; apply coinAvg_congr; intro cA
      congr
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB]
  simp only [← avg_sum, ← avg_add]
  apply avg_mono; intro c1; apply avg_mono; intro c2; apply avg_mono; intro cA
  have hy : ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA)).length = rA :=
    eval_len _ _
  have := pw_main KP Bp hC lam hH1 (List.ofFn c1) (List.ofFn c2)
    ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA))
    (by rw [List.length_ofFn]; try rfl) (by rw [List.length_ofFn]; try rfl) (Rb lam) (RF lam)
    (hRb _ _ (by rw [List.length_ofFn]; try rfl) hy) (hRF _ (by rw [List.length_ofFn]; try rfl))
  rw [hy] at this
  exact this

end L


theorem avg_nonneg (n : ℕ) (f : (Fin n → Bool) → ℝ) (h : ∀ c, 0 ≤ f c) : 0 ≤ coinAvg n f := by
  unfold coinAvg; exact div_nonneg (Finset.sum_nonneg (fun c _ => h c)) (by positivity)

open Classical in
theorem pc_prob_nonneg (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) : 0 ≤ B.prob x E := by
  unfold ProbCircuit.prob
  apply avg_nonneg; intro c
  try dsimp only
  split
  · split_ifs <;> norm_num
  · exact le_rfl

open Classical in
theorem trivPC_prob (x : List Bool) (E : List Bool → Prop) (hE : ¬ E []) : trivPC.prob x E = 0 := by
  unfold ProbCircuit.prob coinAvg
  apply div_eq_zero_iff.2; left
  apply Finset.sum_eq_zero; intro c _
  unfold ProbCircuit.out trivPC
  split_ifs with h
  · simp only [Circuit.eval, List.map_nil, List.foldl_nil]
    rw [if_neg hE]
  · rfl

section L2
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
  (hC : U.Complete)
include hP hBp hC

set_option maxHeartbeats 4000000 in
attribute [local irreducible] f2A f2B Iof trT in
open Classical in
/-- **Non-faultiness**: each `B_r` answers wrongly with probability at most the soundness advantages. -/
theorem nf_le (A : Adversary) (LC LZ Rb RF : ℕ → ℕ) (lam : ℕ) (hH1 : 1 ≤ U.H lam) (r : ℕ)
    (hLC : ∀ c1 : List Bool, c1.length = nS1 KP lam → (U.setup.run (lam, KP.N.eval lam) c1).length ≤ LC lam)
    (hLZ : ∀ c2 : List Bool, c2.length = nD2 KP lam → (Z.D.run (2 ^ U.H lam, lam) c2).length ≤ LZ lam)
    (hRb : ∀ c2 y : List Bool, c2.length = nD2 KP lam → y.length = (AC KP P Bp A lam).circ.outs.length →
      (trT KP lam (Z.D.run (2 ^ U.H lam, lam) c2) y).length ≤ Rb lam) :
    PrW (Z := Z) (U := U) (BsAdv KP P Bp A LZ RF r) lam ≤
      ∑ r' ∈ Finset.Icc 12 (Rb lam), U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r') lam := by
  have hnn : 0 ≤ ∑ r' ∈ Finset.Icc 12 (Rb lam), U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r') lam := by
    apply Finset.sum_nonneg; intro r' _
    unfold UUSNARG.soundAdv
    exact avg_nonneg _ _ (fun c => pc_prob_nonneg _ _ _)
  by_cases hcond : (AC KP P Bp A lam).circ.WF ∧ (AC KP P Bp A lam).circ.nIn = Elen KP P Bp lam + (AC KP P Bp A lam).coins ∧
      r ≤ RF lam
  swap
  · have h0 : PrW (Z := Z) (U := U) (BsAdv KP P Bp A LZ RF r) lam = 0 := by
      unfold PrW coinAvg
      apply div_eq_zero_iff.2; left
      apply Finset.sum_eq_zero; intro c _
      unfold Adversary.prob
      have : BsAdv KP P Bp A LZ RF r lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)).length = trivPC := by
        unfold BsAdv; rw [if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩)]
      rw [this]
      exact trivPC_prob _ _ (by simp)
    rw [h0]; exact hnn
  set kA := (AC KP P Bp A lam).coins
  set rA := (AC KP P Bp A lam).circ.outs.length
  have hA : ∀ r' ∈ Finset.Icc 12 (Rb lam), U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r') lam =
      coinAvg (nS1 KP lam) (fun c1 => coinAvg (nD2 KP lam) (fun c2 => coinAvg kA (fun cA =>
        if succS (U := U) lam (KP.N.eval lam) (U.setup.run (lam, KP.N.eval lam) (List.ofFn c1))
          (f2A KP ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA) ++
            (U.setup.run (lam, KP.N.eval lam) (List.ofFn c1) ++ List.ofFn c2) ++
            parT [lam, (U.setup.run (lam, KP.N.eval lam) (List.ofFn c1)).length, nD2 KP lam, r', rA]))
        then 1 else 0))) := by
    intro r' hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
    unfold UUSNARG.soundAdv
    apply coinAvg_congr; intro c1
    exact As_nf KP P Bp hP hBp A LC Rb r' lam (List.ofFn c1) (by rw [List.length_ofFn]; try rfl)
      ⟨hcond.1, hcond.2.1, hr1, hr2, hLC _ (by rw [List.length_ofFn]; try rfl)⟩ _
  have hW : PrW (Z := Z) (U := U) (BsAdv KP P Bp A LZ RF r) lam =
      coinAvg (nS1 KP lam) (fun c1 => coinAvg (nD2 KP lam) (fun c2 => coinAvg kA (fun cA =>
        if ∃ w, f2B KP ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA) ++
            (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2) ++ List.ofFn c1) ++
            parT [lam, (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2)).length, nS1 KP lam, r, rA]) = true :: w ∧
          w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2))
        then 1 else 0))) := by
    unfold PrW
    rw [show Z.D.numCoins (2 ^ U.H lam, lam) = nD2 KP lam from rfl]
    refine (coinAvg_congr _ _ (fun c2 => coinAvg (nS1 KP lam) (fun c1 => coinAvg kA (fun cA =>
        if ∃ w, f2B KP ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA) ++
            (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2) ++ List.ofFn c1) ++
            parT [lam, (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2)).length, nS1 KP lam, r, rA]) = true :: w ∧
          w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2))
        then 1 else 0))) ?_).trans (avg_swap _ _ _)
    intro c2
    refine (Bs_nf KP P Bp hP hBp A LZ RF r lam (List.ofFn c2) (by rw [List.length_ofFn]; try rfl)
      ⟨hcond.1, hcond.2.1, hcond.2.2, hLZ _ (by rw [List.length_ofFn]; try rfl)⟩
      (fun y => ∃ w, y = true :: w ∧ w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c2)))).trans ?_
    apply coinAvg_congr; intro c1; apply coinAvg_congr; intro cA
    congr
  rw [hW, Finset.sum_congr rfl hA]
  simp only [← avg_sum]
  apply avg_mono; intro c1; apply avg_mono; intro c2; apply avg_mono; intro cA
  have hy : ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA)).length = rA :=
    eval_len _ _
  have := pw_nf KP hC lam hH1 (List.ofFn c1) (List.ofFn c2)
    ((AC KP P Bp A lam).circ.eval ((Iof KP Bp lam (List.ofFn c1) (List.ofFn c2)).enc ++ List.ofFn cA))
    (by rw [List.length_ofFn]; try rfl) (by rw [List.length_ofFn]; try rfl) (Rb lam) r
    (hRb _ _ (by rw [List.length_ofFn]; try rfl) hy)
  rw [hy] at this
  exact this

end L2

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_l42 -/
section

/-! # Corollary 4.8: applying Lemma 4.2 to the soundness adversaries -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (P Bp : ℕ[X])

theorem f2A_triple (lam : ℕ) (crs cD y : List Bool) (r rA : ℕ) (hy : y.length = rA)
    (hcD : cD.length = Z.D.numCoins (2 ^ U.H lam, lam))
    (hon : U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam (Z.D.run (2 ^ U.H lam, lam) cD), crs)) :
    ∃ C t st, f2A KP (y ++ (crs ++ cD) ++ parT [lam, crs.length, Z.D.numCoins (2 ^ U.H lam, lam), r, rA]) =
      UUSNARG.encTriple C t st ∧ t ≤ 2 ^ U.H lam := by
  obtain ⟨e1, e2, e3⟩ := x3A_eq KP lam crs cD y r rA hy hcD
  unfold f2A
  rw [e1, e2, e3]
  split_ifs with h
  · rw [tripOf_eq KP lam crs _ hon]
    refine ⟨_, _, _, rfl, ?_⟩
    have := h.1; rw [mL_eq KP lam crs _ hon, hL_eq] at this; exact this
  · obtain ⟨C, st, hd⟩ := dummyT_triple (un r).length
    exact ⟨C, 0, st, hd, Nat.zero_le _⟩

section B
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp

set_option maxHeartbeats 4000000 in
attribute [local irreducible] f1A f2A Iof in
/-- **The soundness adversaries output `⊥` or a triple with `t ≤ 2^H`.** -/
theorem As_bot (A : Adversary) (LC Rb : ℕ → ℕ) (r : ℕ) :
    U.BotOrTimeBounded KP.N (fun lam => 2 ^ U.H lam) (AsAdv KP P Bp A LC Rb r) := by
  intro lam crs hcrs c y hout
  obtain ⟨c1, h1, rfl⟩ := hcrs
  unfold AsAdv at hout
  split_ifs at hout with hcond
  swap
  · left
    unfold ProbCircuit.out trivPC at hout
    split_ifs at hout
    · simp [Circuit.eval] at hout; exact hout
  right
  have hon0 : ∀ own : List Bool, own.length = nD2 KP lam →
      U.Honest (lam, KP.N.eval lam, Cz KP.toKit lam (Z.D.run (2 ^ U.H lam, lam) own), U.setup.run (lam, KP.N.eval lam) c1) :=
    fun own ho => honest_c12 KP P Bp hP hBp lam c1 own h1 ho
  have hlen0 : ∀ own : List Bool, own.length = nD2 KP lam →
      (instz KP.toKit lam (U.setup.run (lam, KP.N.eval lam) c1) (Z.D.run (2 ^ U.H lam, lam) own) (Bp.eval lam)).enc.length =
        Elen KP P Bp lam :=
    fun own ho => enc_len_fixed KP P Bp hP hBp lam c1 own h1 ho
  have hcl : (List.ofFn c).length = nD2 KP lam + (AC KP P Bp A lam).coins := by
    rw [List.length_ofFn]; unfold AsAdv; rw [if_pos hcond]; rfl
  have hy : y = (pipeK (f1A_poly KP Bp) (f2A_poly KP) (AC KP P Bp A lam).circ
      ((U.setup.run (lam, KP.N.eval lam) c1).length + nD2 KP lam) (Elen KP P Bp lam) (AC KP P Bp A lam).coins
      (AC KP P Bp A lam).circ.outs.length r (parT [lam, (U.setup.run (lam, KP.N.eval lam) c1).length, nD2 KP lam])
      (parT [lam, (U.setup.run (lam, KP.N.eval lam) c1).length, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length])).eval
      (U.setup.run (lam, KP.N.eval lam) c1 ++ List.ofFn c) := by
    unfold ProbCircuit.out pipeP at hout
    split_ifs at hout
    exact (Option.some.inj hout).symm
  generalize List.ofFn c = cl at hy hcl
  rw [hy]
  generalize U.setup.run (lam, KP.N.eval lam) c1 = crs at *
  obtain ⟨cp, hcp⟩ := pipe_spec (f1A_poly KP Bp) (f2A_poly KP)
  obtain ⟨k1, k2, k3, k4, k5⟩ := hcp (AC KP P Bp A lam).circ (crs.length + nD2 KP lam) (Elen KP P Bp lam)
    (AC KP P Bp A lam).coins (AC KP P Bp A lam).circ.outs.length r (parT [lam, crs.length, nD2 KP lam])
    (parT [lam, crs.length, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length]) hcond.1 hcond.2.1 rfl
  set own := cl.take (nD2 KP lam) with hown_def
  set cA := cl.drop (nD2 KP lam) with hcA_def
  have hown : own.length = nD2 KP lam := by rw [hown_def, List.length_take]; omega
  have hcA : cA.length = (AC KP P Bp A lam).coins := by rw [hcA_def, List.length_drop]; omega
  have hsplit : crs ++ cl = (crs ++ own) ++ cA := by
    rw [hown_def, hcA_def, List.append_assoc, List.take_append_drop]
  have hon := hon0 own hown
  have hl1 : (f1A KP Bp (crs ++ own ++ parT [lam, crs.length, nD2 KP lam])).length = Elen KP P Bp lam := by
    have e := f1A_eq KP Bp lam crs own hown hon
    rw [show nD2 KP lam = Z.D.numCoins (2 ^ U.H lam, lam) from rfl, e]; exact hlen0 own hown
  have hf := (fld5 ((AC KP P Bp A lam).circ.eval (f1A KP Bp (crs ++ own ++ parT [lam, crs.length, nD2 KP lam]) ++ cA) ++
    (crs ++ own)) lam crs.length (nD2 KP lam) r (AC KP P Bp A lam).circ.outs.length).2.2.2.1
  have hl2 : (f2A KP ((AC KP P Bp A lam).circ.eval (f1A KP Bp (crs ++ own ++ parT [lam, crs.length, nD2 KP lam]) ++ cA) ++
      (crs ++ own) ++ parT [lam, crs.length, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length])).length = r := by
    rw [f2A_len KP _ (by rw [hf]; exact hcond.2.2.1), hf]
  rw [hsplit, k5 (crs ++ own) cA (by simp [hown]) hcA hl1 hl2]
  exact f2A_triple KP lam crs own _ r (AC KP P Bp A lam).circ.outs.length (eval_len _ _) hown hon

end B


/-! ### Sizes -/

theorem outs_le_size (C : Circuit) (h : C.WF) : C.outs.length ≤ C.size := by
  have hsub : C.outs.toFinset ⊆ Finset.range C.size := by
    intro o ho; rw [List.mem_toFinset] at ho; rw [Finset.mem_range]; unfold Circuit.size; exact h.2.1 o ho
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup h.2.2, Finset.card_range] at this

theorem parT_len (fs : List ℕ) : (parT fs).length = (fs.map (fun a => 2 * a + 1)).sum := by
  unfold parT; rw [List.length_reverse, List.length_flatMap]
  congr 1; apply List.map_congr_left; intro a _; simp [encStr, un, List.length_flatMap]; ring

/-- Arithmetic for size bounds: `s0 + a^c ≤ X^((M+6)c + M + 1)` when `s0 ≤ X^M` and `a ≤ 40 X^M`. -/
theorem size_arith (X M c s0 a : ℕ) (hX : 2 ≤ X) (hs : s0 ≤ X ^ M) (ha : a ≤ 40 * X ^ M) :
    s0 + a ^ c ≤ X ^ ((M + 6) * c + M + 1) := by
  have h6 : 40 ≤ X ^ 6 := by
    calc 40 ≤ 2 ^ 6 := by norm_num
      _ ≤ X ^ 6 := Nat.pow_le_pow_left hX 6
  have ha' : a ≤ X ^ (M + 6) := by
    rw [pow_add]; calc a ≤ 40 * X ^ M := ha
      _ ≤ X ^ 6 * X ^ M := Nat.mul_le_mul_right _ h6
      _ = X ^ M * X ^ 6 := by ring
  have h1 : a ^ c ≤ X ^ ((M + 6) * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left ha' c
  have h2 : X ^ M ≤ X ^ ((M + 6) * c + M) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : X ^ ((M + 6) * c) ≤ X ^ ((M + 6) * c + M) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 * X ^ ((M + 6) * c + M) ≤ X ^ ((M + 6) * c + M + 1) := two_pw X _ hX
  omega


theorem trivPC_ok (b : ℝ) (hb : 0 ≤ b) : trivPC.circ.WF ∧ (trivPC.circ.size : ℝ) ≤ b :=
  ⟨⟨fun k hk => by simp [trivPC] at hk, fun o ho => by simp [trivPC] at ho, List.nodup_nil⟩,
    by simp [trivPC, Circuit.size]; exact hb⟩

/-- **The `As_r` have polynomial size, uniformly in `r`.** -/
theorem As_size (A : Adversary) (LC Rb : ℕ → ℕ) (M : ℕ) (hM3 : 3 ≤ M)
    (hM : ∀ lam, LC lam ≤ (lam + 2) ^ M ∧ Rb lam ≤ (lam + 2) ^ M ∧ nD2 KP lam ≤ (lam + 2) ^ M ∧
      Elen KP P Bp lam ≤ (lam + 2) ^ M ∧ lam ≤ (lam + 2) ^ M ∧
      ((AC KP P Bp A lam).circ.WF → (AC KP P Bp A lam).circ.size ≤ (lam + 2) ^ M)) :
    ∃ cs : ℕ, ∀ r, (AsAdv KP P Bp A LC Rb r).SizeLE (fun lam => ((lam : ℝ) + 2) ^ cs) := by
  obtain ⟨cp, hcp⟩ := pipe_spec (f1A_poly KP Bp) (f2A_poly KP)
  refine ⟨(M + 6) * cp + M + 1, fun r lam ℓ => ?_⟩
  unfold AsAdv
  split_ifs with hcond
  · obtain ⟨g1, -, -, g4, -⟩ := hcp (AC KP P Bp A lam).circ (ℓ + nD2 KP lam) (Elen KP P Bp lam)
      (AC KP P Bp A lam).coins (AC KP P Bp A lam).circ.outs.length r (parT [lam, ℓ, nD2 KP lam])
      (parT [lam, ℓ, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length]) hcond.1 hcond.2.1 rfl
    refine ⟨g1, ?_⟩
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM lam
    have hs := m6 hcond.1
    have hk : (AC KP P Bp A lam).coins ≤ (AC KP P Bp A lam).circ.size := by
      have := hcond.2.1; unfold Circuit.size; omega
    have ho := outs_le_size _ hcond.1
    have hl := hcond.2.2.2.2
    have hr := hcond.2.2.2.1
    have hX : (2 : ℕ) ^ 3 ≤ (lam + 2) ^ M :=
      (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) hM3)
    have hT1 := parT_len [lam, ℓ, nD2 KP lam]
    have hT2 := parT_len [lam, ℓ, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hT1 hT2
    have key := size_arith (lam + 2) M cp (AC KP P Bp A lam).circ.size (ℓ + nD2 KP lam + (AC KP P Bp A lam).coins +
      Elen KP P Bp lam + (AC KP P Bp A lam).circ.outs.length + r + (parT [lam, ℓ, nD2 KP lam]).length +
      (parT [lam, ℓ, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length]).length + 2) (by omega) hs (by omega)
    have := g4.trans key
    have : ((pipeP (f1A_poly KP Bp) (f2A_poly KP) (AC KP P Bp A lam) ℓ (nD2 KP lam) (Elen KP P Bp lam) r
      (parT [lam, ℓ, nD2 KP lam]) (parT [lam, ℓ, nD2 KP lam, r, (AC KP P Bp A lam).circ.outs.length])).circ.size : ℝ) ≤
        (((lam + 2) ^ ((M + 6) * cp + M + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  · exact trivPC_ok _ (by positivity)

/-- **The `B_r` have polynomial size, uniformly in `r`.** -/
theorem Bs_size (A : Adversary) (LZ RF : ℕ → ℕ) (M : ℕ) (hM3 : 3 ≤ M)
    (hM : ∀ lam, LZ lam ≤ (lam + 2) ^ M ∧ RF lam ≤ (lam + 2) ^ M ∧ nS1 KP lam ≤ (lam + 2) ^ M ∧
      Elen KP P Bp lam ≤ (lam + 2) ^ M ∧ lam ≤ (lam + 2) ^ M ∧
      ((AC KP P Bp A lam).circ.WF → (AC KP P Bp A lam).circ.size ≤ (lam + 2) ^ M)) :
    ∃ cs : ℕ, ∀ r, (BsAdv KP P Bp A LZ RF r).SizeLE (fun lam => ((lam : ℝ) + 2) ^ cs) := by
  obtain ⟨cp, hcp⟩ := pipe_spec (f1B_poly KP Bp) (f2B_poly KP)
  refine ⟨(M + 6) * cp + M + 1, fun r lam ℓ => ?_⟩
  unfold BsAdv
  split_ifs with hcond
  · obtain ⟨g1, -, -, g4, -⟩ := hcp (AC KP P Bp A lam).circ (ℓ + nS1 KP lam) (Elen KP P Bp lam)
      (AC KP P Bp A lam).coins (AC KP P Bp A lam).circ.outs.length (r + 1) (parT [lam, ℓ, nS1 KP lam])
      (parT [lam, ℓ, nS1 KP lam, r, (AC KP P Bp A lam).circ.outs.length]) hcond.1 hcond.2.1 rfl
    refine ⟨g1, ?_⟩
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM lam
    have hs := m6 hcond.1
    have hk : (AC KP P Bp A lam).coins ≤ (AC KP P Bp A lam).circ.size := by
      have := hcond.2.1; unfold Circuit.size; omega
    have ho := outs_le_size _ hcond.1
    have hl := hcond.2.2.2
    have hr := hcond.2.2.1
    have hX : (2 : ℕ) ^ 3 ≤ (lam + 2) ^ M :=
      (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) hM3)
    have hT1 := parT_len [lam, ℓ, nS1 KP lam]
    have hT2 := parT_len [lam, ℓ, nS1 KP lam, r, (AC KP P Bp A lam).circ.outs.length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hT1 hT2
    have key := size_arith (lam + 2) M cp (AC KP P Bp A lam).circ.size (ℓ + nS1 KP lam + (AC KP P Bp A lam).coins +
      Elen KP P Bp lam + (AC KP P Bp A lam).circ.outs.length + (r + 1) + (parT [lam, ℓ, nS1 KP lam]).length +
      (parT [lam, ℓ, nS1 KP lam, r, (AC KP P Bp A lam).circ.outs.length]).length + 2) (by omega) hs (by omega)
    have := g4.trans key
    have : ((pipeP (f1B_poly KP Bp) (f2B_poly KP) (AC KP P Bp A lam) ℓ (nS1 KP lam) (Elen KP P Bp lam) (r + 1)
      (parT [lam, ℓ, nS1 KP lam]) (parT [lam, ℓ, nS1 KP lam, r, (AC KP P Bp A lam).circ.outs.length])).circ.size : ℝ) ≤
        (((lam + 2) ^ ((M + 6) * cp + M + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  · exact trivPC_ok _ (by positivity)


/-! ### Soundness advantages are negligible -/

theorem size_glue (X Y cs b k : ℕ) (hX : 2 ≤ X) (hY : 1 ≤ Y) (n : ℕ) (hn : n ≤ X ^ b) :
    X ^ cs + (Y + 2) * (X + n) ^ k ≤ X ^ (cs + (b + 2) * k + 2) * Y := by
  have e1 : X + n ≤ X ^ (b + 2) := by
    have a1 : X ≤ X ^ (b + 1) := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : X ^ b ≤ X ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : 2 * X ^ (b + 1) ≤ X ^ (b + 2) := two_pw X (b + 1) hX
    omega
  have e2 : (X + n) ^ k ≤ X ^ ((b + 2) * k) := by rw [pow_mul]; exact Nat.pow_le_pow_left e1 k
  set Mx := cs + (b + 2) * k
  have e3 : X ^ cs ≤ X ^ Mx := Nat.pow_le_pow_right (by omega) (by omega)
  have e4 : X ^ ((b + 2) * k) ≤ X ^ Mx := Nat.pow_le_pow_right (by omega) (by omega)
  have e5 : 4 * X ^ Mx ≤ X ^ (Mx + 2) := by
    have e : X ^ (Mx + 2) = X ^ Mx * X ^ 2 := by rw [← pow_add]
    have : 4 ≤ X ^ 2 := by nlinarith
    rw [e]
    calc 4 * X ^ Mx = X ^ Mx * 4 := by ring
      _ ≤ X ^ Mx * X ^ 2 := Nat.mul_le_mul_left _ this
  calc X ^ cs + (Y + 2) * (X + n) ^ k ≤ X ^ Mx * Y + 3 * Y * X ^ Mx := by
        have : (Y + 2) * (X + n) ^ k ≤ 3 * Y * X ^ Mx :=
          Nat.mul_le_mul (by omega) (e2.trans e4)
        have : X ^ cs ≤ X ^ Mx * Y := e3.trans (Nat.le_mul_of_pos_right _ (by omega))
        omega
    _ = 4 * X ^ Mx * Y := by ring
    _ ≤ X ^ (Mx + 2) * Y := Nat.mul_le_mul_right _ e5

section D
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp

open Classical in
/-- **Every soundness advantage is below one negligible function.** -/
theorem sound_le (hU : U.IsUUSNARG)
    (hUniq : ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, Negligible δ ∧
      U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N)
    (A : Adversary) (LC Rb : ℕ → ℕ) (cs : ℕ)
    (hsz : ∀ r, (AsAdv KP P Bp A LC Rb r).SizeLE (fun lam => ((lam : ℝ) + 2) ^ cs)) :
    ∃ δU : ℕ → ℝ, Negligible δU ∧ ∀ r lam, U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r) lam ≤ δU lam := by
  obtain ⟨k, hk⟩ := lemma_4_2 U hU
  obtain ⟨b, hb⟩ := poly_bound KP.N
  obtain ⟨δU, hδ, hSU⟩ := hUniq KP.N (cs + (b + 2) * k + 2)
  refine ⟨δU, hδ, fun r lam => ?_⟩
  obtain ⟨A', hA's, hA'a⟩ := hk KP.N (fun lam => 2 ^ U.H lam) (fun lam => ((lam : ℝ) + 2) ^ cs)
    (fun lam => U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r) lam) (AsAdv KP P Bp A LC Rb r) (hsz r)
    (As_bot KP P Bp hP hBp A LC Rb r) lam le_rfl
  let A3 : Adversary := fun l ℓ => if l = lam then A' l ℓ else trivPC
  have hA3 : A3.SizeLE (fun l => ((l : ℝ) + 2) ^ (cs + (b + 2) * k + 2) * 2 ^ U.H l) := by
    intro l ℓ
    by_cases hl : l = lam
    · subst hl
      simp only [A3, if_true]
      obtain ⟨w1, w2⟩ := hA's ℓ
      refine ⟨w1, w2.trans ?_⟩
      have hg := size_glue (l + 2) (2 ^ U.H l) cs b k (by omega) (Nat.one_le_two_pow) (KP.N.eval l) (hb l)
      have hc := (Nat.cast_le (α := ℝ)).2 hg
      push_cast at hc ⊢
      have e : ((l : ℝ) + (↑(Polynomial.eval l KP.N) : ℝ) + 2) = (((l : ℝ) + 2) + (↑(Polynomial.eval l KP.N) : ℝ)) := by ring
      rw [e]
      exact hc
    · simp only [A3, if_neg hl]
      exact trivPC_ok _ (by positivity)
  have heq : U.uniqAdv KP.N A3 lam = U.uniqAdv KP.N A' lam := by
    unfold UUSNARG.uniqAdv Adversary.prob
    simp only [A3, if_true]
  calc U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r) lam ≤ U.uniqAdv KP.N A' lam := hA'a
    _ = U.uniqAdv KP.N A3 lam := heq.symm
    _ ≤ δU lam := hSU A3 hA3 lam

end D

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_negl -/
section

/-! # Negligible functions: sums and polynomial multiples -/

namespace PPADSIS.SubexpSIS.R4
open PPADSIS.SubexpSIS

theorem negl_add {δ δ' : ℕ → ℝ} (h : Negligible δ) (h' : Negligible δ') : Negligible (fun l => δ l + δ' l) := by
  refine ⟨fun l => add_nonneg (h.1 l) (h'.1 l), fun c hc => ?_⟩
  obtain ⟨l1, h1⟩ := h.2 (c + 1) (by linarith)
  obtain ⟨l2, h2⟩ := h'.2 (c + 1) (by linarith)
  refine ⟨l1 + l2 + 2, fun l hl => ?_⟩
  have hlpos : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  have a := h1 l (by omega); have b := h2 l (by omega)
  have e : (l : ℝ) ^ (-c) = (l : ℝ) * (l : ℝ) ^ (-(c + 1)) := by
    rw [show -c = 1 + -(c + 1) by ring, Real.rpow_add (by linarith), Real.rpow_one]
  have hp : 0 ≤ (l : ℝ) ^ (-(c + 1)) := Real.rpow_nonneg (by linarith) _
  rw [e]; nlinarith

theorem negl_mul_poly {δ : ℕ → ℝ} (h : Negligible δ) (q : ℕ → ℝ) (hq0 : ∀ l, 0 ≤ q l) (d : ℕ)
    (hq : ∀ l, q l ≤ ((l : ℝ) + 2) ^ d) : Negligible (fun l => q l * δ l) := by
  refine ⟨fun l => mul_nonneg (hq0 l) (h.1 l), fun c hc => ?_⟩
  obtain ⟨l1, h1⟩ := h.2 (c + d + 1) (by linarith)
  refine ⟨l1 + 2 ^ d + 2, fun l hl => ?_⟩
  have h2d := Nat.one_le_two_pow (n := d)
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  have hlpos : (0 : ℝ) < l := by linarith
  have hd : ((l : ℝ) + 2) ^ d ≤ (l : ℝ) ^ (d + 1) := by
    have a1 : (l : ℝ) + 2 ≤ 2 * l := by linarith
    have a2 : ((2 : ℝ) ^ d) ≤ l := by exact_mod_cast (show 2 ^ d ≤ l by omega)
    calc ((l : ℝ) + 2) ^ d ≤ (2 * (l : ℝ)) ^ d := pow_le_pow_left₀ (by linarith) a1 d
      _ = 2 ^ d * (l : ℝ) ^ d := by rw [mul_pow]
      _ ≤ (l : ℝ) * (l : ℝ) ^ d := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = (l : ℝ) ^ (d + 1) := by ring
  have hδ := h1 l (by omega)
  have e : (l : ℝ) ^ (-c) = (l : ℝ) ^ ((d : ℝ) + 1) * (l : ℝ) ^ (-(c + d + 1)) := by
    rw [← Real.rpow_add hlpos]; congr 1; ring
  rw [e]
  have e2 : (l : ℝ) ^ ((d : ℝ) + 1) = (l : ℝ) ^ (d + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [e2]
  exact mul_le_mul ((hq l).trans hd) hδ (h.1 l) (by positivity)

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_rsvl -/
section

/-! # Corollary 4.8: `RSVL[U, F, D]` is a hard distribution -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

variable {U : UUSNARG} {Z : TreePuzzle} (KP : KitP U Z) (P Bp : ℕ[X])

theorem size_exT (m H : ℕ) (y : List Bool) : Nat.size (exT m (2 ^ H) y) ≤ y.length + H + 1 := by
  unfold exT
  split_ifs
  · have h := Concrete.valBE_lt (y.tail.drop m)
    have : Nat.size (valBE (y.tail.drop m)) ≤ (y.tail.drop m).length := Nat.size_le.2 h
    simp at this ⊢; omega
  · rw [Nat.size_pow]; omega

theorem exV_len (m : ℕ) (y : List Bool) : (exV m y).length ≤ y.length := by
  unfold exV; split_ifs <;> simp

theorem trT_len (lam : ℕ) (z y : List Bool) :
    (trT KP lam z y).length ≤ (Cz KP.toKit lam z).enc.length + 4 * y.length + 2 * U.H lam + 4 := by
  unfold trT UUSNARG.encTriple
  simp only [List.length_append]
  have h1 := encNat_len' (exT (mz KP.toKit lam) (2 ^ U.H lam) y)
  have h2 := size_exT (mz KP.toKit lam) (U.H lam) y
  have h3 : (encStr ((exV (mz KP.toKit lam) y).drop (U.H lam + 1))).length ≤ 2 * y.length + 1 := by
    have := exV_len (mz KP.toKit lam) y
    simp [encStr, List.length_flatMap]; omega
  omega


section H
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp

theorem run_len (lam : ℕ) (c : List Bool) (hc : c.length = P.eval lam) :
    ((DR KP P Bp).run lam c).length = Elen KP P Bp lam := by
  rw [run_eq KP P hP Bp lam c hc]
  have h1 : (coinS (nS1 KP lam) c).length = nS1 KP lam := by
    unfold coinS; rw [List.length_take]; have := hP lam; omega
  have h2 : (coinD (nS1 KP lam) (nD2 KP lam) c).length = nD2 KP lam := by
    unfold coinD; rw [List.length_take, List.length_drop]; have := hP lam; omega
  exact enc_len_fixed KP P Bp hP hBp lam _ _ h1 h2

open Classical in
/-- If `A`'s circuit does not read descriptions of length `Elen λ` with its coins, it never succeeds. -/
theorem rsvl_fail (A : Adversary) (lam : ℕ)
    (hno : ¬ (AC KP P Bp A lam).circ.nIn = Elen KP P Bp lam + (AC KP P Bp A lam).coins) :
    coinAvg ((DR KP P Bp).numCoins lam) (fun c => A.prob lam ((DR KP P Bp).run lam (List.ofFn c))
      (fun y => ∃ I : RSVLInstance, (DR KP P Bp).run lam (List.ofFn c) = I.enc ∧ I.IsSolution y)) = 0 := by
  have hN : (DR KP P Bp).numCoins lam = P.eval lam := by
    show P.eval (unary lam).length = P.eval lam; simp [unary]
  unfold coinAvg
  apply div_eq_zero_iff.2; left
  apply Finset.sum_eq_zero; intro c _
  have hl := run_len KP P Bp hP hBp lam (List.ofFn c) (by rw [List.length_ofFn]; exact hN)
  unfold Adversary.prob
  rw [hl]
  exact prob_fail _ _ _ (by rw [hl]; exact hno)

end H


theorem pw_le (X i M : ℕ) (hX : 2 ≤ X) (h : i ≤ M) : X ^ i ≤ X ^ M := Nat.pow_le_pow_right (by omega) h

section MainH
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp

set_option maxHeartbeats 8000000 in
open Classical in
/-- **`RSVL[U, F, D]` is hard against polynomial-size adversaries.** -/
theorem rsvl_hardness (hU : U.IsUUSNARG)
    (hUniq : ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, Negligible δ ∧
      U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N)
    (hHard : ∀ A : Adversary, A.PolySize →
      (∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ lam : ℕ,
        coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => ∃ w, y = true :: w ∧ w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam) →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ lam : ℕ,
        coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => y = true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam)
    (hSyn : Z.SyntaxBounds) (A : Adversary) (hA : A.PolySize) :
    ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ lam : ℕ,
      coinAvg ((DR KP P Bp).numCoins lam) (fun c => A.prob lam ((DR KP P Bp).run lam (List.ofFn c))
        (fun y => ∃ I : RSVLInstance, (DR KP P Bp).run lam (List.ofFn c) = I.enc ∧ I.IsSolution y)) ≤ δ lam := by
  obtain ⟨⟨cH, hcH⟩, hH1, -⟩ := hU.1
  have hC : U.Complete := hU.2.1
  obtain ⟨kS, hkS, -⟩ := hSyn
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cC, hcC⟩ := crs_bound KP P hP
  obtain ⟨cZ, hcZ⟩ := z_bound KP P hP
  obtain ⟨cCE, hcCE⟩ := C_bound KP P hP
  obtain ⟨cE, hcE⟩ := E_bound KP P hP Bp
  obtain ⟨cP, hcP⟩ := poly_bound P
  -- the bounds
  set S := cC + cZ + cCE + cA + cH + cE + cP + 3 with hS
  set M := (S + 3) * (kS + 1) + 3 with hM
  let LC : ℕ → ℕ := fun l => (l + 2) ^ cC
  let LZ : ℕ → ℕ := fun l => (l + 2) ^ cZ
  let Rb : ℕ → ℕ := fun l => (l + 2) ^ cCE + 4 * (l + 2) ^ cA + 2 * (l + 2) ^ cH + 4
  let RF : ℕ → ℕ := fun l => ((l + 2) ^ cH + (l + 2) ^ cZ + 2) ^ kS
  have hAs : ∀ l, (AC KP P Bp A l).circ.WF ∧ (AC KP P Bp A l).circ.size ≤ (l + 2) ^ cA := by
    intro l
    obtain ⟨w1, w2⟩ := hcA l (Elen KP P Bp l)
    refine ⟨w1, ?_⟩
    have : (((AC KP P Bp A l).circ.size : ℕ) : ℝ) ≤ (((l + 2) ^ cA : ℕ) : ℝ) := by push_cast; exact w2
    exact_mod_cast this
  have hEl : ∀ l, Elen KP P Bp l ≤ (l + 2) ^ cE := fun l => hcE l _ (by simp)
  have hRbM : ∀ l, Rb l ≤ (l + 2) ^ M := by
    intro l
    have hX : 2 ≤ l + 2 := by omega
    have a1 := pw_le (l + 2) cCE S hX (by omega)
    have a2 := pw_le (l + 2) cA S hX (by omega)
    have a3 := pw_le (l + 2) cH S hX (by omega)
    have a4 : 4 ≤ (l + 2) ^ S := (Nat.pow_le_pow_left hX 2).trans (pw_le (l + 2) 2 S hX (by omega)) |>.trans' (by norm_num)
    have a5 : 11 * (l + 2) ^ S ≤ (l + 2) ^ (S + 4) := by
      rw [show (l + 2) ^ (S + 4) = (l + 2) ^ S * (l + 2) ^ 4 by rw [← pow_add]]
      have : 16 ≤ (l + 2) ^ 4 := (Nat.pow_le_pow_left hX 4).trans' (by norm_num)
      calc 11 * (l + 2) ^ S ≤ (l + 2) ^ S * 16 := by omega
        _ ≤ (l + 2) ^ S * (l + 2) ^ 4 := Nat.mul_le_mul_left _ this
    have a6 := pw_le (l + 2) (S + 4) M hX (by rw [hM]; nlinarith)
    show (l + 2) ^ cCE + 4 * (l + 2) ^ cA + 2 * (l + 2) ^ cH + 4 ≤ _
    omega
  have hRFM : ∀ l, RF l ≤ (l + 2) ^ M := by
    intro l
    have hX : 2 ≤ l + 2 := by omega
    have a1 := pw_le (l + 2) cH S hX (by omega)
    have a2 := pw_le (l + 2) cZ S hX (by omega)
    have a4 : 4 ≤ (l + 2) ^ S := (Nat.pow_le_pow_left hX 2).trans (pw_le (l + 2) 2 S hX (by omega)) |>.trans' (by norm_num)
    have a5 : (l + 2) ^ cH + (l + 2) ^ cZ + 2 ≤ (l + 2) ^ (S + 2) := by
      rw [show (l + 2) ^ (S + 2) = (l + 2) ^ S * (l + 2) ^ 2 by rw [← pow_add]]
      have : 4 ≤ (l + 2) ^ 2 := (Nat.pow_le_pow_left hX 2).trans' (by norm_num)
      calc (l + 2) ^ cH + (l + 2) ^ cZ + 2 ≤ (l + 2) ^ S * 4 := by omega
        _ ≤ (l + 2) ^ S * (l + 2) ^ 2 := Nat.mul_le_mul_left _ this
    show ((l + 2) ^ cH + (l + 2) ^ cZ + 2) ^ kS ≤ _
    calc ((l + 2) ^ cH + (l + 2) ^ cZ + 2) ^ kS ≤ ((l + 2) ^ (S + 2)) ^ kS := Nat.pow_le_pow_left a5 kS
      _ = (l + 2) ^ ((S + 2) * kS) := by rw [← pow_mul]
      _ ≤ (l + 2) ^ M := pw_le (l + 2) _ M hX (by rw [hM]; nlinarith)
  have hRbR : ∀ l, (Rb l : ℝ) ≤ ((l : ℝ) + 2) ^ M := by
    intro l; have := (Nat.cast_le (α := ℝ)).2 (hRbM l); push_cast at this; exact this
  have hRFR : ∀ l, (RF l : ℝ) + 1 ≤ ((l : ℝ) + 2) ^ (M + 1) := by
    intro l
    have h1 := (Nat.cast_le (α := ℝ)).2 (hRFM l); push_cast at h1
    have h2 : ((l : ℝ) + 2) ^ (M + 1) = ((l : ℝ) + 2) ^ M * ((l : ℝ) + 2) := pow_succ _ _
    have h3 : (1 : ℝ) ≤ ((l : ℝ) + 2) ^ M := one_le_pow₀ (by linarith)
    rw [h2]; nlinarith
  -- the hypotheses of the averaged inequalities
  have hLC : ∀ l (c1 : List Bool), c1.length = nS1 KP l → (U.setup.run (l, KP.N.eval l) c1).length ≤ LC l :=
    fun l c1 h => hcC l c1 h
  have hLZ : ∀ l (c2 : List Bool), c2.length = nD2 KP l → (Z.D.run (2 ^ U.H l, l) c2).length ≤ LZ l :=
    fun l c2 h => hcZ l c2 h
  have hRb : ∀ l (c2 y : List Bool), c2.length = nD2 KP l → y.length = (AC KP P Bp A l).circ.outs.length →
      (trT KP l (Z.D.run (2 ^ U.H l, l) c2) y).length ≤ Rb l := by
    intro l c2 y h2 hy
    have e1 := trT_len KP l (Z.D.run (2 ^ U.H l, l) c2) y
    have e2 := hcCE l c2 h2
    have e3 := outs_le_size _ (hAs l).1
    have e4 := (hAs l).2
    have e5 := hcH l
    show _ ≤ (l + 2) ^ cCE + 4 * (l + 2) ^ cA + 2 * (l + 2) ^ cH + 4
    omega
  have hRF : ∀ l (c2 : List Bool), c2.length = nD2 KP l →
      (Z.F (2 ^ U.H l) (Z.D.run (2 ^ U.H l, l) c2)).length ≤ RF l := by
    intro l c2 h2
    have e1 := hkS (2 ^ U.H l) (Z.D.run (2 ^ U.H l, l) c2)
    rw [Nat.log_pow (by norm_num)] at e1
    refine e1.trans (Nat.pow_le_pow_left ?_ kS)
    have := hcH l; have := hcZ l c2 h2; omega
  have hMA : ∀ l, LC l ≤ (l + 2) ^ M ∧ Rb l ≤ (l + 2) ^ M ∧ nD2 KP l ≤ (l + 2) ^ M ∧
      Elen KP P Bp l ≤ (l + 2) ^ M ∧ l ≤ (l + 2) ^ M ∧
      ((AC KP P Bp A l).circ.WF → (AC KP P Bp A l).circ.size ≤ (l + 2) ^ M) := by
    intro l
    have hX : 2 ≤ l + 2 := by omega
    have hSM : S ≤ M := by rw [hM]; nlinarith
    refine ⟨pw_le (l + 2) cC M hX (by omega), hRbM l, ?_, (hEl l).trans (pw_le (l + 2) cE M hX (by omega)), ?_,
      fun _ => (hAs l).2.trans (pw_le (l + 2) cA M hX (by omega))⟩
    · have := hP l; have := hcP l
      exact (by omega : nD2 KP l ≤ P.eval l).trans (this.trans (pw_le (l + 2) cP M hX (by omega)))
    · calc l ≤ (l + 2) ^ 1 := by simp
        _ ≤ _ := pw_le (l + 2) 1 M hX (by omega)
  have hMB : ∀ l, LZ l ≤ (l + 2) ^ M ∧ RF l ≤ (l + 2) ^ M ∧ nS1 KP l ≤ (l + 2) ^ M ∧
      Elen KP P Bp l ≤ (l + 2) ^ M ∧ l ≤ (l + 2) ^ M ∧
      ((AC KP P Bp A l).circ.WF → (AC KP P Bp A l).circ.size ≤ (l + 2) ^ M) := by
    intro l
    obtain ⟨-, -, -, h4, h5, h6⟩ := hMA l
    have hX : 2 ≤ l + 2 := by omega
    have hSM : S ≤ M := by rw [hM]; nlinarith
    refine ⟨pw_le (l + 2) cZ M hX (by omega), hRFM l, ?_, h4, h5, h6⟩
    have := hP l; have := hcP l
    exact (by omega : nS1 KP l ≤ P.eval l).trans (this.trans (pw_le (l + 2) cP M hX (by omega)))
  obtain ⟨cs, hcs⟩ := As_size KP P Bp A LC Rb M (by omega) hMA
  obtain ⟨cb, hcb⟩ := Bs_size KP P Bp A LZ RF M (by omega) hMB
  obtain ⟨δU, hδU, hsU⟩ := sound_le KP P Bp hP hBp hU hUniq A LC Rb cs hcs
  -- the sum of soundness advantages
  have hSum : ∀ l, ∑ r ∈ Finset.Icc 12 (Rb l), U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r) l ≤ (Rb l : ℝ) * δU l := by
    intro l
    calc ∑ r ∈ Finset.Icc 12 (Rb l), U.soundAdv KP.N (AsAdv KP P Bp A LC Rb r) l
        ≤ ∑ _r ∈ Finset.Icc 12 (Rb l), δU l := Finset.sum_le_sum (fun r _ => hsU r l)
      _ = ((Finset.Icc 12 (Rb l)).card : ℝ) * δU l := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Rb l : ℝ) * δU l := by
          apply mul_le_mul_of_nonneg_right _ (hδU.1 l)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : Rb l + 1 - 12 ≤ Rb l)
  -- the best solver at each `λ`
  have hex : ∀ l, ∃ r ∈ Finset.range (RF l + 1), ∀ r' ∈ Finset.range (RF l + 1),
      PrB (Z := Z) (U := U) (BsAdv KP P Bp A LZ RF r') l ≤ PrB (Z := Z) (U := U) (BsAdv KP P Bp A LZ RF r) l :=
    fun l => Finset.exists_max_image _ _ ⟨0, by simp⟩
  choose rs hrs hmax using hex
  let Bst : Adversary := fun l ℓ => BsAdv KP P Bp A LZ RF (rs l) l ℓ
  have hBst : Bst.PolySize := ⟨cb, fun l ℓ => hcb (rs l) l ℓ⟩
  have hWn : Negligible (fun l => (Rb l : ℝ) * δU l) :=
    negl_mul_poly hδU _ (fun l => by positivity) M hRbR
  have hW : ∀ l, PrW (Z := Z) (U := U) Bst l ≤ (Rb l : ℝ) * δU l := fun l =>
    (nf_le KP P Bp hP hBp hC A LC LZ Rb RF l (hH1 l) (rs l) (hLC l) (hLZ l) (hRb l)).trans (hSum l)
  obtain ⟨δB, hδB, hBb⟩ := hHard Bst hBst ⟨_, hWn, hW⟩
  have hBn : Negligible (fun l => ((RF l : ℝ) + 1) * δB l) :=
    negl_mul_poly hδB _ (fun l => by positivity) (M + 1) hRFR
  refine ⟨fun l => (Rb l : ℝ) * δU l + ((RF l : ℝ) + 1) * δB l, negl_add hWn hBn, fun l => ?_⟩
  by_cases hok : (AC KP P Bp A l).circ.nIn = Elen KP P Bp l + (AC KP P Bp A l).coins
  · refine (rsvl_le KP P Bp hP hBp hC A LC LZ Rb RF l (hH1 l) ⟨(hAs l).1, hok⟩ (hLC l) (hLZ l) (hRb l) (hRF l)).trans ?_
    apply add_le_add (hSum l)
    calc ∑ r ∈ Finset.range (RF l + 1), PrB (Z := Z) (U := U) (BsAdv KP P Bp A LZ RF r) l
        ≤ ∑ _r ∈ Finset.range (RF l + 1), PrB (Z := Z) (U := U) Bst l :=
          Finset.sum_le_sum (fun r hr => hmax l r hr)
      _ = ((RF l : ℝ) + 1) * PrB (Z := Z) (U := U) Bst l := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((RF l : ℝ) + 1) * δB l := mul_le_mul_of_nonneg_left (hBb l) (by positivity)
  · rw [rsvl_fail KP P Bp hP hBp A l hok]
    exact add_nonneg (mul_nonneg (by positivity) (hδU.1 l)) (mul_nonneg (by positivity) (hδB.1 l))

end MainH


section Dist
variable (hP : ∀ lam, nS1 KP lam + nD2 KP lam ≤ P.eval lam)
  (hBp : ∀ lam (c : List Bool), c.length = P.eval lam →
    (encStr (datL KP (unary lam, crsC KP lam c, zC KP lam c))).length ≤ Bp.eval lam)
include hP hBp

/-- **`RSVL[U, F, D]` is a hard distribution of RSVL** (Theorem 4.7). -/
theorem rsvl_hard_dist (hU : U.IsUUSNARG)
    (hUniq : ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, Negligible δ ∧
      U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N)
    (hHard : ∀ A : Adversary, A.PolySize →
      (∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ lam : ℕ,
        coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => ∃ w, y = true :: w ∧ w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam) →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ lam : ℕ,
        coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => y = true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam)
    (hSyn : Z.SyntaxBounds) : IsHardRSVL (DR KP P Bp) := by
  refine ⟨DR_ppt KP P Bp, ⟨0, fun lam _ x hx => ?_⟩, fun A hA => rsvl_hardness KP P Bp hP hBp hU hUniq hHard hSyn A hA⟩
  obtain ⟨c, hc, rfl⟩ := hx
  have hc' : c.length = P.eval lam := by rw [hc]; show P.eval (unary lam).length = _; simp [unary]
  rw [run_eq KP P hP Bp lam c hc']
  exact ⟨_, rfl, promise KP.toKit lam _ _ (Bp.eval lam) (honest_C KP P hP lam c hc') hU.2.1⟩

end Dist

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_einj -/
section

/-! # Descriptions of EOML instances are injective -/

namespace PPADSIS.SubexpSIS.R4
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Parse

theorem nat_split (a a' : ℕ) (r r' : List Bool) (h : encNat a ++ r = encNat a' ++ r') : a = a' ∧ r = r' := by
  have ha : a = a' := by
    have := congrArg natVal h; rwa [natVal_enc', natVal_enc'] at this
  subst ha
  exact ⟨rfl, List.append_cancel_left h⟩

theorem circ_split (C C' : Circuit) (r r' : List Bool) (h : C.enc ++ r = C'.enc ++ r') : C = C' ∧ r = r' := by
  have := congrArg parseC h
  rw [parseC_enc, parseC_enc, Prod.mk.injEq] at this
  have hC := cRep_inj this.1
  subst hC
  exact ⟨rfl, List.append_cancel_left h⟩

theorem str_inj (x x' : List Bool) (h : encStr x = encStr x') : x = x' := by
  have := congrArg pBits (show encStr x ++ [] = encStr x' ++ [] by simpa using h)
  rwa [pBits_enc, pBits_enc] at this

theorem eoml_enc_inj {I I' : EOMLInstance} (h : I.enc = I'.enc) : I = I' := by
  simp only [EOMLInstance.enc, List.append_assoc] at h
  obtain ⟨hm, h⟩ := nat_split _ _ _ _ h
  obtain ⟨hS, h⟩ := circ_split _ _ _ _ h
  obtain ⟨hP, h⟩ := circ_split _ _ _ _ h
  obtain ⟨hM, h⟩ := circ_split _ _ _ _ h
  have hv := str_inj _ _ h
  cases I; cases I'
  simp only at hm hS hP hM hv
  subst hm hS hP hM hv; rfl

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_ew -/
section

/-! # From hard RSVL to hard EOML: word maps -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction

section W
variable (g1 g2 : List Bool → List Bool)

/-- Input map: `x ++ c2 ++ T1 ↦ g1 x` (the EOML instance description). -/
def gE1 (w : List Bool) : List Bool := g1 (w.take (fld w 0))

/-- Output map: `z ++ (x ++ c2) ++ T2 ↦` the decoder's output `g2 (encStr (encStr x ++ z) ++ c2)` if it has
length `r`, else `0^r`. Fields: `|x|, |c2|, r, |z|`. -/
def gE2 (w : List Bool) : List Bool :=
  if (g2 (encStr (encStr ((w.drop (fld w 3)).take (fld w 0)) ++ w.take (fld w 3)) ++
      (((w.drop (fld w 3)).drop (fld w 0)).take (fld w 1)))).length = fld w 2
  then g2 (encStr (encStr ((w.drop (fld w 3)).take (fld w 0)) ++ w.take (fld w 3)) ++
      (((w.drop (fld w 3)).drop (fld w 0)).take (fld w 1)))
  else (un (fld w 2)).map (fun _ => false)

variable {g1 g2}

theorem gE1_poly (h1 : Poly g1) : Poly (gE1 g1) := by
  unfold gE1; exact Poly.comp h1 (take_c Poly.identity (fld_c Poly.identity 0))

theorem gE2_poly (h2 : Poly g2) : Poly (gE2 g2) := by
  unfold gE2
  have hX := drop_c Poly.identity (fld_c Poly.identity 3)
  have hin : Poly (fun w : List Bool => encStr (encStr ((w.drop (fld w 3)).take (fld w 0)) ++ w.take (fld w 3)) ++
      (((w.drop (fld w 3)).drop (fld w 0)).take (fld w 1))) :=
    app_c (encStr_c (app_c (encStr_c (take_c hX (fld_c Poly.identity 0))) (take_c Poly.identity (fld_c Poly.identity 3))))
      (take_c (drop_c hX (fld_c Poly.identity 0)) (fld_c Poly.identity 1))
  have ho := Poly.comp h2 hin
  exact Poly.ite_prop (Poly.nat_eq_comp (len_c ho) (fld_c Poly.identity 2)) ho
    (Poly.list_map (f := fun (_ : List Bool) (_ : Bool) => false) (const_c false) (fldU_c Poly.identity 2))

theorem gE1_eq (x own : List Bool) : gE1 g1 (x ++ own ++ parT [x.length]) = g1 x := by
  unfold gE1
  rw [fld_parT _ [x.length] 0 (by simp)]
  simp [List.append_assoc]

theorem gE2_eq (x c2 z : List Bool) (r : ℕ) :
    gE2 g2 (z ++ (x ++ c2) ++ parT [x.length, c2.length, r, z.length]) =
      if (g2 (encStr (encStr x ++ z) ++ c2)).length = r then g2 (encStr (encStr x ++ z) ++ c2)
      else List.replicate r false := by
  have f := fld_parT (z ++ (x ++ c2)) [x.length, c2.length, r, z.length]
  have f0 := f 0 (by simp); have f1 := f 1 (by simp); have f2 := f 2 (by simp); have f3 := f 3 (by simp)
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at f0 f1 f2 f3
  unfold gE2
  rw [f0, f1, f2, f3]
  have e1 : (z ++ (x ++ c2) ++ parT [x.length, c2.length, r, z.length]).take z.length = z := by
    rw [List.append_assoc, List.take_left]
  have e2 : (z ++ (x ++ c2) ++ parT [x.length, c2.length, r, z.length]).drop z.length =
      x ++ c2 ++ parT [x.length, c2.length, r, z.length] := by rw [List.append_assoc, List.drop_left]
  rw [e1, e2, List.append_assoc, List.take_left, List.drop_left, List.take_left]
  simp [un, List.map_const']

end W

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_eoml -/
section

/-! # From a hard distribution of RSVL to one of EOML (Theorem 3.3) -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

section E
variable (D : CoinAlg unary) (R1 : RSVLInstance → EOMLInstance) (R2 : CoinAlg decoderCode)
  (g1 : List Bool → List Bool) (hg1 : Poly g1) (hg1e : ∀ I : RSVLInstance, g1 I.enc = (R1 I).enc)

/-- The EOML sampler: `R1` applied to the RSVL sampler's output. -/
def DE : CoinAlg unary := ⟨D.coins, fun lam cs => g1 (D.run lam cs)⟩

include hg1 in
theorem DE_ppt (hD : D.IsPPT) : (DE D g1).IsPPT := by
  obtain ⟨gD, hgD, hgDe⟩ := Sim.poly_of_ppt D hD
  exact ⟨fun w => g1 (gD w), ptc_of_poly (Poly.comp hg1 hgD), fun lam c hc => by
    show g1 (gD _) = g1 (D.run lam c); rw [hgDe lam c hc]⟩

include hg1e in
theorem DE_promise (hK : IsRandKarpRSVLtoEOML R1 R2)
    (hS : ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ x, D.InSupport lam x → ∃ I : RSVLInstance, x = I.enc ∧ I.Promise) :
    ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ x, (DE D g1).InSupport lam x → ∃ I : EOMLInstance, x = I.enc ∧ I.Guarantee := by
  obtain ⟨l0, hl0⟩ := hS
  obtain ⟨-, -, c, hc⟩ := hK
  refine ⟨l0, fun lam hl x hx => ?_⟩
  obtain ⟨cs, hcs, rfl⟩ := hx
  obtain ⟨I, hI, hP⟩ := hl0 lam hl _ ⟨cs, hcs, rfl⟩
  refine ⟨R1 I, ?_, (hc I hP).1⟩
  show g1 (D.run lam cs) = _
  rw [hI, hg1e]

end E


section A
variable (R2 : CoinAlg decoderCode) (g1 g2 : List Bool → List Bool) (hg1 : Poly g1) (hg2 : Poly g2)

/-- The decoder's coin count on `(I, z)` with `|I.enc| = ℓ`, `|z| = rA`. -/
def dR (ℓ rA : ℕ) : ℕ := R2.coins.eval (2 * ℓ + 1 + rA)

open Classical in
/-- **The RSVL adversary `A_R^{e,r}`**: map the RSVL instance to EOML with `R1`, run the EOML adversary's
circuit for descriptions of length `e`, decode with `R2`, keep outputs of length `r`. -/
noncomputable def ARad (A : Adversary) (EB RB LB : ℕ → ℕ) (e r : ℕ) : Adversary := fun lam ℓ =>
  if (A lam e).circ.WF ∧ (A lam e).circ.nIn = e + (A lam e).coins ∧ e ≤ EB lam ∧ r ≤ RB lam ∧ ℓ ≤ LB lam then
    pipeP (gE1_poly hg1) (gE2_poly hg2) (A lam e) ℓ (dR R2 ℓ (A lam e).circ.outs.length) e r (parT [ℓ])
      (parT [ℓ, dR R2 ℓ (A lam e).circ.outs.length, r, (A lam e).circ.outs.length])
  else trivPC

theorem gE2_len (w : List Bool) : (gE2 g2 w).length = fld w 2 := by
  unfold gE2; split_ifs with h
  · exact h
  · simp [un]

open Classical in
theorem ARad_nf (A : Adversary) (EB RB LB : ℕ → ℕ) (e r lam : ℕ) (x : List Bool)
    (hcond : (A lam e).circ.WF ∧ (A lam e).circ.nIn = e + (A lam e).coins ∧ e ≤ EB lam ∧ r ≤ RB lam ∧ x.length ≤ LB lam)
    (hx : (g1 x).length = e) (E : List Bool → Prop) :
    (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r).prob lam x E =
      coinAvg (dR R2 x.length (A lam e).circ.outs.length) (fun c2 => coinAvg (A lam e).coins (fun cE =>
        if E (gE2 g2 ((A lam e).circ.eval (g1 x ++ List.ofFn cE) ++ (x ++ List.ofFn c2) ++
          parT [x.length, dR R2 x.length (A lam e).circ.outs.length, r, (A lam e).circ.outs.length]))
        then 1 else 0)) := by
  unfold Adversary.prob
  rw [show ARad R2 g1 g2 hg1 hg2 A EB RB LB e r lam x.length = pipeP (gE1_poly hg1) (gE2_poly hg2) (A lam e) x.length
      (dR R2 x.length (A lam e).circ.outs.length) e r (parT [x.length])
      (parT [x.length, dR R2 x.length (A lam e).circ.outs.length, r, (A lam e).circ.outs.length]) by
    unfold ARad; rw [if_pos hcond]]
  rw [pipeP_prob (gE1_poly hg1) (gE2_poly hg2) _ hcond.1 x.length _ e r _ _ hcond.2.1 x rfl
    (fun own _ => by rw [gE1_eq]; exact hx)
    (fun own cA ho hcA => by
      have hf := (fld_parT ((A lam e).circ.eval (gE1 g1 (x ++ own ++ parT [x.length]) ++ cA) ++ (x ++ own))
        [x.length, dR R2 x.length (A lam e).circ.outs.length, r, (A lam e).circ.outs.length] 2 (by simp))
      rw [gE2_len, hf]; rfl) E]
  apply coinAvg_congr; intro c2; apply coinAvg_congr; intro cE
  rw [gE1_eq]

end A


section P
variable (R1 : RSVLInstance → EOMLInstance) (R2 : CoinAlg decoderCode) (g2 : List Bool → List Bool)
  (hg2e : ∀ a c, c.length = R2.numCoins a → g2 (encStr (decoderCode a) ++ c) = R2.run a c)

theorem numCoins_R2 (I : RSVLInstance) (z : List Bool) : R2.numCoins (I, z) = dR R2 I.enc.length z.length := by
  unfold CoinAlg.numCoins dR decoderCode encPair
  simp [encStr, List.length_flatMap]; ring_nf

include hg2e in
open Classical in
/-- **Pointwise (Theorem 3.3)**: an EOML solution of `R1(I)` is decoded into an RSVL solution of `I`
with probability `≥ (|I| + 2)^{-c}`, and the decoded string is one of the guessed lengths. -/
theorem ptE (c : ℕ) (hc : ∀ I : RSVLInstance, I.Promise → (R1 I).Guarantee ∧ ∀ z : List Bool, (R1 I).IsSolution z →
      R2.prob (I, z) I.IsSolution ≥ 1 / ((I.enc.length : ℝ) + 2) ^ c)
    (I : RSVLInstance) (hP : I.Promise) (z : List Bool) (RB : ℕ)
    (hRB : ∀ c2 : List Bool, c2.length = dR R2 I.enc.length z.length → (R2.run (I, z) c2).length ≤ RB) :
    (if (R1 I).IsSolution z then (1 : ℝ) else 0) ≤ ((I.enc.length : ℝ) + 2) ^ c *
      coinAvg (dR R2 I.enc.length z.length) (fun c2 => ∑ r ∈ Finset.range (RB + 1),
        if I.IsSolution (gE2 g2 (z ++ (I.enc ++ List.ofFn c2) ++ parT [I.enc.length, dR R2 I.enc.length z.length, r, z.length]))
        then 1 else 0) := by
  have hX : (0 : ℝ) < ((I.enc.length : ℝ) + 2) ^ c := by positivity
  have hnn : 0 ≤ coinAvg (dR R2 I.enc.length z.length) (fun c2 => ∑ r ∈ Finset.range (RB + 1),
      if I.IsSolution (gE2 g2 (z ++ (I.enc ++ List.ofFn c2) ++ parT [I.enc.length, dR R2 I.enc.length z.length, r, z.length]))
      then (1 : ℝ) else 0) :=
    avg_nonneg _ _ (fun c2 => Finset.sum_nonneg (fun r _ => by split_ifs <;> norm_num))
  by_cases hs : (R1 I).IsSolution z
  swap
  · rw [if_neg hs]; positivity
  rw [if_pos hs]
  have h1 := (hc I hP).2 z hs
  have h2 : R2.prob (I, z) I.IsSolution ≤ coinAvg (dR R2 I.enc.length z.length) (fun c2 => ∑ r ∈ Finset.range (RB + 1),
      if I.IsSolution (gE2 g2 (z ++ (I.enc ++ List.ofFn c2) ++ parT [I.enc.length, dR R2 I.enc.length z.length, r, z.length]))
      then 1 else 0) := by
    unfold CoinAlg.prob
    rw [numCoins_R2]
    apply avg_mono; intro c2
    have hl : (List.ofFn c2).length = R2.numCoins (I, z) := by rw [List.length_ofFn, numCoins_R2]
    have hrun := hg2e (I, z) (List.ofFn c2) hl
    set out := R2.run (I, z) (List.ofFn c2)
    have hnn2 : ∀ r ∈ Finset.range (RB + 1), 0 ≤ (if I.IsSolution (gE2 g2 (z ++ (I.enc ++ List.ofFn c2) ++
        parT [I.enc.length, dR R2 I.enc.length z.length, r, z.length])) then (1 : ℝ) else 0) := by
      intro r _; split_ifs <;> norm_num
    by_cases ho : I.IsSolution out
    · rw [if_pos ho]
      have hmem : out.length ∈ Finset.range (RB + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (hRB _ (by rw [List.length_ofFn])))
      have := Finset.single_le_sum hnn2 hmem
      have hv : gE2 g2 (z ++ (I.enc ++ List.ofFn c2) ++ parT [I.enc.length, dR R2 I.enc.length z.length, out.length, z.length]) = out := by
        have e := gE2_eq (g2 := g2) I.enc (List.ofFn c2) z out.length
        rw [List.length_ofFn] at e
        rw [e]
        have hd : encStr (encStr I.enc ++ z) ++ List.ofFn c2 = encStr (decoderCode (I, z)) ++ List.ofFn c2 := rfl
        rw [hd, hrun, if_pos rfl]
      rw [hv, if_pos ho] at this
      exact this
    · rw [if_neg ho]; exact Finset.sum_nonneg hnn2
  have h3 : 1 ≤ ((I.enc.length : ℝ) + 2) ^ c * R2.prob (I, z) I.IsSolution := by
    rw [ge_iff_le, div_le_iff₀ hX] at h1; linarith
  calc (1 : ℝ) ≤ ((I.enc.length : ℝ) + 2) ^ c * R2.prob (I, z) I.IsSolution := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hX.le

end P


section L
variable (D : CoinAlg unary) (R1 : RSVLInstance → EOMLInstance) (R2 : CoinAlg decoderCode)
  (g1 g2 : List Bool → List Bool) (hg1 : Poly g1) (hg2 : Poly g2)
  (hg1e : ∀ I : RSVLInstance, g1 I.enc = (R1 I).enc)
  (hg2e : ∀ a c, c.length = R2.numCoins a → g2 (encStr (decoderCode a) ++ c) = R2.run a c)

theorem avg_mul (n : ℕ) (a : ℝ) (f : (Fin n → Bool) → ℝ) : coinAvg n (fun c => a * f c) = a * coinAvg n f := by
  unfold coinAvg; rw [← Finset.mul_sum, mul_div_assoc]

open Classical in
noncomputable def PrR (B : Adversary) (lam : ℕ) : ℝ :=
  coinAvg (D.numCoins lam) (fun cs => B.prob lam (D.run lam (List.ofFn cs))
    (fun y => ∃ I : RSVLInstance, D.run lam (List.ofFn cs) = I.enc ∧ I.IsSolution y))

include hg1e hg2e in
open Classical in
/-- **The EOML success probability at `λ`** is at most a polynomial times the RSVL success probabilities of the
`A_R^{e,r}`. -/
theorem eoml_le (c : ℕ) (hc : ∀ I : RSVLInstance, I.Promise → (R1 I).Guarantee ∧ ∀ z : List Bool, (R1 I).IsSolution z →
      R2.prob (I, z) I.IsSolution ≥ 1 / ((I.enc.length : ℝ) + 2) ^ c)
    (A : Adversary) (EB RB LB : ℕ → ℕ) (lam : ℕ)
    (hsupp : ∀ x, D.InSupport lam x → ∃ I : RSVLInstance, x = I.enc ∧ I.Promise)
    (hWF : ∀ e, (A lam e).circ.WF)
    (hLB : ∀ cs : List Bool, cs.length = D.numCoins lam → (D.run lam cs).length ≤ LB lam)
    (hEB : ∀ cs : List Bool, cs.length = D.numCoins lam → (g1 (D.run lam cs)).length ≤ EB lam)
    (hRB : ∀ (I : RSVLInstance) (z c2 : List Bool), I.enc.length ≤ LB lam →
      z.length = (A lam (R1 I).enc.length).circ.outs.length → c2.length = dR R2 I.enc.length z.length →
      (R2.run (I, z) c2).length ≤ RB lam) :
    coinAvg ((DE D g1).numCoins lam) (fun cs => A.prob lam ((DE D g1).run lam (List.ofFn cs))
      (fun y => ∃ I : EOMLInstance, (DE D g1).run lam (List.ofFn cs) = I.enc ∧ I.IsSolution y)) ≤
    ((LB lam : ℝ) + 2) ^ c * ∑ e ∈ Finset.range (EB lam + 1), ∑ r ∈ Finset.range (RB lam + 1),
      PrR D (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r) lam := by
  have hcomm : ((LB lam : ℝ) + 2) ^ c * ∑ e ∈ Finset.range (EB lam + 1), ∑ r ∈ Finset.range (RB lam + 1),
      PrR D (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r) lam =
      coinAvg ((DE D g1).numCoins lam) (fun cs => ((LB lam : ℝ) + 2) ^ c * ∑ e ∈ Finset.range (EB lam + 1),
        ∑ r ∈ Finset.range (RB lam + 1), (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r).prob lam (D.run lam (List.ofFn cs))
          (fun y => ∃ I : RSVLInstance, D.run lam (List.ofFn cs) = I.enc ∧ I.IsSolution y)) := by
    rw [avg_mul, avg_sum]
    congr 1
    apply Finset.sum_congr rfl; intro e _
    rw [avg_sum]
    rfl
  rw [hcomm]
  apply avg_mono; intro cs
  have hcs : (List.ofFn cs).length = D.numCoins lam := by rw [List.length_ofFn]; rfl
  obtain ⟨I, hI, hP⟩ := hsupp _ ⟨_, hcs, rfl⟩
  set x := D.run lam (List.ofFn cs)
  have hxE : (DE D g1).run lam (List.ofFn cs) = (R1 I).enc := by show g1 x = _; rw [hI, hg1e]
  rw [hxE]
  set e0 := (R1 I).enc.length
  have he0 : e0 ≤ EB lam := by
    have := hEB _ hcs; rw [show D.run lam (List.ofFn cs) = I.enc from hI, hg1e] at this; exact this
  have hxl : I.enc.length ≤ LB lam := by rw [← show D.run lam (List.ofFn cs) = I.enc from hI]; exact hLB _ hcs
  have hnnP : ∀ e r, 0 ≤ (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r).prob lam x
      (fun y => ∃ I : RSVLInstance, x = I.enc ∧ I.IsSolution y) := fun e r => pc_prob_nonneg _ _ _
  have hX : ((I.enc.length : ℝ) + 2) ^ c ≤ ((LB lam : ℝ) + 2) ^ c :=
    pow_le_pow_left₀ (by positivity) (by have := (Nat.cast_le (α := ℝ)).2 hxl; linarith) c
  have hS0 : 0 ≤ ∑ e ∈ Finset.range (EB lam + 1), ∑ r ∈ Finset.range (RB lam + 1),
      (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r).prob lam x (fun y => ∃ I : RSVLInstance, x = I.enc ∧ I.IsSolution y) :=
    Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun r _ => hnnP e r))
  -- the EOML event is the solution event of `R1 I`
  have hev : (fun y => ∃ I' : EOMLInstance, (R1 I).enc = I'.enc ∧ I'.IsSolution y) = fun y => (R1 I).IsSolution y := by
    funext y; apply propext; constructor
    · rintro ⟨I', h1, h2⟩; rw [eoml_enc_inj h1]; exact h2
    · intro h; exact ⟨_, rfl, h⟩
  rw [hev]
  by_cases hn : (A lam e0).circ.nIn = e0 + (A lam e0).coins
  swap
  · unfold Adversary.prob
    rw [prob_fail _ _ _ (by exact hn)]
    exact mul_nonneg (by positivity) hS0
  -- the `e0` term
  have hcond : ∀ r ∈ Finset.range (RB lam + 1), (A lam e0).circ.WF ∧ (A lam e0).circ.nIn = e0 + (A lam e0).coins ∧
      e0 ≤ EB lam ∧ r ≤ RB lam ∧ x.length ≤ LB lam :=
    fun r hr => ⟨hWF e0, hn, he0, by simpa [Nat.lt_succ_iff] using hr, by rw [hI]; exact hxl⟩
  have hsolR : ∀ y, (∃ I' : RSVLInstance, x = I'.enc ∧ I'.IsSolution y) ↔ I.IsSolution y := by
    intro y; constructor
    · rintro ⟨I', h1, h2⟩; rw [hI] at h1; rw [enc_inj h1]; exact h2
    · intro h; exact ⟨I, hI, h⟩
  have hR : ∀ r ∈ Finset.range (RB lam + 1), (ARad R2 g1 g2 hg1 hg2 A EB RB LB e0 r).prob lam x
      (fun y => ∃ I' : RSVLInstance, x = I'.enc ∧ I'.IsSolution y) =
      coinAvg (dR R2 x.length (A lam e0).circ.outs.length) (fun c2 => coinAvg (A lam e0).coins (fun cE =>
        if I.IsSolution (gE2 g2 ((A lam e0).circ.eval (g1 x ++ List.ofFn cE) ++ (x ++ List.ofFn c2) ++
          parT [x.length, dR R2 x.length (A lam e0).circ.outs.length, r, (A lam e0).circ.outs.length]))
        then 1 else 0)) := by
    intro r hr
    rw [ARad_nf R2 g1 g2 hg1 hg2 A EB RB LB e0 r lam x (hcond r hr) (by rw [hI, hg1e])]
    apply coinAvg_congr; intro c2; apply coinAvg_congr; intro cE
    simp only [hsolR]
  have hsum_e : ∑ r ∈ Finset.range (RB lam + 1), (ARad R2 g1 g2 hg1 hg2 A EB RB LB e0 r).prob lam x
      (fun y => ∃ I' : RSVLInstance, x = I'.enc ∧ I'.IsSolution y) ≤
      ∑ e ∈ Finset.range (EB lam + 1), ∑ r ∈ Finset.range (RB lam + 1),
        (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r).prob lam x (fun y => ∃ I : RSVLInstance, x = I.enc ∧ I.IsSolution y) :=
    Finset.single_le_sum (f := fun e => ∑ r ∈ Finset.range (RB lam + 1),
        (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r).prob lam x (fun y => ∃ I : RSVLInstance, x = I.enc ∧ I.IsSolution y))
      (fun e _ => Finset.sum_nonneg (fun r _ => hnnP e r)) (Finset.mem_range.2 (by omega))
  refine le_trans ?_ (mul_le_mul hX hsum_e (Finset.sum_nonneg (fun r _ => hnnP e0 r)) (by positivity))
  rw [Finset.sum_congr rfl hR]
  unfold Adversary.prob
  rw [prob_run _ _ _ (by exact hn)]
  -- now average the pointwise inequality
  clear_value x
  subst hI
  simp only [hg1e]
  set kE := (A lam e0).coins
  set rA := (A lam e0).circ.outs.length
  have hpt : ∀ cE : Fin kE → Bool, (if (R1 I).IsSolution ((A lam e0).circ.eval ((R1 I).enc ++ List.ofFn cE)) then (1 : ℝ) else 0) ≤
      ((I.enc.length : ℝ) + 2) ^ c * coinAvg (dR R2 I.enc.length rA) (fun c2 => ∑ r ∈ Finset.range (RB lam + 1),
        if I.IsSolution (gE2 g2 ((A lam e0).circ.eval ((R1 I).enc ++ List.ofFn cE) ++ (I.enc ++ List.ofFn c2) ++
          parT [I.enc.length, dR R2 I.enc.length rA, r, rA])) then 1 else 0) := by
    intro cE
    have hz : ((A lam e0).circ.eval ((R1 I).enc ++ List.ofFn cE)).length = rA := eval_len _ _
    have := ptE R1 R2 g2 hg2e c hc I hP ((A lam e0).circ.eval ((R1 I).enc ++ List.ofFn cE)) (RB lam)
      (fun c2 hc2 => hRB I _ c2 hxl hz hc2)
    rw [hz] at this
    exact this
  calc coinAvg kE (fun cE => if (R1 I).IsSolution ((A lam e0).circ.eval ((R1 I).enc ++ List.ofFn cE)) then (1 : ℝ) else 0)
      ≤ coinAvg kE (fun cE => ((I.enc.length : ℝ) + 2) ^ c * coinAvg (dR R2 I.enc.length rA) (fun c2 =>
          ∑ r ∈ Finset.range (RB lam + 1),
            if I.IsSolution (gE2 g2 ((A lam e0).circ.eval ((R1 I).enc ++ List.ofFn cE) ++ (I.enc ++ List.ofFn c2) ++
              parT [I.enc.length, dR R2 I.enc.length rA, r, rA])) then 1 else 0)) := avg_mono _ _ _ hpt
    _ = _ := by
      rw [avg_mul, avg_swap]
      congr 1
      rw [← avg_sum]
      apply coinAvg_congr; intro c2
      rw [avg_sum]

end L

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_eoml2 -/
section

/-! # From a hard distribution of RSVL to one of EOML: the final step -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

theorem absorb (X m a k : ℕ) (hX : 2 ≤ X) (hk : k ≤ 64) (ha : a ≤ k * X ^ m) : a ≤ X ^ (m + 6) := by
  have h6 : 64 ≤ X ^ 6 := (Nat.pow_le_pow_left hX 6).trans' (by norm_num)
  rw [pow_add]
  calc a ≤ k * X ^ m := ha
    _ ≤ 64 * X ^ m := Nat.mul_le_mul_right _ hk
    _ ≤ X ^ 6 * X ^ m := Nat.mul_le_mul_right _ h6
    _ = X ^ m * X ^ 6 := by ring

theorem pmono (X i m : ℕ) (hX : 2 ≤ X) (h : i ≤ m) : X ^ i ≤ X ^ m := Nat.pow_le_pow_right (by omega) h
theorem pone (X i : ℕ) (hX : 2 ≤ X) : 1 ≤ X ^ i := Nat.one_le_pow _ _ (by omega)

theorem negl_ind (l0 : ℕ) : Negligible (fun l => if l < l0 then (1 : ℝ) else 0) := by
  refine ⟨fun l => by dsimp only; split_ifs <;> norm_num, fun c hc => ⟨l0, fun l hl => ?_⟩⟩
  dsimp only; rw [if_neg (by omega)]; exact Real.rpow_nonneg (by positivity) _

open Classical in
theorem pc_prob_le_one (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) : B.prob x E ≤ 1 := by
  unfold ProbCircuit.prob coinAvg
  rw [div_le_one (by positivity)]
  calc ∑ c, _ ≤ ∑ _c : Fin B.coins → Bool, (1 : ℝ) := Finset.sum_le_sum (fun c _ => by
        split
        · split_ifs <;> norm_num
        · norm_num)
    _ = 2 ^ B.coins := by simp

theorem avg_le_one (n : ℕ) (f : (Fin n → Bool) → ℝ) (h : ∀ c, f c ≤ 1) : coinAvg n f ≤ 1 := by
  unfold coinAvg
  rw [div_le_one (by positivity)]
  calc ∑ c, f c ≤ ∑ _c : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum (fun c _ => h c)
    _ = 2 ^ n := by simp


section S
variable (R2 : CoinAlg decoderCode) (g1 g2 : List Bool → List Bool) (hg1 : Poly g1) (hg2 : Poly g2)

theorem ARad_size (A : Adversary) (EB RB LB : ℕ → ℕ) (M0 M : ℕ) (hM3 : 3 ≤ M) (hM0 : M0 ≤ M)
    (hM : ∀ lam, LB lam ≤ (lam + 2) ^ M ∧ EB lam ≤ (lam + 2) ^ M ∧ RB lam ≤ (lam + 2) ^ M ∧
      (∀ ℓ rA, ℓ ≤ LB lam → rA ≤ (lam + 2) ^ M0 → dR R2 ℓ rA ≤ (lam + 2) ^ M) ∧
      (∀ e, (A lam e).circ.WF → (A lam e).circ.size ≤ (lam + 2) ^ M0)) :
    ∃ cs : ℕ, ∀ e r, (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r).SizeLE (fun lam => ((lam : ℝ) + 2) ^ cs) := by
  obtain ⟨cp, hcp⟩ := pipe_spec (gE1_poly hg1) (gE2_poly hg2)
  refine ⟨(M + 6) * cp + M + 1, fun e r lam ℓ => ?_⟩
  unfold ARad
  split_ifs with hcond
  · obtain ⟨g1', -, -, g4, -⟩ := hcp (A lam e).circ (ℓ + dR R2 ℓ (A lam e).circ.outs.length) e
      (A lam e).coins (A lam e).circ.outs.length r (parT [ℓ])
      (parT [ℓ, dR R2 ℓ (A lam e).circ.outs.length, r, (A lam e).circ.outs.length]) hcond.1 hcond.2.1 rfl
    refine ⟨g1', ?_⟩
    obtain ⟨m1, m2, m3, m4, m5⟩ := hM lam
    have hs0 := m5 e hcond.1
    have hs : (A lam e).circ.size ≤ (lam + 2) ^ M := hs0.trans (Nat.pow_le_pow_right (by omega) hM0)
    have hk : (A lam e).coins ≤ (A lam e).circ.size := by have := hcond.2.1; unfold Circuit.size; omega
    have ho := outs_le_size _ hcond.1
    have hd := m4 ℓ (A lam e).circ.outs.length hcond.2.2.2.2 (by omega)
    have hX : (2 : ℕ) ^ 3 ≤ (lam + 2) ^ M :=
      (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) hM3)
    have hT1 := parT_len [ℓ]
    have hT2 := parT_len [ℓ, dR R2 ℓ (A lam e).circ.outs.length, r, (A lam e).circ.outs.length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hT1 hT2
    have hl := hcond.2.2.2.2
    have he := hcond.2.2.1
    have hr := hcond.2.2.2.1
    have key := size_arith (lam + 2) M cp (A lam e).circ.size (ℓ + dR R2 ℓ (A lam e).circ.outs.length + (A lam e).coins +
      e + (A lam e).circ.outs.length + r + (parT [ℓ]).length +
      (parT [ℓ, dR R2 ℓ (A lam e).circ.outs.length, r, (A lam e).circ.outs.length]).length + 2) (by omega) hs (by omega)
    have := g4.trans key
    have : ((pipeP (gE1_poly hg1) (gE2_poly hg2) (A lam e) ℓ (dR R2 ℓ (A lam e).circ.outs.length) e r (parT [ℓ])
      (parT [ℓ, dR R2 ℓ (A lam e).circ.outs.length, r, (A lam e).circ.outs.length])).circ.size : ℝ) ≤
        (((lam + 2) ^ ((M + 6) * cp + M + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  · exact trivPC_ok _ (by positivity)

end S


set_option maxHeartbeats 8000000 in
open Classical in
/-- **A hard distribution of RSVL gives one of EOML** (Theorem 3.3). -/
theorem eoml_of_rsvl (D : CoinAlg unary) (hD : IsHardRSVL D) : ∃ DE : CoinAlg unary, IsHardEOML DE := by
  obtain ⟨R1, R2, hK⟩ := theorem_3_3
  obtain ⟨hR1, hR2, c, hc⟩ := hK
  obtain ⟨g1, hg1, hg1e⟩ := Sim.poly_of_polyTimeOn hR1
  obtain ⟨g2, hg2, hg2e⟩ := Sim.poly_of_ppt R2 hR2
  obtain ⟨hDp, ⟨l0, hl0⟩, hDh⟩ := hD
  obtain ⟨gD, hgD, hgDe⟩ := Sim.poly_of_ppt D hDp
  refine ⟨DE D g1, DE_ppt D g1 hg1 hDp, DE_promise D R1 R2 g1 hg1e ⟨hR1, hR2, c, hc⟩ ⟨l0, hl0⟩, fun A hA => ?_⟩
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cx, hcx⟩ := boundU D.coins hgD
  obtain ⟨c1, hc1⟩ := poly_len hg1
  obtain ⟨c2, hc2⟩ := poly_len hg2
  obtain ⟨cR, hcR⟩ := poly_bound R2.coins
  set K1 := (cx + 6) * c1
  set K2 := (cx + cA + 6) * cR
  set K3 := (cx + cA + K2 + 6) * c2
  set M := cx + cA + K1 + K2 + K3 + 3
  let LB : ℕ → ℕ := fun l => (l + 2) ^ cx
  let EB : ℕ → ℕ := fun l => (l + 2) ^ K1
  let RB : ℕ → ℕ := fun l => (l + 2) ^ K3
  have hnc : ∀ l, D.numCoins l = D.coins.eval l := fun l => by simp [CoinAlg.numCoins, unary]
  have hLB : ∀ l (cs : List Bool), cs.length = D.numCoins l → (D.run l cs).length ≤ LB l := by
    intro l cs hcs
    rw [← hgDe l cs hcs]; exact hcx l cs (by rw [hcs, hnc])
  have hEB : ∀ l (cs : List Bool), cs.length = D.numCoins l → (g1 (D.run l cs)).length ≤ EB l := by
    intro l cs hcs
    refine (hc1 _).trans ?_
    show _ ≤ (l + 2) ^ ((cx + 6) * c1)
    rw [pow_mul]; apply Nat.pow_le_pow_left
    exact absorb (l + 2) cx _ 3 (by omega) (by norm_num) (by have := hLB l cs hcs; have := pone (l + 2) cx (by omega); simp only [LB] at *; omega)
  have hSz : ∀ l e, (A l e).circ.WF ∧ (A l e).circ.size ≤ (l + 2) ^ cA := by
    intro l e
    obtain ⟨w1, w2⟩ := hcA l e
    exact ⟨w1, by have : (((A l e).circ.size : ℕ) : ℝ) ≤ (((l + 2) ^ cA : ℕ) : ℝ) := by push_cast; exact w2
                  exact_mod_cast this⟩
  have hdR : ∀ l ℓ rA, ℓ ≤ LB l → rA ≤ (l + 2) ^ cA → dR R2 ℓ rA ≤ (l + 2) ^ K2 := by
    intro l ℓ rA hl hr
    refine (hcR _).trans ?_
    show _ ≤ (l + 2) ^ ((cx + cA + 6) * cR)
    rw [pow_mul]; apply Nat.pow_le_pow_left
    have a1 := pmono (l + 2) cx (cx + cA) (by omega) (by omega)
    have a2 := pmono (l + 2) cA (cx + cA) (by omega) (by omega)
    have a3 := pone (l + 2) (cx + cA) (by omega)
    exact absorb (l + 2) (cx + cA) _ 6 (by omega) (by norm_num) (by simp only [LB] at hl; omega)
  have hRB : ∀ l (I : RSVLInstance) (z c2' : List Bool), I.enc.length ≤ LB l →
      z.length = (A l (R1 I).enc.length).circ.outs.length → c2'.length = dR R2 I.enc.length z.length →
      (R2.run (I, z) c2').length ≤ RB l := by
    intro l I z c2' hx hz hc2'
    have hzb : z.length ≤ (l + 2) ^ cA := by
      rw [hz]; exact (outs_le_size _ (hSz l _).1).trans (hSz l _).2
    rw [← hg2e (I, z) c2' (by rw [hc2', numCoins_R2])]
    refine (hc2 _).trans ?_
    show _ ≤ (l + 2) ^ ((cx + cA + K2 + 6) * c2)
    rw [pow_mul]; apply Nat.pow_le_pow_left
    have hd := hdR l _ _ hx hzb
    have a1 := pmono (l + 2) cx (cx + cA + K2) (by omega) (by omega)
    have a2 := pmono (l + 2) cA (cx + cA + K2) (by omega) (by omega)
    have a3 := pmono (l + 2) K2 (cx + cA + K2) (by omega) (by omega)
    have a4 := pone (l + 2) (cx + cA + K2) (by omega)
    have hlen : (encStr (decoderCode (I, z)) ++ c2').length = 2 * (2 * I.enc.length + 1 + z.length) + 1 + c2'.length := by
      simp [decoderCode, encPair, encStr, List.length_flatMap]; ring
    rw [hlen]
    exact absorb (l + 2) (cx + cA + K2) _ 12 (by omega) (by norm_num) (by simp only [LB] at hx; omega)
  -- sizes of the `A_R^{e,r}`
  have hM : ∀ l, LB l ≤ (l + 2) ^ M ∧ EB l ≤ (l + 2) ^ M ∧ RB l ≤ (l + 2) ^ M ∧
      (∀ ℓ rA, ℓ ≤ LB l → rA ≤ (l + 2) ^ cA → dR R2 ℓ rA ≤ (l + 2) ^ M) ∧
      (∀ e, (A l e).circ.WF → (A l e).circ.size ≤ (l + 2) ^ cA) := by
    intro l
    refine ⟨pmono _ _ _ (by omega) (by omega), pmono _ _ _ (by omega) (by omega), pmono _ _ _ (by omega) (by omega),
      fun ℓ rA h1 h2 => (hdR l ℓ rA h1 h2).trans (pmono _ _ _ (by omega) (by omega)), fun e _ => (hSz l e).2⟩
  obtain ⟨cs, hcs⟩ := ARad_size R2 g1 g2 hg1 hg2 A EB RB LB cA M (by omega) (by omega) hM
  -- the best `A_R^{e,r}` at each `λ`
  have hex : ∀ l, ∃ p ∈ Finset.range (EB l + 1) ×ˢ Finset.range (RB l + 1), ∀ p' ∈ Finset.range (EB l + 1) ×ˢ Finset.range (RB l + 1),
      PrR D (ARad R2 g1 g2 hg1 hg2 A EB RB LB p'.1 p'.2) l ≤ PrR D (ARad R2 g1 g2 hg1 hg2 A EB RB LB p.1 p.2) l :=
    fun l => Finset.exists_max_image _ _ ⟨(0, 0), by simp⟩
  choose ps hps hmax using hex
  let Ast : Adversary := fun l ℓ => ARad R2 g1 g2 hg1 hg2 A EB RB LB (ps l).1 (ps l).2 l ℓ
  obtain ⟨δs, hδs, hbs⟩ := hDh Ast ⟨cs, fun l ℓ => hcs (ps l).1 (ps l).2 l ℓ⟩
  -- the bound
  set Q := (cx + 6) * c + K1 + 6 + K3 + 6
  have hq : ∀ l, ((LB l : ℝ) + 2) ^ c * (((EB l : ℝ) + 1) * ((RB l : ℝ) + 1)) ≤ ((l : ℝ) + 2) ^ Q := by
    intro l
    have b1 : LB l + 2 ≤ (l + 2) ^ (cx + 6) := absorb (l + 2) cx _ 3 (by omega) (by norm_num)
      (by have := pone (l + 2) cx (by omega); simp only [LB]; omega)
    have b2 : EB l + 1 ≤ (l + 2) ^ (K1 + 6) := absorb (l + 2) K1 _ 2 (by omega) (by norm_num)
      (by have := pone (l + 2) K1 (by omega); simp only [EB]; omega)
    have b3 : RB l + 1 ≤ (l + 2) ^ (K3 + 6) := absorb (l + 2) K3 _ 2 (by omega) (by norm_num)
      (by have := pone (l + 2) K3 (by omega); simp only [RB]; omega)
    have hn : (LB l + 2) ^ c * ((EB l + 1) * (RB l + 1)) ≤ (l + 2) ^ Q := by
      calc (LB l + 2) ^ c * ((EB l + 1) * (RB l + 1)) ≤ ((l + 2) ^ (cx + 6)) ^ c * ((l + 2) ^ (K1 + 6) * (l + 2) ^ (K3 + 6)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left b1 c) (Nat.mul_le_mul b2 b3)
        _ = (l + 2) ^ Q := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
          rw [show Q = (cx + 6) * c + K1 + 6 + K3 + 6 from rfl]; ring
    have := (Nat.cast_le (α := ℝ)).2 hn
    push_cast at this; exact this
  have hqn : Negligible (fun l => ((LB l : ℝ) + 2) ^ c * (((EB l : ℝ) + 1) * ((RB l : ℝ) + 1)) * δs l) :=
    negl_mul_poly hδs _ (fun l => by positivity) Q hq
  refine ⟨fun l => ((LB l : ℝ) + 2) ^ c * (((EB l : ℝ) + 1) * ((RB l : ℝ) + 1)) * δs l + (if l < l0 then 1 else 0),
    negl_add hqn (negl_ind l0), fun l => ?_⟩
  beta_reduce
  by_cases hl : l < l0
  · rw [if_pos hl]
    have h0 : 0 ≤ ((LB l : ℝ) + 2) ^ c * (((EB l : ℝ) + 1) * ((RB l : ℝ) + 1)) * δs l :=
      mul_nonneg (by positivity) (hδs.1 l)
    have h1 : coinAvg ((DE D g1).numCoins l) (fun cs => A.prob l ((DE D g1).run l (List.ofFn cs))
        (fun y => ∃ I : EOMLInstance, (DE D g1).run l (List.ofFn cs) = I.enc ∧ I.IsSolution y)) ≤ 1 :=
      avg_le_one _ _ (fun cs => by unfold Adversary.prob; exact pc_prob_le_one _ _ _)
    linarith
  rw [if_neg hl, add_zero]
  have hle := eoml_le D R1 R2 g1 g2 hg1 hg2 hg1e hg2e c hc A EB RB LB l (hl0 l (by omega)) (fun e => (hSz l e).1)
    (hLB l) (hEB l) (hRB l)
  refine hle.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ∑ e ∈ Finset.range (EB l + 1), ∑ r ∈ Finset.range (RB l + 1), PrR D (ARad R2 g1 g2 hg1 hg2 A EB RB LB e r) l
      = ∑ p ∈ Finset.range (EB l + 1) ×ˢ Finset.range (RB l + 1), PrR D (ARad R2 g1 g2 hg1 hg2 A EB RB LB p.1 p.2) l := by
        rw [Finset.sum_product]
    _ ≤ ∑ _p ∈ Finset.range (EB l + 1) ×ˢ Finset.range (RB l + 1), PrR D Ast l :=
        Finset.sum_le_sum (fun p hp => hmax l p hp)
    _ = (((EB l : ℝ) + 1) * ((RB l : ℝ) + 1)) * PrR D Ast l := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (((EB l : ℝ) + 1) * ((RB l : ℝ) + 1)) * δs l := mul_le_mul_of_nonneg_left (hbs l) (by positivity)

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_kit -/
section

/-! # Corollary 4.8: building the kit from the hypotheses -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

theorem gates_le_enc (C : Circuit) : C.gates.length ≤ C.enc.length := by
  simp only [Circuit.enc, List.length_append]
  have : C.gates.length ≤ (C.gates.flatMap Gate.enc).length := by
    rw [List.length_flatMap]
    calc C.gates.length = (C.gates.map (fun _ => 1)).sum := by simp
      _ ≤ (C.gates.map (fun g => (Gate.enc g).length)).sum := by
        apply List.sum_le_sum; intro g _; cases g <;> simp [Gate.enc]
  omega

theorem outs_le_enc (C : Circuit) : C.outs.length ≤ C.enc.length := by
  simp only [Circuit.enc, List.length_append]
  have : C.outs.length ≤ (C.outs.flatMap encNat).length := by
    rw [List.length_flatMap]
    calc C.outs.length = (C.outs.map (fun _ => 1)).sum := by simp
      _ ≤ (C.outs.map (fun o => (encNat o).length)).sum := by
        apply List.sum_le_sum; intro o _; rw [encNat_len']; omega
  omega

theorem circ_enc_le_rtc (C : RTC) (D : Circuit) (h : D ∈ C.comb) : D.enc.length ≤ C.enc.length := by
  simp only [RTC.enc, List.length_append]
  have : D.enc.length ≤ (C.comb.flatMap Circuit.enc).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨D, h, rfl⟩)
  omega

/-- **Size of a regular tree circuit from its description**: `|C| ≤ (p + 1)(3|desc C| + 1)`. -/
theorem rtc_size_le (C : RTC) (hC : C.WF) : C.size ≤ (C.p + 1) * (3 * C.enc.length + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hC
  have hleaf : C.leaf.size ≤ C.p + C.enc.length := by
    unfold Circuit.size
    have := gates_le_enc C.leaf
    have : C.leaf.enc.length ≤ C.enc.length := by simp [RTC.enc]; omega
    omega
  have hcomb : ∀ D ∈ C.comb, D.size ≤ 3 * C.enc.length := by
    intro D hD
    obtain ⟨h, hh, hhp, rfl⟩ : ∃ h, 1 ≤ h ∧ h ≤ C.p ∧ C.combAt h = D := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hD
      exact ⟨i + 1, by omega, by omega, by simp [RTC.combAt, List.getD_eq_getElem?_getD, hi]⟩
    obtain ⟨-, hn⟩ := h4 h hh hhp
    unfold Circuit.size
    rw [hn]
    have hg := gates_le_enc (C.combAt h)
    have hge := circ_enc_le_rtc C (C.combAt h) hD
    have hw : C.width (h - 1) ≤ C.enc.length := by
      unfold RTC.width
      split_ifs with h0
      · have := outs_le_enc C.leaf; have : C.leaf.enc.length ≤ C.enc.length := by simp [RTC.enc]; omega
        omega
      · have hmem : C.combAt (h - 1) ∈ C.comb := by
          unfold RTC.combAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          simp
        have := outs_le_enc (C.combAt (h - 1)); have := circ_enc_le_rtc C _ hmem
        omega
    omega
  unfold RTC.size
  have hs : (C.comb.map Circuit.size).sum ≤ C.comb.length * (3 * C.enc.length) := by
    calc (C.comb.map Circuit.size).sum ≤ (C.comb.map (fun _ => 3 * C.enc.length)).sum :=
          List.sum_le_sum (fun D hD => hcomb D hD)
      _ = C.comb.length * (3 * C.enc.length) := by simp
  rw [h1] at hs
  nlinarith


section K
variable {U : UUSNARG} {Z : TreePuzzle}

/-- The size polynomial `N`. -/
theorem N_exists (cH : ℕ) (hcH : ∀ lam, U.H lam ≤ (lam + 2) ^ cH) (kS : ℕ)
    (hDl : ∀ t lam x, Z.D.InSupport (t, lam) x → x.length ≤ (Nat.log 2 t + lam + 2) ^ kS)
    (G : ℕ → List Bool → RTC) (hGs : ∀ p x, (G p x).WF ∧ (G p x).p = p ∧ (G p x).output = Z.F (2 ^ p) x)
    (gG : List Bool → List Bool) (hgG : Poly gG) (hgGe : ∀ p x, gG (encNat (2 ^ p) ++ x) = (G p x).enc) :
    ∃ N : ℕ[X], ∀ lam z, Z.D.InSupport (2 ^ U.H lam, lam) z → (G (U.H lam) z).size ≤ N.eval lam := by
  obtain ⟨cG, hcG⟩ := poly_len hgG
  set a := (cH + 7) * kS
  set b := cH + a + 6
  refine ⟨(X + 2) ^ (cH + b * cG + 12), fun lam z hz => ?_⟩
  simp only [eval_pow, eval_add, eval_X, eval_ofNat]
  have hY : 2 ≤ lam + 2 := by omega
  have hH := hcH lam
  have hz1 := hDl _ _ _ hz
  rw [Nat.log_pow (by norm_num)] at hz1
  have hzb : z.length ≤ (lam + 2) ^ a := by
    refine hz1.trans ?_
    show _ ≤ (lam + 2) ^ ((cH + 7) * kS)
    rw [pow_mul]; apply Nat.pow_le_pow_left
    have := pmono (lam + 2) cH (cH + 1) hY (by omega); have := pmono (lam + 2) 1 (cH + 1) hY (by omega)
    have := hH
    have hl1 : lam + 2 ≤ (lam + 2) ^ (cH + 1) := by
      calc lam + 2 = (lam + 2) ^ 1 := (pow_one _).symm
        _ ≤ _ := pmono (lam + 2) 1 (cH + 1) hY (by omega)
    exact absorb (lam + 2) (cH + 1) _ 3 hY (by norm_num) (by omega)
  have he := hcG (encNat (2 ^ U.H lam) ++ z)
  rw [hgGe] at he
  have hin : (encNat (2 ^ U.H lam) ++ z).length + 2 ≤ (lam + 2) ^ b := by
    rw [List.length_append, encNat_len', Nat.size_pow]
    have := pmono (lam + 2) cH (cH + a) hY (by omega); have := pmono (lam + 2) a (cH + a) hY (by omega)
    have := pone (lam + 2) (cH + a) hY
    exact absorb (lam + 2) (cH + a) _ 8 hY (by norm_num) (by omega)
  have henc : (G (U.H lam) z).enc.length ≤ (lam + 2) ^ (b * cG) := by
    rw [pow_mul]; exact he.trans (Nat.pow_le_pow_left hin cG)
  have hs := rtc_size_le (G (U.H lam) z) (hGs _ _).1
  rw [(hGs _ _).2.1] at hs
  refine hs.trans ?_
  have h1 : U.H lam + 1 ≤ (lam + 2) ^ (cH + 6) := by
    have := pone (lam + 2) cH hY
    exact absorb (lam + 2) cH _ 2 hY (by norm_num) (by omega)
  have h2 : 3 * (G (U.H lam) z).enc.length + 1 ≤ (lam + 2) ^ (b * cG + 6) := by
    have := pone (lam + 2) (b * cG) hY
    exact absorb (lam + 2) (b * cG) _ 4 hY (by norm_num) (by omega)
  calc (U.H lam + 1) * (3 * (G (U.H lam) z).enc.length + 1) ≤ (lam + 2) ^ (cH + 6) * (lam + 2) ^ (b * cG + 6) := Nat.mul_le_mul h1 h2
    _ = (lam + 2) ^ (cH + b * cG + 12) := by rw [← pow_add]; ring_nf

end K

end PPADSIS.SubexpSIS.R4

end


/-! ## Part: Solutions.R4_final -/
section

/-! # Corollary 4.8 -/

namespace PPADSIS.SubexpSIS.R4
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse PPADSIS.SubexpSIS.Reduction Polynomial

/-- **The kit exists.** -/
theorem kit_exists {U : UUSNARG} {Z : TreePuzzle} (hU : U.IsUUSNARG)
    (hZ : Z.SyntaxBounds ∧ Z.Efficient ∧ Z.TreeStructured) : Nonempty (KitP U Z) := by
  obtain ⟨⟨cH, hcH⟩, -, hHpt⟩ := hU.1
  obtain ⟨ℓ, k, -, hSpt, hlen, tP, tI, tU, tV, tO⟩ := hU.2.2
  obtain ⟨⟨kS, -, hDl⟩, ⟨-, hDpt⟩, ⟨G, hGpt, hGs⟩⟩ := hZ
  obtain ⟨gHh, hgHh, hgHhe⟩ := Sim.poly_of_polyTimeOn hHpt
  obtain ⟨gG, hgG, hgGe⟩ := Sim.poly_of_polyTimeOn hGpt
  obtain ⟨gSet, hgSet, hgSete⟩ := Sim.poly_of_ppt U.setup hSpt
  obtain ⟨gD, hgD, hgDe⟩ := Sim.poly_of_ppt Z.D hDpt
  obtain ⟨N, hN⟩ := N_exists cH hcH kS hDl G hGs gG hgG (fun p x => hgGe (p, x))
  obtain ⟨NP, hNP⟩ := Sim.sim_of_timeBounded tP
  obtain ⟨NI, hNI⟩ := Sim.sim_of_timeBounded tI
  obtain ⟨NU, hNU⟩ := Sim.sim_of_timeBounded tU
  obtain ⟨NV, hNV⟩ := Sim.sim_of_timeBounded tV
  obtain ⟨NO, hNO⟩ := Sim.sim_of_timeBounded tO
  exact ⟨{
    G := G, G_spec := hGs, N := N, N_spec := hN, k := k, ℓ := ℓ,
    NP := NP, NI := NI, NU := NU, NV := NV, NO := NO,
    sP := fun a ha u hu => hNP ⟨a, ha⟩ u hu,
    sI := fun a ha u hu => hNI ⟨a, ha⟩ u hu,
    sU := fun a st ha hst u hu => hNU ⟨(a, st), ha, hst⟩ u hu,
    sV := fun a t st ha ht hst u hu => hNV ⟨(a, t, st), ha, ht, hst⟩ u hu,
    sO := fun a st ha hst u hu => hNO ⟨(a, st), ha, hst⟩ u hu,
    lenI := fun a ha => (hlen a ha).1,
    lenU := fun a st ha hst => (hlen a ha).2 st hst,
    gHh := gHh, gHh_poly := hgHh, gHh_eq := hgHhe,
    gG := gG, gG_poly := hgG, gG_eq := fun p x => hgGe (p, x),
    gSet := gSet, gSet_poly := hgSet, gSet_eq := hgSete,
    gD := gD, gD_poly := hgD, gD_eq := hgDe }⟩

end PPADSIS.SubexpSIS.R4

open Polynomial in
/-- **Corollary 4.8** (Theorem 4.7 with Theorem 3.3), flag-bit form. -/
theorem PPADSIS.SubexpSIS.corollary_4_8_flag_proof (U : PPADSIS.SubexpSIS.UUSNARG) (hU : U.IsUUSNARG)
    (Z : PPADSIS.SubexpSIS.TreePuzzle)
    (hZ : Z.SyntaxBounds ∧ Z.Efficient ∧ Z.TreeStructured)
    (hHard : ∀ A : PPADSIS.SubexpSIS.Adversary, A.PolySize →
      (∃ δ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible δ ∧ ∀ lam : ℕ,
        PPADSIS.SubexpSIS.coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => ∃ w, y = true :: w ∧ w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam) →
      ∃ δ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible δ ∧ ∀ lam : ℕ,
        PPADSIS.SubexpSIS.coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => y = true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam)
    (hUniq : ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible δ ∧
      U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N) :
    ∃ D : PPADSIS.SubexpSIS.CoinAlg PPADSIS.SubexpSIS.unary, PPADSIS.SubexpSIS.IsHardEOML D := by
  obtain ⟨KP⟩ := PPADSIS.SubexpSIS.R4.kit_exists hU hZ
  obtain ⟨P, hP⟩ := PPADSIS.SubexpSIS.R4.P_exists KP hU.1.1
  obtain ⟨Bp, hBp⟩ := PPADSIS.SubexpSIS.R4.Bp_exists KP P hP
  exact PPADSIS.SubexpSIS.R4.eoml_of_rsvl _
    (PPADSIS.SubexpSIS.R4.rsvl_hard_dist KP P Bp hP hBp hU hUniq hHard hZ.1)

end


/-! ## Part: Solutions.R4_sol -/
section


end

open PPADSIS.SubexpSIS in
open Polynomial in
theorem solution (U : UUSNARG) (hU : U.IsUUSNARG) (Z : TreePuzzle)
    (hZ : Z.SyntaxBounds ∧ Z.Efficient ∧ Z.TreeStructured)
    (hHard : ∀ A : Adversary, A.PolySize →
      (∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ lam : ℕ,
        coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => ∃ w, y = true :: w ∧ w ≠ Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam) →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ lam : ℕ,
        coinAvg (Z.D.numCoins (2 ^ U.H lam, lam)) (fun c =>
          A.prob lam (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c))
            (fun y => y = true :: Z.F (2 ^ U.H lam) (Z.D.run (2 ^ U.H lam, lam) (List.ofFn c)))) ≤ δ lam)
    (hUniq : ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, Negligible δ ∧
      U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N) :
    ∃ D : CoinAlg unary, IsHardEOML D :=
  PPADSIS.SubexpSIS.corollary_4_8_flag_proof U hU Z hZ hHard hUniq


