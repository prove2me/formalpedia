-- Prove2me | solution 1 for NearOptOWF.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:34:35.188454+00:00
-- url     : https://prove2.me/submissions/be46f737-cbb2-47ad-a08a-ac54326d59b0

import Mathlib
import Definitions.hex_21.hex_49.Def_LaconicBarrier_MCircuit
import Definitions.hex_2d.hex_17.Def_NearOptOWF_KeyedFam_IsSubexpPRF
import Definitions.hex_dd.hex_fc.Def_LaconicBarrier_RunsWithin

section
namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Formula

/-- The value of one gate on the wire values. -/
def gval (vals : List Bool) : Gate → Bool
  | .const b => b
  | .not i => !(vals.getD i false)
  | .and i j => vals.getD i false && vals.getD j false
  | .or i j => vals.getD i false || vals.getD j false

def runG (gs : List Gate) (vals : List Bool) : List Bool :=
  gs.foldl (fun vals g => vals ++ [gval vals g]) vals

lemma wires_eq {n : ℕ} (C : MCircuit n) (x : List Bool) : C.wires x = runG C.base.gates x := by
  unfold MCircuit.wires runG
  congr 1

lemma runG_append (gs hs : List Gate) (v : List Bool) : runG (gs ++ hs) v = runG hs (runG gs v) := by
  simp [runG, List.foldl_append]

lemma runG_length (gs : List Gate) (v : List Bool) : (runG gs v).length = v.length + gs.length := by
  induction gs generalizing v with
  | nil => simp [runG]
  | cons g gs ih =>
    have : runG (g :: gs) v = runG gs (v ++ [gval v g]) := rfl
    rw [this, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma runG_prefix (gs : List Gate) (v : List Bool) : v <+: runG gs v := by
  induction gs generalizing v with
  | nil => simp [runG]
  | cons g gs ih =>
    have : runG (g :: gs) v = runG gs (v ++ [gval v g]) := rfl
    rw [this]
    exact (List.prefix_append _ _).trans (ih _)

lemma runG_getD_lt (gs : List Gate) (v : List Bool) (i : ℕ) (h : i < v.length) :
    (runG gs v).getD i false = v.getD i false := by
  obtain ⟨t, ht⟩ := runG_prefix gs v
  rw [← ht, List.getD_append _ _ _ _ h]

/-- Well-formedness relative to `n` inputs: gate `g` reads only wires `< n + g`. -/
def WF (n : ℕ) (gs : List Gate) : Prop :=
  ∀ (g : ℕ) (hg : g < gs.length), ∀ i ∈ (gs[g]).refs, i < n + g

lemma WF_nil (n : ℕ) : WF n [] := by
  intro g hg; simp at hg

lemma WF_snoc {n : ℕ} {gs : List Gate} (h : WF n gs) (g : Gate)
    (hg : ∀ i ∈ g.refs, i < n + gs.length) : WF n (gs ++ [g]) := by
  intro k hk i hi
  by_cases hk' : k < gs.length
  · rw [List.getElem_append_left hk'] at hi
    exact h k hk' i hi
  · have : k = gs.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega
    subst this
    simp at hi
    exact hg i hi

inductive Fm where
  | var (i : ℕ)
  | tru
  | neg (a : Fm)
  | conj (a b : Fm)
  | disj (a b : Fm)

def Fm.ev (x : List Bool) : Fm → Bool
  | .var i => x.getD i false
  | .tru => true
  | .neg a => !(a.ev x)
  | .conj a b => a.ev x && b.ev x
  | .disj a b => a.ev x || b.ev x

def Fm.sz : Fm → ℕ
  | .var _ => 1
  | .tru => 1
  | .neg a => a.sz + 1
  | .conj a b => a.sz + b.sz + 1
  | .disj a b => a.sz + b.sz + 1

def Fm.Below (n : ℕ) : Fm → Prop
  | .var i => i < n
  | .tru => True
  | .neg a => a.Below n
  | .conj a b => a.Below n ∧ b.Below n
  | .disj a b => a.Below n ∧ b.Below n

/-- Append to `gs` the gates computing the formula; return the new gate list and the output wire. -/
def Fm.comp (n : ℕ) : Fm → List Gate → List Gate × ℕ
  | .var i, gs => (gs ++ [.or i i], n + gs.length)
  | .tru, gs => (gs ++ [.const true], n + gs.length)
  | .neg a, gs =>
      let r := a.comp n gs
      (r.1 ++ [.not r.2], n + r.1.length)
  | .conj a b, gs =>
      let r := a.comp n gs
      let s := b.comp n r.1
      (s.1 ++ [.and r.2 s.2], n + s.1.length)
  | .disj a b, gs =>
      let r := a.comp n gs
      let s := b.comp n r.1
      (s.1 ++ [.or r.2 s.2], n + s.1.length)

lemma step_spec (gs1 : List Gate) (g : Gate) (x : List Bool) (n : ℕ) (hx : x.length = n) :
    (runG (gs1 ++ [g]) x).getD (n + gs1.length) false = gval (runG gs1 x) g := by
  rw [runG_append]
  have : runG [g] (runG gs1 x) = runG gs1 x ++ [gval (runG gs1 x) g] := rfl
  rw [this, List.getD_append_right _ _ _ _ (by rw [runG_length]; omega)]
  rw [runG_length, hx]
  simp

lemma comp_spec (n : ℕ) (x : List Bool) (hx : x.length = n) (f : Fm) :
    ∀ gs : List Gate, WF n gs → f.Below n →
      WF n (f.comp n gs).1 ∧ gs <+: (f.comp n gs).1 ∧
      (f.comp n gs).1.length = gs.length + f.sz ∧
      (f.comp n gs).2 < n + (f.comp n gs).1.length ∧
      (runG (f.comp n gs).1 x).getD (f.comp n gs).2 false = f.ev x := by
  induction f with
  | var i =>
    intro gs hgs hb
    simp only [Fm.Below] at hb
    refine ⟨WF_snoc hgs _ (by simp [Gate.refs]; omega), List.prefix_append _ _, by simp [Fm.comp, Fm.sz],
      by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, Bool.or_self, Fm.ev]
    exact runG_getD_lt _ _ _ (by omega)
  | tru =>
    intro gs hgs _
    refine ⟨WF_snoc hgs _ (by simp [Gate.refs]), List.prefix_append _ _, by simp [Fm.comp, Fm.sz],
      by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    rfl
  | neg a iha =>
    intro gs hgs hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := iha gs hgs hb
    refine ⟨WF_snoc h1 _ (by simpa [Gate.refs] using h4), h2.trans (List.prefix_append _ _),
      by simp [Fm.comp, Fm.sz, h3, Nat.add_assoc], by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, h5, Fm.ev]
  | conj a b iha ihb =>
    intro gs hgs hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := iha gs hgs hb.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := ihb _ h1 hb.2
    have hlt : (a.comp n gs).2 < n + (b.comp n (a.comp n gs).1).1.length := by
      have := k2.length_le; omega
    have hkeep : (runG (b.comp n (a.comp n gs).1).1 x).getD (a.comp n gs).2 false = a.ev x := by
      obtain ⟨t, ht⟩ := k2
      rw [← ht, runG_append, runG_getD_lt _ _ _ (by rw [runG_length]; omega)]
      exact h5
    refine ⟨WF_snoc k1 _ (by simp [Gate.refs]; exact ⟨hlt, k4⟩),
      (h2.trans k2).trans (List.prefix_append _ _),
      by simp [Fm.comp, Fm.sz, k3, h3]; omega, by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, hkeep, k5, Fm.ev]
  | disj a b iha ihb =>
    intro gs hgs hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := iha gs hgs hb.1
    obtain ⟨k1, k2, k3, k4, k5⟩ := ihb _ h1 hb.2
    have hlt : (a.comp n gs).2 < n + (b.comp n (a.comp n gs).1).1.length := by
      have := k2.length_le; omega
    have hkeep : (runG (b.comp n (a.comp n gs).1).1 x).getD (a.comp n gs).2 false = a.ev x := by
      obtain ⟨t, ht⟩ := k2
      rw [← ht, runG_append, runG_getD_lt _ _ _ (by rw [runG_length]; omega)]
      exact h5
    refine ⟨WF_snoc k1 _ (by simp [Gate.refs]; exact ⟨hlt, k4⟩),
      (h2.trans k2).trans (List.prefix_append _ _),
      by simp [Fm.comp, Fm.sz, k3, h3]; omega, by simp [Fm.comp], ?_⟩
    simp only [Fm.comp]
    rw [step_spec _ _ _ _ hx]
    simp only [gval, hkeep, k5, Fm.ev]

/-- A one-output circuit computing the formula. -/
lemma exists_circuit (n : ℕ) (f : Fm) (hf : f.Below n) :
    ∃ C : MCircuit n, C.size = f.sz + 1 ∧ ∀ x : List Bool, x.length = n → C.eval x = [f.ev x] := by
  have h0 := fun (x : List Bool) (hx : x.length = n) => comp_spec n x hx f [] (WF_nil n) hf
  have hd := h0 (List.replicate n false) (by simp)
  refine ⟨{ base := ⟨(f.comp n []).1, hd.1⟩, outs := [(f.comp n []).2],
            outs_wf := fun i hi => by
              rw [List.mem_singleton] at hi; subst hi; exact hd.2.2.2.1 }, ?_, ?_⟩
  · simp only [MCircuit.size, hd.2.2.1]
    simp
  · intro x hx
    unfold MCircuit.eval
    simp only [List.map_cons, List.map_nil, wires_eq]
    rw [(h0 x hx).2.2.2.2]

/-- Big conjunction. -/
def conjL : List Fm → Fm
  | [] => .tru
  | f :: fs => .conj f (conjL fs)

lemma conjL_ev (x : List Bool) (l : List Fm) : (conjL l).ev x = true ↔ ∀ f ∈ l, f.ev x = true := by
  induction l with
  | nil => simp [conjL, Fm.ev]
  | cons a l ih => simp [conjL, Fm.ev, ih]

lemma conjL_below (n : ℕ) (l : List Fm) (h : ∀ f ∈ l, f.Below n) : (conjL l).Below n := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨h a (by simp), ih (fun f hf => h f (by simp [hf]))⟩

lemma conjL_sz (l : List Fm) (B : ℕ) (h : ∀ f ∈ l, f.sz ≤ B) : (conjL l).sz ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [conjL, Fm.sz]
  | cons a l ih =>
    simp only [conjL, Fm.sz, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun f hf => h f (by simp [hf]))
    rw [Nat.add_mul]
    omega

/-- The constant circuit with output `s`. -/
lemma exists_const (a : ℕ) (s : List Bool) :
    ∃ C : MCircuit a, C.size = 2 * s.length ∧ ∀ x : List Bool, x.length = a → C.eval x = s := by
  set gs : List Gate := s.map Gate.const with hgs
  have hrun : ∀ (l : List Bool) (v : List Bool), runG (l.map Gate.const) v = v ++ l := by
    intro l
    induction l with
    | nil => simp [runG]
    | cons b l ih =>
      intro v
      have : runG ((b :: l).map Gate.const) v = runG (l.map Gate.const) (v ++ [b]) := rfl
      rw [this, ih]
      simp
  refine ⟨{ base := ⟨gs, ?_⟩, outs := (List.range s.length).map (a + ·), outs_wf := ?_ }, ?_, ?_⟩
  · intro g hg i hi
    simp [hgs, Gate.refs] at hi
  · intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp [hgs, hj]
  · simp [MCircuit.size, hgs, two_mul]
  · intro x hx
    unfold MCircuit.eval
    simp only [wires_eq, hgs, hrun, List.map_map]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hx, h2]

end Dev.Formula
end NearOptOWF
end

section
namespace NearOptOWF
open LaconicBarrier

namespace Dev.L410
open Dev.Formula

/-! ### The tuple encoding of the oracle answers -/

lemma enc1_length (s : List Bool) : (s.flatMap (fun b => [true, b])).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.flatMap_cons, ih]; omega

lemma enc1_marker (s t : List Bool) (i : ℕ) (hi : i < s.length) :
    (s.flatMap (fun b => [true, b]) ++ t).getD (2 * i) false = true := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    cases i with
    | zero => simp
    | succ i =>
      have : 2 * (i + 1) = 2 * i + 2 := by ring
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, this, List.getD_cons_succ]
      exact ih i (by simpa using hi)

lemma enc1_data (s t : List Bool) (i : ℕ) (hi : i < s.length) :
    (s.flatMap (fun b => [true, b]) ++ t).getD (2 * i + 1) false = s.getD i false := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    cases i with
    | zero => simp
    | succ i =>
      have : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by ring
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, this, List.getD_cons_succ]
      exact ih i (by simpa using hi)

lemma enc1_end (s t : List Bool) :
    (s.flatMap (fun b => [true, b]) ++ false :: t).getD (2 * s.length) false = false := by
  rw [List.getD_append_right _ _ _ _ (by rw [enc1_length]), enc1_length, Nat.sub_self]
  rfl

abbrev tup := QAdvFew.PoQOracle.tup

lemma tup_cons (s : List Bool) (l : List (List Bool)) :
    tup (s :: l) = s.flatMap (fun b => [true, b]) ++ false :: false :: tup l := by
  simp [tup, QAdvFew.PoQOracle.tup, List.flatMap_cons]

/-- The offset of the `j`-th block. -/
def off (m j : ℕ) : ℕ := j * (2 * m + 2)

/-- All answers have length `m` iff all markers are in place. -/
def Shaped (m : ℕ) (w : List Bool) (j : ℕ) : Prop :=
  (∀ i < m, w.getD (off m j + 2 * i) false = true) ∧ w.getD (off m j + 2 * m) false = false

lemma shaped_iff (m : ℕ) (l : List (List Bool)) (t : List Bool) :
    (∀ j < l.length, Shaped m (tup l ++ t) j) ↔ ∀ s ∈ l, s.length = m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : tup (a :: l) ++ t = a.flatMap (fun b => [true, b]) ++ false :: false :: (tup l ++ t) := by
      rw [tup_cons]; simp
    have h0 : Shaped m (tup (a :: l) ++ t) 0 ↔ a.length = m := by
      unfold Shaped off
      rw [e]
      simp only [Nat.zero_mul, Nat.zero_add]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy a.length m with h | h | h
        · have := h1 a.length h
          rw [enc1_end] at this
          exact absurd this (by simp)
        · exact h
        · rw [enc1_marker _ _ _ h] at h2
          exact absurd h2 (by simp)
      · rintro rfl
        exact ⟨fun i hi => enc1_marker _ _ _ hi, enc1_end _ _⟩
    have hs : a.length = m → ∀ j, (Shaped m (tup (a :: l) ++ t) (j + 1) ↔ Shaped m (tup l ++ t) j) := by
      intro ha j
      have key : ∀ k, (tup (a :: l) ++ t).getD (off m (j + 1) + k) false =
          (tup l ++ t).getD (off m j + k) false := by
        intro k
        have : off m (j + 1) + k = (off m j + k) + 2 + 2 * a.length := by
          unfold off; rw [ha]; ring
        rw [e, this, List.getD_append_right _ _ _ _ (by rw [enc1_length]; omega), enc1_length,
          Nat.add_sub_cancel]
        rfl
      unfold Shaped
      simp only [key]
    constructor
    · intro h s hsm
      have ha := h0.1 (h 0 (by simp))
      rcases List.mem_cons.1 hsm with rfl | hsm
      · exact ha
      · exact ih.1 (fun j hj => (hs ha j).1 (h (j + 1) (by simpa using hj))) s hsm
    · intro h j hj
      have ha := h a (by simp)
      cases j with
      | zero => exact h0.2 ha
      | succ j =>
        exact (hs ha j).2 ((ih.2 (fun s hsm => h s (by simp [hsm]))) j (by simpa using hj))

lemma tup_data (m : ℕ) (l : List (List Bool)) (t : List Bool) (h : ∀ s ∈ l, s.length = m)
    (j : ℕ) (hj : j < l.length) (i : ℕ) (hi : i < m) :
    (tup l ++ t).getD (off m j + (2 * i + 1)) false = (l[j]).getD i false := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    have ha := h a (by simp)
    have e : tup (a :: l) ++ t = a.flatMap (fun b => [true, b]) ++ false :: false :: (tup l ++ t) := by
      rw [tup_cons]; simp
    cases j with
    | zero =>
      simp only [off, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [e]
      exact enc1_data _ _ _ (by omega)
    | succ j =>
      have : off m (j + 1) + (2 * i + 1) = (off m j + (2 * i + 1)) + 2 + 2 * a.length := by
        unfold off; rw [ha]; ring
      rw [e, this, List.getD_append_right _ _ _ _ (by rw [enc1_length]; omega), enc1_length,
        Nat.add_sub_cancel]
      simp only [List.getD_cons_succ, List.getElem_cons_succ]
      exact ih (fun s hs => h s (by simp [hs])) j (by simpa using hj)

/-! ### The collision formula -/

def shapeF (m j : ℕ) : Fm :=
  .conj (conjL ((List.range m).map (fun i => Fm.var (off m j + 2 * i))))
    (.neg (.var (off m j + 2 * m)))

def eqF (m j : ℕ) : Fm :=
  conjL ((List.range m).map (fun i =>
    Fm.disj (.conj (.var (off m j + (2 * i + 1))) (.var (off m 0 + (2 * i + 1))))
      (.conj (.neg (.var (off m j + (2 * i + 1)))) (.neg (.var (off m 0 + (2 * i + 1)))))))

def collF (m k : ℕ) : Fm :=
  conjL ((List.range k).map (fun j => .conj (shapeF m j) (eqF m j)))

lemma shapeF_ev (m j : ℕ) (w : List Bool) : (shapeF m j).ev w = true ↔ Shaped m w j := by
  unfold shapeF Shaped
  simp only [Fm.ev, Bool.and_eq_true, conjL_ev, List.forall_mem_map, List.mem_range,
    Bool.not_eq_true']

lemma eqF_ev (m j : ℕ) (w : List Bool) : (eqF m j).ev w = true ↔
    ∀ i < m, w.getD (off m j + (2 * i + 1)) false = w.getD (off m 0 + (2 * i + 1)) false := by
  unfold eqF
  simp only [conjL_ev, List.forall_mem_map, List.mem_range]
  refine forall₂_congr (fun i _ => ?_)
  simp only [Fm.ev]
  cases w.getD (off m j + (2 * i + 1)) false <;>
    cases w.getD (off m 0 + (2 * i + 1)) false <;> simp

lemma collF_ev (m k : ℕ) (l : List (List Bool)) (hl : l.length = k) (t : List Bool) :
    (collF m k).ev (tup l ++ t) = true ↔
      (∀ s ∈ l, s.length = m) ∧ ∀ s ∈ l, ∀ s' ∈ l, s = s' := by
  unfold collF
  simp only [conjL_ev, List.forall_mem_map, List.mem_range, Fm.ev, Bool.and_eq_true]
  rw [forall₂_and]
  simp only [shapeF_ev, eqF_ev]
  rw [← hl, shaped_iff]
  refine and_congr_right (fun hlen => ?_)
  constructor
  · intro h s hs s' hs'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.1 hs'
    have h0 : 0 < l.length := by omega
    have key : ∀ j (hj : j < l.length), l[j] = l[0] := by
      intro j hj
      apply List.ext_getElem
      · rw [hlen _ (List.getElem_mem _), hlen _ (List.getElem_mem _)]
      · intro i h1 h2
        have hi : i < m := by rwa [hlen _ (List.getElem_mem _)] at h1
        have := h j hj i hi
        rw [tup_data m l t hlen j hj i hi, tup_data m l t hlen 0 h0 i hi,
          List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
        exact this
    rw [key j hj, key j' hj']
  · intro h j hj i hi
    have h0 : 0 < l.length := by omega
    rw [tup_data m l t hlen j hj i hi, tup_data m l t hlen 0 h0 i hi,
      h _ (List.getElem_mem hj) _ (List.getElem_mem h0)]

lemma shapeF_below (m j k : ℕ) (hj : j < k) : (shapeF m j).Below (k * (2 * m + 2)) := by
  have h : off m j + 2 * m < k * (2 * m + 2) := by
    unfold off
    have := Nat.mul_le_mul_right (2 * m + 2) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  refine ⟨conjL_below _ _ ?_, h⟩
  simp only [List.forall_mem_map, List.mem_range, Fm.Below]
  intro i hi
  omega

lemma eqF_below (m j k : ℕ) (hj : j < k) : (eqF m j).Below (k * (2 * m + 2)) := by
  have h : off m j + (2 * m + 2) ≤ k * (2 * m + 2) := by
    unfold off
    have := Nat.mul_le_mul_right (2 * m + 2) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  have h0 : off m 0 = 0 := by simp [off]
  refine conjL_below _ _ ?_
  simp only [List.forall_mem_map, List.mem_range, Fm.Below, h0]
  intro i hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

lemma collF_below (m k : ℕ) : (collF m k).Below (k * (2 * m + 2)) := by
  refine conjL_below _ _ ?_
  simp only [List.forall_mem_map, List.mem_range]
  intro j hj
  exact ⟨shapeF_below m j k hj, eqF_below m j k hj⟩

lemma collF_sz (m k : ℕ) : (collF m k).sz ≤ k * (20 * m + 20) + 1 := by
  have h1 : ∀ j, (shapeF m j).sz ≤ 2 * m + 5 := by
    intro j
    have := conjL_sz ((List.range m).map (fun i => Fm.var (off m j + 2 * i))) 1
      (by simp [Fm.sz])
    simp only [List.length_map, List.length_range] at this
    simp only [shapeF, Fm.sz]
    omega
  have h2 : ∀ j, (eqF m j).sz ≤ m * 10 + 1 := by
    intro j
    have := conjL_sz ((List.range m).map (fun i =>
      Fm.disj (.conj (.var (off m j + (2 * i + 1))) (.var (off m 0 + (2 * i + 1))))
        (.conj (.neg (.var (off m j + (2 * i + 1)))) (.neg (.var (off m 0 + (2 * i + 1))))))) 9
      (by simp [Fm.sz])
    simp only [List.length_map, List.length_range] at this
    exact this
  have := conjL_sz ((List.range k).map (fun j => Fm.conj (shapeF m j) (eqF m j))) (12 * m + 7)
    (by
      simp only [List.forall_mem_map, List.mem_range, Fm.sz]
      intro j _
      have := h1 j; have := h2 j; omega)
  simp only [List.length_map, List.length_range] at this
  refine this.trans ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1

/-! ### The distinguisher -/

/-- A distinguisher that asks the constant queries `xs` and applies the formula to the answers. -/
lemma exists_dist (n ar : ℕ) (xs : List (List Bool)) (hxs : ∀ x ∈ xs, x.length = n) (f : Fm)
    (hf : f.Below ar) :
    ∃ D : OracleDist, D.size ≤ ar + xs.length + xs.length * (2 * n) + (f.sz + 1) ∧
      ∀ O : List Bool → List Bool, D.run n O = f.ev (padIn ar (tup (xs.map O))) := by
  have hQ : ∀ x : List Bool, ∃ C : MCircuit ar, C.size = 2 * x.length ∧
      ∀ w : List Bool, w.length = ar → C.eval w = x := fun x => exists_const ar x
  choose Q hQs hQe using hQ
  obtain ⟨F, hFs, hFe⟩ := exists_circuit ar f hf
  have hpad : ∀ s : List Bool, (padIn ar s).length = ar := by
    intro s; simp [padIn]; omega
  refine ⟨⟨ar, xs.map Q, F⟩, ?_, ?_⟩
  · unfold OracleDist.size
    simp only [List.length_map, List.map_map]
    have : (xs.map ((fun Q => Q.size) ∘ Q)).sum ≤ xs.length * (2 * n) := by
      have := List.sum_le_card_nsmul (xs.map ((fun Q => Q.size) ∘ Q)) (2 * n) (by
        simp only [List.forall_mem_map, Function.comp]
        intro x hx
        rw [hQs, hxs x hx])
      simpa using this
    omega
  · intro O
    have hfold : ∀ (l : List (List Bool)) (ans : List (List Bool)), (∀ x ∈ l, x.length = n) →
        (l.map Q).foldl (fun ans q => ans ++
          [O ((q.eval (padIn ar (tup ans)) ++ List.replicate n false).take n)]) ans =
          ans ++ l.map O := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro ans h
        have ha : ((Q a).eval (padIn ar (tup ans)) ++ List.replicate n false).take n = a := by
          rw [hQe a _ (hpad _)]
          exact List.take_left' (h a (by simp))
        simp only [List.map_cons, List.foldl_cons, ha]
        rw [ih _ (fun x hx => h x (by simp [hx]))]
        simp
    unfold OracleDist.run
    simp only
    rw [hfold xs [] hxs]
    simp only [List.nil_append]
    rw [hFe _ (hpad _)]
    rfl

/-- The collision test on `k` fixed queries. -/
lemma exists_collision_dist (n m k : ℕ) (x : Fin k → (Fin n → Bool)) :
    ∃ D : OracleDist, D.size ≤ k * (2 * m + 2) + k + k * (2 * n) + (k * (20 * m + 20) + 2) ∧
      ∀ O : List Bool → List Bool,
        (D.run n O = true ↔ (∀ j, (O (List.ofFn (x j))).length = m) ∧
          ∀ j j', O (List.ofFn (x j)) = O (List.ofFn (x j'))) := by
  obtain ⟨D, hDs, hDr⟩ := exists_dist n (k * (2 * m + 2))
    (List.ofFn (fun j => List.ofFn (x j))) (by simp [List.forall_mem_ofFn_iff]) (collF m k)
    (collF_below m k)
  refine ⟨D, ?_, fun O => ?_⟩
  · have := collF_sz m k
    simp only [List.length_ofFn] at hDs
    omega
  · rw [hDr]
    set l := (List.ofFn (fun j => List.ofFn (x j))).map O with hl
    have hll : l.length = k := by simp [hl]
    have hmem : ∀ s, s ∈ l ↔ ∃ j, O (List.ofFn (x j)) = s := by
      intro s
      simp [hl, List.map_ofFn, List.mem_ofFn, Function.comp]
    have rhs : ((∀ j, (O (List.ofFn (x j))).length = m) ∧
          ∀ j j', O (List.ofFn (x j)) = O (List.ofFn (x j'))) ↔
        (∀ s ∈ l, s.length = m) ∧ ∀ s ∈ l, ∀ s' ∈ l, s = s' := by
      simp only [hmem]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun s ⟨j, hj⟩ => hj ▸ h1 j, fun s ⟨j, hj⟩ s' ⟨j', hj'⟩ => hj ▸ hj' ▸ h2 j j'⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun j => h1 _ ⟨j, rfl⟩, fun j j' => h2 _ ⟨j, rfl⟩ _ ⟨j', rfl⟩⟩
    rw [rhs]
    -- the padded input starts with the encoding of the answers
    have hbelow := collF_below m k
    have hagree : ∀ (f : Fm) (a : ℕ) (u v : List Bool), f.Below a →
        (∀ i < a, u.getD i false = v.getD i false) → f.ev u = f.ev v := by
      intro f a u v hb huv
      induction f with
      | var i => exact huv i hb
      | tru => rfl
      | neg g ih => simp only [Fm.ev, ih hb]
      | conj g h ig ih => simp only [Fm.ev, ig hb.1, ih hb.2]
      | disj g h ig ih => simp only [Fm.ev, ig hb.1, ih hb.2]
    have hpad : (collF m k).ev (padIn (k * (2 * m + 2)) (tup l)) =
        (collF m k).ev (tup l ++ (true :: List.replicate (k * (2 * m + 2)) false)) := by
      refine hagree _ _ _ _ hbelow (fun i hi => ?_)
      unfold padIn
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    rw [hpad]
    exact collF_ev m k l hll _

/-- The length test: one query, checking that the answer has length `m`. -/
lemma exists_length_dist (n m : ℕ) :
    ∃ D : OracleDist, D.size ≤ 1 * (2 * m + 2) + 1 + 1 * (2 * n) + (1 * (20 * m + 20) + 2) ∧
      ∀ O : List Bool → List Bool,
        (D.run n O = true ↔ (O (List.replicate n false)).length = m) := by
  obtain ⟨D, hs, hr⟩ := exists_collision_dist n m 1 (fun _ _ => false)
  refine ⟨D, hs, fun O => ?_⟩
  rw [hr]
  have : List.ofFn (fun _ : Fin n => false) = List.replicate n false := by
    simp
  simp only [this, forall_const, implies_true, and_true]

/-! ### Counting -/

lemma coinAvg_mono {m : ℕ} {f g : (Fin m → Bool) → ℝ} (h : ∀ r, f r ≤ g r) :
    coinAvg m f ≤ coinAvg m g := by
  unfold coinAvg
  gcongr with r
  exact h r

lemma coinAvg_const (m : ℕ) (c : ℝ) : coinAvg m (fun _ => c) = c := by
  simp [coinAvg, Finset.card_univ]

lemma coinAvg_add (m : ℕ) (f g : (Fin m → Bool) → ℝ) :
    coinAvg m (fun r => f r + g r) = coinAvg m f + coinAvg m g := by
  simp [coinAvg, Finset.sum_add_distrib, add_div]

lemma coinAvg_mul (m : ℕ) (c : ℝ) (f : (Fin m → Bool) → ℝ) :
    coinAvg m (fun r => c * f r) = c * coinAvg m f := by
  simp [coinAvg, ← Finset.mul_sum, mul_div_assoc]

lemma coinAvg_nonneg (m : ℕ) (f : (Fin m → Bool) → ℝ) (h : ∀ r, 0 ≤ f r) : 0 ≤ coinAvg m f :=
  div_nonneg (Finset.sum_nonneg (fun r _ => h r)) (by positivity)

lemma coinAvg_le_one (m : ℕ) (f : (Fin m → Bool) → ℝ) (h : ∀ r, f r ≤ 1) : coinAvg m f ≤ 1 := by
  refine (coinAvg_mono (g := fun _ => 1) h).trans ?_
  rw [coinAvg_const]

open Classical in
/-- Probability that a uniformly random function takes equal values at `k` distinct points. -/
lemma card_const_on {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (k : ℕ) (hk : 0 < k) (x : Fin k → α) (hx : Function.Injective x) :
    (Finset.univ.filter (fun R : α → β => ∀ j j', R (x j) = R (x j'))).card ≤
      Fintype.card β * Fintype.card β ^ (Fintype.card α - k) := by
  set S := Finset.univ.image x with hS
  have hScard : S.card = k := by
    rw [hS, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  set T := (Finset.univ.filter (fun R : α → β => ∀ j j', R (x j) = R (x j')))
  let enc : (α → β) → β × ({a // a ∉ S} → β) := fun R => (R (x ⟨0, hk⟩), fun a => R a.1)
  have hinj : Set.InjOn enc T := by
    intro R hR R' hR' h
    simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hR hR'
    simp only [enc, Prod.mk.injEq] at h
    funext a
    by_cases ha : a ∈ S
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ha
      rw [hR j ⟨0, hk⟩, hR' j ⟨0, hk⟩]
      exact h.1
    · exact congrFun h.2 ⟨a, ha⟩
  have := Finset.card_le_card_of_injOn enc (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
  refine this.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]

end Dev.L410
end NearOptOWF
end

section
namespace NearOptOWF
open LaconicBarrier

namespace Dev.L410
open Dev.Formula
open scoped Classical

/-- The collision probability bound: the number of keys with a large fibre is small. -/
lemma bad_bound (K : KeyedFam) (n m k lam t : ℕ) (hk : 0 < k) (hkt : 2 * k ≤ t) (eps : ℝ)
    (heps : 0 ≤ eps)
    (hsec : ∀ x : Fin k → (Fin n → Bool), ∀ D : OracleDist,
      D.size ≤ k * (2 * m + 2) + k + k * (2 * n) + (k * (20 * m + 20) + 2) →
      |coinAvg (K.keyLen lam n m) (fun key =>
          if D.run n (K.circ lam n m key).eval = true then 1 else 0) -
        (∑ R : (Fin n → Bool) → (Fin m → Bool),
            (if D.run n (fun q => List.ofFn (R (fun i => q.getD (i : ℕ) false))) = true
              then 1 else 0 : ℝ)) /
          (Fintype.card ((Fin n → Bool) → (Fin m → Bool)) : ℝ)| ≤ eps) :
    coinAvg (K.keyLen lam n m) (fun key =>
        if (K.circ lam n m key).outs.length = m ∧ ∃ y : Fin m → Bool,
          t ≤ (Finset.univ.filter (fun x : Fin n → Bool =>
            (K.circ lam n m key).eval (bits x) = bits y)).card then 1 else 0) *
      ((t : ℝ) / 2) ^ k ≤
      (2 : ℝ) ^ (n * k) * (((2 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ k) + eps) := by
  set inj : Finset (Fin k → (Fin n → Bool)) :=
    Finset.univ.filter (fun x => Function.Injective x) with hinj
  set P : (Fin (K.keyLen lam n m) → Bool) → (Fin k → (Fin n → Bool)) → Prop := fun key x =>
    (∀ j, ((K.circ lam n m key).eval (bits (x j))).length = m) ∧
      ∀ j j', (K.circ lam n m key).eval (bits (x j)) = (K.circ lam n m key).eval (bits (x j')) with hP
  -- upper bound for each tuple of distinct points
  have upper : ∀ x ∈ inj, coinAvg (K.keyLen lam n m) (fun key => if P key x then 1 else 0) ≤
      (2 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ k + eps := by
    intro x hx
    have hxi : Function.Injective x := by simpa [hinj] using hx
    obtain ⟨D, hDs, hDr⟩ := exists_collision_dist n m k x
    have h := hsec x D hDs
    have e1 : (fun key => if D.run n (K.circ lam n m key).eval = true then (1 : ℝ) else 0) =
        fun key => if P key x then 1 else 0 := by
      funext key
      exact if_congr (hDr _) rfl rfl
    have hq : ∀ (R : (Fin n → Bool) → (Fin m → Bool)) (j : Fin k),
        List.ofFn (R (fun i => (List.ofFn (x j)).getD (i : ℕ) false)) = List.ofFn (R (x j)) := by
      intro R j
      have : (fun i : Fin n => (List.ofFn (x j)).getD (i : ℕ) false) = x j := by
        funext i
        simp
      rw [this]
    have e2 : (∑ R : (Fin n → Bool) → (Fin m → Bool),
        (if D.run n (fun q => List.ofFn (R (fun i => q.getD (i : ℕ) false))) = true
          then 1 else 0 : ℝ)) =
        ((Finset.univ.filter (fun R : (Fin n → Bool) → (Fin m → Bool) =>
          ∀ j j', R (x j) = R (x j'))).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl (fun R _ => if_congr ?_ rfl rfl)
      rw [hDr]
      simp only [hq, List.length_ofFn, implies_true, true_and, List.ofFn_inj]
    rw [e1, e2] at h
    have hcard := card_const_on (β := Fin m → Bool) k hk x hxi
    have hkn : k ≤ Fintype.card (Fin n → Bool) := by
      simpa using Fintype.card_le_of_injective x hxi
    have frac : ((Finset.univ.filter (fun R : (Fin n → Bool) → (Fin m → Bool) =>
          ∀ j j', R (x j) = R (x j'))).card : ℝ) /
        (Fintype.card ((Fin n → Bool) → (Fin m → Bool)) : ℝ) ≤
        (2 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ k := by
      rw [Fintype.card_fun (α := Fin n → Bool),
        div_le_div_iff₀ (by exact_mod_cast pow_pos Fintype.card_pos _) (by positivity)]
      have hB : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
      have := Nat.mul_le_mul_right ((2 ^ m) ^ k) hcard
      rw [hB] at this ⊢
      have e : 2 ^ m * (2 ^ m) ^ (Fintype.card (Fin n → Bool) - k) * (2 ^ m) ^ k =
          2 ^ m * (2 ^ m) ^ Fintype.card (Fin n → Bool) := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
      rw [e] at this
      exact_mod_cast this
    have := (abs_le.1 h).2
    linarith
  -- lower bound for each bad key
  have lower : ∀ key : Fin (K.keyLen lam n m) → Bool,
      (if (K.circ lam n m key).outs.length = m ∧ ∃ y : Fin m → Bool,
          t ≤ (Finset.univ.filter (fun x : Fin n → Bool =>
            (K.circ lam n m key).eval (bits x) = bits y)).card then (1 : ℝ) else 0) *
        ((t : ℝ) / 2) ^ k ≤ ∑ x ∈ inj, (if P key x then (1 : ℝ) else 0) := by
    intro key
    split_ifs with hbad
    swap
    · rw [zero_mul]
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    rw [one_mul]
    obtain ⟨_, y, hy⟩ := hbad
    set S := Finset.univ.filter (fun x : Fin n → Bool => (K.circ lam n m key).eval (bits x) = bits y)
      with hS
    have hsub : Finset.univ.image (fun e : Fin k ↪ S => fun j => ((e j : S) : Fin n → Bool)) ⊆
        inj.filter (fun x => P key x) := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
      have hv : ∀ j, (K.circ lam n m key).eval (bits ((e j : S) : Fin n → Bool)) = bits y := by
        intro j
        exact (Finset.mem_filter.1 (e j).2).2
      refine Finset.mem_filter.2 ⟨?_, ?_, ?_⟩
      · rw [hinj, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Subtype.val_injective.comp e.injective⟩
      · intro j
        rw [hv j]
        simp [bits]
      · intro j j'
        rw [hv j, hv j']
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (by
      intro e e' h
      ext1 j
      exact Subtype.val_injective (congrFun h j)), Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_coe] at hcard
    have h1 : (S.card + 1 - k) ^ k ≤ S.card.descFactorial k := Nat.pow_sub_le_descFactorial _ _
    have h2 : (t : ℝ) / 2 ≤ ((S.card + 1 - k : ℕ) : ℝ) := by
      have : t ≤ 2 * (S.card + 1 - k) := by omega
      have : (t : ℝ) ≤ 2 * ((S.card + 1 - k : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc ((t : ℝ) / 2) ^ k ≤ (((S.card + 1 - k : ℕ) : ℝ)) ^ k := by
          exact pow_le_pow_left₀ (by positivity) h2 k
      _ ≤ ((inj.filter (fun x => P key x)).card : ℝ) := by
          exact_mod_cast h1.trans hcard
      _ = ∑ x ∈ inj, (if P key x then (1 : ℝ) else 0) := by rw [Finset.sum_boole]
  have := coinAvg_mono (m := K.keyLen lam n m) lower
  have comm : coinAvg (K.keyLen lam n m) (fun key => ∑ x ∈ inj, (if P key x then (1 : ℝ) else 0)) =
      ∑ x ∈ inj, coinAvg (K.keyLen lam n m) (fun key => if P key x then 1 else 0) := by
    unfold coinAvg
    rw [Finset.sum_comm, Finset.sum_div]
  rw [comm] at this
  have e : ∀ (f : (Fin (K.keyLen lam n m) → Bool) → ℝ) (c : ℝ),
      coinAvg (K.keyLen lam n m) (fun key => f key * c) = coinAvg (K.keyLen lam n m) f * c := by
    intro f c
    unfold coinAvg
    rw [← Finset.sum_mul, div_mul_eq_mul_div]
  rw [e] at this
  refine this.trans ((Finset.sum_le_sum upper).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : inj.card ≤ 2 ^ (n * k) := by
    refine (Finset.card_le_univ _).trans (le_of_eq ?_)
    simp [pow_mul]
  exact_mod_cast this

/-- The arithmetic of the max-load step. -/
lemma arith_bad (n m k t : ℕ) (p : ℝ) (hp : 0 ≤ p) (eps : ℝ) (heps : 0 ≤ eps)
    (hnm : 32 ≤ n * m) (hm : 1 ≤ m) (hn : 32 ≤ n) (hk : k = n * m / 2)
    (ht : (n : ℝ) * m * 2 ^ n ≤ t * 2 ^ m)
    (heps' : eps * (2 : ℝ) ^ ((m + 1) * k) ≤ (2 : ℝ)⁻¹ ^ (n * m))
    (h : p * ((t : ℝ) / 2) ^ k ≤ (2 : ℝ) ^ (n * k) * (((2 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ k) + eps)) :
    p ≤ 2 * (2 : ℝ)⁻¹ ^ (n * m) := by
  have hnm' : (32 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnm
  have ht0 : (0 : ℝ) < t := by
    have h1 : (0 : ℝ) < (n : ℝ) * m * 2 ^ n := by
      have : (0 : ℝ) < (n : ℝ) * m := by linarith
      positivity
    have h2 := lt_of_lt_of_le h1 ht
    exact pos_of_mul_pos_left h2 (by positivity)
  set q : ℝ := (2 : ℝ) ^ (n + 1) / t with hq
  have hq0 : 0 ≤ q := by positivity
  -- q ≤ 2^(m+1)/(nm)
  have hqle : q ≤ (2 : ℝ) ^ m * (2 / ((n : ℝ) * m)) := by
    rw [hq, ← mul_div_assoc, div_le_div_iff₀ ht0 (by linarith), pow_succ]
    calc (2 : ℝ) ^ n * 2 * ((n : ℝ) * m) = 2 * ((n : ℝ) * m * 2 ^ n) := by ring
      _ ≤ 2 * (t * 2 ^ m) := by linarith
      _ = 2 ^ m * 2 * t := by ring
  have hp1 : p ≤ q ^ k * (((2 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ k) + eps) := by
    have h2 : (0 : ℝ) < ((t : ℝ) / 2) ^ k := by positivity
    have e : q ^ k * (((2 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ k) + eps) * ((t : ℝ) / 2) ^ k =
        (2 : ℝ) ^ (n * k) * (((2 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ k) + eps) := by
      have : q ^ k * ((t : ℝ) / 2) ^ k = (2 : ℝ) ^ (n * k) := by
        rw [← mul_pow, pow_mul, hq, pow_succ]
        congr 1
        field_simp
      rw [← this]
      ring
    rw [← e] at h
    exact le_of_mul_le_mul_right h h2
  have hm2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hr : 2 / ((n : ℝ) * m) ≤ (2 : ℝ)⁻¹ ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    norm_num
    linarith
  have term1 : q ^ k * ((2 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ k) ≤ (2 : ℝ)⁻¹ ^ (n * m) := by
    have h1 : q ^ k ≤ ((2 : ℝ) ^ m) ^ k * ((2 : ℝ)⁻¹ ^ 4) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hq0 (hqle.trans (mul_le_mul_of_nonneg_left hr hm2.le)) k
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    have e : ((2 : ℝ) ^ m) ^ k * ((2 : ℝ)⁻¹ ^ 4) ^ k * ((2 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ k) =
        (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (4 * k) := by
      rw [pow_mul (2 : ℝ)⁻¹]
      field_simp
    rw [e]
    have hexp : n * m + m ≤ 4 * k := by
      have h2k : n * m ≤ 2 * k + 1 := by omega
      have : m + 2 ≤ n * m := by
        have := Nat.mul_le_mul_right m hn
        omega
      omega
    have : (2 : ℝ)⁻¹ ^ (4 * k) ≤ (2 : ℝ)⁻¹ ^ (n * m + m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    refine (mul_le_mul_of_nonneg_left this hm2.le).trans (le_of_eq ?_)
    rw [pow_add, mul_left_comm, ← mul_pow]
    norm_num
  have term2 : q ^ k * eps ≤ (2 : ℝ)⁻¹ ^ (n * m) := by
    have h2 : 2 / ((n : ℝ) * m) ≤ 2 := by
      refine hr.trans (by norm_num)
    have h1 : q ^ k ≤ (2 : ℝ) ^ ((m + 1) * k) := by
      rw [pow_mul, pow_succ]
      exact pow_le_pow_left₀ hq0 (hqle.trans (mul_le_mul_of_nonneg_left h2 hm2.le)) k
    calc q ^ k * eps ≤ (2 : ℝ) ^ ((m + 1) * k) * eps := mul_le_mul_of_nonneg_right h1 heps
      _ = eps * (2 : ℝ) ^ ((m + 1) * k) := mul_comm _ _
      _ ≤ _ := heps'
  rw [mul_add] at hp1
  linarith

end Dev.L410

open Dev.L410 Dev.Formula
open scoped Classical in
theorem chk_lemma_4_10 (K : KeyedFam) (hK : K.IsSubexpPRF) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ n₀ : ℕ, ∀ n m lam : ℕ, n₀ ≤ n → 1 ≤ m → (n + m) ^ k₀ ≤ lam →
      ∀ (a : ℕ) (A : List Bool → List Bool → (Fin a → Bool) → List Bool) (ε : ℝ),
        ε ≤ coinAvg (K.keyLen lam n m) (fun key => coinAvg n (fun x => coinAvg a (fun r =>
          if (A (K.circ lam n m key).code ((K.circ lam n m key).eval (bits x)) r).length = n ∧
              (K.circ lam n m key).eval
                (A (K.circ lam n m key).code ((K.circ lam n m key).eval (bits x)) r) =
                (K.circ lam n m key).eval (bits x)
          then 1 else 0))) →
        (2 : ℝ) ^ (((min n m : ℕ) : ℝ) - (m : ℝ)) / ((n : ℝ) * m) * ε - (2 : ℝ) ^ (-(c * n * m)) ≤
          coinAvg (K.keyLen lam n m) (fun key => coinAvg m (fun y => coinAvg a (fun r =>
            if (A (K.circ lam n m key).code (bits y) r).length = n ∧
                (K.circ lam n m key).eval (A (K.circ lam n m key).code (bits y) r) = bits y
            then 1 else 0))) := by
  obtain ⟨δ, hδ, hsec⟩ := hK
  have hp := hsec (Polynomial.C 100 * Polynomial.X + Polynomial.C 100)
  rw [Filter.eventually_atTop] at hp
  obtain ⟨Λ, hΛ⟩ := hp
  refine ⟨1 / 2, by norm_num, max 4 ⌈4 / δ⌉₊, max 32 Λ, ?_⟩
  intro n m lam hn hm hlam a A ε hε
  have hn32 : 32 ≤ n := le_trans (le_max_left _ _) hn
  have hnm : 32 ≤ n * m := le_trans hn32 (Nat.le_mul_of_pos_right n hm)
  set s := n + m with hs
  have hs1 : 1 ≤ s := by omega
  have hs4 : s ^ 4 ≤ lam := le_trans (pow_le_pow_right₀ hs1 (le_max_left _ _)) hlam
  have hslam : s ≤ lam := le_trans (Nat.le_self_pow (by norm_num) s) hs4
  have hs3 : s ^ 3 ≤ lam := le_trans (pow_le_pow_right₀ hs1 (by norm_num)) hs4
  have hΛlam : Λ ≤ lam := le_trans (le_trans (le_max_right _ _) hn) (by omega)
  have hsec' := hΛ lam hΛlam n m
    (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega)
    (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega)
  have hpe : (Polynomial.C 100 * Polynomial.X + Polynomial.C 100 : Polynomial ℕ).eval lam =
      100 * lam + 100 := by simp
  rw [hpe] at hsec'
  set eps : ℝ := (2 : ℝ) ^ (-(lam : ℝ) ^ δ) with hepsdef
  have heps : 0 ≤ eps := by positivity
  -- lambda^δ is large
  have hbig : ((s ^ 4 : ℕ) : ℝ) ≤ (lam : ℝ) ^ δ := by
    have h1 : ((s : ℝ) ^ (max 4 ⌈4 / δ⌉₊ : ℕ)) ≤ lam := by exact_mod_cast hlam
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδ.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    refine le_trans ?_ h2
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs1) ?_
    have h3 : 4 / δ ≤ ((max 4 ⌈4 / δ⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hδ] at h3
    exact_mod_cast h3
  have heps2 : ∀ e : ℕ, e ≤ s ^ 4 → eps * (2 : ℝ) ^ e ≤ 1 := by
    intro e he
    have h1 : (e : ℝ) ≤ (lam : ℝ) ^ δ := le_trans (by exact_mod_cast he) hbig
    rw [hepsdef, ← Real.rpow_natCast 2 e, ← Real.rpow_add two_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hnms : n * m ≤ s ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hs34 : 2 * s ^ 3 ≤ s ^ 4 := by
    rw [pow_succ s 3, mul_comm (s ^ 3)]
    exact Nat.mul_le_mul_right _ (by omega)
  have heps3 : ∀ e : ℕ, e + n * m ≤ s ^ 4 → eps * (2 : ℝ) ^ e ≤ (2 : ℝ)⁻¹ ^ (n * m) := by
    intro e he
    have := heps2 _ he
    rw [pow_add, ← mul_assoc] at this
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    exact this
  -- notation
  set f := fun key => K.circ lam n m key with hf
  set k := n * m / 2 with hk
  set t := n * m * max 1 (2 ^ (n - m)) with ht
  have hk0 : 0 < k := by omega
  have hkt : 2 * k ≤ t := by
    have : n * m ≤ t := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hkle : k ≤ n * m := Nat.div_le_self _ _
  -- size of the distinguishers
  have hsize : ∀ j : ℕ, j ≤ s ^ 2 →
      j * (2 * m + 2) + j + j * (2 * n) + (j * (20 * m + 20) + 2) ≤ 100 * lam + 100 := by
    intro j hj
    have e : j * (2 * m + 2) + j + j * (2 * n) + (j * (20 * m + 20) + 2) =
        j * (22 * m + 2 * n + 23) + 2 := by ring
    have h1 : 22 * m + 2 * n + 23 ≤ 45 * s := by omega
    have h2 : j * (22 * m + 2 * n + 23) ≤ s ^ 2 * (45 * s) := Nat.mul_le_mul hj h1
    have h3 : s ^ 2 * (45 * s) = 45 * s ^ 3 := by ring
    omega
  -- bad keys: large fibre
  have hbad := bad_bound K n m k lam t hk0 hkt eps heps (fun x D hD =>
    hsec' D (hD.trans (hsize k (le_trans hkle hnms))))
  set pbad := coinAvg (K.keyLen lam n m) (fun key =>
        if (K.circ lam n m key).outs.length = m ∧ ∃ y : Fin m → Bool,
          t ≤ (Finset.univ.filter (fun x : Fin n → Bool =>
            (K.circ lam n m key).eval (bits x) = bits y)).card then (1 : ℝ) else 0) with hpbad
  have ht2 : (n : ℝ) * m * 2 ^ n ≤ (t : ℝ) * 2 ^ m := by
    have : n * m * 2 ^ n ≤ t * 2 ^ m := by
      rw [ht, mul_assoc (n * m)]
      refine Nat.mul_le_mul_left _ ?_
      have : 2 ^ n ≤ 2 ^ (n - m) * 2 ^ m := by
        rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
      exact this.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    exact_mod_cast this
  have hpbad_le : pbad ≤ 2 * (2 : ℝ)⁻¹ ^ (n * m) := by
    refine arith_bad n m k t pbad (coinAvg_nonneg _ _ (fun _ => by split_ifs <;> norm_num)) eps heps
      hnm hm hn32 rfl ht2 (heps3 _ ?_) hbad
    have h1 : (m + 1) * k ≤ s * s ^ 2 := Nat.mul_le_mul (by omega) (le_trans hkle hnms)
    have h2 : s * s ^ 2 = s ^ 3 := by ring
    have h3 : n * m ≤ s ^ 3 := le_trans hnms (pow_le_pow_right₀ hs1 (by norm_num))
    omega
  -- wrong output length
  set pgoodlen := coinAvg (K.keyLen lam n m)
    (fun key => if (K.circ lam n m key).outs.length = m then (1 : ℝ) else 0) with hpg
  have hlen : 1 - pgoodlen ≤ (2 : ℝ)⁻¹ ^ (n * m) := by
    obtain ⟨D, hDs, hDr⟩ := exists_length_dist n m
    have h := hsec' D (hDs.trans (hsize 1 (Nat.one_le_pow _ _ hs1)))
    have e1 : (fun key => if D.run n (K.circ lam n m key).eval = true then (1 : ℝ) else 0) =
        fun key => if (K.circ lam n m key).outs.length = m then 1 else 0 := by
      funext key
      refine if_congr ?_ rfl rfl
      rw [hDr]
      unfold MCircuit.eval
      rw [List.length_map]
    have e2 : (∑ R : (Fin n → Bool) → (Fin m → Bool),
        (if D.run n (fun q => List.ofFn (R (fun i => q.getD (i : ℕ) false))) = true
          then 1 else 0 : ℝ)) / (Fintype.card ((Fin n → Bool) → (Fin m → Bool)) : ℝ) = 1 := by
      have : ∀ R : (Fin n → Bool) → (Fin m → Bool),
          D.run n (fun q => List.ofFn (R (fun i => q.getD (i : ℕ) false))) = true := by
        intro R
        rw [hDr]
        simp
      simp only [this, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact div_self (by exact_mod_cast Fintype.card_ne_zero)
    rw [e1, e2] at h
    have h' := (abs_le.1 h).1
    have : eps ≤ (2 : ℝ)⁻¹ ^ (n * m) := by
      have := heps3 0 (by
        have : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
        omega)
      simpa using this
    linarith
  -- the main inequality
  set Inv : (Fin (K.keyLen lam n m) → Bool) → (Fin m → Bool) → ℝ := fun key y =>
    coinAvg a (fun r =>
      if (A (K.circ lam n m key).code (bits y) r).length = n ∧
          (K.circ lam n m key).eval (A (K.circ lam n m key).code (bits y) r) = bits y
      then 1 else 0) with hInv
  have hInv0 : ∀ key y, 0 ≤ Inv key y := fun key y =>
    coinAvg_nonneg _ _ (fun _ => by split_ifs <;> norm_num)
  set E := coinAvg (K.keyLen lam n m) (fun key => coinAvg m (fun y => Inv key y)) with hE
  have hE0 : 0 ≤ E := coinAvg_nonneg _ _ (fun key => coinAvg_nonneg _ _ (hInv0 key))
  set B : ℝ := (n : ℝ) * m * 2 ^ (m - min n m) with hB
  have htB : (t : ℝ) * 2 ^ m = B * 2 ^ n := by
    have : t * 2 ^ m = n * m * 2 ^ (m - min n m) * 2 ^ n := by
      have h1 : max 1 (2 ^ (n - m)) = 2 ^ (n - m) := max_eq_right (Nat.one_le_two_pow)
      rw [ht, h1, mul_assoc, mul_assoc (n * m), ← pow_add, ← pow_add]
      congr 2
      omega
    rw [hB]
    exact_mod_cast this
  have hB1 : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast (le_trans (by norm_num) hnm : 1 ≤ n * m)
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ one_le_two)
  have key_bound : ∀ key : Fin (K.keyLen lam n m) → Bool,
      coinAvg n (fun x => coinAvg a (fun r =>
          if (A (K.circ lam n m key).code ((K.circ lam n m key).eval (bits x)) r).length = n ∧
              (K.circ lam n m key).eval
                (A (K.circ lam n m key).code ((K.circ lam n m key).eval (bits x)) r) =
                (K.circ lam n m key).eval (bits x)
          then 1 else 0)) ≤
        B * coinAvg m (fun y => Inv key y) +
          ((if (K.circ lam n m key).outs.length = m ∧ ∃ y : Fin m → Bool,
              t ≤ (Finset.univ.filter (fun x : Fin n → Bool =>
                (K.circ lam n m key).eval (bits x) = bits y)).card then (1 : ℝ) else 0) +
            (1 - if (K.circ lam n m key).outs.length = m then (1 : ℝ) else 0)) := by
    intro key
    have hle1 : coinAvg n (fun x => coinAvg a (fun r =>
          if (A (K.circ lam n m key).code ((K.circ lam n m key).eval (bits x)) r).length = n ∧
              (K.circ lam n m key).eval
                (A (K.circ lam n m key).code ((K.circ lam n m key).eval (bits x)) r) =
                (K.circ lam n m key).eval (bits x)
          then 1 else 0)) ≤ 1 :=
      coinAvg_le_one _ _ (fun x => coinAvg_le_one _ _ (fun r => by split_ifs <;> norm_num))
    have hI0 : 0 ≤ B * coinAvg m (fun y => Inv key y) :=
      mul_nonneg (by linarith) (coinAvg_nonneg _ _ (hInv0 key))
    by_cases hl : (K.circ lam n m key).outs.length = m
    swap
    · rw [if_neg (fun h => hl h.1), if_neg hl]
      linarith
    rw [if_pos hl]
    by_cases hb : ∃ y : Fin m → Bool, t ≤ (Finset.univ.filter (fun x : Fin n → Bool =>
        (K.circ lam n m key).eval (bits x) = bits y)).card
    · rw [if_pos ⟨hl, hb⟩]
      linarith
    rw [if_neg (fun h => hb h.2), sub_self, add_zero, add_zero]
    push Not at hb
    -- the image of `x`
    have hlen' : ∀ x : Fin n → Bool, ((K.circ lam n m key).eval (bits x)).length = m := by
      intro x; simp [MCircuit.eval, hl]
    set Y : (Fin n → Bool) → (Fin m → Bool) := fun x i =>
      ((K.circ lam n m key).eval (bits x)).getD i false with hY
    have hbY : ∀ x, bits (Y x) = (K.circ lam n m key).eval (bits x) := by
      intro x
      apply List.ext_getElem
      · show (List.ofFn (Y x)).length = _
        rw [List.length_ofFn, hlen']
      · intro i h1 h2
        simp only [bits, List.getElem_ofFn, hY]
        exact List.getD_eq_getElem _ _ h2
    have e1 : (fun x : Fin n → Bool => coinAvg a (fun r =>
          if (A (K.circ lam n m key).code ((K.circ lam n m key).eval (bits x)) r).length = n ∧
              (K.circ lam n m key).eval
                (A (K.circ lam n m key).code ((K.circ lam n m key).eval (bits x)) r) =
                (K.circ lam n m key).eval (bits x)
          then 1 else 0)) = fun x => Inv key (Y x) := by
      funext x
      simp only [hInv, hbY]
    rw [e1]
    have hfib : ∀ y, ((Finset.univ.filter (fun x => Y x = y)).card : ℝ) ≤ t := by
      intro y
      have : Finset.univ.filter (fun x => Y x = y) =
          Finset.univ.filter (fun x : Fin n → Bool =>
            (K.circ lam n m key).eval (bits x) = bits y) := by
        refine Finset.filter_congr (fun x _ => ?_)
        rw [← hbY]
        exact (List.ofFn_inj).symm
      rw [this]
      exact_mod_cast (hb y).le
    have hsum : ∑ x, Inv key (Y x) ≤ (t : ℝ) * ∑ y, Inv key y := by
      rw [← Finset.sum_fiberwise Finset.univ Y (fun x => Inv key (Y x)), Finset.mul_sum]
      refine Finset.sum_le_sum (fun y _ => ?_)
      have : ∑ x ∈ Finset.univ.filter (fun x => Y x = y), Inv key (Y x) =
          ((Finset.univ.filter (fun x => Y x = y)).card : ℝ) * Inv key y := by
        rw [Finset.sum_congr rfl (g := fun _ => Inv key y)
          (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]
      rw [this]
      exact mul_le_mul_of_nonneg_right (hfib y) (hInv0 _ _)
    unfold coinAvg
    rw [div_le_iff₀ (by positivity)]
    refine hsum.trans (le_of_eq ?_)
    have : (t : ℝ) = B * 2 ^ n / 2 ^ m := by
      rw [← htB]; field_simp
    rw [this]
    ring
  have main := le_trans hε (coinAvg_mono key_bound)
  rw [coinAvg_add, coinAvg_mul, coinAvg_add, ← hE, ← hpbad] at main
  have e3 : coinAvg (K.keyLen lam n m)
      (fun key => 1 - if (K.circ lam n m key).outs.length = m then (1 : ℝ) else 0) =
      1 - pgoodlen := by
    rw [hpg]
    simp only [coinAvg, Finset.sum_sub_distrib, sub_div]
    simp
  rw [e3] at main
  set β : ℝ := 3 * (2 : ℝ)⁻¹ ^ (n * m) with hβ
  have hεE : ε ≤ B * E + β := by rw [hβ]; linarith
  have hβ0 : 0 ≤ β := by positivity
  have hfac : (2 : ℝ) ^ (((min n m : ℕ) : ℝ) - (m : ℝ)) / ((n : ℝ) * m) = 1 / B := by
    have h1 : min n m ≤ m := min_le_right _ _
    rw [show ((min n m : ℕ) : ℝ) - (m : ℝ) = -((m - min n m : ℕ) : ℝ) by
      rw [Nat.cast_sub h1]; ring]
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, hB]
    have : (0 : ℝ) < (n : ℝ) * m := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hnm : 0 < n * m)
    field_simp
  have hfinal : β ≤ (2 : ℝ) ^ (-(1 / 2 * (n : ℝ) * m)) := by
    have h1 : (2 : ℝ) ^ (-(1 / 2 * (n : ℝ) * m)) = (2 : ℝ) ^ (((n * m : ℕ) : ℝ) / 2) *
        (2 : ℝ)⁻¹ ^ (n * m) := by
      rw [inv_pow, ← Real.rpow_natCast 2 (n * m), ← Real.rpow_neg two_pos.le,
        ← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    rw [h1, hβ]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : (2 : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((n * m : ℕ) : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : (32 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast hnm
      push_cast at this ⊢
      linarith
    rw [Real.rpow_natCast] at h2
    linarith
  rw [hfac]
  refine le_trans ?_ (le_refl E)
  have : 1 / B * ε ≤ E + β := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
    have : β ≤ β * B := le_mul_of_one_le_right hβ0 hB1
    nlinarith
  linarith

end NearOptOWF
end

theorem solution : type_of% @NearOptOWF.chk_lemma_4_10 := @NearOptOWF.chk_lemma_4_10
