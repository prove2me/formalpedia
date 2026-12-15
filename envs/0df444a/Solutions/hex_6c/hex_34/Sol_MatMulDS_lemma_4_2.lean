-- Prove2me | solution 1 for MatMulDS.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:58:18.446468+00:00
-- url     : https://prove2.me/submissions/e4942247-eaa9-4a3a-96fb-d26baa521755

import Mathlib
import Definitions.hex_0c.hex_a2.Def_MatMulDS_BilinearDS
import Definitions.hex_2c.hex_f2.Def_MatMulDS_MM

set_option autoImplicit false

open MatMulDS

namespace L42

variable {F : Type} [Field F]

def run (x : ℕ → F) (vals : List F) (gs : List (LinGate F)) : List F :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) vals

lemma gateValues_eq (C : LinCircuit F) (x : ℕ → F) : C.gateValues x = run x [] C.gates := rfl

lemma run_append (x : ℕ → F) (vals : List F) (g1 g2 : List (LinGate F)) :
    run x vals (g1 ++ g2) = run x (run x vals g1) g2 := by
  simp [run, List.foldl_append]

lemma run_length (x : ℕ → F) (vals : List F) (gs : List (LinGate F)) :
    (run x vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [run]
  | cons g gs ih =>
    have : run x vals (g :: gs) = run x (vals ++ [g.eval x vals]) gs := rfl
    rw [this, ih]; simp; omega

lemma gv_length (C : LinCircuit F) (x : ℕ → F) : (C.gateValues x).length = C.size := by
  rw [gateValues_eq, run_length]; simp [LinCircuit.size]

lemma out_eq (C : LinCircuit F) (x : ℕ → F) (p : ℕ) :
    C.out x p = (C.outputs.map fun o => (C.gateValues x).getD o 0).getD p 0 := rfl

lemma out_big (C : LinCircuit F) (x : ℕ → F) (p : ℕ) (h : C.outputs.length ≤ p) : C.out x p = 0 := by
  rw [out_eq]; apply List.getD_eq_default; simpa using h

def reloc (off : ℕ) (ι : ℕ → LinGate F) : LinGate F → LinGate F
  | .input i => ι i
  | .scale c g => .scale c (off + g)
  | .add g h => .add (off + g) (off + h)

lemma getD_app_right (pre acc : List F) (g : ℕ) :
    (pre ++ acc).getD (pre.length + g) 0 = acc.getD g 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; simp

lemma run_reloc (x' y : ℕ → F) (pre : List F) (ι : ℕ → LinGate F)
    (hι : ∀ i suf, (ι i).eval x' (pre ++ suf) = y i) (gs : List (LinGate F)) :
    ∀ acc, run x' (pre ++ acc) (gs.map (reloc pre.length ι)) = pre ++ run y acc gs := by
  induction gs with
  | nil => intro acc; simp [run]
  | cons g gs ih =>
    intro acc
    have e : (reloc pre.length ι g).eval x' (pre ++ acc) = g.eval y acc := by
      cases g with
      | input i => exact hι i acc
      | scale c g => simp only [reloc, LinGate.eval]; rw [getD_app_right]
      | add g h => simp only [reloc, LinGate.eval]; rw [getD_app_right, getD_app_right]
    have h1 : run x' (pre ++ acc) ((g :: gs).map (reloc pre.length ι)) =
        run x' ((pre ++ acc) ++ [(reloc pre.length ι g).eval x' (pre ++ acc)])
          (gs.map (reloc pre.length ι)) := rfl
    have h2 : run y acc (g :: gs) = run y (acc ++ [g.eval y acc]) gs := rfl
    rw [h1, h2, e, List.append_assoc, ih]

lemma length_blocks {α : Type} (f : ℕ → List α) (s : ℕ) (n : ℕ) (h : ∀ k < n, (f k).length = s) :
    ((List.range n).flatMap f).length = n * s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun k hk => h k (by omega))]
    simp [h n (by omega)]; ring

lemma getD_blocks {α : Type} (f : ℕ → List α) (s : ℕ) (d : α) (n : ℕ)
    (h : ∀ k < n, (f k).length = s) (k g : ℕ) (hk : k < n) (hg : g < s) :
    ((List.range n).flatMap f).getD (k * s + g) d = (f k).getD g d := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl := length_blocks f s n (fun k hk => h k (by omega))
    rw [List.range_succ, List.flatMap_append]
    by_cases hkn : k < n
    · rw [List.getD_append _ _ _ _ (by rw [hl]; nlinarith)]
      exact ih (fun k hk => h k (by omega)) hkn
    · have : k = n := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl]
      simp

def stage (off : ℕ) (C : LinCircuit F) (n : ℕ) (ι : ℕ → ℕ → LinGate F) : List (LinGate F) :=
  (List.range n).flatMap fun k => C.gates.map (reloc (off + k * C.size) (ι k))

lemma stage_length (off : ℕ) (C : LinCircuit F) (n : ℕ) (ι : ℕ → ℕ → LinGate F) :
    (stage off C n ι).length = n * C.size := by
  unfold stage; apply length_blocks; intro k _; simp [LinCircuit.size]

lemma run_stage (x' : ℕ → F) (pre : List F) (C : LinCircuit F) (ι : ℕ → ℕ → LinGate F)
    (y : ℕ → ℕ → F) (n : ℕ)
    (hι : ∀ k < n, ∀ i suf, (ι k i).eval x' (pre ++ suf) = y k i) :
    run x' pre (stage pre.length C n ι) =
      pre ++ (List.range n).flatMap (fun k => C.gateValues (y k)) := by
  induction n with
  | zero => simp [stage, run]
  | succ n ih =>
    have hl := length_blocks (fun k => C.gateValues (y k)) C.size n (fun k _ => gv_length C _)
    unfold stage at ih ⊢
    rw [List.range_succ, List.flatMap_append, run_append, ih (fun k hk => hι k (by omega))]
    simp only [List.flatMap_singleton, List.flatMap_nil, List.append_nil, List.flatMap_append]
    have hlen : (pre ++ (List.range n).flatMap (fun k => C.gateValues (y k))).length
        = pre.length + n * C.size := by rw [List.length_append, hl]
    rw [← hlen]
    have := run_reloc x' (y n) (pre ++ (List.range n).flatMap (fun k => C.gateValues (y k))) (ι n)
      (fun i suf => by rw [List.append_assoc]; exact hι n (by omega) i _) C.gates []
    rw [List.append_nil] at this
    rw [this, gateValues_eq, List.append_assoc]

def og (C : LinCircuit F) (q : ℕ) : Option ℕ :=
  (C.outputs[q]?).bind fun o => if o < C.size then some o else none

lemma og_lt (C : LinCircuit F) (q g : ℕ) (h : og C q = some g) : g < C.size := by
  unfold og at h
  cases h' : C.outputs[q]? with
  | none => rw [h'] at h; simp at h
  | some o =>
    rw [h'] at h
    simp only [Option.bind_some] at h
    split_ifs at h with h2
    · cases h; exact h2

lemma out_og (C : LinCircuit F) (x : ℕ → F) (q : ℕ) :
    C.out x q = match og C q with
      | some g => (C.gateValues x).getD g 0
      | none => 0 := by
  rw [out_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
  unfold og
  cases h' : C.outputs[q]? with
  | none => simp
  | some o =>
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    split_ifs with h2
    · rfl
    · simp only
      apply List.getD_eq_default
      rw [gv_length]; omega

def zg : LinGate F := .scale 0 0

lemma zg_eval (x : ℕ → F) (vals : List F) : (zg : LinGate F).eval x vals = 0 := by
  simp [zg, LinGate.eval]

def inGate : Option ℕ → LinGate F
  | some q => .input q
  | none => zg

def oget (x : ℕ → F) : Option ℕ → F
  | some q => x q
  | none => 0

lemma inGate_eval (x : ℕ → F) (vals : List F) (o : Option ℕ) :
    (inGate o : LinGate F).eval x vals = oget x o := by
  cases o with
  | none => exact zg_eval x vals
  | some q => rfl

def wire2 (C1 : LinCircuit F) (n1 : ℕ) : Option (ℕ × ℕ) → LinGate F
  | some (k, j) =>
    if k < n1 then
      (match og C1 j with
        | some g => .scale 1 (k * C1.size + g)
        | none => zg)
    else zg
  | none => zg

def wval (C1 : LinCircuit F) (n1 : ℕ) (y1 : ℕ → ℕ → F) : Option (ℕ × ℕ) → F
  | some (k, j) => if k < n1 then C1.out (y1 k) j else 0
  | none => 0

lemma wire2_eval (C1 : LinCircuit F) (n1 : ℕ) (y1 : ℕ → ℕ → F) (x : ℕ → F) (w : Option (ℕ × ℕ))
    (suf : List F) :
    (wire2 C1 n1 w).eval x ((List.range n1).flatMap (fun k => C1.gateValues (y1 k)) ++ suf) =
      wval C1 n1 y1 w := by
  have hl := length_blocks (fun k => C1.gateValues (y1 k)) C1.size n1 (fun k _ => gv_length C1 _)
  rcases w with _ | ⟨k, j⟩
  · exact zg_eval _ _
  · unfold wire2 wval
    by_cases hk : k < n1
    · simp only [hk, if_true]
      rw [out_og]
      cases hg : og C1 j with
      | none => exact zg_eval _ _
      | some g =>
        have hgl := og_lt C1 j g hg
        simp only [LinGate.eval, one_mul]
        rw [List.getD_append _ _ _ _ (by rw [hl]; nlinarith)]
        exact getD_blocks _ C1.size 0 n1 (fun k _ => gv_length C1 _) k g hk hgl
    · simp only [hk, if_false]; exact zg_eval _ _

def stageOuts (off : ℕ) (C : LinCircuit F) (n BIG : ℕ) : List ℕ :=
  (List.range n).flatMap fun k =>
    C.outputs.map fun o => if o < C.size then off + k * C.size + o else BIG

lemma stageOuts_length (off : ℕ) (C : LinCircuit F) (n BIG : ℕ) :
    (stageOuts off C n BIG).length = n * C.outputs.length := by
  unfold stageOuts; apply length_blocks; intro k _; simp

lemma stageOuts_getD (off : ℕ) (C : LinCircuit F) (n BIG : ℕ) (G : ℕ → F) (k i : ℕ) (hk : k < n)
    (hi : i < C.outputs.length) :
    ((stageOuts off C n BIG).map G).getD (k * C.outputs.length + i) 0 =
      (C.outputs.map fun o => G (if o < C.size then off + k * C.size + o else BIG)).getD i 0 := by
  unfold stageOuts
  rw [List.map_flatMap]
  rw [getD_blocks _ C.outputs.length 0 n (fun k _ => by simp) k i hk hi]
  simp [Function.comp_def]

def two (C1 : LinCircuit F) (n1 : ℕ) (ι1 : ℕ → ℕ → LinGate F) (C2 : LinCircuit F) (n2 : ℕ)
    (ι2 : ℕ → ℕ → LinGate F) : LinCircuit F :=
  ⟨stage 0 C1 n1 ι1 ++ stage (n1 * C1.size) C2 n2 ι2,
   stageOuts 0 C1 n1 (n1 * C1.size + n2 * C2.size) ++
     stageOuts (n1 * C1.size) C2 n2 (n1 * C1.size + n2 * C2.size)⟩

section two
variable (C1 : LinCircuit F) (n1 : ℕ) (ι1 : ℕ → ℕ → LinGate F) (C2 : LinCircuit F) (n2 : ℕ)
    (ι2 : ℕ → ℕ → LinGate F)

lemma two_size : (two C1 n1 ι1 C2 n2 ι2).size = n1 * C1.size + n2 * C2.size := by
  simp [two, LinCircuit.size, stage_length]

lemma two_outlen : (two C1 n1 ι1 C2 n2 ι2).outputs.length =
    n1 * C1.outputs.length + n2 * C2.outputs.length := by
  simp [two, stageOuts_length]

variable (x : ℕ → F) (y1 y2 : ℕ → ℕ → F)
  (h1 : ∀ k < n1, ∀ i suf, (ι1 k i).eval x suf = y1 k i)
  (h2 : ∀ p < n2, ∀ i suf, (ι2 p i).eval x
      ((List.range n1).flatMap (fun k => C1.gateValues (y1 k)) ++ suf) = y2 p i)

include h1 h2

lemma two_gv : (two C1 n1 ι1 C2 n2 ι2).gateValues x =
    (List.range n1).flatMap (fun k => C1.gateValues (y1 k)) ++
      (List.range n2).flatMap (fun p => C2.gateValues (y2 p)) := by
  have hl := length_blocks (fun k => C1.gateValues (y1 k)) C1.size n1 (fun k _ => gv_length C1 _)
  rw [gateValues_eq]
  show run x [] (stage 0 C1 n1 ι1 ++ stage (n1 * C1.size) C2 n2 ι2) = _
  rw [run_append]
  have e1 := run_stage x [] C1 ι1 y1 n1 (by simpa using h1)
  simp only [List.length_nil, List.nil_append] at e1
  rw [e1, ← hl]
  exact run_stage x _ C2 ι2 y2 n2 h2

lemma two_out1 (k i : ℕ) (hk : k < n1) (hi : i < C1.outputs.length) :
    (two C1 n1 ι1 C2 n2 ι2).out x (k * C1.outputs.length + i) = C1.out (y1 k) i := by
  have hl := length_blocks (fun k => C1.gateValues (y1 k)) C1.size n1 (fun k _ => gv_length C1 _)
  have hl2 := length_blocks (fun p => C2.gateValues (y2 p)) C2.size n2 (fun k _ => gv_length C2 _)
  rw [out_eq, two_gv C1 n1 ι1 C2 n2 ι2 x y1 y2 h1 h2, out_eq]
  show ((stageOuts 0 C1 n1 _ ++ stageOuts _ C2 n2 _).map _).getD _ 0 = _
  rw [List.map_append, List.getD_append _ _ _ _
    (by rw [List.length_map, stageOuts_length]; nlinarith)]
  rw [stageOuts_getD _ _ _ _ _ k i hk hi]
  congr 1
  apply List.map_congr_left
  intro o _
  split_ifs with ho
  · rw [List.getD_append _ _ _ _ (by rw [hl]; nlinarith), Nat.zero_add]
    exact getD_blocks _ C1.size 0 n1 (fun k _ => gv_length C1 _) k o hk ho
  · rw [List.getD_eq_default _ _ (by rw [List.length_append, hl, hl2]),
      List.getD_eq_default _ _ (by rw [gv_length]; omega)]

lemma two_out2 (p j : ℕ) (hp : p < n2) (hj : j < C2.outputs.length) :
    (two C1 n1 ι1 C2 n2 ι2).out x (n1 * C1.outputs.length + (p * C2.outputs.length + j)) =
      C2.out (y2 p) j := by
  have hl := length_blocks (fun k => C1.gateValues (y1 k)) C1.size n1 (fun k _ => gv_length C1 _)
  have hl2 := length_blocks (fun p => C2.gateValues (y2 p)) C2.size n2 (fun k _ => gv_length C2 _)
  rw [out_eq, two_gv C1 n1 ι1 C2 n2 ι2 x y1 y2 h1 h2, out_eq]
  show ((stageOuts 0 C1 n1 _ ++ stageOuts _ C2 n2 _).map _).getD _ 0 = _
  rw [List.map_append, List.getD_append_right _ _ _ _
    (by rw [List.length_map, stageOuts_length]; omega), List.length_map, stageOuts_length,
    Nat.add_sub_cancel_left]
  rw [stageOuts_getD _ _ _ _ _ p j hp hj]
  congr 1
  apply List.map_congr_left
  intro o _
  split_ifs with ho
  · rw [← hl, Nat.add_assoc, getD_app_right]
    exact getD_blocks _ C2.size 0 n2 (fun k _ => gv_length C2 _) p o hp ho
  · rw [List.getD_eq_default _ _ (by rw [List.length_append, hl, hl2]),
      List.getD_eq_default _ _ (by rw [gv_length]; omega)]

end two

/-- normalise the output width -/
def norm (C : LinCircuit F) (W : ℕ) : LinCircuit F :=
  ⟨C.gates, (List.range W).map fun p => C.outputs.getD p C.size⟩

lemma norm_size (C : LinCircuit F) (W : ℕ) : (norm C W).size = C.size := rfl

lemma norm_outlen (C : LinCircuit F) (W : ℕ) : (norm C W).outputs.length = W := by simp [norm]

lemma norm_out (C : LinCircuit F) (W : ℕ) (x : ℕ → F) (p : ℕ) (hp : p < W) :
    (norm C W).out x p = C.out x p := by
  rw [out_eq, out_eq]
  have e : (norm C W).gateValues x = C.gateValues x := rfl
  rw [e]
  simp only [norm, List.map_map]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
    List.getElem?_range hp]
  simp only [Option.map_some, Option.getD_some, Function.comp]
  cases h : C.outputs[p]? with
  | none =>
    have hd : C.outputs.getD p C.size = C.size := by rw [List.getD_eq_getElem?_getD, h]; rfl
    rw [hd]
    simp only [Option.getD_none, Option.map_none]
    apply List.getD_eq_default; rw [gv_length]
  | some o =>
    have hd : C.outputs.getD p C.size = o := by rw [List.getD_eq_getElem?_getD, h]; rfl
    rw [hd]; simp

lemma run_sum {T : Type} (s : Finset T) (y : T → ℕ → F) (gs : List (LinGate F)) :
    ∀ g, (run (fun i => ∑ t ∈ s, y t i) [] gs).getD g 0 = ∑ t ∈ s, (run (y t) [] gs).getD g 0 := by
  induction gs using List.reverseRecOn with
  | nil => intro g; simp [run]
  | append_singleton gs a ih =>
    intro g
    have e : ∀ x : ℕ → F, run x [] (gs ++ [a]) = run x [] gs ++ [a.eval x (run x [] gs)] := by
      intro x; rw [run_append]; rfl
    have hlen : ∀ x : ℕ → F, (run x [] gs).length = gs.length := by
      intro x; rw [run_length]; simp
    rw [e]
    rcases Nat.lt_trichotomy g gs.length with hg | hg | hg
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hg), ih]
      apply Finset.sum_congr rfl; intro t _
      rw [e, List.getD_append _ _ _ _ (by rw [hlen]; exact hg)]
    · have h1 : ∀ x : ℕ → F, (run x [] gs ++ [a.eval x (run x [] gs)]).getD g 0 =
          a.eval x (run x [] gs) := by
        intro x
        rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, hg]; simp
      rw [h1]
      have : ∑ t ∈ s, (run (y t) [] (gs ++ [a])).getD g 0 =
          ∑ t ∈ s, a.eval (y t) (run (y t) [] gs) := by
        apply Finset.sum_congr rfl; intro t _; rw [e, h1]
      rw [this]
      cases a with
      | input i => rfl
      | scale c g' => simp only [LinGate.eval]; rw [ih, Finset.mul_sum]
      | add g' h' => simp only [LinGate.eval]; rw [ih, ih, Finset.sum_add_distrib]
    · rw [List.getD_eq_default _ _ (by rw [List.length_append, hlen]; simp; omega)]
      symm; apply Finset.sum_eq_zero; intro t _
      rw [e, List.getD_eq_default _ _ (by rw [List.length_append, hlen]; simp; omega)]

lemma out_sum {T : Type} (s : Finset T) (y : T → ℕ → F) (C : LinCircuit F) (q : ℕ) :
    C.out (fun i => ∑ t ∈ s, y t i) q = ∑ t ∈ s, C.out (y t) q := by
  rw [out_og]
  have : ∀ t, C.out (y t) q = match og C q with
      | some g => (C.gateValues (y t)).getD g 0
      | none => 0 := fun t => out_og C (y t) q
  simp only [this]
  cases og C q with
  | none => simp
  | some g => exact run_sum s y C.gates g

lemma matList_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matList A = (List.range m).flatMap (fun i => (List.range n).map
      (fun j => if h : i < m ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)) := by
  unfold matList
  rw [← List.map_coe_finRange_eq_range (n := m), List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [← List.map_coe_finRange_eq_range (n := n), List.map_map]
  apply List.map_congr_left
  intro j _
  simp

lemma matInput_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) :
    matInput A (i * n + j) = A i j := by
  unfold matInput
  rw [matList_eq, getD_blocks _ n 0 m (fun k _ => by simp) i j i.2 j.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2]
  simp

lemma matInput_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (q : ℕ) (h : m * n ≤ q) :
    matInput A q = 0 := by
  unfold matInput
  apply List.getD_eq_default
  rw [matList_eq, length_blocks _ n m (fun k _ => by simp)]
  exact h

lemma idx_lt {a b R m : ℕ} (ha : a < R) (hb : b < m) : a * m + b < R * m := by
  have : (a + 1) * m ≤ R * m := Nat.mul_le_mul_right m ha
  nlinarith

lemma dm_div {c v k : ℕ} (hk : k < v) : (c * v + k) / v = c := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]

lemma dm_mod {c v k : ℕ} (hk : k < v) : (c * v + k) % v = k := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- two-stage circuit with standard wiring -/
def tw (C1 : LinCircuit F) (n1 : ℕ) (in1 : ℕ → ℕ → Option ℕ) (C2 : LinCircuit F) (n2 : ℕ)
    (w : ℕ → ℕ → Option (ℕ × ℕ)) : LinCircuit F :=
  two C1 n1 (fun k i => inGate (in1 k i)) C2 n2 (fun p i => wire2 C1 n1 (w p i))

section tw
variable (C1 : LinCircuit F) (n1 : ℕ) (in1 : ℕ → ℕ → Option ℕ) (C2 : LinCircuit F) (n2 : ℕ)
    (w : ℕ → ℕ → Option (ℕ × ℕ)) (x : ℕ → F)

lemma tw_size : (tw C1 n1 in1 C2 n2 w).size = n1 * C1.size + n2 * C2.size := two_size _ _ _ _ _ _

lemma tw_outlen : (tw C1 n1 in1 C2 n2 w).outputs.length =
    n1 * C1.outputs.length + n2 * C2.outputs.length := two_outlen _ _ _ _ _ _

lemma tw_out1 (k i : ℕ) (hk : k < n1) (hi : i < C1.outputs.length) :
    (tw C1 n1 in1 C2 n2 w).out x (k * C1.outputs.length + i) =
      C1.out (fun i => oget x (in1 k i)) i :=
  two_out1 C1 n1 _ C2 n2 _ x (fun k i => oget x (in1 k i))
    (fun p i => wval C1 n1 (fun k i => oget x (in1 k i)) (w p i))
    (fun k _ i suf => inGate_eval x suf _) (fun p _ i suf => wire2_eval C1 n1 _ x _ suf) k i hk hi

lemma tw_out2 (p j : ℕ) (hp : p < n2) (hj : j < C2.outputs.length) :
    (tw C1 n1 in1 C2 n2 w).out x (n1 * C1.outputs.length + (p * C2.outputs.length + j)) =
      C2.out (fun i => wval C1 n1 (fun k i => oget x (in1 k i)) (w p i)) j :=
  two_out2 C1 n1 _ C2 n2 _ x (fun k i => oget x (in1 k i))
    (fun p i => wval C1 n1 (fun k i => oget x (in1 k i)) (w p i))
    (fun k _ i suf => inGate_eval x suf _) (fun p _ i suf => wire2_eval C1 n1 _ x _ suf) p j hp hj

end tw

/-! ### schoolbook algorithm -/

def sumC (v : ℕ) : LinCircuit F :=
  ⟨[zg] ++ (List.range v).flatMap (fun k => [LinGate.input k, LinGate.add (2 * k) (2 * k + 1)]),
   [2 * v]⟩

lemma sumC_run (x : ℕ → F) (v : ℕ) :
    ∃ L : List F, run x []
      ([zg] ++ (List.range v).flatMap (fun k => [LinGate.input k, LinGate.add (2 * k) (2 * k + 1)]))
        = L ∧ L.length = 2 * v + 1 ∧ L.getD (2 * v) 0 = ∑ k ∈ Finset.range v, x k := by
  induction v with
  | zero =>
    refine ⟨[0], ?_, rfl, rfl⟩
    simp [run, zg, LinGate.eval]
  | succ v ih =>
    obtain ⟨L, hL, hlen, hsum⟩ := ih
    refine ⟨(L ++ [x v]) ++ [(L ++ [x v]).getD (2 * v) 0 + (L ++ [x v]).getD (2 * v + 1) 0], ?_, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, ← List.append_assoc, run_append, hL]
      rfl
    · simp [hlen]; omega
    · rw [List.getD_append_right _ _ _ _ (by simp [hlen]; omega)]
      have e : 2 * (v + 1) - (L ++ [x v]).length = 0 := by simp [hlen]; omega
      rw [e]
      show (L ++ [x v]).getD (2 * v) 0 + (L ++ [x v]).getD (2 * v + 1) 0 = _
      rw [List.getD_append _ _ _ _ (by omega), hsum,
        List.getD_append_right _ _ _ _ (by omega), Finset.sum_range_succ]
      have e2 : 2 * v + 1 - L.length = 0 := by omega
      rw [e2]; rfl

lemma sumC_out (x : ℕ → F) (v : ℕ) : (sumC v).out x 0 = ∑ k ∈ Finset.range v, x k := by
  obtain ⟨L, hL, hlen, hsum⟩ := sumC_run x v
  rw [out_eq, gateValues_eq]
  have hg : run x [] (sumC v : LinCircuit F).gates = L := hL
  show ([2 * v].map fun o => (run x [] (sumC v : LinCircuit F).gates).getD o 0).getD 0 0 = _
  rw [hg]
  simpa using hsum

lemma run_inputs (x : ℕ → F) (l : List ℕ) :
    ∀ acc, run x acc (l.map LinGate.input) = acc ++ l.map x := by
  induction l with
  | nil => intro acc; simp [run]
  | cons a l ih =>
    intro acc
    have : run x acc ((a :: l).map LinGate.input) = run x (acc ++ [x a]) (l.map LinGate.input) := rfl
    rw [this, ih]; simp

def idC (n : ℕ) : LinCircuit F := ⟨(List.range n).map LinGate.input, List.range n⟩

lemma idC_out (x : ℕ → F) (n q : ℕ) (hq : q < n) : (idC n).out x q = x q := by
  rw [out_eq, gateValues_eq]
  show ((List.range n).map fun o => (run x [] ((List.range n).map LinGate.input)).getD o 0).getD q 0 = _
  rw [run_inputs]
  simp [hq]

def schoolbook (u v w : ℕ) : BilinearAlgorithm F u v w where
  encA := idC (u * v)
  encB := idC (v * w)
  r := u * w * v
  a := fun q => (q / v / w) * v + q % v
  b := fun q => (q % v) * w + (q / v) % w
  dec := tw (sumC v) (u * w) (fun c k => if k < v then some (c * v + k) else none) (sumC 0) 0
    (fun _ _ => none)
  correct := by
    intro X Y i j
    have h1 := tw_out1 (sumC v) (u * w) (fun c k => if k < v then some (c * v + k) else none)
      (sumC 0) 0 (fun _ _ => none)
      (productInput (idC (u * v)) (idC (v * w)) (fun q : Fin (u * w * v) => ((q : ℕ) / v / w) * v + q % v)
        (fun q : Fin (u * w * v) => ((q : ℕ) % v) * w + (q / v) % w) (matInput X) (matInput Y))
      (i * w + j) 0 (idx_lt i.2 j.2) (by simp [sumC])
    have e : (i * w + j) * (sumC v : LinCircuit F).outputs.length + 0 = i * w + j := by simp [sumC]
    rw [e] at h1
    have hs : ∑ k : Fin v, X i k * Y k j = ∑ k ∈ Finset.range v,
        (if h : k < v then X i ⟨k, h⟩ * Y ⟨k, h⟩ j else 0) := by
      rw [Finset.sum_range]; simp
    rw [h1, sumC_out, Matrix.mul_apply, hs]
    apply Finset.sum_congr rfl
    intro k hk
    have hk : k < v := Finset.mem_range.mp hk
    simp only [hk, if_true, oget, dif_pos]
    have hlt : (i * w + j) * v + k < u * w * v := idx_lt (idx_lt i.2 j.2) hk
    unfold productInput
    rw [dif_pos hlt]
    simp only [dm_div hk, dm_mod hk, dm_div j.2, dm_mod j.2]
    rw [idC_out _ _ _ (idx_lt i.2 hk), idC_out _ _ _ (idx_lt hk j.2)]
    have := matInput_lt X i ⟨k, hk⟩
    have := matInput_lt Y ⟨k, hk⟩ j
    simp_all

lemma exists_alg (u v w : ℕ) : ∃ alg : BilinearAlgorithm F u v w, alg.cost = MM F u v w :=
  Nat.sInf_mem (s := {c | ∃ alg : BilinearAlgorithm F u v w, alg.cost = c}) ⟨_, schoolbook u v w, rfl⟩

/-! ### block encoders -/

def blk {R Cn m n : ℕ} (A : Matrix (Fin (R * m)) (Fin (Cn * n)) F) (s : Fin R) (t : Fin Cn) :
    Matrix (Fin m) (Fin n) F :=
  fun i j => A ⟨s * m + i, idx_lt s.2 i.2⟩ ⟨t * n + j, idx_lt t.2 j.2⟩

def encIn (Cn m n : ℕ) (k i : ℕ) : Option ℕ :=
  if i < m * n then some (((k / Cn) * m + i / n) * (Cn * n) + ((k % Cn) * n + i % n)) else none

def enc (Φ : LinCircuit F) (R Cn m n : ℕ) (E : LinCircuit F) (P : ℕ) (a : ℕ → ℕ) : LinCircuit F :=
  tw Φ (R * Cn) (encIn Cn m n) E P (fun p i => if i < R * Cn then some (i, a p) else none)

lemma encIn_eq {R Cn m n : ℕ} (A : Matrix (Fin (R * m)) (Fin (Cn * n)) F) (s : Fin R) (t : Fin Cn) :
    (fun i => oget (matInput A) (encIn Cn m n (s * Cn + t) i)) = matInput (blk A s t) := by
  funext i
  unfold encIn
  rw [dm_div t.2, dm_mod t.2]
  by_cases hi : i < m * n
  · rw [if_pos hi]
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hi
      · exact h
    have hi' : i / n < m := by rw [Nat.div_lt_iff_lt_mul hn]; exact hi
    have hm : i % n < n := Nat.mod_lt _ hn
    show matInput A _ = _
    have e1 := matInput_lt A ⟨s * m + i / n, idx_lt s.2 hi'⟩ ⟨t * n + i % n, idx_lt t.2 hm⟩
    have e2 := matInput_lt (blk A s t) ⟨i / n, hi'⟩ ⟨i % n, hm⟩
    simp only at e1 e2
    rw [Nat.div_add_mod'] at e2
    rw [e1, e2]; rfl
  · rw [if_neg hi]
    show (0 : F) = _
    rw [matInput_ge _ _ (by omega)]

def Xmat (Φ : LinCircuit F) {R Cn m n : ℕ} (A : Matrix (Fin (R * m)) (Fin (Cn * n)) F) (q : ℕ) :
    Matrix (Fin R) (Fin Cn) F :=
  fun s t => Φ.out (matInput (blk A s t)) q

section enc
variable (Φ : LinCircuit F) (R Cn m n : ℕ) (E : LinCircuit F) (P : ℕ) (a : ℕ → ℕ)
  (A : Matrix (Fin (R * m)) (Fin (Cn * n)) F)

lemma enc_size : (enc Φ R Cn m n E P a).size = R * Cn * Φ.size + P * E.size := tw_size _ _ _ _ _ _

lemma enc_outlen : (enc Φ R Cn m n E P a).outputs.length =
    R * Cn * Φ.outputs.length + P * E.outputs.length := tw_outlen _ _ _ _ _ _

lemma enc_out1 (s : Fin R) (t : Fin Cn) (q : ℕ) (hq : q < Φ.outputs.length) :
    (enc Φ R Cn m n E P a).out (matInput A) ((s * Cn + t) * Φ.outputs.length + q) =
      Φ.out (matInput (blk A s t)) q := by
  unfold enc
  rw [tw_out1 _ _ _ _ _ _ _ _ _ (idx_lt s.2 t.2) hq, encIn_eq]

lemma enc_out2 (p j : ℕ) (hp : p < P) (hj : j < E.outputs.length) :
    (enc Φ R Cn m n E P a).out (matInput A)
      (R * Cn * Φ.outputs.length + (p * E.outputs.length + j)) =
      E.out (matInput (Xmat Φ A (a p))) j := by
  unfold enc
  rw [tw_out2 _ _ _ _ _ _ _ _ _ hp hj]
  congr 1
  funext i
  by_cases hi : i < R * Cn
  · rw [if_pos hi]
    simp only [wval, hi, if_true]
    have hC : 0 < Cn := by
      rcases Nat.eq_zero_or_pos Cn with h | h
      · subst h; simp at hi
      · exact h
    have hd : i / Cn < R := by rw [Nat.div_lt_iff_lt_mul hC]; exact hi
    have hm : i % Cn < Cn := Nat.mod_lt _ hC
    have e := matInput_lt (Xmat Φ A (a p)) ⟨i / Cn, hd⟩ ⟨i % Cn, hm⟩
    simp only at e
    rw [Nat.div_add_mod'] at e
    rw [e]
    have e3 := encIn_eq A ⟨i / Cn, hd⟩ ⟨i % Cn, hm⟩
    simp only [Nat.div_add_mod'] at e3
    rw [e3]; rfl
  · rw [if_neg hi]
    show (0 : F) = _
    rw [matInput_ge _ _ (by omega)]

def pidx (base mE BIG r : ℕ) (al : Fin r → ℕ) (q : ℕ) : ℕ :=
  if h : q % (r + 1) < r then
    (if al ⟨_, h⟩ < mE then base + ((q / (r + 1)) * mE + al ⟨_, h⟩) else BIG)
  else BIG

lemma enc_pidx (r : ℕ) (al : Fin r → ℕ) (p ρ : ℕ) (hp : p < P) (hρ : ρ < r + 1) :
    (enc Φ R Cn m n E P a).out (matInput A)
      (pidx (R * Cn * Φ.outputs.length) E.outputs.length
        (R * Cn * Φ.outputs.length + P * E.outputs.length) r al (p * (r + 1) + ρ)) =
      if h : ρ < r then E.out (matInput (Xmat Φ A (a p))) (al ⟨ρ, h⟩) else 0 := by
  unfold pidx
  simp only [dm_div hρ, dm_mod hρ]
  by_cases h : ρ < r
  · rw [dif_pos h, dif_pos h]
    by_cases h2 : al ⟨ρ, h⟩ < E.outputs.length
    · rw [if_pos h2, enc_out2 _ _ _ _ _ _ _ _ _ _ _ hp h2]
    · rw [if_neg h2, out_big _ _ _ (by rw [enc_outlen]), out_big _ _ _ (by omega)]
  · rw [dif_neg h, dif_neg h, out_big _ _ _ (by rw [enc_outlen])]

end enc

lemma mul_blocks {lo li n d : ℕ} (A : Matrix (Fin (lo * n)) (Fin (li * d)) F)
    (B : Matrix (Fin (li * d)) (Fin (lo * n)) F) (I J : Fin (lo * n)) :
    (A * B) I J = ∑ t : Fin li, (blk A I.divNat t * blk B t J.divNat) I.modNat J.modNat := by
  simp only [Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp (fun c => A I c * B c J), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro j _
  unfold blk
  have hI : (⟨(I.divNat : ℕ) * n + (I.modNat : ℕ), idx_lt I.divNat.2 I.modNat.2⟩ : Fin (lo * n)) = I := by
    apply Fin.ext; simp [Fin.divNat, Fin.modNat, Nat.div_add_mod']
  have hJ : (⟨(J.divNat : ℕ) * n + (J.modNat : ℕ), idx_lt J.divNat.2 J.modNat.2⟩ : Fin (lo * n)) = J := by
    apply Fin.ext; simp [Fin.divNat, Fin.modNat, Nat.div_add_mod']
  have hc : (⟨(t : ℕ) * d + (j : ℕ), idx_lt t.2 j.2⟩ : Fin (li * d)) = finProdFinEquiv (t, j) := by
    apply Fin.ext; simp [finProdFinEquiv]; ring
  rw [hI, hJ, hc]

lemma list_sum_finsum {T : Type} (s : Finset T) (L : List (F × ℕ)) (G : T → ℕ → F) :
    (L.map (fun c => c.1 * ∑ t ∈ s, G t c.2)).sum = ∑ t ∈ s, (L.map (fun c => c.1 * G t c.2)).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.map_cons, List.sum_cons, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _; simp

lemma sum_range_mul' (f : ℕ → F) (W : ℕ) (l : ℕ) :
    ∑ p ∈ Finset.range (l * W), f p = ∑ t ∈ Finset.range l, ∑ p ∈ Finset.range W, f (t * W + p) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma mul_sup_le {α : Type} (s : Finset α) (f : α → ℕ) (c B : ℕ) (h : ∀ q ∈ s, c * f q ≤ B) :
    c * s.sup f ≤ B := by
  rcases s.eq_empty_or_nonempty with h0 | h0
  · subst h0; simp
  · obtain ⟨q, hq, e⟩ := Finset.exists_mem_eq_sup s h0 f
    rw [e]; exact h q hq

/-! ### the lifted structure -/

section lift
variable {n d : ℕ} (S : BilinearDS F n d) (lo li : ℕ) (alg : BilinearAlgorithm F lo li lo)

def aN (p : ℕ) : ℕ := if h : p < S.Ppre then S.a ⟨p, h⟩ else 0
def bN (p : ℕ) : ℕ := if h : p < S.Ppre then S.b ⟨p, h⟩ else 0

def PhiN : LinCircuit F := enc S.Φ lo li n d alg.encA S.Ppre (aN S)
def PsiN : LinCircuit F := enc S.Ψ li lo d n alg.encB S.Ppre (bN S)

def aNew (q : Fin (S.Ppre * (alg.r + 1))) : ℕ :=
  pidx (lo * li * S.Φ.outputs.length) alg.encA.outputs.length
    (lo * li * S.Φ.outputs.length + S.Ppre * alg.encA.outputs.length) alg.r alg.a q

def bNew (q : Fin (S.Ppre * (alg.r + 1))) : ℕ :=
  pidx (li * lo * S.Ψ.outputs.length) alg.encB.outputs.length
    (li * lo * S.Ψ.outputs.length + S.Ppre * alg.encB.outputs.length) alg.r alg.b q

def CboxN : LinCircuit F :=
  tw alg.dec S.Ppre (fun p ρ => if ρ < alg.r + 1 then some (p * (alg.r + 1) + ρ) else none)
    S.Cbox (lo * lo) (fun c p => if p < S.Ppre then some (p, c) else none)

def PIN (A : Matrix (Fin (lo * n)) (Fin (li * d)) F) (B : Matrix (Fin (li * d)) (Fin (lo * n)) F) :
    ℕ → F :=
  productInput (PhiN S lo li alg) (PsiN S lo li alg) (aNew S lo li alg) (bNew S lo li alg)
    (matInput A) (matInput B)

variable (A : Matrix (Fin (lo * n)) (Fin (li * d)) F) (B : Matrix (Fin (li * d)) (Fin (lo * n)) F)

lemma prodN (p ρ : ℕ) (hp : p < S.Ppre) (hρ : ρ < alg.r + 1) :
    PIN S lo li alg A B (p * (alg.r + 1) + ρ) =
      productInput alg.encA alg.encB alg.a alg.b (matInput (Xmat S.Φ A (aN S p)))
        (matInput (Xmat S.Ψ B (bN S p))) ρ := by
  unfold PIN productInput
  rw [dif_pos (idx_lt hp hρ)]
  show (PhiN S lo li alg).out (matInput A) (pidx _ _ _ alg.r alg.a (p * (alg.r + 1) + ρ)) *
    (PsiN S lo li alg).out (matInput B) (pidx _ _ _ alg.r alg.b (p * (alg.r + 1) + ρ)) = _
  unfold PhiN PsiN
  rw [enc_pidx _ _ _ _ _ _ _ _ _ _ _ _ _ hp hρ, enc_pidx _ _ _ _ _ _ _ _ _ _ _ _ _ hp hρ]
  by_cases h : ρ < alg.r
  · simp [h]
  · simp [h]

def PIthin (s s' : Fin lo) (t : Fin li) : ℕ → F :=
  productInput S.Φ S.Ψ S.a S.b (matInput (blk A s t)) (matInput (blk B t s'))

lemma CboxN_out (s s' : Fin lo) (idx : ℕ) (hidx : idx < S.Cbox.outputs.length) :
    (CboxN S lo li alg).out (PIN S lo li alg A B)
      (S.Ppre * alg.dec.outputs.length + ((s * lo + s') * S.Cbox.outputs.length + idx)) =
      ∑ t : Fin li, S.Cbox.out (PIthin S lo li A B s s' t) idx := by
  unfold CboxN
  rw [tw_out2 _ _ _ _ _ _ _ _ _ (idx_lt s.2 s'.2) hidx,
    ← out_sum Finset.univ (fun t => PIthin S lo li A B s s' t)]
  congr 1
  funext p'
  by_cases hp : p' < S.Ppre
  · rw [if_pos hp]
    simp only [wval, hp, if_true]
    have hy : (fun i => oget (PIN S lo li alg A B)
        (if i < alg.r + 1 then some (p' * (alg.r + 1) + i) else none)) =
        productInput alg.encA alg.encB alg.a alg.b (matInput (Xmat S.Φ A (aN S p')))
          (matInput (Xmat S.Ψ B (bN S p'))) := by
      funext ρ
      by_cases hρ : ρ < alg.r + 1
      · rw [if_pos hρ]; exact prodN S lo li alg A B p' ρ hp hρ
      · rw [if_neg hρ]
        show (0 : F) = _
        unfold productInput
        rw [dif_neg (by omega)]
    rw [hy, ← alg.correct, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    unfold PIthin productInput
    rw [dif_pos hp]
    simp [Xmat, aN, bN, hp]
  · rw [if_neg hp]
    show (0 : F) = _
    symm
    apply Finset.sum_eq_zero
    intro t _
    unfold PIthin productInput
    rw [dif_neg hp]

def ridx (s s' idx : ℕ) : ℕ :=
  if idx < S.Cbox.outputs.length then
    S.Ppre * alg.dec.outputs.length + ((s * lo + s') * S.Cbox.outputs.length + idx)
  else S.Ppre * alg.dec.outputs.length + lo * lo * S.Cbox.outputs.length

lemma CboxN_ridx (s s' : Fin lo) (idx : ℕ) :
    (CboxN S lo li alg).out (PIN S lo li alg A B) (ridx S lo li alg s s' idx) =
      ∑ t : Fin li, S.Cbox.out (PIthin S lo li A B s s' t) idx := by
  unfold ridx
  by_cases h : idx < S.Cbox.outputs.length
  · rw [if_pos h]; exact CboxN_out S lo li alg A B s s' idx h
  · rw [if_neg h, out_big _ _ _ (by unfold CboxN; rw [tw_outlen])]
    symm
    apply Finset.sum_eq_zero
    intro t _
    exact out_big _ _ _ (by omega)

def CAq (I J : Fin (lo * n)) : LinCircuit F :=
  tw (norm (S.CAnew I.modNat J.modNat) S.Pnew) li
    (fun t q => if q < S.Φ.outputs.length then
      some (((I.divNat : ℕ) * li + t) * S.Φ.outputs.length + q) else none)
    (norm (S.CAnew I.modNat J.modNat) 0) 0 (fun _ _ => none)

def CBq (I J : Fin (lo * n)) : LinCircuit F :=
  tw (norm (S.CBnew I.modNat J.modNat) S.Pnew) li
    (fun t q => if q < S.Ψ.outputs.length then
      some ((t * lo + (J.divNat : ℕ)) * S.Ψ.outputs.length + q) else none)
    (norm (S.CBnew I.modNat J.modNat) 0) 0 (fun _ _ => none)

lemma CAq_out (I J : Fin (lo * n)) (t : Fin li) (p : ℕ) (hp : p < S.Pnew) :
    (CAq S lo li I J).out ((PhiN S lo li alg).out (matInput A)) (t * S.Pnew + p) =
      (S.CAnew I.modNat J.modNat).out (S.Φ.out (matInput (blk A I.divNat t))) p := by
  have h := tw_out1 (norm (S.CAnew I.modNat J.modNat) S.Pnew) li
    (fun t q => if q < S.Φ.outputs.length then
      some (((I.divNat : ℕ) * li + t) * S.Φ.outputs.length + q) else none)
    (norm (S.CAnew I.modNat J.modNat) 0) 0 (fun _ _ => none)
    ((PhiN S lo li alg).out (matInput A)) t p t.2 (by rw [norm_outlen]; exact hp)
  rw [norm_outlen] at h
  unfold CAq
  rw [h, norm_out _ _ _ _ hp]
  congr 1
  funext q
  by_cases hq : q < S.Φ.outputs.length
  · rw [if_pos hq]
    exact enc_out1 S.Φ lo li n d alg.encA S.Ppre (aN S) A I.divNat t q hq
  · rw [if_neg hq]
    show (0 : F) = _
    rw [out_big _ _ _ (by omega)]

lemma CBq_out (I J : Fin (lo * n)) (t : Fin li) (p : ℕ) (hp : p < S.Pnew) :
    (CBq S lo li I J).out ((PsiN S lo li alg).out (matInput B)) (t * S.Pnew + p) =
      (S.CBnew I.modNat J.modNat).out (S.Ψ.out (matInput (blk B t J.divNat))) p := by
  have h := tw_out1 (norm (S.CBnew I.modNat J.modNat) S.Pnew) li
    (fun t q => if q < S.Ψ.outputs.length then
      some ((t * lo + (J.divNat : ℕ)) * S.Ψ.outputs.length + q) else none)
    (norm (S.CBnew I.modNat J.modNat) 0) 0 (fun _ _ => none)
    ((PsiN S lo li alg).out (matInput B)) t p t.2 (by rw [norm_outlen]; exact hp)
  rw [norm_outlen] at h
  unfold CBq
  rw [h, norm_out _ _ _ _ hp]
  congr 1
  funext q
  by_cases hq : q < S.Ψ.outputs.length
  · rw [if_pos hq]
    exact enc_out1 S.Ψ li lo d n alg.encB S.Ppre (bN S) B t J.divNat q hq
  · rw [if_neg hq]
    show (0 : F) = _
    rw [out_big _ _ _ (by omega)]

lemma qsize (I J : Fin (lo * n)) :
    (CAq S lo li I J).size + (CBq S lo li I J).size =
      li * ((S.CAnew I.modNat J.modNat).size + (S.CBnew I.modNat J.modNat).size) := by
  unfold CAq CBq
  simp only [tw_size, norm_size]; ring

lemma supN (hlo : 1 ≤ lo) :
    ((Finset.univ : Finset (Fin (lo * n) × Fin (lo * n))).sup fun q =>
      (CAq S lo li q.1 q.2).size + (CBq S lo li q.1 q.2).size) = li * S.Pnew := by
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    rw [qsize]
    apply Nat.mul_le_mul_left
    exact Finset.le_sup (f := fun q : Fin n × Fin n => (S.CAnew q.1 q.2).size + (S.CBnew q.1 q.2).size)
      (Finset.mem_univ (q.1.modNat, q.2.modNat))
  · apply mul_sup_le
    intro q _
    have hb : ∀ i : Fin n, (i : ℕ) < lo * n := fun i => by
      have := i.2; nlinarith
    have hm : ∀ i : Fin n, (⟨i, hb i⟩ : Fin (lo * n)).modNat = i := fun i => by
      apply Fin.ext; simp [Fin.modNat, Nat.mod_eq_of_lt i.2]
    have h := Finset.le_sup (f := fun q : Fin (lo * n) × Fin (lo * n) =>
      (CAq S lo li q.1 q.2).size + (CBq S lo li q.1 q.2).size)
      (Finset.mem_univ ((⟨q.1, hb q.1⟩ : Fin (lo * n)), (⟨q.2, hb q.2⟩ : Fin (lo * n))))
    refine le_trans (le_of_eq ?_) h
    show _ = (CAq S lo li ⟨q.1, hb q.1⟩ ⟨q.2, hb q.2⟩).size + (CBq S lo li ⟨q.1, hb q.1⟩ ⟨q.2, hb q.2⟩).size
    rw [qsize, hm, hm]

def CrelN (I J : Fin (lo * n)) : List (F × ℕ) :=
  (S.Crel I.modNat J.modNat).map fun c => (c.1, ridx S lo li alg I.divNat J.divNat c.2)

lemma lift_correct (hlo : 1 ≤ lo) (I J : Fin (lo * n)) :
    (A * B) I J =
      ((CrelN S lo li alg I J).map fun t =>
        t.1 * (CboxN S lo li alg).out (productInput (PhiN S lo li alg) (PsiN S lo li alg)
          (aNew S lo li alg) (bNew S lo li alg) (matInput A) (matInput B)) t.2).sum +
      ∑ p ∈ Finset.range ((Finset.univ : Finset (Fin (lo * n) × Fin (lo * n))).sup fun q =>
          (CAq S lo li q.1 q.2).size + (CBq S lo li q.1 q.2).size),
        (CAq S lo li I J).out ((PhiN S lo li alg).out (matInput A)) p *
          (CBq S lo li I J).out ((PsiN S lo li alg).out (matInput B)) p := by
  rw [supN S lo li hlo, mul_blocks A B I J]
  have hc : ∀ t : Fin li, (blk A I.divNat t * blk B t J.divNat) I.modNat J.modNat =
      ((S.Crel I.modNat J.modNat).map fun c =>
        c.1 * S.Cbox.out (PIthin S lo li A B I.divNat J.divNat t) c.2).sum +
      ∑ p ∈ Finset.range S.Pnew,
        (S.CAnew I.modNat J.modNat).out (S.Φ.out (matInput (blk A I.divNat t))) p *
          (S.CBnew I.modNat J.modNat).out (S.Ψ.out (matInput (blk B t J.divNat))) p :=
    fun t => S.correct (blk A I.divNat t) (blk B t J.divNat) I.modNat J.modNat
  rw [Finset.sum_congr rfl (fun t _ => hc t), Finset.sum_add_distrib]
  congr 1
  · unfold CrelN
    rw [List.map_map, ← list_sum_finsum]
    congr 1
    apply List.map_congr_left
    intro c _
    symm
    show c.1 * (CboxN S lo li alg).out (PIN S lo li alg A B) (ridx S lo li alg I.divNat J.divNat c.2) = _
    rw [CboxN_ridx]
  · rw [sum_range_mul', Finset.sum_range]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro p hp
    have hp : p < S.Pnew := Finset.mem_range.mp hp
    rw [CAq_out S lo li alg A I J t p hp, CBq_out S lo li alg B I J t p hp]

def lift (hlo : 1 ≤ lo) : BilinearDS F (lo * n) (li * d) where
  Φ := PhiN S lo li alg
  Ψ := PsiN S lo li alg
  Ppre := S.Ppre * (alg.r + 1)
  Ppre_pos := Nat.mul_pos S.Ppre_pos (Nat.succ_pos _)
  a := aNew S lo li alg
  b := bNew S lo li alg
  Cbox := CboxN S lo li alg
  CAnew := CAq S lo li
  CBnew := CBq S lo li
  Crel := CrelN S lo li alg
  correct := fun A B I J => lift_correct S lo li alg A B hlo I J

end lift

end L42

open L42 in
theorem solution {F : Type} [Field F] {Nthin Dthin : ℕ} (S : BilinearDS F Nthin Dthin) (lout lin : ℕ)
    (hout : 1 ≤ lout) (hin : 1 ≤ lin) :
    ∃ S' : BilinearDS F (lout * Nthin) (lin * Dthin),
      S'.Tpre ≤ lout * lin * S.Tenc + MM F lout lin lout * S.Ppre + lout ^ 2 * S.Tbox ∧
      S'.Tquery ≤ lin * S.Tquery := by
  obtain ⟨alg, hcost⟩ := exists_alg (F := F) lout lin lout
  refine ⟨lift S lout lin alg hout, ?_, ?_⟩
  · rw [← hcost]
    have h1 : (lift S lout lin alg hout).Tpre =
        (lout * lin * S.Φ.size + S.Ppre * alg.encA.size) +
        (lin * lout * S.Ψ.size + S.Ppre * alg.encB.size) + S.Ppre * (alg.r + 1) +
        (S.Ppre * alg.dec.size + lout * lout * S.Cbox.size) := by
      show (PhiN S lout lin alg).size + (PsiN S lout lin alg).size + S.Ppre * (alg.r + 1) +
        (CboxN S lout lin alg).size = _
      unfold PhiN PsiN CboxN
      rw [enc_size, enc_size, tw_size]
    rw [h1]
    unfold BilinearAlgorithm.cost BilinearDS.Tenc BilinearDS.Tbox
    have hpos : 1 ≤ lout * lin := Nat.mul_pos hout hin
    nlinarith [Nat.zero_le (S.Ppre * (lout * lin - 1)), Nat.zero_le (S.Ppre * (lin * lout)),
      Nat.zero_le (S.Ppre * (lout * lout)), Nat.mul_le_mul_left S.Ppre hpos]
  · have h1 : (lift S lout lin alg hout).Pnew = lin * S.Pnew := supN S lout lin hout
    have h2 : (lift S lout lin alg hout).Trel ≤ S.Trel := by
      apply Finset.sup_le
      intro q _
      show (CrelN S lout lin alg q.1 q.2).length ≤ _
      unfold CrelN
      rw [List.length_map]
      exact Finset.le_sup (f := fun q : Fin Nthin × Fin Nthin => (S.Crel q.1 q.2).length)
        (Finset.mem_univ (q.1.modNat, q.2.modNat))
    unfold BilinearDS.Tquery
    rw [h1]
    have : S.Trel ≤ lin * S.Trel := Nat.le_mul_of_pos_left _ hin
    nlinarith
