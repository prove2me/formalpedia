-- Prove2me | solution 1 for PPSLattice.pointAndPermuteGarb_game_of_uniformPRF
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T03:13:37.006912+00:00
-- url     : https://prove2.me/submissions/2c41b648-bab1-4bd7-a1ae-a89e352f1394

import Mathlib
import Definitions.hex_39.hex_2e.Def_PPSLattice_UniformPRF
import Definitions.hex_52.hex_95.Def_PPSLattice_PointAndPermuteIdealChallenge
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_50.hex_1e.Def_PPSLattice_PointAndPermuteNativeReplay
import Definitions.hex_95.hex_b3.Def_PPSLattice_PointAndPermuteMarkedReplay
import Theorems.hex_b3.hex_41.Thm_PPSLattice_pointAndPermute_cellChallenge_endpoints
import Theorems.hex_98.hex_6f.Thm_PPSLattice_GarbRows_oracleChallengeWord_ideal_marked_row
import Theorems.hex_c8.hex_53.Thm_PPSLattice_GarbRows_prepareReplay_ideal_exact
import Theorems.hex_33.hex_5e.Thm_PPSLattice_GarbRows_prepareReplay_real_exact
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Definitions.hex_eb.hex_c4.Def_PPSLattice_circSize
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_04.hex_89.Def_PPSLattice_decGMove
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary
import Definitions.hex_89.hex_d7.Def_RestrictedDec_Circuit
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable

section FILE_GarbFixedTopology

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[simp] theorem run_nil (w : Str) : run w [] = w := rfl
@[simp] theorem run_cons (w : Str) (g : Gate) (gs : List Gate) :
    run w (g::gs) = run (step w g) gs := rfl

@[simp] theorem run_append (w : Str) (gs hs : List Gate) :
    run w (gs ++ hs) = run (run w gs) hs := by simp [run, List.foldl_append]

@[simp] theorem step_length (w : Str) (g : Gate) : (step w g).length = w.length+1 := by
  simp [step]

@[simp] theorem run_length (w : Str) (gs : List Gate) :
    (run w gs).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [run_cons, ih, step_length, List.length_cons]; omega

theorem getD_step_of_lt (w : Str) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (step w g).getD i false = w.getD i false := by
  simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_step_end (w : Str) (g : Gate) :
    (step w g).getD w.length false = g.table (w.getD g.left false) (w.getD g.right false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem getD_run_of_lt (w : Str) (gs : List Gate) (i : ℕ) (hi : i < w.length) :
    (run w gs).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [run_cons, ih _ (by simpa using Nat.lt_succ_of_lt hi), getD_step_of_lt _ _ _ hi]

@[simp] theorem length_selectSteps (base : ℕ) (ws : List ℕ) (i : Option ℕ) :
    (selectSteps base ws i).length = ws.length := by
  induction ws generalizing base i with
  | nil => rfl
  | cons w ws ih => simp [selectSteps, ih]

theorem shape_selectSteps (base : ℕ) (ws : List ℕ) (i j : Option ℕ) :
    shape (selectSteps base ws i) = shape (selectSteps base ws j) := by
  induction ws generalizing base i j with
  | nil => rfl
  | cons w ws ih =>
    change (w,base) :: shape (selectSteps (base+1) ws (advance i)) =
      (w,base) :: shape (selectSteps (base+1) ws (advance j))
    rw [ih]

private def chooseWire (w : Str) (ws : List ℕ) (i : Option ℕ) (fallback : Bool) : Bool :=
  ((i.bind (fun j => ws[j]?)).map (fun j => w.getD j false)).getD fallback

private theorem eval_selectSteps (w : Str) (base : ℕ) (ws : List ℕ) (i : Option ℕ)
    (hbase : w.length = base+1) (hw : ∀ j ∈ ws, j < w.length) :
    (run w (selectSteps base ws i)).getD (base+ws.length) false =
      chooseWire w ws i (w.getD base false) := by
  induction ws generalizing base w i with
  | nil => cases i <;> simp [selectSteps, chooseWire]
  | cons j js ih =>
    let g : Gate := ⟨j, base, fun a b => if i = some 0 then a else b⟩
    have hbase' : (step w g).length = (base+1)+1 := by simp [hbase]
    have hrest (k : ℕ) (hk : k ∈ js) : k < (step w g).length := by
      simp only [step_length]
      exact Nat.lt_succ_of_lt (hw k (by simp [hk]))
    have hacc : (step w g).getD (base+1) false =
        if i = some 0 then w.getD j false else w.getD base false := by
      simpa only [hbase, g] using getD_step_end w g
    change (run (step w g) (selectSteps (base+1) js (advance i))).getD (base+(js.length+1)) false = _
    rw [show base+(js.length+1)=base+1+js.length by omega, ih _ _ _ hbase' hrest, hacc]
    cases i with
    | none => simp [chooseWire, advance]
    | some i =>
      cases i with
      | zero => simp [chooseWire, advance]
      | succ k =>
        simp only [chooseWire, advance, Option.bind_some, Nat.succ_ne_zero,
          Option.some.injEq, if_false, List.getElem?_cons_succ]
        cases hget : js[k]? with
        | none => simp
        | some l =>
          have hl : l ∈ js := List.mem_of_getElem? hget
          simpa using getD_step_of_lt w g l (hw l (by simp [hl]))

@[simp] theorem length_select (base : ℕ) (ws : List ℕ) (i : ℕ) :
    (select base ws i).length = ws.length+1 := by simp [select]

theorem shape_select (base : ℕ) (ws : List ℕ) (i j : ℕ) :
    shape (select base ws i) = shape (select base ws j) := by
  change (0,0) :: shape (selectSteps base ws (some i)) =
    (0,0) :: shape (selectSteps base ws (some j))
  rw [shape_selectSteps base ws (some i) (some j)]

/-- The selector agrees with the mission's total default-false wire lookup. -/
theorem eval_select (w : Str) (ws : List ℕ) (i : ℕ)
    (hw : ∀ j ∈ ws, j < w.length) :
    (run w (select w.length ws i)).getD (w.length+ws.length) false =
      (ws.map (fun j => w.getD j false)).getD i false := by
  let g : Gate := ⟨0,0,fun _ _ => false⟩
  have hg (j : ℕ) (hj : j ∈ ws) : j < (step w g).length := by
    simp only [step_length]
    exact Nat.lt_succ_of_lt (hw j hj)
  change (run (step w g) (selectSteps w.length ws (some i))).getD (w.length+ws.length) false = _
  rw [eval_selectSteps _ _ _ _ (step_length _ _) hg, getD_step_end]
  simp only [chooseWire, Option.bind_some, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hi : ws[i]? with
  | none => rfl
  | some j =>
    have hj := hw j (List.mem_of_getElem? hi)
    simpa only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD] using
      getD_step_of_lt w g j hj

end PPSLattice.FixedTopology

end FILE_GarbFixedTopology

section FILE_GarbFixedCompiler

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[simp] theorem shape_append (gs hs : List Gate) : shape (gs ++ hs) = shape gs ++ shape hs := by
  simp [shape]

theorem read_run_of_lt (w : Str) (gs : List Gate) (ws : List ℕ)
    (h : ∀ j ∈ ws, j < w.length) : read (run w gs) ws = read w ws := by
  unfold read
  apply List.map_congr_left
  intro j hj
  exact getD_run_of_lt w gs j (h j hj)

@[simp] theorem length_compileGate (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) :
    (compileGate base ws g).length = 2*(ws.length+1)+1 := by
  simp only [compileGate, List.length_append, length_select, List.length_cons, List.length_nil]
  omega

theorem shape_compileGate (base : ℕ) (ws : List ℕ) (g g' : Option (ℕ × ℕ)) :
    shape (compileGate base ws g) = shape (compileGate base ws g') := by
  unfold compileGate
  simp only [shape, List.map_append, List.map_cons, List.map_nil]
  change (shape (select base ws (g.getD (0,0)).1) ++
    shape (select (base+ws.length+1) ws (g.getD (0,0)).2)) ++ _ =
    (shape (select base ws (g'.getD (0,0)).1) ++
    shape (select (base+ws.length+1) ws (g'.getD (0,0)).2)) ++ _
  rw [shape_select base ws (g.getD (0,0)).1 (g'.getD (0,0)).1,
    shape_select (base+ws.length+1) ws (g.getD (0,0)).2 (g'.getD (0,0)).2]

theorem eval_compileGate (w : Str) (ws : List ℕ) (g : Option (ℕ × ℕ))
    (hw : ∀ j ∈ ws, j < w.length) :
    read (run w (compileGate w.length ws g)) (ws ++ [nextWire w.length ws]) =
      padStep (read w ws) g := by
  let base := w.length
  let p := g.getD (0,0)
  let wl := run w (select base ws p.1)
  let wr := run wl (select (base+ws.length+1) ws p.2)
  let l := base+ws.length
  let r := base+ws.length+1+ws.length
  let gate : Gate := ⟨l, r, fun a b => if g.isSome then !(a && b) else false⟩
  let out := run w (compileGate base ws g)
  have hwl : wl.length = base+ws.length+1 := by simp [wl, base, Nat.add_assoc]
  have hwr : wr.length = nextWire base ws := by
    simp only [wr, run_length, length_select, hwl, nextWire]
    omega
  have hout : out = step wr gate := by
    simp [out, compileGate, p, wl, wr, gate, l, r]
  have hws (j : ℕ) (hj : j ∈ ws) : j < wl.length := by
    have hj' := hw j hj
    omega
  have hl : wr.getD l false = (read w ws).getD p.1 false := by
    have hlt : l < wl.length := by omega
    have hprev : wr.getD l false = wl.getD l false :=
      getD_run_of_lt _ _ _ hlt
    rw [hprev]
    exact eval_select w ws p.1 hw
  have hr : wr.getD r false = (read w ws).getD p.2 false := by
    have hsel := eval_select wl ws p.2 hws
    rw [show wl.length+ws.length = r by omega, hwl] at hsel
    change wr.getD r false = (read wl ws).getD p.2 false at hsel
    have hread : read wl ws = read w ws := read_run_of_lt w (select base ws p.1) ws hw
    rwa [hread] at hsel
  have hnew : out.getD (nextWire base ws) false =
      if g.isSome then !((read w ws).getD p.1 false && (read w ws).getD p.2 false)
      else false := by
    rw [hout, ← hwr, getD_step_end]
    change (if g.isSome then !(wr.getD l false && wr.getD r false) else false) = _
    rw [hl, hr]
  change read out (ws ++ [nextWire base ws]) = padStep (read w ws) g
  rw [show read out (ws ++ [nextWire base ws]) =
        read out ws ++ [out.getD (nextWire base ws) false] from List.map_append,
      read_run_of_lt _ _ _ hw, hnew]
  cases g <;> rfl

theorem shape_compileGates (base : ℕ) (ws : List ℕ) (gs hs : List (Option (ℕ × ℕ)))
    (h : gs.length = hs.length) :
    (shape (compileGates base ws gs).1, (compileGates base ws gs).2) =
      (shape (compileGates base ws hs).1, (compileGates base ws hs).2) := by
  induction gs generalizing base ws hs with
  | nil => cases hs <;> simp_all
  | cons g gs ih =>
    cases hs with
    | nil => simp at h
    | cons j js =>
      let k := nextWire base ws
      have ch := ih (k+1) (ws ++ [k]) js (by simpa using h)
      have hl := congrArg Prod.fst ch
      have hr := congrArg Prod.snd ch
      dsimp only at hl hr
      simp only [compileGates, shape_append]
      rw [shape_compileGate base ws g j, hl, hr]

@[simp] theorem compileGates_wires_size (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ))) :
    (compileGates base ws gs).2.length = ws.length+gs.length := by
  induction gs generalizing base ws with
  | nil => simp [compileGates]
  | cons g gs ih => simp only [compileGates, ih, List.length_append, List.length_cons, List.length_nil]; omega

theorem eval_compileGates (w : Str) (ws : List ℕ) (gs : List (Option (ℕ × ℕ)))
    (hw : ∀ j ∈ ws, j < w.length) :
    let r := compileGates w.length ws gs
    read (run w r.1) r.2 = gs.foldl padStep (read w ws) ∧
    (∀ j ∈ r.2, j < (run w r.1).length) := by
  induction gs generalizing w ws with
  | nil => simpa [compileGates] using hw
  | cons g gs ih =>
    let base := w.length
    let k := nextWire base ws
    let first := compileGate base ws g
    let w' := run w first
    have hlen : w'.length = k+1 := by
      simp only [w', first, run_length, length_compileGate, k, nextWire, base]
      omega
    have hk (j : ℕ) (hj : j ∈ ws ++ [k]) : j < w'.length := by
      simp only [List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | rfl
      · have hj' := hw j hj
        simp only [w', run_length] at *
        omega
      · omega
    have hc := ih w' (ws ++ [k]) hk
    dsimp only at hc
    rw [hlen] at hc
    have hfirst : read w' (ws ++ [k]) = padStep (read w ws) g := eval_compileGate w ws g hw
    simpa only [compileGates, run_append, List.foldl_cons, base, k, first, w', hfirst] using hc

theorem shape_compileOutputs (base : ℕ) (ws js hs : List ℕ) (h : js.length = hs.length) :
    (shape (compileOutputs base ws js).1, (compileOutputs base ws js).2) =
      (shape (compileOutputs base ws hs).1, (compileOutputs base ws hs).2) := by
  induction js generalizing base hs with
  | nil => cases hs <;> simp_all
  | cons j js ih =>
    cases hs with
    | nil => simp at h
    | cons t ts =>
      let k := base+ws.length
      have ch := ih (k+1) ts (by simpa using h)
      have hl := congrArg Prod.fst ch
      have hr := congrArg Prod.snd ch
      dsimp only at hl hr
      change (shape (select base ws j ++ (compileOutputs (k+1) ws js).1),
          k :: (compileOutputs (k+1) ws js).2) =
        (shape (select base ws t ++ (compileOutputs (k+1) ws ts).1),
          k :: (compileOutputs (k+1) ws ts).2)
      simp only [shape_append]
      rw [shape_select base ws j t, hl, hr]

@[simp] theorem compileOutputs_size (base : ℕ) (ws js : List ℕ) :
    (compileOutputs base ws js).1.length = (ws.length+1)*js.length := by
  induction js generalizing base with
  | nil => simp [compileOutputs]
  | cons j js ih =>
    simp only [compileOutputs, List.length_append, length_select, ih, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    omega

theorem eval_compileOutputs (w : Str) (ws js : List ℕ) (hw : ∀ j ∈ ws, j < w.length) :
    let r := compileOutputs w.length ws js
    read (run w r.1) r.2 = js.map (fun j => (read w ws).getD j false) := by
  induction js generalizing w with
  | nil => rfl
  | cons j js ih =>
    let k := w.length+ws.length
    let first := select w.length ws j
    let w' := run w first
    let tail := compileOutputs (k+1) ws js
    have hlen : w'.length = k+1 := by simp [w', first, k, Nat.add_assoc]
    have hk (i : ℕ) (hi : i ∈ ws) : i < w'.length := by
      have h := hw i hi
      omega
    have ht := ih w' hk
    dsimp only at ht
    rw [hlen, read_run_of_lt w first ws hw] at ht
    change read (run w (first ++ tail.1)) (k :: tail.2) =
      (read w ws).getD j false :: js.map (fun i => (read w ws).getD i false)
    rw [run_append]
    change (run w' tail.1).getD k false :: read (run w' tail.1) tail.2 = _
    rw [getD_run_of_lt _ _ _ (by omega), eval_select w ws j hw, ht]
    rfl

end PPSLattice.FixedTopology

end FILE_GarbFixedCompiler

section FILE_GarbTopologyReduction

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[simp] private theorem padded_length (s : ℕ) (gs : List (ℕ × ℕ)) :
    (padded s gs).length = s := by
  simp only [padded, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

private theorem padFold_none (w : Str) (n : ℕ) :
    (List.replicate n none).foldl padStep w = w ++ List.replicate n false := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, ih, padStep, List.append_assoc,
      List.cons_append, List.nil_append]

private theorem padFold_some (w : Str) (gs : List (ℕ × ℕ)) :
    (gs.map some).foldl padStep w =
      gs.foldl (fun b g => b ++ [!(b.getD g.1 false && b.getD g.2 false)]) w := by
  simp [List.foldl_map, padStep]

private theorem getD_pad_false (w : Str) (i n : ℕ) :
    (w ++ List.replicate n false).getD i false = w.getD i false := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have hi : w.length ≤ i := by omega
    have hout : w[i]? = none := List.getElem?_eq_none hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi,
      List.getElem?_replicate, hout, Option.getD_none]
    split <;> rfl

private theorem read_range (x : Str) :
    read x (List.range x.length) = x := by
  apply List.ext_getElem
  · simp [read]
  · intro i hi hj
    simp [read, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- Raw NAND circuits of the same output width produce exactly the same programmable
gate topology, including their output wire indices. -/
theorem compile_sameTopology (ell s : ℕ) (C D : RestrictedDec.Circuit)
    (h : C.outs.length = D.outs.length) :
    sameTopology (compile ell s C) = sameTopology (compile ell s D) := by
  let rC := compileGates ell (List.range ell) (padded s C.gates)
  let rD := compileGates ell (List.range ell) (padded s D.gates)
  have hr := shape_compileGates ell (List.range ell) (padded s C.gates) (padded s D.gates)
    (by simp)
  have hs : shape rC.1 = shape rD.1 := congrArg Prod.fst hr
  have hw : rC.2 = rD.2 := congrArg (@Prod.snd (List (ℕ × ℕ)) (List ℕ)) hr
  have hl : rC.1.length = rD.1.length := by
    simpa [shape] using congrArg List.length hs
  let outC := compileOutputs (ell+rC.1.length) rC.2 C.outs
  let outD := compileOutputs (ell+rD.1.length) rD.2 D.outs
  have ho := shape_compileOutputs (ell+rC.1.length) rC.2 C.outs D.outs h
  rw [hl, hw] at ho
  have hoshape : shape outC.1 = shape outD.1 := by
    simpa only [outC, outD, hl, hw] using congrArg Prod.fst ho
  have hoout : outC.2 = outD.2 := by
    simpa only [outC, outD, hl, hw] using congrArg Prod.snd ho
  change (shape (rC.1 ++ outC.1),outC.2) = (shape (rD.1 ++ outD.1),outD.2)
  rw [shape_append, shape_append, hs, hoshape, hoout]

/-- Compiling to a public topology preserves the exact mission evaluator on every
well-sized input, including empty output lists and out-of-range source wire references. -/
theorem compile_eval (ell s : ℕ) (C : RestrictedDec.Circuit) (x : Str)
    (hx : x.length = ell) (hsize : circSize C ≤ s) :
    read (run x (compile ell s C).1) (compile ell s C).2 = C.eval x := by
  subst ell
  let g := compileGates x.length (List.range x.length) (padded s C.gates)
  let y := run x g.1
  let outs := compileOutputs (x.length+g.1.length) g.2 C.outs
  have hg := eval_compileGates x (List.range x.length) (padded s C.gates)
    (by simp)
  change read y g.2 = (padded s C.gates).foldl padStep (read x (List.range x.length)) ∧
    (∀ j ∈ g.2, j < y.length) at hg
  have ho := eval_compileOutputs y g.2 C.outs hg.2
  dsimp only at ho
  rw [show y.length = x.length+g.1.length by simp [y]] at ho
  change read (run y outs.1) outs.2 = C.outs.map (fun j => (read y g.2).getD j false) at ho
  change read (run x (g.1 ++ outs.1)) outs.2 = _
  rw [run_append]
  change read (run y outs.1) outs.2 = _
  rw [ho, hg.1, read_range]
  have hgsize : C.gates.length ≤ s := hsize
  simp only [padded, List.take_of_length_le hgsize, List.foldl_append, padFold_some, padFold_none,
    getD_pad_false, RestrictedDec.Circuit.eval]

theorem compile_gateCount (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (compile ell s C).1.length = baseGateCount ell s + (ell+s+1)*C.outs.length := by
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let g0 := compileGates ell (List.range ell) (padded s [])
  have h : shape g.1 = shape g0.1 :=
    congrArg Prod.fst (shape_compileGates ell (List.range ell) (padded s C.gates) (padded s []) (by simp))
  have hg : g.1.length = g0.1.length := by simpa [shape] using congrArg List.length h
  have hlen : g.2.length = ell+s := by simp [g]
  change (g.1 ++ (compileOutputs (ell+g.1.length) g.2 C.outs).1).length =
    (g0.1 ++ []).length + (ell+s+1)*C.outs.length
  rw [List.length_append, compileOutputs_size, hlen, hg, List.append_nil]

end PPSLattice.FixedTopology

end FILE_GarbTopologyReduction

section FILE_GarbTopologyScope

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

theorem wellScoped_append (base : ℕ) (gs hs : List Gate) :
    WellScoped base (gs++hs) ↔ WellScoped base gs ∧ WellScoped (base+gs.length) hs := by
  induction gs generalizing base with
  | nil => simp [WellScoped]
  | cons g gs ih =>
    simp only [List.cons_append, WellScoped, ih, List.length_cons]
    rw [show base+1+gs.length = base+(gs.length+1) by omega]
    tauto

theorem scoped_selectSteps (base : ℕ) (ws : List ℕ) (i : Option ℕ)
    (hw : ∀ j ∈ ws, j < base+1) :
    WellScoped (base+1) (selectSteps base ws i) := by
  induction ws generalizing base i with
  | nil => trivial
  | cons j js ih =>
    refine ⟨hw j (by simp), Nat.lt_succ_self base, ih (base+1) (advance i) ?_⟩
    intro k hk
    exact Nat.lt_succ_of_lt (hw k (by simp [hk]))

theorem scoped_select (base : ℕ) (ws : List ℕ) (i : ℕ) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) : WellScoped base (select base ws i) := by
  refine ⟨hb, hb, scoped_selectSteps base ws (some i) ?_⟩
  intro j hj
  exact Nat.lt_succ_of_lt (hw j hj)

theorem scoped_compileGate (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) : WellScoped base (compileGate base ws g) := by
  simp only [compileGate, wellScoped_append, List.length_append, length_select]
  refine ⟨⟨scoped_select _ _ _ hb hw, ?_⟩, ?_⟩
  · rw [show base+(ws.length+1) = base+ws.length+1 by omega]
    apply scoped_select _ _ _ (by omega)
    intro j hj
    have h := hw j hj
    omega
  · change (base+ws.length < base+((ws.length+1)+(ws.length+1))) ∧
      (base+ws.length+1+ws.length < base+((ws.length+1)+(ws.length+1))) ∧ True
    exact ⟨by omega, by omega, trivial⟩

theorem scoped_compileGates (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ)))
    (hb : 0 < base) (hw : ∀ j ∈ ws, j < base) :
    WellScoped base (compileGates base ws gs).1 ∧
      ∀ j ∈ (compileGates base ws gs).2, j < base + (compileGates base ws gs).1.length := by
  induction gs generalizing base ws with
  | nil => simpa [compileGates, WellScoped] using hw
  | cons g gs ih =>
    let k := nextWire base ws
    have hlen : base + (compileGate base ws g).length = k+1 := by
      simp [k,nextWire]
      omega
    have hk (i : ℕ) (hi : i ∈ ws ++ [k]) : i < k+1 := by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · have h := hw i hi
        simp only [k, nextWire]
        omega
      · omega
    obtain ⟨ht, htws⟩ := ih (k+1) (ws ++ [k]) (by omega) hk
    change WellScoped base ((compileGate base ws g) ++ (compileGates (k+1) (ws++[k]) gs).1) ∧ _
    simp only [compileGates, wellScoped_append, List.length_append, ← Nat.add_assoc, hlen]
    exact ⟨⟨scoped_compileGate base ws g hb hw, ht⟩, htws⟩

theorem scoped_compileOutputs (base : ℕ) (ws js : List ℕ) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) :
    WellScoped base (compileOutputs base ws js).1 ∧
      ∀ j ∈ (compileOutputs base ws js).2, j < base+(compileOutputs base ws js).1.length := by
  induction js generalizing base with
  | nil => simp [compileOutputs, WellScoped]
  | cons j js ih =>
    let k := base+ws.length
    have hlen : base+(select base ws j).length = k+1 := by simp [k, Nat.add_assoc]
    have hk (i : ℕ) (hi : i ∈ ws) : i < k+1 := by
      have h := hw i hi
      omega
    obtain ⟨ht, htws⟩ := ih (k+1) (by omega) hk
    change WellScoped base (select base ws j ++ (compileOutputs (k+1) ws js).1) ∧
      ∀ i ∈ k :: (compileOutputs (k+1) ws js).2,
      i < base+(select base ws j ++ (compileOutputs (k+1) ws js).1).length
    simp only [wellScoped_append, List.length_append, ← Nat.add_assoc, hlen]
    refine ⟨⟨scoped_select base ws j hb hw, ht⟩, ?_⟩
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · omega
    · exact htws i hi

/-- The compiler's gate and output indices are valid for the WW24 straight-line model. -/
theorem compile_wellScoped (ell s : ℕ) (C : RestrictedDec.Circuit) (he : 0 < ell) :
    WellScoped ell (compile ell s C).1 ∧
      ∀ j ∈ (compile ell s C).2, j < ell+(compile ell s C).1.length := by
  unfold compile
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let m := ell + g.1.length
  let outs := compileOutputs m g.2 C.outs
  have hg : WellScoped ell g.1 ∧ ∀ j ∈ g.2, j < m :=
    scoped_compileGates ell _ _ he (by simp)
  have hm : 0 < m := by omega
  obtain ⟨houts, houtws⟩ := scoped_compileOutputs m g.2 C.outs hm hg.2
  change WellScoped ell (g.1 ++ outs.1) ∧ ∀ j ∈ outs.2, j < ell+(g.1 ++ outs.1).length
  simp only [wellScoped_append, List.length_append, ← Nat.add_assoc]
  exact ⟨⟨hg.1,houts⟩,houtws⟩

end PPSLattice.FixedTopology

end FILE_GarbTopologyScope

section FILE_GarbClosedTopology

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace PPSLattice.FixedTopology

theorem gateStart_succ (base ell j : ℕ) :
    gateStart base ell (j+1) = gateOutput base ell j+1 := by
  simp only [gateOutput, gateStart]
  ring

def slots (base : ℕ) (init : List ℕ) (j : ℕ) : List ℕ :=
  init ++ (List.range j).map (gateOutput base init.length)

@[simp] theorem slots_zero (base : ℕ) (init : List ℕ) : slots base init 0 = init := by
  simp [slots]

@[simp] theorem slots_length (base : ℕ) (init : List ℕ) (j : ℕ) :
    (slots base init j).length = init.length+j := by simp [slots]

theorem slots_succ (base : ℕ) (init : List ℕ) (j : ℕ) :
    slots base init (j+1) = slots base init j ++ [gateOutput base init.length j] := by
  simp [slots, List.range_succ, List.append_assoc]

/-- The generated topology's size is available without constructing the gate list. -/
theorem length_compileGates_exact (base : ℕ) (init : List ℕ) (j : ℕ) (raw : List (Option (ℕ × ℕ))) :
    (compileGates (gateStart base init.length j) (slots base init j) raw).1.length =
      gateStart base init.length (j+raw.length) - gateStart base init.length j := by
  induction raw generalizing j with
  | nil => simp [compileGates]
  | cons g gs ih =>
    have hk : nextWire (gateStart base init.length j) (slots base init j) =
        gateOutput base init.length j := by simp [nextWire, gateOutput]
    simp only [compileGates, hk, ← gateStart_succ, ← slots_succ, List.length_append,
      length_compileGate, slots_length, ih, List.length_cons]
    rw [show j+(gs.length+1) = j+1+gs.length by omega]
    have h := gateStart_succ base init.length j
    simp only [gateOutput] at h
    have hmono : gateStart base init.length (j+1) ≤ gateStart base init.length (j+1+gs.length) := by
      simp only [gateStart]
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
    omega

theorem baseGateCount_closedForm (ell s : ℕ) :
    baseGateCount ell s = s*(2*ell+s+2) := by
  have h := length_compileGates_exact ell (List.range ell) 0 (padded s [])
  rw [show (padded s ([] : List (ℕ × ℕ))).length = s by simp [padded]] at h
  simp only [List.length_range, slots_zero, gateStart, Nat.zero_mul, Nat.add_zero,
    Nat.zero_add, Nat.add_sub_cancel_left] at h
  simpa [baseGateCount, compile, compileOutputs] using h

end PPSLattice.FixedTopology

end FILE_GarbClosedTopology

section FILE_UniformCoinLaws

set_option autoImplicit false

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e]
  rw [tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    have hb : b ≠ e a := by
      intro h
      exact ha ((e.eq_symm_apply).mpr h.symm)
    simp [hb]

/-- Two independent finite uniform samples are jointly uniform. -/
theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  classical
  ext p
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
    · intro b hb
      simp [Prod.ext_iff, Ne.symm hb]
  · intro a ha
    have hz : (PMF.map (a, ·) (PMF.uniformOfFintype β)) p = 0 := by
      rw [PMF.map_apply]
      simp [Prod.ext_iff, Ne.symm ha]
    simp [hz]

end UniformCoins
end PPSLattice

end FILE_UniformCoinLaws

section FILE_GarbRows

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem xorLabel_cancel {n : ℕ} (a b : Label n) : xorLabel (xorLabel a b) b = a := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [xorLabel,ha,hb]

@[simp] theorem fill_chosen {n : ℕ} (r : Row) (mask selected : Label n)
    (other : {q : Row // q ≠ r} → Label n) : fill r mask selected other r = xorLabel selected mask := by
  simp [fill]

@[simp] theorem fill_other {n : ℕ} (r : Row) (mask selected : Label n)
    (other : {q : Row // q ≠ r} → Label n) (q : {q : Row // q ≠ r}) :
    fill r mask selected other q = other q := by
  simp [fill,q.property]

def fillEquiv {n : ℕ} (r : Row) (mask : Label n) :
    Label n × ({q : Row // q ≠ r} → Label n) ≃ Table n where
  toFun p := fill r mask p.1 p.2
  invFun t := (xorLabel (t r) mask, fun q => t q)
  left_inv p := by
    apply Prod.ext
    · simp [xorLabel_cancel]
    · funext q
      simp
  right_inv t := by
    funext q
    by_cases h : q = r
    · subst q
      simp [xorLabel_cancel]
    · exact fill_other _ _ _ _ ⟨q,h⟩

end PPSLattice.GarbRows

end FILE_GarbRows

section FILE_GarbRealGate

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[simp] theorem wireLabel_color {n : ℕ} (K : WireKeys n) (b : Bool) :
    color (wireLabel K b) = xor b K.flip := by simp [color, wireLabel]

@[simp] theorem tapeLabels_getD {n : ℕ} (K : ℕ → WireKeys n) (w : Str) (i : ℕ)
    (hi : i < w.length) :
    (tapeLabels K w).getD i (fun _ => false) = wireLabel (K i) (w.getD i false) := by
  simp [tapeLabels, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem tapeLabels_step {n : ℕ} (K : ℕ → WireKeys n) (w : Str) (g : FixedTopology.Gate) :
    tapeLabels K (FixedTopology.step w g) =
      tapeLabels K w ++ [wireLabel (K w.length) (g.table (w.getD g.left false) (w.getD g.right false))] := by
  simp [tapeLabels, FixedTopology.step, List.mapIdx_append]

end PPSLattice.GarbRows

end FILE_GarbRealGate

section FILE_GarbSerialization

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity PPSLattice.UniformCoins

namespace PPSLattice.GarbRows

private def splitWord (a b : ℕ) :
    Label (a+b) ≃ Label a × Label b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem uniformDist_bind_append (a b : ℕ) :
    ((AvgPHETH.uniformDist a).bind fun x => (AvgPHETH.uniformDist b).map (x ++ ·)) =
      AvgPHETH.uniformDist (a+b) := by
  let q := fun p : Label a × Label b => List.ofFn p.1 ++ List.ofFn p.2
  have he (w : Label (a+b)) : List.ofFn w = q (splitWord a b w) := List.ofFn_add
  simp only [AvgPHETH.uniformDist]
  conv_rhs => arg 1; ext w; rw [he]
  change _ = (PMF.uniformOfFintype (Label (a+b))).map (q ∘ splitWord a b)
  rw [← PMF.map_comp, UniformCoins.map_equiv, ← UniformCoins.prod, PMF.map_bind]
  simp [q, PMF.map, PMF.bind_bind]

theorem uniform_tableWord (n : ℕ) :
    (PMF.uniformOfFintype (Table n)).map tableWord = AvgPHETH.uniformDist (4*n) := by
  unfold tableWord AvgPHETH.uniformDist
  change (PMF.uniformOfFintype (Table n)).map (List.ofFn ∘ tableBits n) = _
  rw [← PMF.map_comp, UniformCoins.map_equiv]

end PPSLattice.GarbRows

end FILE_GarbSerialization

section FILE_GarbBitEval

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[simp] theorem readLabel_ofFn_append {n : ℕ} (x : Label n) (rest : Str) :
    readLabel n (List.ofFn x ++ rest) = x := by
  funext i
  have hi : i.val < (List.ofFn x).length := by simp
  simp [readLabel, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

@[simp] theorem tableWord_length {n : ℕ} (T : Table n) : (tableWord T).length = 4*n := by
  simp [tableWord]

@[simp] theorem readTables_encoded {n : ℕ} (T : List (Table n)) (rest : Str) :
    readTables n T.length (T.flatMap tableWord ++ rest) = T := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readTables]
    have hlen : (tableWord t).length = 4*n := tableWord_length t
    have hd : (tableWord t ++ (ts.flatMap tableWord ++ rest)).drop (4*n) =
        ts.flatMap tableWord ++ rest := by rw [← hlen, List.drop_left]
    rw [hd, ih]
    change (tableBits n).symm (readLabel (4*n) (List.ofFn (tableBits n t) ++ _)) :: ts = _
    rw [readLabel_ofFn_append, Equiv.symm_apply_apply]

end PPSLattice.GarbRows

end FILE_GarbBitEval

section FILE_GarbFromPRF

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem inputLabels_fullKey (n ell : ℕ) (raw internal x : Str) (hx : x.length = ell) :
    tapeLabels (fullKey n ell raw internal) x = tapeLabels (rawKey n raw) x := by
  apply List.ext_getElem
  · simp [tapeLabels]
  · intro j hj hk
    have h : j < x.length := by simpa [tapeLabels] using hj
    simp [tapeLabels, fullKey, hx ▸ h]

end PPSLattice.GarbRows

end FILE_GarbFromPRF

section FILE_ExactTupleProgram

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace BeyondDS
namespace ExactTupleProgram

private def stageField (w : Str) : Str := w.flatMap (fun b => [true, b])
private def stageTuple (ws : List Str) : Str := ws.flatMap (fun w => stageField w ++ [false, false])

private def stage : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => if a = b then (none, [true, b]) else if b then (none, [false, false]) else (none, [])
  finish _ := []

private def unfinished (cur : Str) : Str → Str
  | a :: b :: rest =>
    if a = b then unfinished (b :: cur) rest else if b then unfinished [] rest else unfinished cur rest
  | _ => cur.reverse

private theorem stage_run (cur w : Str) :
    stageField cur.reverse ++ stage.run none w =
      stageTuple (untupAux cur w) ++ stageField (unfinished cur w) := by
  match w with
  | [] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | [a] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (false :: cur) rest
    · have h := stage_run [] rest
      simp [stage, Transducer.run, untupAux, unfinished, stageTuple, List.append_assoc]
      simpa [stageField, stage, stageTuple] using h
    · simpa [stage, Transducer.run, untupAux, unfinished] using stage_run cur rest
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (true :: cur) rest
termination_by w.length

private def trim : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next s b := match s with
    | none => (none, [b])
    | some none => (some (some b), [])
    | some (some a) => if b then (some none, []) else (none, [a, b])
  finish _ := []

private theorem trim_copy (w : Str) : trim.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem trim_discard_field (w rest : Str) :
    trim.run (some none) ((stageField w).reverse ++ rest) = trim.run (some none) rest := by
  induction w generalizing rest with
  | nil => rfl
  | cons b w ih =>
    simp only [stageField, List.flatMap_cons, List.reverse_append, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

private theorem trim_stageTuple (ws : List Str) :
    trim.run (some none) (stageTuple ws).reverse = (stageTuple ws).reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws w _ =>
    simp only [stageTuple, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
    change trim.run (some none) (false :: false :: _) = _
    change false :: false :: trim.run none _ = _
    rw [trim_copy]
    rfl

private def outputFields : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => (none, if a then [true, b] else [false])
  finish _ := []

private theorem outputFields_stage (w rest : Str) :
    outputFields.run none (stageField w ++ [false, false] ++ rest) = quote w ++ outputFields.run none rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: outputFields.run none (stageField w ++ [false, false] ++ rest) = _
    rw [ih]
    rfl

private theorem outputFields_tuple (ws : List Str) :
    outputFields.run none (stageTuple ws) = encodeList id ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change outputFields.run none ((stageField w ++ [false,false]) ++ stageTuple ws) = _
    rw [outputFields_stage, ih]
    rfl

/-- A concrete finite-stack program implementing the published tuple parser on every raw word. -/
noncomputable def program : PolyProgram id (encodeList id) untup :=
  ((((stage.program.comp PolyProgram.reverse).comp trim.program).comp PolyProgram.reverse).comp
    outputFields.program).of_word (fun w => by
      have hs := stage_run [] w
      simp only [List.reverse_nil, stageField, List.flatMap_nil, List.nil_append] at hs
      change outputFields.run none
        (trim.run (some none) (stage.run none w).reverse).reverse = _
      rw [show stage.run none w = stageTuple (untup w) ++ stageField (unfinished [] w) from hs]
      rw [List.reverse_append, trim_discard_field, trim_stageTuple, List.reverse_reverse,
        outputFields_tuple])

end ExactTupleProgram

/-- The exact tuple parser in the published binary-machine list representation. -/
noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
  ExactTupleProgram.program

end BeyondDS

end FILE_ExactTupleProgram

section FILE_FigureBinaryPrograms

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
  ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr _ (fun w => by simp)

private def unaryScan : Transducer where
  Q := Bool
  initial := true
  next active b := if active && b then (true, [true]) else (false, [])
  finish _ := []

private theorem run_unaryScan_false (w : Str) : unaryScan.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_unaryScan (w : Str) : unaryScan.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact run_unaryScan_false w
    · exact congrArg (true :: ·) ih

noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace PPSLattice

private theorem decBin_eq_value (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

noncomputable def decBinPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decBin :=
  BooleanLists.valueProgram.congr _ (fun w => (decBin_eq_value w).symm)

@[fun_prop] theorem poly_decBin : Poly decBin := ⟨decBinPolyProgram⟩

end PPSLattice

end FILE_FigureBinaryPrograms

section FILE_TimedLists

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

@[fun_prop] theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem poly_nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

@[fun_prop] theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] theorem poly_boundedRange : Poly (fun x : Str × ℕ => boundedRange x.1 x.2) := by
  exact Poly.comp poly_take (Poly.pair (Poly.comp Poly.list_indices Poly.fst) Poly.snd)

@[fun_prop] theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

end PPSLattice

end FILE_TimedLists

section FILE_NativeTreeEval

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyTree

@[fun_prop] theorem poly_rawXor : Poly (fun x : Str × Str => rawXor x.1 x.2) := by
  unfold rawXor
  refine Poly.list_map (f := fun (_ : Str × Str) (p : Bool × Bool) => xor p.1 p.2) ?_
    Poly.list_zip
  exact Poly.comp (f := fun x : Bool × Bool => xor x.1 x.2) ⟨PolyProgram.boolXor⟩ Poly.snd

@[fun_prop] private theorem poly_bool_nat : Poly (Bool.toNat) := by
  refine ⟨PolyProgram.boolFunction encodeBool Nat.bits Bool.toNat ?_⟩
  intro a b h
  simpa [encodeBool] using h

end TwoKeyTree
end PPSLattice

end FILE_NativeTreeEval

section FILE_StaticSize

set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

namespace PPSLattice

end PPSLattice

end FILE_StaticSize

section FILE_StaticWireCode

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

@[fun_prop] theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

end PPSLattice

end FILE_StaticWireCode

section FILE_NativeTreeDeterministic

set_option autoImplicit false
set_option maxHeartbeats 700000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyBundle

end TwoKeyBundle
namespace NativeTupleMachines

theorem raw_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

end NativeTupleMachines

namespace TwoKeyTree

end TwoKeyTree

end PPSLattice

end FILE_NativeTreeDeterministic

section FILE_GarbInitialRuntime

set_option autoImplicit false
set_option maxHeartbeats 800000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.GarbRows

@[fun_prop] private theorem poly_xor : Poly (fun p : Bool × Bool => xor p.1 p.2) := by
  have hb : Poly (fun p : Bool × Bool => (p.1 || p.2) && !(p.1 && p.2)) := by fun_prop
  convert hb using 1
  funext p
  cases p.1 <;> cases p.2 <;> decide

@[fun_prop] theorem poly_nativeWire : Poly (fun p : Str × Str × ℕ × Bool =>
    nativeWire p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold nativeWire
  dsimp only
  let start (p : Str × Str × ℕ × Bool) :=
    (2*BeyondDS.decNat p.1+1)*p.2.2.1+(if p.2.2.2 then BeyondDS.decNat p.1 else 0)
  have hword : Poly (fun p : Str × Str × ℕ × Bool =>
      ((boundedRange p.1 (BeyondDS.decNat p.1)).map fun i => p.2.1.getD (start p+i) false)) := by
    apply Poly.list_map
    · unfold start
      fun_prop
    · fun_prop
  refine Poly.comp Poly.list_append (Poly.pair hword ?_)
  fun_prop

end PPSLattice.GarbRows

end FILE_GarbInitialRuntime

section FILE_GarbNativeTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[fun_prop] theorem poly_mapIdx_native {α β γ : Type} [Coding α]
    [Coding β] [Coding γ]
    [Inhabited β] [Inhabited γ] (f : α → ℕ → β → γ) (xs : α → List β)
    (hf : Poly (fun y : α × (β × ℕ) => f y.1 y.2.2 y.2.1)) (hx : Poly xs) :
    Poly (fun x => (xs x).mapIdx (f x)) := by
  simp only [List.mapIdx_eq_zipIdx_map, List.zipIdx_eq_zip_range', ← List.range_eq_range']
  exact Poly.list_map (f := fun x (w : β × ℕ) => f x w.2 w.1) hf
    (Poly.comp Poly.list_zip (Poly.pair hx (Poly.comp (f := fun bs : List β => List.range bs.length) Poly.list_indices hx)))

@[fun_prop] theorem poly_nativeSelect : Poly (fun a : ℕ × List ℕ × ℕ =>
    nativeSelect a.1 a.2.1 a.2.2) := by
  unfold nativeSelect
  have h : Poly (fun a : ℕ × List ℕ × ℕ =>
    a.2.1.mapIdx (fun j w => (w,a.1+j,if a.2.2 = j then 1 else 2))) := by
    apply poly_mapIdx_native <;> fun_prop
  exact Poly.comp (f := fun a : GateCode × List GateCode => a.1::a.2)
    Poly.list_cons (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const (0,0,0)) h)

@[fun_prop] theorem poly_nativeBlock : Poly (fun a : ℕ × List ℕ × (ℕ × ℕ) × Bool =>
    nativeBlock a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold nativeBlock
  fun_prop

@[fun_prop] theorem poly_gateStart : Poly (fun a : ℕ × ℕ × ℕ => gateStart a.1 a.2.1 a.2.2) := by
  unfold gateStart
  fun_prop

@[fun_prop] theorem poly_gateOutput : Poly (fun a : ℕ × ℕ × ℕ => gateOutput a.1 a.2.1 a.2.2) := by
  unfold gateOutput
  fun_prop

@[fun_prop] theorem poly_nativeSlots : Poly (fun a : Str × ℕ × ℕ =>
    nativeSlots a.1 a.2.1 a.2.2) := by
  unfold nativeSlots
  have h : Poly (fun a : Str × ℕ × ℕ =>
    (boundedRange a.1 a.2.2).map (gateOutput a.2.1 a.2.1)) := by
    exact Poly.list_map (f := fun (a : Str × ℕ × ℕ) j => gateOutput a.2.1 a.2.1 j)
      (as := fun a => boundedRange a.1 a.2.2) (by fun_prop) (by fun_prop)
  exact Poly.comp Poly.list_append (Poly.pair
    (Poly.comp poly_boundedRange (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))) h)

@[fun_prop] theorem poly_flatten_natGates : Poly (List.flatten : List (List GateCode) → List GateCode) := by
  simpa [List.flatMap_def] using
    (Poly.list_flatMap (f := fun (_ : List (List GateCode)) (z : List GateCode) => z)
      (as := id) Poly.snd Poly.identity)

abbrev PlanInput := Str × ℕ × ℕ × List (ℕ × ℕ) × List ℕ

theorem poly_nativePlan : Poly (fun a : PlanInput =>
    nativePlan a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
  unfold nativePlan
  dsimp only
  let start (a : PlanInput) := gateStart a.2.1 a.2.1 a.2.2.1
  let ws (a : PlanInput) := nativeSlots a.1 a.2.1 a.2.2.1
  let emit (a : PlanInput) (j w : ℕ) := nativeSelect (start a+j*((ws a).length+1)) (ws a) w
  have hb : Poly (fun a : PlanInput => a.2.2.2.2.mapIdx (emit a)) := by
    apply poly_mapIdx_native
    · unfold emit
      unfold start ws
      fun_prop
    · fun_prop
  have ha : Poly (fun a : PlanInput => (boundedRange a.1 a.2.2.1).flatMap fun j =>
      nativeBlock (gateStart a.2.1 a.2.1 j) (nativeSlots a.1 a.2.1 j) (a.2.2.2.1.getD j (0,0))
        (decide (j < a.2.2.2.1.length))) := by
    apply Poly.list_flatMap <;> fun_prop
  have hc : Poly (fun a : PlanInput => (List.range a.2.2.2.2.length).map
      (fun j => start a+j*((ws a).length+1)+(ws a).length)) := by
    apply Poly.list_map
    · unfold start ws
      fun_prop
    · exact Poly.comp (f := fun xs : List ℕ => List.range xs.length) (g := fun a : PlanInput => a.2.2.2.2)
        Poly.list_indices (by fun_prop)
  exact Poly.pair (Poly.comp Poly.list_append (Poly.pair ha (Poly.comp poly_flatten_natGates hb))) hc

end PPSLattice.FixedTopology

end FILE_GarbNativeTopology

section FILE_GarbNativeRows

set_option autoImplicit false
set_option maxHeartbeats 900000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[fun_prop] theorem poly_sliceWidth : Poly (fun p : Str × Str × ℕ × ℕ =>
    sliceWidth p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold sliceWidth
  exact Poly.list_map (f := fun (p : Str × Str × ℕ × ℕ) i => p.2.1.getD (p.2.2.1+i) false)
    (as := fun p => boundedRange p.1 p.2.2.2) (by fun_prop) (by fun_prop)

@[fun_prop] theorem poly_rowNumber : Poly rowNumber := by
  have h : Poly (Bool.toNat) :=
    ⟨PolyProgram.boolFunction encodeBool Nat.bits Bool.toNat (by intro a b hab; simpa [encodeBool] using hab)⟩
  unfold rowNumber
  have h₁ : Poly (fun p : Row => p.1.toNat) := Poly.comp h Poly.fst
  have h₂ : Poly (fun p : Row => p.2.toNat) := Poly.comp h Poly.snd
  fun_prop

@[fun_prop] theorem poly_nativeAddress : Poly (fun p : Str × Str × Row × Bool =>
    nativeAddress p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold nativeAddress; fun_prop

end PPSLattice.GarbRows

end FILE_GarbNativeRows

section FILE_GarbNativeRealRows

set_option autoImplicit false
set_option maxHeartbeats 900000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[fun_prop] theorem poly_nativeFullWire : Poly (fun p : Str × Str × Str × ℕ × ℕ × Bool =>
    nativeFullWire p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold nativeFullWire
  fun_prop

@[fun_prop] theorem poly_nativeFlip : Poly (fun p : Str × Str × Str × ℕ × ℕ =>
    nativeFlip p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold nativeFlip
  fun_prop

@[fun_prop] theorem poly_gateTruth : Poly (fun p : FixedTopology.GateCode × Bool × Bool =>
    (FixedTopology.interpret p.1).table p.2.1 p.2.2) := by
  unfold FixedTopology.interpret
  dsimp only
  fun_prop

end PPSLattice.GarbRows

end FILE_GarbNativeRealRows

section FILE_GarbSimClock

set_option autoImplicit false
set_option maxHeartbeats 600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

noncomputable def uniformTables (n : ℕ) : ℕ → PMF (List (Table n))
  | 0 => PMF.pure []
  | k+1 => (PMF.uniformOfFintype (Table n)).bind fun t => (uniformTables n k).map (t :: ·)

/-- The joint circuit simulator has an equivalent deterministic transformation of
one uniform string containing all gate rows. -/
theorem uniformTables_word (n k : ℕ) :
    (uniformTables n k).map (fun ts => ts.flatMap tableWord) = AvgPHETH.uniformDist (4*n*k) := by
  induction k with
  | zero =>
    have hz : AvgPHETH.uniformDist 0 = PMF.pure [] := by
      unfold AvgPHETH.uniformDist
      change (PMF.uniformOfFintype (Fin 0 → Bool)).map (Function.const _ []) = _
      exact PMF.map_const _ _
    rw [Nat.mul_zero,hz]
    simp [uniformTables, PMF.pure_map]
  | succ k ih =>
    rw [uniformTables, PMF.map_bind]
    simp only [PMF.map_comp]
    have he (t : Table n) :
        (fun ts : List (Table n) => ts.flatMap tableWord) ∘ (t :: ·) =
          (tableWord t ++ ·) ∘ (fun ts : List (Table n) => ts.flatMap tableWord) := by
      funext ts
      simp
    simp only [he, ← PMF.map_comp, ih, Nat.mul_succ]
    rw [show 4*n*k+4*n = 4*n+4*n*k by omega, ← uniformDist_bind_append (4*n) (4*n*k),
      ← uniform_tableWord n]
    simp [PMF.bind_map, Function.comp_def]

end PPSLattice.GarbRows

end FILE_GarbSimClock

section FILE_GarbCoinWords

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  classical
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [PMF.mem_support_iff] at ha
    simp [ha]

theorem uniform_length (n : ℕ) (w : Str) (h : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

theorem uniformTables_support_length (n k : ℕ) (ts : List (Table n))
    (h : ts ∈ (uniformTables n k).support) : ts.length = k := by
  induction k generalizing ts with
  | zero =>
    simpa [uniformTables, PMF.support_pure] using h
  | succ k ih =>
    obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨rest,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    simp [ih _ hr]

theorem map_congr_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  apply bind_congr_support
  intro a ha
  simp [h a ha]

end PPSLattice.GarbRows

end FILE_GarbCoinWords

section FILE_GarbCircRuntime

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic Polynomial

namespace PPSLattice.GarbRows

@[fun_prop] theorem poly_nativeCircuit : Poly nativeCircuit := by
  unfold nativeCircuit
  dsimp only
  have h (i : ℕ) : Poly (fun w : Str => BeyondDS.untup ((BeyondDS.untup w).getD i [])) := by fun_prop
  have hg : Poly (fun z : Str => (BeyondDS.decNat ((BeyondDS.untup z).getD 0 []),
    BeyondDS.decNat ((BeyondDS.untup z).getD 1 []))) := by fun_prop
  exact Poly.pair (Poly.list_map (f := fun (_ : Str) z =>
    (BeyondDS.decNat ((BeyondDS.untup z).getD 0 []),BeyondDS.decNat ((BeyondDS.untup z).getD 1 [])))
    (Poly.comp hg Poly.snd) (h 0))
    (Poly.list_map (f := fun (_ : Str) z => BeyondDS.decNat z)
      (Poly.comp BeyondDS.poly_decNat Poly.snd) (h 1))

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

end PPSLattice.GarbRows

end FILE_GarbCircRuntime

section FILE_GarbRedactedRows

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- Independent wire seeds and an independent point-and-permute bit. -/
noncomputable def freshWireKeys (n : ℕ) : PMF (WireKeys n) :=
  (PMF.uniformOfFintype (Label n)).bind fun left =>
    (PMF.uniformOfFintype (Label n)).bind fun right =>
      (PMF.uniformOfFintype Bool).map fun flip => ⟨fun b => if b then right else left,flip⟩

private def xorBit (b : Bool) : Bool ≃ Bool where
  toFun x := xor b x
  invFun x := xor b x
  left_inv x := by cases b <;> cases x <;> decide
  right_inv x := by cases b <;> cases x <;> decide

private def appendTag (n : ℕ) : Label n × Bool ≃ Label (n+1) where
  toFun p := Fin.lastCases p.2 p.1
  invFun s := (seed s,color s)
  left_inv p := by
    apply Prod.ext
    · funext i; simp [seed]
    · simp [color]
  right_inv s := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [color]
    · simp [seed]

private theorem uniform_tag (n : ℕ) (b : Bool) :
    ((PMF.uniformOfFintype (Label n)).bind fun k =>
      (PMF.uniformOfFintype Bool).map fun x => Fin.lastCases (xor b x) k) =
      PMF.uniformOfFintype (Label (n+1)) := by
  have hw (k : Label n) :
      ((PMF.uniformOfFintype Bool).map fun x => Fin.lastCases (xor b x) k) =
      ((PMF.uniformOfFintype Bool).map fun x => appendTag n (k,x)) := by
    calc
      _ = ((PMF.uniformOfFintype Bool).map (xorBit b)).map (fun x => appendTag n (k,x)) := by
        rw [PMF.map_comp]
        rfl
      _ = _ := by rw [UniformCoins.map_equiv]
  simp_rw [hw]
  have he := UniformCoins.map_equiv (appendTag n)
  rw [← UniformCoins.prod,PMF.map_bind] at he
  simpa only [PMF.map_comp,Function.comp_def] using he

/-- The label on either chosen side of a fresh wire is exactly uniformly random,
including its public permutation bit. -/
theorem freshWireKeys_active (n : ℕ) (b : Bool) :
    (freshWireKeys n).map (fun K => wireLabel K b) = PMF.uniformOfFintype (Label (n+1)) := by
  unfold freshWireKeys
  cases b
  · have h (a b : Label n) (x : Bool) :
        wireLabel (⟨fun k => if k then b else a,x⟩ : WireKeys n) false =
          Fin.lastCases (xor false x) a := rfl
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,h,PMF.bind_const]
    exact uniform_tag n false
  · have h (a b : Label n) (x : Bool) :
        wireLabel (⟨fun k => if k then b else a,x⟩ : WireKeys n) true =
          Fin.lastCases (xor true x) b := rfl
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,h,PMF.bind_const]
    exact uniform_tag n true

/-- Under well-scoped evaluation, a gate's sole reachable row is the row formed
by the active left/right labels. Any different row uses a hidden port. -/
theorem inactive_row_hidden {n : ℕ} (L R : WireKeys n) (a b : Bool) (r : Row)
    (h : r ≠ row (wireLabel L a) (wireLabel R b)) :
    xor r.1 L.flip ≠ a ∨ xor r.2 R.flip ≠ b := by
  by_contra hn
  push Not at hn
  obtain ⟨hl,hr⟩ := hn
  have cancel (x y : Bool) : xor (xor x y) y = x := by cases x <;> cases y <;> decide
  apply h
  apply Prod.ext
  · simp only [row,wireLabel_color]
    rw [← hl,cancel]
  · simp only [row,wireLabel_color]
    rw [← hr,cancel]

/-- The active row of a real table is already the active-row part of the
simulated gate. -/
theorem realTable_selected {n : ℕ} (F : PRFFunction n) (nonce : Str) (number : ℕ)
    (L R O : WireKeys n) (f : Bool → Bool → Bool) (a b : Bool) :
    realTable F nonce number L R O f (row (wireLabel L a) (wireLabel R b)) =
      xorLabel (wireLabel O (f a b)) (pad F nonce number (wireLabel L a) (wireLabel R b)) := by
  have cancel (x y : Bool) : xor (xor x y) y = x := by cases x <;> cases y <;> decide
  simp only [realTable,row,wireLabel_color,cancel]

/-- The exact endpoint of the challenge-row hybrid. A fresh gate wire still has
both of its original seeds and permutation bit before it is projected to its
reachable label. The unused rows are independently randomized. -/
noncomputable def redactedTrace {σ : Type} {n m : ℕ} (last : σ → Label m) (y : Label m) :
    List (SimGate σ (n+1)) → Str → σ → PMF (List (Table (n+1)) × Label m)
  | [],_,st => PMF.pure ([],xorLabel y (last st))
  | g::gs,bits,st =>
    let r := g.row st
    (freshWireKeys n).bind fun K =>
      let u := wireLabel K (bits.headD false)
      (PMF.uniformOfFintype ({q : Row // q ≠ r} → Label (n+1))).bind fun others =>
        (redactedTrace last y gs bits.tail (g.push st u)).map
          (fun tail => (fill r (g.mask st) u others::tail.1,tail.2))

/-- Projecting each independent real wire to either side gives exactly the
simulator's reachable-label transition, even when the row and mask depend on
all earlier reachable labels and on the public nonce. -/
theorem redactedTrace_eq_traceFor {σ : Type} {n m : ℕ} (last : σ → Label m) (y : Label m)
    (gs : List (SimGate σ (n+1))) (bits : Str) (st : σ) :
    redactedTrace last y gs bits st = traceFor last y gs st := by
  induction gs generalizing bits st with
  | nil => rfl
  | cons g gs ih =>
    simp only [redactedTrace,traceFor,ih]
    rw [← freshWireKeys_active n (bits.headD false),PMF.bind_map]
    rfl

end PPSLattice.GarbRows

end FILE_GarbRedactedRows

section FILE_GarbWireCoinLaw

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem wireKeys_ext {n : ℕ} {a b : WireKeys n} (hk : a.key=b.key) (hf : a.flip=b.flip) :
    a=b := by cases a; cases b; simp_all

private theorem rawKey_zero_fields (n : ℕ) (a b : Label n) (f : Bool) :
    rawKey n (List.ofFn a ++ (List.ofFn b ++ [f])) 0 =
      (⟨fun z => if z then b else a,f⟩ : WireKeys n) := by
  have hl : (List.ofFn a).length=n := by simp
  have hr : (List.ofFn b).length=n := by simp
  have hp (l : Label n) (i : Fin n) : (List.ofFn l).getD i.val false = l i := by
    rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
    exact List.getElem_ofFn _
  apply wireKeys_ext
  · funext s i
    cases s
    · simp only [rawKey,Nat.mul_zero,Nat.zero_add,Bool.false_eq_true,if_false]
      rw [List.getD_append _ _ _ _ (hl.symm ▸ i.isLt),hp]
    · simp only [rawKey,Nat.mul_zero,Nat.zero_add,if_true]
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega),hl,Nat.add_sub_cancel_left]
      rw [List.getD_append _ _ _ _ (hr.symm ▸ i.isLt),hp]
  · simp only [rawKey,Nat.mul_zero,Nat.zero_add]
    rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega),hl,
      show 2*n-n=n by omega]
    rw [List.getD_append_right _ _ _ _ hr.le,hr,Nat.sub_self]
    rfl

private theorem uniformSingleton :
    AvgPHETH.uniformDist 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  have hh := UniformCoins.map_equiv e
  unfold AvgPHETH.uniformDist
  rw [← hh,PMF.map_comp]
  congr 1
  all_goals rfl

/-- Decoding the original fair tape segment gives exactly the independent
seed pair and permutation bit. -/
theorem rawKey_zero_law (n : ℕ) :
    (AvgPHETH.uniformDist (2*n+1)).map (fun w => rawKey n w 0) = freshWireKeys n := by
  rw [show 2*n+1 = n+(n+1) by omega,← uniformDist_bind_append,PMF.map_bind]
  simp only [PMF.map_comp]
  simp_rw [← uniformDist_bind_append n 1,PMF.map_bind,PMF.map_comp]
  rw [uniformSingleton]
  unfold AvgPHETH.uniformDist freshWireKeys
  simp only [PMF.bind_map,PMF.map_comp,Function.comp_def,rawKey_zero_fields]

theorem rawKey_append_zero (n : ℕ) (x y : Str) (h : x.length=2*n+1) :
    rawKey n (x++y) 0 = rawKey n x 0 := by
  apply wireKeys_ext
  · funext b i
    change (x++y).getD ((2*n+1)*0+(if b then n else 0)+i.val) false =
      x.getD ((2*n+1)*0+(if b then n else 0)+i.val) false
    apply List.getD_append
    have hi := i.isLt
    cases b <;> simp only [Nat.mul_zero,Nat.zero_add,if_true, Bool.false_eq_true, if_false] <;>
      omega
  · unfold rawKey
    dsimp only
    rw [Nat.mul_zero,Nat.zero_add,List.getD_append _ _ _ _ (by omega)]

theorem rawKey_append_succ (n j : ℕ) (x y : Str) (h : x.length=2*n+1) :
    rawKey n (x++y) (j+1) = rawKey n y j := by
  apply wireKeys_ext
  · funext b i
    let z := (2*n+1)*j+(if b then n else 0)+i.val
    have hz : (2*n+1)*(j+1)+(if b then n else 0)+i.val = x.length+z := by
      rw [h,Nat.mul_succ]
      unfold z
      omega
    unfold rawKey
    dsimp only
    rw [hz,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  · have hz : (2*n+1)*(j+1)+2*n=x.length+((2*n+1)*j+2*n) := by rw [h,Nat.mul_succ]; omega
    unfold rawKey
    dsimp only
    rw [hz,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

end PPSLattice.GarbRows

end FILE_GarbWireCoinLaw

section FILE_GarbRedactedEndpoint

set_option autoImplicit false
set_option maxHeartbeats 4300000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- Challenge rows with the reachable row formed from the original raw wire
tape and all other rows replaced by independent words. -/
noncomputable def redactedTraceFromTape {σ : Type} {n m : ℕ} (last : σ → Label m) (y : Label m) :
    List (SimGate σ (n+1)) → Str → σ → Str → PMF (List (Table (n+1)) × Label m)
  | [],_,st,_ => PMF.pure ([],xorLabel y (last st))
  | g::gs,bits,st,tape =>
    let r := g.row st
    let u := wireLabel (rawKey n tape 0) (bits.headD false)
    (PMF.uniformOfFintype ({q : Row // q ≠ r} → Label (n+1))).bind fun others =>
      (redactedTraceFromTape last y gs bits.tail (g.push st u) (tape.drop (2*n+1))).map
        (fun tail => (fill r (g.mask st) u others::tail.1,tail.2))

/-- The public game's actual fair tape can be decoded gate by gate at the
fully randomized endpoint. -/
theorem redactedTraceFromTape_law {σ : Type} {n m : ℕ} (last : σ → Label m) (y : Label m)
    (gs : List (SimGate σ (n+1))) (bits : Str) (st : σ) :
    (AvgPHETH.uniformDist ((2*n+1)*gs.length)).bind (redactedTraceFromTape last y gs bits st) =
      redactedTrace last y gs bits st := by
  induction gs generalizing bits st with
  | nil => simp only [redactedTraceFromTape,redactedTrace,PMF.bind_const]
  | cons g gs ih =>
    let b := 2*n+1
    let k := b*gs.length
    let others := PMF.uniformOfFintype ({q : Row // q ≠ g.row st} → Label (n+1))
    let sample := fun K : WireKeys n => wireLabel K (bits.headD false)
    let out := fun u o (tail : List (Table (n+1)) × Label m) =>
      (fill (g.row st) (g.mask st) u o :: tail.1,tail.2)
    have hLen : (2*n+1)*(g::gs).length = b+k := by simp only [List.length_cons,b,k]; ring
    rw [hLen,← uniformDist_bind_append,PMF.bind_bind]
    change (AvgPHETH.uniformDist b).bind _ = _
    have hSplit :
        ((AvgPHETH.uniformDist b).bind fun head =>
          ((AvgPHETH.uniformDist k).map (head ++ ·)).bind
            (redactedTraceFromTape last y (g::gs) bits st)) =
        (AvgPHETH.uniformDist b).bind fun head =>
          (AvgPHETH.uniformDist k).bind fun tail =>
            let u := sample (rawKey n head 0)
            others.bind fun o =>
              (redactedTraceFromTape last y gs bits.tail (g.push st u) tail).map (out u o) := by
      apply bind_congr_support
      intro head hh
      have hhead : head.length=b := uniform_length _ _ hh
      rw [PMF.bind_map]
      congr 1
      funext tail
      have hhead' : head.length = 2*n+1 := hhead
      simp only [Function.comp_def,redactedTraceFromTape,rawKey_append_zero n _ _ hhead',
        List.drop_left' hhead',out,others,sample]
    rw [hSplit]
    have hRest (head : Str) :
        ((AvgPHETH.uniformDist k).bind fun tail =>
          let u := sample (rawKey n head 0)
          others.bind fun o =>
            (redactedTraceFromTape last y gs bits.tail (g.push st u) tail).map (out u o)) =
        others.bind fun o =>
          ((redactedTrace last y gs bits.tail (g.push st (sample (rawKey n head 0))))).map
            (out (sample (rawKey n head 0)) o) := by
      rw [PMF.bind_comm (AvgPHETH.uniformDist k) others]
      congr 1
      funext o
      rw [← PMF.map_bind]
      change ((AvgPHETH.uniformDist ((2*n+1)*gs.length)).bind
        (redactedTraceFromTape last y gs bits.tail (g.push st (sample (rawKey n head 0))))).map _ = _
      rw [ih]
    simp only [hRest]
    simp only [redactedTrace]
    rw [← rawKey_zero_law n,PMF.bind_map]
    rfl

noncomputable def redactedCircuitLaw (F : PRFFamily) (n s ell : ℕ) (raw x : Str)
    (C : RestrictedDec.Circuit) : PMF Str :=
  let c := FixedTopology.compile ell s C
  let topo := publicTopology ell s C.outs.length
  let output := C.eval x
  let bits := (FixedTopology.run x c.1).drop x.length
  let g := topo.1.mapIdx (simGate (F n))
  let y := readLabel topo.2.length output
  let tagged := tapeLabels (rawKey n raw) x
  (AvgPHETH.uniformDist n).bind fun nonce =>
    ((AvgPHETH.uniformDist ((2*n+1)*c.1.length)).bind
      (redactedTraceFromTape (simOutput topo.2) y g bits (nonce,tagged))).map
        (fun p => nonce ++ encodeTrace p)

/-- After randomizing all unreachable challenge cells, the original raw-key
hybrid has exactly the concrete simulator's garbled bitstring law. -/
theorem redactedCircuitLaw_eq_simulatorLaw (F : PRFFamily) (n s ell : ℕ) (raw x : Str)
    (C : RestrictedDec.Circuit) :
    redactedCircuitLaw F n s ell raw x C = simulatorLaw F n s ell raw x (C.eval x) := by
  let c := FixedTopology.compile ell s C
  let topo := publicTopology ell s C.outs.length
  let output := C.eval x
  have hOut : output.length=C.outs.length := by
    unfold output RestrictedDec.Circuit.eval
    simp
  have hShape : FixedTopology.shape c.1 = topo.1 := congrArg Prod.fst
    (FixedTopology.compile_sameTopology ell s C ⟨[],List.replicate C.outs.length 0⟩ (by simp))
  have hSize : (topo.1.mapIdx (simGate (F n))).length = c.1.length := by
    rw [List.length_mapIdx,← hShape]
    simp [FixedTopology.shape]
  unfold redactedCircuitLaw simulatorLaw
  rw [hOut]
  unfold simBits
  dsimp only
  congr 1
  funext nonce
  rw [← hSize,redactedTraceFromTape_law,redactedTrace_eq_traceFor]

end PPSLattice.GarbRows

end FILE_GarbRedactedEndpoint

section FILE_GarbHybridCells

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem scoped_cell (gs : List FixedTopology.Gate) (base : ℕ) (i : Fin gs.length)
    (h : FixedTopology.WellScoped base gs) : gs[i].left < base+i.val ∧ gs[i].right < base+i.val := by
  induction gs generalizing base with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    obtain ⟨hl,hr,hs⟩ := h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using And.intro hl hr
    · have h' := ih (base+1) j hs
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

private theorem rank_bound (r : Row) : rowNumber r < 4 := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem rank_injective (r q : Row) (h : rowNumber r = rowNumber q) : r=q := by
  rcases r with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [rowNumber]

theorem cellNumber_inj {i j : ℕ} {r q : Row} (h : cellNumber i r = cellNumber j q) :
    i=j ∧ r=q := by
  have hr := rank_bound r
  have hq := rank_bound q
  unfold cellNumber at h
  have hi : i=j := by omega
  exact ⟨hi,rank_injective r q (by omega)⟩

theorem hiddenPortAt_spec {n : ℕ} (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (i : Fin gs.length) (r : Row)
    (h : FixedTopology.WellScoped start.length gs) (hr : r ≠ activeRowAt K start gs i) :
    let wire := portKeyAt K gs i r (hiddenPortAt K start gs i r)
    wire.1 < start.length+i.val ∧ wire.2 ≠
      (FixedTopology.run start (gs.take i.val)).getD wire.1 false := by
  let prior := FixedTopology.run start (gs.take i.val)
  let g := gs[i]
  have hScope := scoped_cell gs start.length i h
  have ha := inactive_row_hidden (K g.left) (K g.right)
    (prior.getD g.left false) (prior.getD g.right false) r hr
  by_cases hh : xor r.1 (K g.left).flip = prior.getD g.left false
  · have h' := ha.resolve_left (not_not.mpr hh)
    have hp : hiddenPortAt K start gs i r = true := decide_eq_true hh
    dsimp only
    rw [hp]
    exact ⟨hScope.2,h'⟩
  · have hp : hiddenPortAt K start gs i r = false := decide_eq_false hh
    dsimp only
    rw [hp]
    exact ⟨hScope.1,hh⟩

/-- If the hidden key is internal, its producing gate precedes the target
cell. Every row of that producing gate lies earlier in the hybrid. -/
theorem hiddenPortAt_earlier {n : ℕ} (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (i : Fin gs.length) (r : Row)
    (h : FixedTopology.WellScoped start.length gs) (hr : r ≠ activeRowAt K start gs i) :
    let w := (portKeyAt K gs i r (hiddenPortAt K start gs i r)).1
    start.length ≤ w → ∀ q : Row, cellNumber (w-start.length) q < cellNumber i.val r := by
  intro w hw q
  have hs := (hiddenPortAt_spec K start gs i r h hr).1
  have hq := rank_bound q
  unfold cellNumber
  change w < start.length+i.val at hs
  omega

/-- Replace just the off-path cells earlier than the cut. The random row word
is left opaque here so the same definition applies to every PRF hybrid. -/
def hybridTableAt {n : ℕ} (F : PRFFunction n) (nonce : Str) (K : ℕ → WireKeys n)
    (start : Str) (gs : List FixedTopology.Gate) (cut : ℕ) (i : Fin gs.length)
    (randomRows : Table (n+1)) : Table (n+1) :=
  let g := gs[i]
  let active := activeRowAt K start gs i
  fun r => if cellNumber i.val r < cut ∧ r ≠ active then randomRows r else
    realTable F nonce i.val (K g.left) (K g.right) (K (start.length+i.val)) g.table r

theorem hybridTableAt_adjacent_only {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (cut : ℕ) (i : Fin gs.length) (randomRows : Table (n+1)) (r : Row)
    (h : cellNumber i.val r ≠ cut ∨ r = activeRowAt K start gs i) :
    hybridTableAt F nonce K start gs cut i randomRows r =
      hybridTableAt F nonce K start gs (cut+1) i randomRows r := by
  unfold hybridTableAt
  rcases h with h|h
  · have he : cellNumber i.val r < cut ↔ cellNumber i.val r < cut+1 := by omega
    simp only [he]
  · simp [h]

end PPSLattice.GarbRows

end FILE_GarbHybridCells

section FILE_GarbOracleTable

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- At a next-to-be-redacted row, its selected hidden port exists and its
seed is inactive in the full clear computation. If it was produced internally,
the producing gate was already passed by the cut. -/
theorem oracleTargetInvariant {n : ℕ} (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (i : Fin gs.length) (r : Row)
    (hs : FixedTopology.WellScoped start.length gs) (hr : r ≠ activeRowAt K start gs i) :
    let wire := portKeyAt K gs i r (hiddenPortAt K start gs i r)
    ((FixedTopology.run start gs).getD wire.1 false ≠ wire.2) ∧
      (∀ (j : Fin gs.length) (q : Row), wire.1 = start.length+j.val →
        cellNumber j.val q < cellNumber i.val r) := by
  let wire := portKeyAt K gs i r (hiddenPortAt K start gs i r)
  obtain ⟨hPrior, hHidden⟩ := hiddenPortAt_spec K start gs i r hs hr
  change wire.1 < start.length+i.val at hPrior
  change wire.2 ≠ (FixedTopology.run start (gs.take i.val)).getD wire.1 false at hHidden
  have hLen : (FixedTopology.run start (gs.take i.val)).length=start.length+i.val := by
    rw [FixedTopology.run_length,List.length_take,Nat.min_eq_left i.isLt.le]
  have hW : wire.1 < (FixedTopology.run start (gs.take i.val)).length := hLen ▸ hPrior
  have hStable := FixedTopology.getD_run_of_lt (FixedTopology.run start (gs.take i.val))
    (gs.drop i.val) wire.1 hW
  rw [← FixedTopology.run_append,List.take_append_drop] at hStable
  refine ⟨fun he => hHidden (he.symm.trans hStable),?_⟩
  intro j q hj
  change wire.1 = start.length+j.val at hj
  have hb : start.length ≤ wire.1 := by omega
  have ht := hiddenPortAt_earlier K start gs i r hs hr hb q
  change cellNumber (wire.1-start.length) q < cellNumber i.val r at ht
  have he : wire.1-start.length=j.val := by omega
  simpa only [he] using ht

end PPSLattice.GarbRows

end FILE_GarbOracleTable

section FILE_ResidueBitCodec

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩

theorem wordValue_testBit (xs : List Bool) (i : ℕ) :
    (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    have hvalue : Word.value (b :: xs) = Nat.bit b (Word.value xs) := by
      rw [Word.value_cons, Nat.bit_val]
      omega
    rw [hvalue]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]

end PPSLattice

end FILE_ResidueBitCodec

section FILE_GarbNativeOracle

set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem str_eq_of_len_value (xs ys : Str) (hL : xs.length = ys.length)
    (hV : Word.value xs = Word.value ys) : xs = ys := by
  apply List.ext_getElem hL
  intro i hx hy
  have h := congrArg (fun z : ℕ => z.testBit i) hV
  rw [wordValue_testBit, wordValue_testBit, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy] at h
  exact h

private theorem poly_strEq : Poly (fun p : Str × Str => decide (p.1 = p.2)) := by
  have hLen₁ : Poly (fun p : Str × Str => p.1.length) := by fun_prop
  have hLen₂ : Poly (fun p : Str × Str => p.2.length) := by fun_prop
  have hVal₁ := Poly.comp (f := Word.value) poly_wordValue (Poly.fst (α:=Str) (β:=Str))
  have hVal₂ := Poly.comp (f := Word.value) poly_wordValue (Poly.snd (α:=Str) (β:=Str))
  let P := Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and
    (Poly.pair (Poly.nat_eq_comp hLen₁ hLen₂) (Poly.nat_eq_comp hVal₁ hVal₂))
  exact ⟨P.program.congr _ (fun p => by
    change (decide (p.1.length = p.2.length) && decide (Word.value p.1 = Word.value p.2)) =
      decide (p.1 = p.2)
    rw [← Bool.decide_and]
    congr
    exact propext ⟨fun h => str_eq_of_len_value p.1 p.2 h.1 h.2, fun h => by simp [h]⟩)⟩

@[fun_prop] theorem poly_sameWord : Poly (fun p : Str × Str => decide (p.1=p.2)) := poly_strEq

open UniformPRF

@[fun_prop] theorem poly_replayLookup : Poly (fun p : Str × Memo => replayLookup p.1 p.2) := by
  have hFilter : Poly (fun p : Str × Memo => p.2.filter (fun item => decide (item.1=p.1))) :=
    Poly.list_filter (f := fun (p : Str × Memo) (x : Str × Str) => decide (x.1=p.1))
      (Poly.comp poly_strEq
        (Poly.pair (show Poly (fun x : (Str × Memo) × (Str × Str) => x.2.1) by fun_prop)
          (show Poly (fun x : (Str × Memo) × (Str × Str) => x.1.1) by fun_prop))) Poly.snd
  exact Poly.comp Poly.snd (Poly.list_head_comp (([],[]) : Str × Str) hFilter)

abbrev OraclePadArgs := OracleContext × Str × Row × Bool × ℕ × Bool

theorem poly_nativeOraclePad (M : Str → Str) (hM : Poly M) :
    Poly (fun p : OraclePadArgs => nativeOraclePad M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold nativeOraclePad
  dsimp only
  let address (p : OraclePadArgs) := nativeAddress p.1.1.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1
  have hAddress : Poly address := by unfold address; fun_prop
  have hWire : Poly (fun p : OraclePadArgs =>
      nativeFullWire p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
    fun_prop
  have hArg : Poly (fun p : OraclePadArgs => BeyondDS.tup [p.1.1.1,
      nativeFullWire p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2,
      address p]) := by fun_prop
  have hKnown : Poly (fun p : OraclePadArgs => sliceWidth (false::p.1.1.1)
      (replayLookup (address p) p.1.2.2.2) 0 (BeyondDS.decNat p.1.1.1+1)) := by
    fun_prop
  have hWhich : Poly (fun p : OraclePadArgs =>
      decide (p.2.2.2.2.1=p.1.2.1 ∧ p.2.2.2.2.2=p.1.2.2.1)) := by
    rw [show (fun p : OraclePadArgs => decide (p.2.2.2.2.1=p.1.2.1 ∧ p.2.2.2.2.2=p.1.2.2.1)) =
      (fun p => decide (p.2.2.2.2.1=p.1.2.1) && decide (p.2.2.2.2.2=p.1.2.2.1)) from
      funext (fun _ => Bool.decide_and _ _)]
    have hNat : Poly (fun p : OraclePadArgs => decide (p.2.2.2.2.1=p.1.2.1)) := by fun_prop
    have hBool := Poly.comp (show Poly (fun p : Bool × Bool => decide (p.1=p.2)) from ⟨PolyProgram.boolEq⟩)
      (Poly.pair (show Poly (fun p : OraclePadArgs => p.2.2.2.2.2) by fun_prop)
        (show Poly (fun p : OraclePadArgs => p.1.2.2.1) by fun_prop))
    exact Poly.comp Poly.bool_and (Poly.pair hNat hBool)
  exact Poly.ite_prop hWhich hKnown (Poly.comp hM hArg)

end PPSLattice.GarbRows

end FILE_GarbNativeOracle

section FILE_GarbNativeMoves

set_option autoImplicit false
set_option maxHeartbeats 1700000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[fun_prop] theorem poly_canonicalUnary : Poly canonicalUnary := by
  unfold canonicalUnary
  fun_prop

@[fun_prop] theorem poly_canonicalGate : Poly canonicalGate := by
  unfold canonicalGate
  fun_prop

@[fun_prop] theorem poly_canonicalCircuit : Poly canonicalCircuit := by
  unfold canonicalCircuit
  have h₀ : Poly (fun w : Str => (BeyondDS.untup ((BeyondDS.untup w).getD 0 [])).map canonicalGate) :=
    Poly.list_map (Poly.comp poly_canonicalGate Poly.snd) (by fun_prop)
  have h₁ : Poly (fun w : Str => (BeyondDS.untup ((BeyondDS.untup w).getD 1 [])).map canonicalUnary) :=
    Poly.list_map (Poly.comp poly_canonicalUnary Poly.snd) (by fun_prop)
  fun_prop

@[fun_prop] theorem poly_circuitAdmissible : Poly circuitAdmissible := by
  unfold circuitAdmissible
  exact Poly.comp poly_sameWord (Poly.pair poly_canonicalCircuit Poly.identity)

@[fun_prop] theorem poly_moveTag : Poly moveTag := by
  let cond (x : Str) : Poly (fun w : Str => decide (w=x)) :=
    Poly.comp poly_sameWord (Poly.pair Poly.identity (OAI.MetricKMedian.Binary.Automatic.Poly.const x))
  unfold moveTag
  exact Poly.ite_prop (cond [false,false]) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
    (Poly.ite_prop (cond [false,true]) (OAI.MetricKMedian.Binary.Automatic.Poly.const 1)
      (Poly.ite_prop (cond [true,false]) (OAI.MetricKMedian.Binary.Automatic.Poly.const 2)
        (OAI.MetricKMedian.Binary.Automatic.Poly.const 3)))

end PPSLattice.GarbRows

end FILE_GarbNativeMoves

section FILE_GarbReactiveTape

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice
namespace ReactiveTape

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

private theorem takeBits_poly {α : Type} [Coding α] {xs : α → Str} {k : α → ℕ}
    (hx : Poly xs) (hk : Poly k) : Poly (fun a => (xs a).take (k a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2) poly_take (Poly.pair hx hk)

private theorem dropBits_poly {α : Type} [Coding α] {xs : α → Str} {k : α → ℕ}
    (hx : Poly xs) (hk : Poly k) : Poly (fun a => (xs a).drop (k a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2) poly_drop (Poly.pair hx hk)

theorem step_poly (f : Step) (hf : Poly f) : Poly (step f) := by
  let request (p : State × Bool) := p.1
  have hTape : Poly (fun p : State × Bool => p.1.2.2) := by fun_prop
  have hSlots : Poly (fun p : State × Bool => p.1.1.2.2.length) := by fun_prop
  have hFrame : Poly (fun p : State × Bool => p.1.2.1) := by fun_prop
  let fromStep (p : State × Bool) :=
    f (p.1.1.1,p.1.2.1.2.2,p.1.2.2.take p.1.1.2.2.length)
  have hr : Poly fromStep := Poly.comp (f := f) hf
    (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (takeBits_poly hTape hSlots)))
  let out (p : State × Bool) := if p.1.2.1.1 then p.1.2.1 else fromStep p
  have hDone : Poly (fun p : State × Bool => decide (p.1.2.1.1 = true)) := by
    simpa using (show Poly (fun p : State × Bool => p.1.2.1.1) by fun_prop)
  have hOut : Poly out := Poly.ite_prop hDone hFrame hr
  have hFlag := Poly.comp Poly.fst hOut
  have hBit := Poly.comp (Poly.comp Poly.fst Poly.snd) hOut
  have hData := takeBits_poly (Poly.comp (Poly.comp Poly.snd Poly.snd) hOut)
    (show Poly (fun p : State × Bool => p.1.1.2.1.length) by fun_prop)
  exact Poly.pair (by fun_prop) (Poly.pair (Poly.pair hFlag (Poly.pair hBit hData)) (dropBits_poly hTape hSlots))

private theorem step_bounds (f : Step) (s : State) (u : Bool) :
    (step f (s,u)).1 = s.1 ∧
      (step f (s,u)).2.1.2.2.length ≤ s.1.2.1.length ∧
      (step f (s,u)).2.2.length ≤ s.2.2.length := by
  dsimp [step]
  exact ⟨rfl,List.length_take_le _ _,by simp⟩

private theorem fold_bounds (f : Step) (as : Str) (s : State) :
    let r := as.foldl (fun s b => step f (s,b)) s
    r.1 = s.1 ∧ r.2.1.2.2.length ≤ max s.2.1.2.2.length s.1.2.1.length ∧
      r.2.2.length ≤ s.2.2.length := by
  induction as generalizing s with
  | nil => exact ⟨rfl,le_max_left _ _,le_refl _⟩
  | cons b as ih =>
    obtain ⟨hr,hm,ht⟩ := ih (step f (s,b))
    obtain ⟨hc,hm',ht'⟩ := step_bounds f s b
    refine ⟨hr.trans hc,hm.trans ?_,ht.trans ht'⟩
    rw [hc,max_eq_right hm']
    exact le_max_right _ _

private theorem frame_enc_length (s : Frame) : (enc s).length = 3*s.2.2.length+6 := by
  change (encodePair encodeBool (encodePair encodeBool (encodeList encodeBool)) s).length = _
  simp [encodePair_length, encodeBool, BooleanLists.length]
  omega

private theorem fold_size_bound (f : Step) (as : Str) (s : State) (pre suf : Str)
    (_ : as = pre++suf) :
    (enc (pre.foldl (fun s b => step f (s,b)) s)).length ≤
      ((4 : Polynomial ℕ)*X+4).eval (enc (as,s)).length := by
  let r := pre.foldl (fun s b => step f (s,b)) s
  obtain ⟨hCfg,hFrame,hTape⟩ := fold_bounds f pre s
  have hGuard : s.1.2.1.length ≤ (enc s.1).length := by
    change s.1.2.1.length ≤ (encodePair (encodeList encodeBool)
      (encodePair (encodeList encodeBool) (encodeList encodeBool)) s.1).length
    simp only [encodePair_length, BooleanLists.length]
    omega
  change (enc r).length ≤ _
  have hSize (t : State) : (enc t).length = 2*(enc t.1).length+1+
      (2*(enc t.2.1).length+1+(enc t.2.2).length) := by
    have h₁ : (enc t).length = 2*(enc t.1).length+1+(enc t.2).length :=
      encodePair_length (α:=Config) (β:=Frame × Str) enc enc t
    have h₂ : (enc t.2).length = 2*(enc t.2.1).length+1+(enc t.2.2).length :=
      encodePair_length (α:=Frame) (β:=Str) enc enc t.2
    rw [h₁,h₂]
  have hA : (enc (as,s)).length = 2*(enc as).length+1+(enc s).length := encodePair_length _ _ _
  change r.1 = s.1 at hCfg
  change r.2.2.length ≤ s.2.2.length at hTape
  rw [hSize r,hA,hSize s,hCfg,frame_enc_length,frame_enc_length]
  change _ ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  have ht : (enc r.2.2).length ≤ (enc s.2.2).length := by
    change (encodeList encodeBool r.2.2).length ≤ (encodeList encodeBool s.2.2).length
    simp only [BooleanLists.length]
    omega
  change r.2.1.2.2.length ≤ max _ _ at hFrame
  omega

theorem fold_poly (f : Step) (hf : Poly f) :
    Poly (fun p : Str × State => p.1.foldl (fun s b => step f (s,b)) p.2) :=
  ⟨(step_poly f hf).program.listFold false ((4 : Polynomial ℕ)*X+4) (fold_size_bound f)⟩

theorem run_poly (f : Step) (hf : Poly f) : Poly (run f) := by
  have hFold := fold_poly f hf
  have hEnd : Poly (fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) := by
    have hBit := Poly.list_head_comp false (show Poly (fun s : State => s.2.2) by fun_prop)
    rw [show (fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) =
      fun s => if s.2.1.1 = true then s.2.1.2.1 else s.2.2.head?.getD false by
        funext s; simp]
    have hDone : Poly (fun s : State => decide (s.2.1.1 = true)) := by
      simpa using (show Poly (fun s : State => s.2.1.1) by fun_prop)
    exact Poly.ite_prop hDone (by fun_prop) hBit
  exact Poly.comp (f := fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) hEnd hFold

end ReactiveTape
end PPSLattice

end FILE_GarbReactiveTape

section FILE_GarbLocalReplayStep

set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[fun_prop] theorem poly_replayField : Poly (fun p : Str × ℕ => replayField p.1 p.2) := by
  unfold replayField
  fun_prop

/-- Frame fields are unary phase, unary step index, challenge input, original
adversary state, and incoming garbling response. -/
@[fun_prop] theorem poly_replayField_comp {α : Type} [Coding α]
    {w : α → Str} {j : α → ℕ} (hw : Poly w) (hj : Poly j) : Poly (fun p => replayField (w p) (j p)) :=
  Poly.comp (f := fun p : Str × ℕ => replayField p.1 p.2) poly_replayField (Poly.pair hw hj)

@[fun_prop] theorem poly_replayFrame : Poly (fun p : Str × Str × Str × Str × Str =>
    replayFrame p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold replayFrame
  fun_prop

private theorem poly_roundMachine (machine : Str → Str) (hm : Poly machine) :
    Poly (fun p : Str × Str × Str × Str => roundMachine machine p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hField (j : ℕ) : Poly (fun p : Str × Str × Str × Str => replayField p.1 j) :=
    poly_replayField_comp Poly.fst (OAI.MetricKMedian.Binary.Automatic.Poly.const j)
  have hBudget : Poly (fun p : Str × Str × Str × Str => BeyondDS.decNat (replayField p.1 1)) :=
    Poly.comp (f := BeyondDS.decNat) BeyondDS.poly_decNat (hField 1)
  have hCoin : Poly (fun p : Str × Str × Str × Str => p.2.2.2.take (BeyondDS.decNat (replayField p.1 1))) :=
    Poly.comp (f := fun p : Str × ℕ => p.1.take p.2) poly_take
      (Poly.pair (show Poly (fun p : Str × Str × Str × Str => p.2.2.2) by fun_prop) hBudget)
  have hFields : Poly (fun p : Str × Str × Str × Str =>
      [replayField p.1 0,p.2.1,p.2.2.1,p.2.2.2.take (BeyondDS.decNat (replayField p.1 1))]) := by
    fun_prop
  unfold roundMachine
  exact Poly.comp (f := machine) hm (Poly.comp (f := BeyondDS.tup) (by fun_prop) hFields)

@[fun_prop] private theorem poly_circuitOK : Poly (fun p : Str × Str => circuitOK p.1 p.2) := by
  unfold circuitOK
  fun_prop

@[fun_prop] private theorem poly_keepGoing : Poly (fun p : Str × Str × Str × Str × Str =>
    keepGoing p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold keepGoing
  fun_prop

@[fun_prop] private theorem poly_finishNow : Poly (fun p : Bool × Bool => finishNow p.1 p.2) := by
  unfold finishNow
  fun_prop

@[fun_prop] private theorem poly_boolEquality : Poly (fun p : Bool × Bool => decide (p.1=p.2)) :=
  ⟨OAI.MetricKMedian.Binary.PolyProgram.boolEq⟩

@[fun_prop] private theorem poly_decideAnd {α : Type} [Coding α]
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  simpa only [Bool.decide_and] using Poly.comp Poly.bool_and (Poly.pair hp hq)

set_option maxHeartbeats 3200000 in
theorem poly_localReplayStep (machine : Str → Str) (hm : Poly machine) (R : ReplayReplies)
    (hinput : Poly R.input) (haux : Poly R.aux) (hchallenge : Poly R.challenge) :
    Poly (localReplayStep machine R) := by
  let field (p : Str × Str × Str) := replayField p.1
  let frame (p : Str × Str × Str) := replayField p.2.1
  let phase (p : Str × Str × Str) := BeyondDS.decNat (frame p 0)
  let budget (p : Str × Str × Str) := BeyondDS.decNat (field p 1)
  let out (p : Str × Str × Str) := roundMachine machine p.1 (frame p 3) (frame p 4) p.2.2
  let st (p : Str × Str × Str) := (replayField (out p) 0).take (budget p)
  let mv (p : Str × Str × Str) := (replayField (out p) 1).take (budget p)
  let body (p : Str × Str × Str) := replayField (mv p) 1
  let tag (p : Str × Str × Str) := moveTag (replayField (mv p) 0)
  let request (p : Str × Str × Str) : ReplyRequest := (p.1,p.2.1,p.2.2,body p)
  have hctx : Poly (fun p : Str × Str × Str => p.1) := Poly.fst
  have hrawframe : Poly (fun p : Str × Str × Str => p.2.1) := Poly.comp Poly.fst Poly.snd
  have hcoins : Poly (fun p : Str × Str × Str => p.2.2) := Poly.comp Poly.snd Poly.snd
  have hconst {α : Type} [Coding α] (v : α) : Poly (fun _ : Str × Str × Str => v) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const v
  have hfield (j : ℕ) : Poly (fun p : Str × Str × Str => field p j) :=
    poly_replayField_comp hctx (hconst j)
  have hframe (j : ℕ) : Poly (fun p : Str × Str × Str => frame p j) :=
    poly_replayField_comp hrawframe (hconst j)
  have hphase : Poly phase := Poly.comp BeyondDS.poly_decNat (hframe 0)
  have hbudget : Poly budget := Poly.comp BeyondDS.poly_decNat (hfield 1)
  have hout : Poly out :=
    Poly.comp (f := fun p : Str × Str × Str × Str => roundMachine machine p.1 p.2.1 p.2.2.1 p.2.2.2)
      (poly_roundMachine machine hm) (Poly.pair hctx (Poly.pair (hframe 3) (Poly.pair (hframe 4) hcoins)))
  have hst : Poly st :=
    Poly.comp (f := fun q : Str × ℕ => q.1.take q.2) poly_take
      (Poly.pair (poly_replayField_comp hout (hconst 0)) hbudget)
  have hmv : Poly mv :=
    Poly.comp (f := fun q : Str × ℕ => q.1.take q.2) poly_take
      (Poly.pair (poly_replayField_comp hout (hconst 1)) hbudget)
  have hbody : Poly body := poly_replayField_comp hmv (hconst 1)
  have htag : Poly tag := Poly.comp (f := moveTag) (by fun_prop) (poly_replayField_comp hmv (hconst 0))
  have hcall : Poly request := Poly.pair hctx (Poly.pair hrawframe (Poly.pair hcoins hbody))
  let ell (p : Str × Str × Str) := BeyondDS.decNat (field p 3)
  let wire (p : Str × Str × Str) := BeyondDS.decNat (field p 4)
  let side (p : Str × Str × Str) := (field p 5).head?.getD false
  let fallback (p : Str × Str × Str) := (p.2.2.drop (budget p)).head?.getD false
  let valid (p : Str × Str × Str) := circuitOK p.1 (body p)
  have hEll : Poly ell := Poly.comp BeyondDS.poly_decNat (hfield 3)
  have hWire : Poly wire := Poly.comp BeyondDS.poly_decNat (hfield 4)
  have hSide : Poly side := Poly.list_head_comp false (hfield 5)
  have hFall : Poly fallback := Poly.list_head_comp false
    (Poly.comp (f := fun q : Str × ℕ => q.1.drop q.2) poly_drop (Poly.pair hcoins hbudget))
  have hValidArg : Poly (fun p : Str × Str × Str => (p.1,body p)) :=
    Poly.pair hctx hbody
  have hValid : Poly valid :=
    Poly.comp (f := fun q : Str × Str => circuitOK q.1 q.2)
      (g := fun p : Str × Str × Str => (p.1,body p)) poly_circuitOK hValidArg
  have hPhase2 := Poly.nat_eq_comp hphase (hconst 2)
  have hfall : Poly (fun p => finishNow (decide (phase p=2)) (fallback p)) :=
    Poly.comp (f := fun q : Bool × Bool => finishNow q.1 q.2) poly_finishNow (Poly.pair hPhase2 hFall)
  let abort := finishNow false false
  have hAbort : Poly (fun _ : Str × Str × Str => abort) := hconst abort
  have hInputMine : Poly (fun p : Str × Str × Str => decide ((body p).getD (wire p) false = side p)) :=
    Poly.comp poly_boolEquality (Poly.pair (Poly.list_getD_comp false hbody hWire) hSide)
  have hInputGuard : Poly (fun p : Str × Str × Str =>
      decide (wire p < ell p ∧ (body p).getD (wire p) false=side p)) :=
    poly_decideAnd (Poly.nat_lt_comp hWire hEll) hInputMine
  have hInputOK : Poly (fun p : Str × Str × Str => decide (phase p=0 ∧ (body p).length=ell p)) :=
    poly_decideAnd (Poly.nat_eq_comp hphase (hconst 0))
      (Poly.nat_eq_comp (Poly.comp Poly.list_length hbody) hEll)
  have hNext {ph x reply : Str × Str × Str → Str} (hp : Poly ph) (hx : Poly x)
      (hr : Poly reply) : Poly (fun p => keepGoing (ph p) (frame p 1) (x p) (st p) (reply p)) :=
    Poly.comp (f := fun q : Str × Str × Str × Str × Str => keepGoing q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) poly_keepGoing (Poly.pair hp (Poly.pair (hframe 1) (Poly.pair hx (Poly.pair hst hr))))
  have hInputReply := Poly.comp (f := R.input) hinput hcall
  have hMadeInput := Poly.ite_prop hInputOK
    (Poly.ite_prop hInputGuard hAbort (hNext (hconst (encNat 1)) hbody hInputReply)) hfall
  have hAuxReply := Poly.comp (f := R.aux) haux hcall
  have hAuxResponse := Poly.ite hValid hAuxReply (hconst ([] : Str))
  have hMadeAux := hNext (hframe 0) (hframe 2) hAuxResponse
  have hChReply := Poly.comp (f := R.challenge) hchallenge hcall
  have hHit : Poly (fun p => (R.challenge (request p)).1) := Poly.comp Poly.fst hChReply
  have hChOK : Poly (fun p : Str × Str × Str => decide (phase p=1 ∧ valid p=true)) :=
    poly_decideAnd (Poly.nat_eq_comp hphase (hconst 1)) (by simpa only [Bool.decide_coe] using hValid)
  have hChNext := hNext (hconst (encNat 2)) (hframe 2) (Poly.comp Poly.snd hChReply)
  have hMadeCh := Poly.ite_prop hChOK (Poly.ite hHit hChNext hAbort) hfall
  have hGuessValid : Poly (fun p => finishNow true ((body p).head?.getD false)) :=
    Poly.comp (f := fun q : Bool × Bool => finishNow q.1 q.2) poly_finishNow (Poly.pair (hconst true) (Poly.list_head_comp false hbody))
  have hGuessInvalid : Poly (fun p => finishNow false (fallback p)) :=
    Poly.comp (f := fun q : Bool × Bool => finishNow q.1 q.2) poly_finishNow (Poly.pair (hconst false) hFall)
  have hGuess := Poly.ite_prop hPhase2 hGuessValid hGuessInvalid
  have hStop := Poly.nat_le_comp hbudget (Poly.comp BeyondDS.poly_decNat (hframe 1))
  exact Poly.ite_prop hStop hfall
    (Poly.ite_prop (Poly.nat_eq_comp htag (hconst 0)) hMadeAux
      (Poly.ite_prop (Poly.nat_eq_comp htag (hconst 1)) hMadeInput
        (Poly.ite_prop (Poly.nat_eq_comp htag (hconst 2)) hMadeCh hGuess)))

end PPSLattice.GarbRows

end FILE_GarbLocalReplayStep

section FILE_GarbNativeClear

set_option autoImplicit false
set_option maxHeartbeats 1300000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[fun_prop] theorem poly_clearStep : Poly clearStep := by
  let Arg := Str × FixedTopology.GateCode
  have hl : Poly (fun p : Arg => p.1.getD p.2.1 false) :=
    Poly.list_getD_comp false Poly.fst (show Poly (fun p : Arg => p.2.1) by exact Poly.comp Poly.fst Poly.snd)
  have hr : Poly (fun p : Arg => p.1.getD p.2.2.1 false) :=
    Poly.list_getD_comp false Poly.fst (show Poly (fun p : Arg => p.2.2.1) by
      exact Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd))
  have hv := Poly.comp poly_gateTruth (Poly.pair (show Poly (fun p : Arg => p.2) from Poly.snd)
    (Poly.pair hl hr))
  have hc := Poly.comp (Poly.list_cons (α:=Bool))
    (Poly.pair hv (OAI.MetricKMedian.Binary.Automatic.Poly.const ([] : Str)))
  unfold clearStep FixedTopology.step
  exact Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) (Poly.list_append (α:=Bool)) (Poly.pair (show Poly (fun p : Arg => p.1) from Poly.fst) hc)

private theorem clearStep_bound (tape : Str) (g : FixedTopology.GateCode) :
    (enc (clearStep (tape,g))).length ≤ (enc tape).length + 3*(2*(enc g).length+1) := by
  change (encodeList encodeBool (clearStep (tape,g))).length ≤
    (encodeList encodeBool tape).length + 3*(2*(enc g).length+1)
  rw [BooleanLists.length,BooleanLists.length]
  simp only [clearStep,FixedTopology.step,List.length_append,List.length_singleton]
  omega

/-- The clear evaluation producing all reachable logical wire sides is a
linear-growth native fold over the already compiled gate code. -/
@[fun_prop] theorem poly_clearTape :
    Poly (fun p : List FixedTopology.GateCode × Str => p.1.foldl (fun tape g => clearStep (tape,g)) p.2) :=
  ⟨poly_clearStep.program.listFoldLinear ((0,0,0) : FixedTopology.GateCode) 3 clearStep_bound⟩

end PPSLattice.GarbRows

end FILE_GarbNativeClear

section FILE_GarbNativeOracleRows

set_option autoImplicit false
set_option maxHeartbeats 1800000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[fun_prop] theorem poly_nativeGateSide :
    Poly (fun p : RealContext × ℕ × Bool => nativeGateSide p.1 p.2.1 p.2.2) := by
  unfold nativeGateSide
  have ha : Poly (fun p : RealContext × ℕ × Bool => p.2.2) := by fun_prop
  have hb : Poly (fun p : RealContext × ℕ × Bool =>
      nativeFlip p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2.1) := by fun_prop
  exact Poly.comp (f := fun q : Bool × Bool => xor q.1 q.2) ⟨PolyProgram.boolXor⟩ (Poly.pair ha hb)

abbrev ReplayRowArgs := OracleContext × Str × ℕ × FixedTopology.GateCode × Row

theorem poly_nativeOracleRow (M : Str → Str) (hM : Poly M) :
    Poly (fun p : ReplayRowArgs => nativeOracleRow M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let side₀ (p : ReplayRowArgs) := nativeGateSide p.1.1 p.2.2.2.1.1 p.2.2.2.2.1
  let side₁ (p : ReplayRowArgs) := nativeGateSide p.1.1 p.2.2.2.1.2.1 p.2.2.2.2.2
  have h₀ : Poly side₀ := by unfold side₀; fun_prop
  have h₁ : Poly side₁ := by unfold side₁; fun_prop
  let l (p : ReplayRowArgs) : OraclePadArgs := (p.1,p.2.1,p.2.2.2.2,false,p.2.2.2.1.1,side₀ p)
  let r (p : ReplayRowArgs) : OraclePadArgs := (p.1,p.2.1,p.2.2.2.2,true,p.2.2.2.1.2.1,side₁ p)
  have hl : Poly l := by unfold l; fun_prop
  have hr : Poly r := by unfold r; fun_prop
  have hout : Poly (fun p : ReplayRowArgs => nativeFullWire p.1.1.1 p.1.1.2.1 p.1.1.2.2.1
      p.1.1.2.2.2.1 p.2.2.1 ((FixedTopology.interpret p.2.2.2.1).table (side₀ p) (side₁ p))) := by
    fun_prop
  unfold nativeOracleRow
  let X : Str × Str → Str := fun p => TwoKeyTree.rawXor p.1 p.2
  have hX : Poly X := TwoKeyTree.poly_rawXor
  exact Poly.comp (f := X) hX (Poly.pair hout (Poly.comp (f := X) hX
    (Poly.pair (Poly.comp (poly_nativeOraclePad M hM) hl) (Poly.comp (poly_nativeOraclePad M hM) hr))))

end PPSLattice.GarbRows

end FILE_GarbNativeOracleRows

section FILE_GarbNativeTarget

set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[fun_prop] theorem poly_rowOfNumber : Poly rowOfNumber := by
  unfold rowOfNumber
  fun_prop

abbrev TargetArgs := RealContext × Str × FixedTopology.GateCode × Row

private theorem poly_bool_eq :
    Poly (fun p : Bool × Bool => decide (p.1=p.2)) := ⟨PolyProgram.boolEq⟩

theorem poly_nativeTarget :
    Poly (fun p : TargetArgs => nativeTarget p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold nativeTarget
  let left (p : TargetArgs) := p.2.2.1.1
  let right (p : TargetArgs) := p.2.2.1.2.1
  have hL : Poly left := by unfold left; fun_prop
  have hR : Poly right := by unfold right; fun_prop
  let a (p : TargetArgs) := nativeGateSide p.1 (left p) p.2.2.2.1
  let b (p : TargetArgs) := nativeGateSide p.1 (right p) p.2.2.2.2
  have ha : Poly a := by unfold a; fun_prop
  have hb : Poly b := by unfold b; fun_prop
  have hclear : Poly (fun p : TargetArgs => p.2.1) := by fun_prop
  let al (p : TargetArgs) := p.2.1.getD (left p) false
  let bl (p : TargetArgs) := p.2.1.getD (right p) false
  have hal : Poly al := Poly.list_getD_comp false hclear hL
  have hbl : Poly bl := Poly.list_getD_comp false hclear hR
  have hcond := Poly.comp poly_bool_eq (Poly.pair ha hal)
  have hNot : Poly (fun p => !(decide (b p=bl p))) :=
    Poly.comp Poly.bool_not (Poly.comp poly_bool_eq (Poly.pair hb hbl))
  have hne : Poly (fun p => decide (b p ≠ bl p)) := by
    simpa only [decide_not] using hNot
  exact Poly.ite_prop hcond
    (Poly.pair hne (Poly.pair (Automatic.Poly.const true) (Poly.pair hR hb)))
    (Poly.pair (Automatic.Poly.const true) (Poly.pair (Automatic.Poly.const false) (Poly.pair hL ha)))

end PPSLattice.GarbRows

end FILE_GarbNativeTarget

section FILE_GarbHybridTraceLaw

set_option autoImplicit false
set_option maxHeartbeats 4500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- The first hybrid is exactly the original real gate tables. -/
theorem hybridTraceTables_zero {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (number : ℕ) (clear : Str) (gs : List FixedTopology.Gate) :
    hybridTraceTables F nonce K 0 number clear gs =
      PMF.pure (realTables F nonce number clear.length K gs) := by
  induction gs generalizing number clear with
  | nil => rfl
  | cons g gs ih =>
    simp [hybridTraceTables,ih,realTables,FixedTopology.step_length,PMF.pure_map]

private theorem projectInactive_uniform {n : ℕ} (r : Row) :
    ((PMF.uniformOfFintype (Table n)).map (fun table (c : {q : Row // q≠r}) => table c.val)) =
      PMF.uniformOfFintype ({q : Row // q≠r} → Label n) := by
  let e := fillEquiv r (fun _ : Fin n => false)
  let f := fun table : Table n => fun c : {q : Row // q≠r} => table c.val
  have hE : f ∘ e = Prod.snd := by
    funext kz c
    exact fill_other _ _ _ _ c
  rw [← UniformCoins.map_equiv e,PMF.map_comp]
  rw [show f ∘ e = Prod.snd from hE]
  rw [← UniformCoins.prod,PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]
  simp only [show (fun x : {q : Row // q ≠ r} → Label n => x) = id from rfl,
    PMF.map_id, PMF.bind_const]

/-- The terminal hybrid is the same active-row trace obtained by drawing
only the three inactive row words at each gate. -/
noncomputable def allInactiveTrace {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) : ℕ → Str → List FixedTopology.Gate → PMF (List (Table (n+1)))
  | _,_,[] => PMF.pure []
  | number,clear,g::gs =>
    let left := wireLabel (K g.left) (clear.getD g.left false)
    let right := wireLabel (K g.right) (clear.getD g.right false)
    let r := row left right
    let out := wireLabel (K clear.length) (g.table (clear.getD g.left false) (clear.getD g.right false))
    (PMF.uniformOfFintype ({q : Row // q≠r} → Label (n+1))).bind fun other =>
      (allInactiveTrace F nonce K (number+1) (FixedTopology.step clear g) gs).map
        (fun tail => fill r (pad F nonce number left right) out other :: tail)

theorem hybridTraceTables_full {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (number cut : ℕ) (clear : Str) (gs : List FixedTopology.Gate)
    (h : 4*(number+gs.length) ≤ cut) :
    hybridTraceTables F nonce K cut number clear gs = allInactiveTrace F nonce K number clear gs := by
  induction gs generalizing number clear with
  | nil => rfl
  | cons g gs ih =>
    have hNext : 4*(number+1+gs.length) ≤ cut := by
      simp only [List.length_cons] at h
      omega
    simp only [hybridTraceTables,allInactiveTrace,ih _ _ hNext]
    let left := wireLabel (K g.left) (clear.getD g.left false)
    let right := wireLabel (K g.right) (clear.getD g.right false)
    let r := row left right
    let out := wireLabel (K clear.length) (g.table (clear.getD g.left false) (clear.getD g.right false))
    rw [← projectInactive_uniform r,PMF.bind_map]
    congr 1
    funext tab
    congr 1
    funext tail
    congr 1
    funext q
    have hR : rowNumber q < 4 := by
      rcases q with ⟨a,b⟩
      cases a <;> cases b <;> decide
    have hQ : cellNumber number q < cut := by
      unfold cellNumber
      simp only [List.length_cons] at h
      omega
    change (if cellNumber number q < cut ∧ q ≠ r then tab q else
      realTable F nonce number (K g.left) (K g.right) (K clear.length) g.table q) =
      fill r (pad F nonce number left right) out (fun q => tab q.val) q
    by_cases hqr : q=r
    · subst q
      rw [if_neg (by simp),fill_chosen]
      exact realTable_selected _ _ _ _ _ _ _ _ _
    · rw [if_pos ⟨hQ,hqr⟩]
      exact (fill_other r (pad F nonce number left right) out (fun q => tab q.val) ⟨q,hqr⟩).symm

end PPSLattice.GarbRows

end FILE_GarbHybridTraceLaw

section FILE_GarbCellGameEndpoints

set_option autoImplicit false
set_option maxHeartbeats 4600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem rawKey_drop (n j : ℕ) (tape : Str) (h : 2*n+1 ≤ tape.length) :
    rawKey n (tape.drop (2*n+1)) j = rawKey n tape (j+1) := by
  have ha : (tape.take (2*n+1)).length=2*n+1 := by simp [List.length_take,Nat.min_eq_left h]
  have hh := rawKey_append_succ n j (tape.take (2*n+1)) (tape.drop (2*n+1)) ha
  rw [List.take_append_drop] at hh
  exact hh.symm

private theorem head_drop_run_cons (w : Str) (g : FixedTopology.Gate) (gs : List FixedTopology.Gate) :
    ((FixedTopology.run w (g::gs)).drop w.length).headD false =
      g.table (w.getD g.left false) (w.getD g.right false) := by
  have h := FixedTopology.getD_run_of_lt (FixedTopology.step w g) gs w.length (by simp)
  rw [FixedTopology.getD_step_end] at h
  rw [FixedTopology.run_cons,List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_drop]
  simpa [List.getD_eq_getElem?_getD,Nat.add_comm] using h

private theorem tail_drop_run_cons (w : Str) (g : FixedTopology.Gate) (gs : List FixedTopology.Gate) :
    ((FixedTopology.run w (g::gs)).drop w.length).tail =
      (FixedTopology.run (FixedTopology.step w g) gs).drop (FixedTopology.step w g).length := by
  rw [← List.drop_one, List.drop_drop, FixedTopology.run_cons,FixedTopology.step_length]

private theorem output_mask_eq {n : ℕ} (K : ℕ → WireKeys n) (w : Str) (outs : List ℕ)
    (hs : ∀ j ∈ outs, j < w.length) (nonce : Str) :
    List.ofFn (xorLabel (readLabel outs.length (FixedTopology.read w outs))
      (simOutput outs (nonce,tapeLabels K w))) = realOutputMasks K outs := by
  apply List.ext_getElem
  · simp [realOutputMasks]
  · intro i hL hR
    have hi : i < outs.length := by simpa using hL
    have hj := hs (outs[i]) (List.getElem_mem hi)
    simp only [List.getElem_ofFn,xorLabel,realOutputMasks, List.getElem_map,readLabel,simOutput]
    unfold FixedTopology.read
    rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,tapeLabels_getD K w _ hj,wireLabel_color]
    cases (w.getD outs[i] false) <;> cases (K outs[i]).flip <;> decide

private noncomputable def prependRedacted {n m : ℕ} (F : PRFFunction n) (nonce : Str)
    (number : ℕ) (a b out : Label (n+1)) (tail : PMF (List (Table (n+1)) × Label m)) : PMF Str :=
  (PMF.uniformOfFintype ({q : Row // q ≠ row a b} → Label (n+1))).bind fun other =>
    tail.map fun t => encodeTrace (fill (row a b) (pad F nonce number a b) out other::t.1,t.2)

private theorem allInactiveTrace_coupled {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (number : ℕ) (w : Str) (gs : List FixedTopology.Gate)
    (outs : List ℕ) (tape : Str) (hLen : (2*n+1)*gs.length ≤ tape.length)
    (hKeys : ∀ j < gs.length, K (w.length+j)=rawKey n tape j)
    (hSc : FixedTopology.WellScoped w.length gs)
    (hOut : ∀ j ∈ outs, j < (FixedTopology.run w gs).length) :
    let last := FixedTopology.run w gs
    let clear := readLabel outs.length (FixedTopology.read last outs)
    (allInactiveTrace F nonce K number w gs).map
      (fun tables =>
        tables.flatMap tableWord ++ realOutputMasks K outs) =
      (redactedTraceFromTape (simOutput outs) clear
        ((FixedTopology.shape gs).mapIdx (fun i ps => simGate F (number+i) ps))
        (last.drop w.length) (nonce,tapeLabels K w) tape).map encodeTrace := by
  induction gs generalizing number w tape with
  | nil =>
    simp only [allInactiveTrace,FixedTopology.run_nil,FixedTopology.shape,List.map_nil,List.mapIdx_nil,
      redactedTraceFromTape,PMF.pure_map,encodeTrace,List.flatMap_nil,List.nil_append]
    rw [output_mask_eq K w outs (by simpa using hOut) nonce]
  | cons g gs ih =>
    obtain ⟨hl,hr,hScope⟩ := hSc
    have hb : 2*n+1 ≤ tape.length := by
      have h := Nat.le_add_left (2*n+1) ((2*n+1)*gs.length)
      simpa [List.length_cons,Nat.mul_succ] using h.trans hLen
    have hTail : (2*n+1)*gs.length ≤ (tape.drop (2*n+1)).length := by
      simp only [List.length_cons,Nat.mul_succ] at hLen
      rw [List.length_drop]
      omega
    have hKey0 : rawKey n tape 0 = K w.length := by simpa using (hKeys 0 (by simp)).symm
    have hKeyTail (j : ℕ) (hj : j < gs.length) :
        K ((FixedTopology.step w g).length+j)=rawKey n (tape.drop (2*n+1)) j := by
      have h' := hKeys (j+1) (by simpa using hj)
      rw [FixedTopology.step_length,rawKey_drop _ _ _ hb]
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'
    have hF : (fun i p => simGate F (number + (i+1)) p) =
        (fun i p => simGate F (number+1+i) p) := by
      funext i p
      rw [show number+(i+1)=number+1+i by omega]
    simp only [allInactiveTrace,FixedTopology.shape,List.map_cons,List.mapIdx_cons,Nat.add_zero,hF,
      redactedTraceFromTape,PMF.map_bind,PMF.map_comp,Function.comp_def]
    dsimp only [simGate]
    let last := FixedTopology.run w (g::gs)
    let newLabel := wireLabel (rawKey n tape 0) ((last.drop w.length).headD false)
    let tailLaw := redactedTraceFromTape (simOutput outs)
      (readLabel outs.length (FixedTopology.read last outs))
      ((gs.map (fun g : FixedTopology.Gate => (g.left,g.right))).mapIdx
        (fun i p => simGate F (number+1+i) p))
      (last.drop w.length).tail (nonce,tapeLabels K w ++ [newLabel]) (tape.drop (2*n+1))
    change _ = prependRedacted F nonce number
      ((tapeLabels K w).getD g.left (fun _ => false)) ((tapeLabels K w).getD g.right (fun _ => false))
      newLabel tailLaw
    dsimp only [last,newLabel,tailLaw]
    rw [tapeLabels_getD K w g.left hl,tapeLabels_getD K w g.right hr,
      head_drop_run_cons,tail_drop_run_cons,hKey0]
    unfold prependRedacted
    congr 1
    funext other
    have ih' := ih (number+1) (FixedTopology.step w g) (tape.drop (2*n+1)) hTail
      hKeyTail (by simpa using hScope) (by simpa using hOut)
    have hShape : FixedTopology.shape gs = gs.map (fun g : FixedTopology.Gate => (g.left,g.right)) := rfl
    simp only [hShape] at ih'
    rw [tapeLabels_step K w g] at ih'
    rw [FixedTopology.run_cons]
    let tbl := fill
      (row (wireLabel (K g.left) (w.getD g.left false)) (wireLabel (K g.right) (w.getD g.right false)))
      (pad F nonce number (wireLabel (K g.left) (w.getD g.left false)) (wireLabel (K g.right) (w.getD g.right false)))
      (wireLabel (K w.length) (g.table (w.getD g.left false) (w.getD g.right false))) other
    have he (t : List (Table (n+1)) × Label outs.length) :
        encodeTrace (tbl::t.1,t.2) = tableWord tbl ++ encodeTrace t := by
      simp [encodeTrace,List.append_assoc]
    simp only [encodeTrace,List.flatMap_cons,List.append_assoc] at ih' ⊢
    have hh := congrArg (fun p : PMF Str => p.map (tableWord tbl ++ ·)) ih'
    simp only [PMF.map_comp,Function.comp_def,List.append_assoc] at hh
    exact hh

theorem cellChallenge_zero (F : PRFFamily) (n s ell : ℕ) (raw x : Str)
    (C : RestrictedDec.Circuit) (hx : x.length = ell) :
    cellChallenge F n s ell raw x C 0 = circuitLaw F n s ell raw C := by
  unfold cellChallenge circuitLaw realBits
  simp only [hybridTraceTables_zero,hx,PMF.map,PMF.pure_bind,List.append_assoc,Function.comp_def]

theorem cellChallenge_saturated (F : PRFFamily) (n s ell : ℕ) (raw x : Str)
    (C : RestrictedDec.Circuit) (cut : ℕ) (hCut : 4*(FixedTopology.compile ell s C).1.length ≤ cut) :
    cellChallenge F n s ell raw x C cut =
      cellChallenge F n s ell raw x C (4*(FixedTopology.compile ell s C).1.length) := by
  unfold cellChallenge
  dsimp only
  congr 1
  funext nonce
  congr 1
  funext tape
  rw [hybridTraceTables_full _ _ _ _ _ _ _ (by simpa using hCut),
    hybridTraceTables_full _ _ _ _ _ _ _ (by simp)]

theorem cellChallenge_full (F : PRFFamily) (n s ell : ℕ) (raw x : Str)
    (C : RestrictedDec.Circuit) (hx : x.length=ell) (he : 0 < ell) (hc : circSize C ≤ s) :
    cellChallenge F n s ell raw x C (4*(FixedTopology.compile ell s C).1.length) =
      redactedCircuitLaw F n s ell raw x C := by
  let c := FixedTopology.compile ell s C
  let topo := publicTopology ell s C.outs.length
  have heq : FixedTopology.sameTopology c = topo :=
    FixedTopology.compile_sameTopology ell s C ⟨[],List.replicate C.outs.length 0⟩ (by simp)
  have hShape : FixedTopology.shape c.1 = topo.1 := congrArg Prod.fst heq
  have hOutEq : c.2=topo.2 := congrArg (fun p : List (ℕ × ℕ) × List ℕ => p.2) heq
  have hRun : FixedTopology.read (FixedTopology.run x c.1) c.2=C.eval x :=
    FixedTopology.compile_eval ell s C x hx hc
  obtain ⟨hScope,hOut⟩ := FixedTopology.compile_wellScoped ell s C he
  unfold cellChallenge redactedCircuitLaw
  dsimp only
  congr 1
  funext nonce
  rw [PMF.map_bind]
  apply bind_congr_support
  intro tape ht
  have hLen := uniform_length _ _ ht
  let K := fullKey n ell raw tape
  have hKeys (j : ℕ) (hj : j<c.1.length) : K (x.length+j)=rawKey n tape j := by
    simp [K,fullKey,hx]
  have h := allInactiveTrace_coupled (F n) nonce K 0 x c.1 c.2 tape hLen.ge hKeys
    (hx.symm ▸ hScope) (fun j hj => by simpa [hx] using hOut j hj)
  have hh := congrArg (fun p : PMF Str => p.map (nonce ++ ·)) h
  simp only [PMF.map_comp,Function.comp_def,Nat.zero_add] at hh
  rw [hybridTraceTables_full _ _ _ _ _ _ _ (by simp)]
  rw [← hRun, ← hOutEq, ← hShape, ← inputLabels_fullKey n ell raw tape x hx]
  simpa only [List.append_assoc] using hh

end PPSLattice.GarbRows

end FILE_GarbCellGameEndpoints

section FILE_GarbHybridTape

set_option autoImplicit false
set_option maxHeartbeats 1800000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem hybridTrace_fromTables {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (cut number : ℕ) (clear : Str) (gs : List FixedTopology.Gate) :
    hybridTraceTables F nonce K cut number clear gs =
      (uniformTables (n+1) gs.length).map (hybridTraceFromRows F nonce K cut number clear gs) := by
  induction gs generalizing number clear with
  | nil => simp [hybridTraceTables,uniformTables,hybridTraceFromRows,PMF.pure_map]
  | cons g gs ih =>
    simp only [hybridTraceTables,List.length_cons,uniformTables,PMF.map_bind,PMF.map_comp,ih,
      Function.comp_def,hybridTraceFromRows,List.headD_cons,List.tail_cons]

theorem uniformTables_fromTape (n k : ℕ) :
    (AvgPHETH.uniformDist (4*n*k)).map (readTables n k) = uniformTables n k := by
  rw [← uniformTables_word n k,PMF.map_comp]
  have h := map_congr_support (uniformTables n k)
    (readTables n k ∘ fun ts => ts.flatMap tableWord) id (fun ts hs => by
      have hk := uniformTables_support_length n k ts hs
      simp only [Function.comp_apply,id]
      rw [← hk]
      simpa using (readTables_encoded ts []))
  rw [h,PMF.map_id]

theorem cellChallenge_fromTape (F : PRFFamily) (n s ell : ℕ) (raw x : Str)
    (C : RestrictedDec.Circuit) (cut : ℕ) :
    cellChallenge F n s ell raw x C cut =
      (AvgPHETH.uniformDist n).bind (fun nonce => tapeChallenge F n s ell raw x nonce C cut) := by
  simp only [cellChallenge,tapeChallenge,hybridTrace_fromTables,← uniformTables_fromTape,PMF.map_comp,
    Function.comp_def]

end PPSLattice.GarbRows

end FILE_GarbHybridTape

section FILE_GarbNativeHybridRow

set_option autoImplicit false
set_option maxHeartbeats 2200000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev HybridRowArgs := RenderContext × ℕ × FixedTopology.GateCode × Row

theorem poly_nativeHybridRow (M : Str → Str) (hM : Poly M) :
    Poly (fun p : HybridRowArgs => nativeHybridRow M p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold nativeHybridRow
  dsimp only
  let cell (p : HybridRowArgs) := cellNumber p.2.1 p.2.2.2
  have hcell : Poly cell := by unfold cell cellNumber; fun_prop
  have hlt : Poly (fun p : HybridRowArgs => decide (cell p < p.1.2.2.2.1)) := by fun_prop
  have htarget := Poly.comp poly_nativeTarget (show Poly (fun p : HybridRowArgs =>
    (p.1.1.1,p.1.2.1,p.2.2.1,p.2.2.2)) by fun_prop)
  have hcond := Poly.comp Poly.bool_and (Poly.pair hlt (Poly.comp Poly.fst htarget))
  have hKnown : Poly (fun p : HybridRowArgs =>
      sliceWidth (false::p.1.1.1.1) p.1.2.2.1
        ((BeyondDS.decNat p.1.1.1.1+1)*cell p) (BeyondDS.decNat p.1.1.1.1+1)) := by fun_prop
  have hArgs : Poly (fun p : HybridRowArgs =>
      (p.1.1,boundedReplicate p.1.2.2.2.2 p.2.1 true ++ [false],
        p.1.1.1.2.2.2.1+p.2.1,p.2.2.1,p.2.2.2)) := by fun_prop
  have hRow := Poly.comp (f := fun p : ReplayRowArgs =>
      nativeOracleRow M p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (poly_nativeOracleRow M hM) hArgs
  exact Poly.ite hcond hKnown hRow

end PPSLattice.GarbRows

end FILE_GarbNativeHybridRow

section FILE_GarbHybridIndex

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem hybridTraceFromRows_length {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (cut number : ℕ) (clear : Str) (gs : List FixedTopology.Gate)
    (rows : List (Table (n+1))) :
    (hybridTraceFromRows F nonce K cut number clear gs rows).length=gs.length := by
  induction gs generalizing number clear rows with
  | nil => rfl
  | cons g gs ih => simp only [hybridTraceFromRows,List.length_cons,ih]

private theorem hybridTraceFromRows_index {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (cut number : ℕ) (clear : Str) (gs : List FixedTopology.Gate)
    (rows : List (Table (n+1))) (i : Fin gs.length) (r : Row) :
    let prior := FixedTopology.run clear (gs.take i.val)
    let g := gs[i]
    let a := wireLabel (K g.left) (prior.getD g.left false)
    let b := wireLabel (K g.right) (prior.getD g.right false)
    ((hybridTraceFromRows F nonce K cut number clear gs rows)[i.val]'(by
      simpa only [hybridTraceFromRows_length] using i.isLt)) r =
      if cellNumber (number+i.val) r < cut ∧ r ≠ row a b then
        rows.getD i.val (fun _ _ => false) r
      else realTable F nonce (number+i.val) (K g.left) (K g.right) (K (clear.length+i.val)) g.table r := by
  induction gs generalizing number clear rows with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases rows <;> rfl
    · have h := ih (number+1) (FixedTopology.step clear g) rows.tail j
      have hg : (g::gs)[j.succ]=gs[j] := rfl
      change ((hybridTraceFromRows F nonce K cut (number+1) (FixedTopology.step clear g) gs rows.tail)[j.val]'(by
        simpa only [hybridTraceFromRows_length] using j.isLt)) r = _
      rw [hg]
      simpa only [Fin.val_succ,List.take_succ_cons,FixedTopology.run_cons,FixedTopology.step_length,
        List.getD_eq_getElem?_getD,List.getElem?_tail,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

/-- The deterministic tape replay uses the same indexed table as the local
protected-port proof. -/
theorem hybridTraceFromRows_index_zero {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (cut : ℕ) (clear : Str) (gs : List FixedTopology.Gate)
    (rows : List (Table (n+1))) (i : Fin gs.length) :
    (hybridTraceFromRows F nonce K cut 0 clear gs rows)[i.val]'(by
      simpa only [hybridTraceFromRows_length] using i.isLt) =
      hybridTableAt F nonce K clear gs cut i (rows.getD i.val (fun _ _ => false)) := by
  funext r
  unfold hybridTableAt
  have h := hybridTraceFromRows_index F nonce K cut 0 clear gs rows i r
  dsimp only at h
  change _ = (if cellNumber i.val r < cut ∧ r ≠ activeRowAt K clear gs i then
    rows.getD i.val (fun _ _ => false) r else
      realTable F nonce i.val (K gs[i].left) (K gs[i].right) (K (clear.length+i.val)) gs[i].table r)
  change _ = (if cellNumber (0+i.val) r < cut ∧ r ≠ activeRowAt K clear gs i then
    rows.getD i.val (fun _ _ => false) r else
      realTable F nonce (0+i.val) (K gs[i].left) (K gs[i].right) (K (clear.length+i.val)) gs[i].table r) at h
  simpa only [Nat.zero_add] using h

end PPSLattice.GarbRows

end FILE_GarbHybridIndex

section FILE_GarbNativeHybridBits

set_option autoImplicit false
set_option maxHeartbeats 3200000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev HybridTableArgs := RenderContext × ℕ × FixedTopology.GateCode

theorem poly_nativeHybridTableWord (M : Str → Str) (hM : Poly M) :
    Poly (fun p : HybridTableArgs => nativeHybridTableWord M p.1 p.2.1 p.2.2) := by
  unfold nativeHybridTableWord
  apply Poly.list_flatMap (f := fun (p : HybridTableArgs) r => nativeHybridRow M p.1 p.2.1 p.2.2 r)
  · exact Poly.comp (f := fun p : HybridRowArgs => nativeHybridRow M p.1 p.2.1 p.2.2.1 p.2.2.2)
      (g := fun p : HybridTableArgs × Row => (p.1.1,p.1.2.1,p.1.2.2,p.2))
      (poly_nativeHybridRow M hM) (by fun_prop)
  · exact OAI.MetricKMedian.Binary.Automatic.Poly.const rows

theorem poly_nativeHybridPayload (M : Str → Str) (hM : Poly M) :
    Poly (fun p : RenderContext × List FixedTopology.GateCode => nativeHybridPayload M p.1 p.2) := by
  unfold nativeHybridPayload
  have hf : Poly (List.flatten : List Str → Str) := by
    simpa [List.flatMap_def] using
      (Poly.list_flatMap (f := fun (_ : List Str) (z : Str) => z)
        (as := id) Poly.snd Poly.identity)
  apply Poly.comp (f := List.flatten) hf
  apply FixedTopology.poly_mapIdx_native (f := fun (p : RenderContext × List FixedTopology.GateCode)
    i g => nativeHybridTableWord M p.1 i g) _ _ Poly.snd
  exact Poly.comp (f := fun p : HybridTableArgs => nativeHybridTableWord M p.1 p.2.1 p.2.2)
    (g := fun p : (RenderContext × List FixedTopology.GateCode) × (FixedTopology.GateCode × ℕ) =>
      (p.1.1,p.2.2,p.2.1))
    (poly_nativeHybridTableWord M hM) (by fun_prop)

abbrev HybridBitsArgs := RenderContext × List FixedTopology.GateCode × List ℕ

theorem poly_nativeHybridBits (M : Str → Str) (hM : Poly M) :
    Poly (fun p : HybridBitsArgs => nativeHybridBits M p.1 p.2.1 p.2.2) := by
  unfold nativeHybridBits
  dsimp only
  have hP := Poly.comp (f := fun p : RenderContext × List FixedTopology.GateCode =>
    nativeHybridPayload M p.1 p.2) (poly_nativeHybridPayload M hM)
    (show Poly (fun p : HybridBitsArgs => (p.1,p.2.1)) by fun_prop)
  have hNonce : Poly (fun p : HybridBitsArgs => p.1.1.1.2.2.2.2) := by fun_prop
  have hOut : Poly (fun p : HybridBitsArgs => p.2.2.map
      (nativeFlip p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2.1)) := by
    apply Poly.list_map (f := fun (p : HybridBitsArgs) i =>
      nativeFlip p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2.1 i) _ (by fun_prop)
    exact Poly.comp (f := fun p : Str × Str × Str × ℕ × ℕ =>
      nativeFlip p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (g := fun p : HybridBitsArgs × ℕ =>
        (p.1.1.1.1.1,p.1.1.1.1.2.1,p.1.1.1.1.2.2.1,p.1.1.1.1.2.2.2.1,p.2))
      poly_nativeFlip (by fun_prop)
  exact Poly.comp (f := fun p : Str × Str => p.1++p.2) Poly.list_append
    (Poly.pair (Poly.comp (f := fun p : Str × Str => p.1++p.2) Poly.list_append (Poly.pair hNonce hP)) hOut)

end PPSLattice.GarbRows

end FILE_GarbNativeHybridBits

section FILE_GarbNonceSupply

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace PPSLattice.GarbRows

open scoped ENNReal

private theorem nonceSupply_length (n k : ℕ) (ys : List (Label n))
    (h : ys ∈ (nonceSupply n k).support) : ys.length=k := by
  induction k generalizing ys with
  | zero => simpa [nonceSupply] using h
  | succ k ih =>
    obtain ⟨tail,ht,hTail⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hTail
    simpa [ih _ ht]

private theorem nonceHit_le (n : ℕ) (ys : List (Label n)) :
    (PMF.uniformOfFintype (Label n)).toOuterMeasure {w | w ∈ ys} ≤
      (ys.length:ℝ≥0∞)/(2:ℝ≥0∞)^n := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have hc : Fintype.card (Label n) = 2^n := by simp [Label]
  have hCard : Fintype.card ↑({w : Label n | w ∈ ys} : Set (Label n)) ≤ ys.length := by
    let e : ↑({w : Label n | w ∈ ys} : Set (Label n)) ≃ ys.toFinset := {
      toFun := fun w => ⟨w.val,List.mem_toFinset.mpr w.property⟩
      invFun := fun w => ⟨w.val,List.mem_toFinset.mp w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e,Fintype.card_coe]
    exact List.toFinset_card_le ys
  rw [hc,Nat.cast_pow,Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast hCard) _

private theorem pmf_mass_one {α : Type} (p : PMF α) : p.toOuterMeasure Set.univ = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)

/-- A collision anywhere among the reserved nonces has probability at most
the number of ordered pairs divided by the nonce space size. This bound
applies without assumptions on which of the reserved entries are consumed. -/
theorem nonceSupply_collision (n k : ℕ) :
    (nonceSupply n k).toOuterMeasure {ys | ¬ ys.Nodup} ≤ (k:ℝ≥0∞)^2/(2:ℝ≥0∞)^n := by
  induction k with
  | zero => simp [nonceSupply]
  | succ k ih =>
    let P := nonceSupply n k
    let U := PMF.uniformOfFintype (Label n)
    let S : Set (List (Label n)) := {ys | ¬ ys.Nodup}
    let cap := (2:ℝ≥0∞)^n
    have hStep : (nonceSupply n (k+1)).toOuterMeasure S ≤ P.toOuterMeasure S+(k:ℝ≥0∞)/cap := by
      unfold nonceSupply
      rw [PMF.toOuterMeasure_bind_apply]
      have hBound (ys : List (Label n)) :
          P ys * (U.map (fun x => x::ys)).toOuterMeasure S ≤
            S.indicator P ys + P ys*((k:ℝ≥0∞)/cap) := by
        by_cases hP : ys ∈ P.support
        · have hLen : ys.length=k := nonceSupply_length _ _ _ hP
          by_cases hd : ys.Nodup
          · have hN : (fun x => x::ys) ⁻¹' S = {w | w ∈ ys} := by ext w; simp [S,hd]
            rw [PMF.toOuterMeasure_map_apply,hN,Set.indicator_of_notMem (show ys ∉ S from not_not.mpr hd),
              zero_add]
            exact mul_le_mul_right (by simpa [hLen,cap,U] using nonceHit_le n ys) _
          · have hN : (fun x : Label n => x::ys) ⁻¹' S = Set.univ := by ext w; simp [S,hd]
            rw [PMF.toOuterMeasure_map_apply,hN,pmf_mass_one,mul_one,Set.indicator_of_mem (show ys ∈ S from hd)]
            exact le_self_add
        · have hp := (PMF.apply_eq_zero_iff _ _).mpr hP
          rw [hp,zero_mul]
          exact zero_le
      calc
        _ ≤ ∑' ys, (S.indicator P ys + P ys*((k:ℝ≥0∞)/cap)) := ENNReal.tsum_le_tsum hBound
        _ = _ := by rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,P.tsum_coe,one_mul,PMF.toOuterMeasure_apply]
    apply hStep.trans
    apply (add_le_add ih le_rfl).trans
    have hNat : k^2+k ≤ (k+1)^2 := by nlinarith
    rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right (by exact_mod_cast hNat) _

end PPSLattice.GarbRows

end FILE_GarbNonceSupply

section FILE_GarbNativeBatch

set_option autoImplicit false
set_option maxHeartbeats 2700000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

@[fun_prop] theorem poly_memoWord : Poly memoWord := by
  unfold memoWord
  have h : Poly (fun p : Memo × (Str × Str) => BeyondDS.tup [p.2.1,p.2.2]) := by fun_prop
  exact Poly.comp (by fun_prop : Poly BeyondDS.tup) (Poly.list_map h Poly.identity)

@[fun_prop] theorem poly_decodeMemo : Poly decodeMemo := by
  unfold decodeMemo
  have h : Poly (fun p : Str × Str =>
      ((BeyondDS.untup p.2).getD 0 ([] : Str),(BeyondDS.untup p.2).getD 1 ([] : Str))) := by fun_prop
  exact Poly.list_map h (by fun_prop)

@[fun_prop] theorem poly_batchPack :
    Poly (fun p : Str × Str × List Str × Memo => batchPack p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold batchPack
  fun_prop

theorem poly_batchContinue (finish : Str × Memo → Bool) (hf : Poly finish) :
    Poly (fun p : Str × List Str × Memo => batchContinue finish p.1 p.2.1 p.2.2) := by
  unfold batchContinue emitFinish emitQuery
  dsimp only
  have hCtx : Poly (fun p : Str × List Str × Memo => (p.1,p.2.2)) := by fun_prop
  have hFin := Poly.comp hf hCtx
  exact Poly.ite
    (Poly.comp Poly.list_empty (show Poly (fun p : Str × List Str × Memo => p.2.1) by fun_prop))
    (by fun_prop) (by fun_prop)

/-- The oracle-side machine only prepares public requests, collects their
responses, and invokes the local replay once. -/
theorem poly_batchStep (prepare : Str × Str → Str × List Str) (hp : Poly prepare)
    (finish : Str × Memo → Bool) (hf : Poly finish) : Poly (batchStep prepare finish) := by
  unfold batchStep
  dsimp only
  let frame (input : Str) := prepare ((BeyondDS.untup input).getD 0 [],(BeyondDS.untup input).getD 3 [])
  have hFrame : Poly frame := by
    unfold frame
    exact Poly.comp hp (by fun_prop)
  have hFresh : Poly (fun input : Str => ((frame input).1,(frame input).2,([] : Memo))) := by
    fun_prop
  let fields (input : Str) := BeyondDS.untup ((BeyondDS.untup input).getD 1 [])
  have hFields : Poly fields := by unfold fields; fun_prop
  have hResume : Poly (fun input : Str => ((fields input).getD 0 [],
      BeyondDS.untup ((fields input).getD 2 []),
      (((fields input).getD 1 [],(BeyondDS.untup input).getD 2 [])::decodeMemo ((fields input).getD 3 [])))) := by
    fun_prop
  exact Poly.ite (by fun_prop) (Poly.comp (poly_batchContinue finish hf) hFresh)
    (Poly.comp (poly_batchContinue finish hf) hResume)

end PPSLattice.UniformPRF

end FILE_GarbNativeBatch

section FILE_GarbLocalReplies

set_option autoImplicit false
set_option maxHeartbeats 6500000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

@[fun_prop] theorem poly_requestNonce : Poly requestNonce := by
  unfold requestNonce
  fun_prop

@[fun_prop] theorem poly_requestPlan : Poly requestPlan := by
  unfold requestPlan
  let args (p : ReplyRequest) : FixedTopology.PlanInput :=
    (replayField p.1 13,BeyondDS.decNat (replayField p.1 3),BeyondDS.decNat (replayField p.1 2),nativeCircuit p.2.2.2)
  have ha : Poly args := by unfold args; fun_prop
  exact Poly.comp (f := fun a : FixedTopology.PlanInput =>
    FixedTopology.nativePlan a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) FixedTopology.poly_nativePlan ha

@[fun_prop] theorem poly_requestBase (challenge : Bool) :
    Poly (fun p : ReplyRequest => requestBase p challenge) := by
  have ha : Poly (fun p : ReplyRequest =>
      (p.2.2.1,BeyondDS.decNat (replayField p.1 1)+1)) := by fun_prop
  have hDrop : Poly (fun p : ReplyRequest => p.2.2.1.drop (BeyondDS.decNat (replayField p.1 1)+1)) :=
    Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2) poly_drop ha
  cases challenge <;> simp only [requestBase,Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem poly_requestOracle (challenge : Bool) : Poly (fun p : ReplyRequest => requestOracle p challenge) := by
  unfold requestOracle
  have hCtx := poly_requestBase challenge
  have hApp : Poly (fun p : ReplyRequest =>
      (requestBase p challenge).2.2.2.1+(requestPlan p).1.length) := by fun_prop
  have hGuess : Poly (fun p : ReplyRequest => BeyondDS.decNat (replayField p.1 4)) := by fun_prop
  have hLt : Poly (fun p : ReplyRequest => decide (BeyondDS.decNat (replayField p.1 4) <
      (requestBase p challenge).2.2.2.1)) := by fun_prop
  have hCond : Poly (fun p : ReplyRequest => challenge || decide (BeyondDS.decNat (replayField p.1 4) <
      (requestBase p challenge).2.2.2.1)) := by
    cases challenge <;> simp only [Bool.false_or,Bool.true_or] <;> first | exact hLt | exact OAI.MetricKMedian.Binary.Automatic.Poly.const true
  exact Poly.pair hCtx (Poly.pair (Poly.ite hCond hGuess hApp)
    (Poly.pair (by fun_prop) (by fun_prop)))

theorem poly_requestInputWord : Poly requestInputWord := by
  unfold requestInputWord
  dsimp only
  have hIdx : Poly (fun p : ReplyRequest => List.range p.2.2.2.length) :=
    Poly.comp (f := fun w : Str => List.range w.length) Poly.list_indices (by fun_prop)
  have hLabels := Poly.list_map (f := fun (p : ReplyRequest) j =>
    nativeWire (replayField p.1 0) (replayField p.1 7) j (p.2.2.2.getD j false))
    (by fun_prop) hIdx
  fun_prop

theorem poly_requestClear (challenge : Bool) : Poly (fun p : ReplyRequest => requestClear p challenge) := by
  let args (p : ReplyRequest) := ((requestPlan p).1,
    if challenge then replayField p.2.1 2
    else boundedReplicate (replayField p.1 13) (BeyondDS.decNat (replayField p.1 3)) false)
  have hA : Poly args := by
    unfold args
    cases challenge <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  unfold requestClear
  exact Poly.comp (f := fun p : List FixedTopology.GateCode × Str =>
    p.1.foldl (fun t g => clearStep (t,g)) p.2) poly_clearTape hA

@[fun_prop] theorem poly_requestCut : Poly requestCut := by
  unfold requestCut
  fun_prop

theorem poly_requestJob (challenge : Bool) : Poly (fun p : ReplyRequest => requestJob p challenge) := by
  have hO := poly_requestOracle challenge
  have hC := poly_requestClear challenge
  let cut (p : ReplyRequest) := if challenge then
    if (replayField p.1 11).head?.getD false then requestCut p+1 else requestCut p
    else 0
  have hCut : Poly cut := by
    cases challenge
    · exact OAI.MetricKMedian.Binary.Automatic.Poly.const 0
    · unfold cut
      simp only [if_true]
      exact Poly.ite (by fun_prop) (by fun_prop) poly_requestCut
  unfold requestJob
  exact Poly.pair hO (Poly.pair hC (Poly.pair (by fun_prop) (Poly.pair hCut (by fun_prop))))

theorem poly_renderRequest (M : Str → Str) (hM : Poly M) (challenge : Bool) :
    Poly (fun p : ReplyRequest => renderRequest M p challenge) := by
  unfold renderRequest
  exact Poly.comp (f := fun p : HybridBitsArgs => nativeHybridBits M p.1 p.2.1 p.2.2)
    (poly_nativeHybridBits M hM) (Poly.pair (poly_requestJob challenge) poly_requestPlan)

private theorem poly_targetBoolEq :
    Poly (fun p : Bool × Bool => decide (p.1=p.2)) := ⟨OAI.MetricKMedian.Binary.PolyProgram.boolEq⟩

theorem poly_checkTarget : Poly checkTarget := by
  unfold checkTarget
  dsimp only
  let i (p : ReplyRequest) := requestCut p/4
  let gs (p : ReplyRequest) := (requestPlan p).1
  let g (p : ReplyRequest) := (gs p).getD (i p) (0,0,0)
  let r (p : ReplyRequest) := rowOfNumber (requestCut p)
  let sel (p : ReplyRequest) := nativeTarget (requestBase p true) (requestClear p true) (g p) (r p)
  let ctx (p : ReplyRequest) := requestOracle p true
  have hi : Poly i := by unfold i; fun_prop
  have hgs : Poly gs := by unfold gs; fun_prop
  have hg : Poly g := Poly.list_getD_comp (0,0,0) hgs hi
  have hr : Poly r := by unfold r; fun_prop
  have hsel : Poly sel :=
    Poly.comp (f := fun p : TargetArgs => nativeTarget p.1 p.2.1 p.2.2.1 p.2.2.2)
      poly_nativeTarget (Poly.pair (poly_requestBase true) (Poly.pair (poly_requestClear true) (Poly.pair hg hr)))
  have hCtx : Poly ctx := poly_requestOracle true
  have hAvail : Poly (fun p : ReplyRequest => decide (i p<(gs p).length)) := by fun_prop
  have hActive : Poly (fun p : ReplyRequest => (sel p).1) := Poly.comp Poly.fst hsel
  have hWire : Poly (fun p : ReplyRequest => decide ((sel p).2.2.1=(ctx p).2.1)) := by fun_prop
  have hSide : Poly (fun p : ReplyRequest => decide ((sel p).2.2.2=(ctx p).2.2.1)) :=
    Poly.comp poly_targetBoolEq (Poly.pair (by fun_prop) (by fun_prop))
  exact Poly.comp Poly.bool_and (Poly.pair (Poly.comp Poly.bool_and
    (Poly.pair (Poly.comp Poly.bool_and (Poly.pair hAvail hActive)) hWire)) hSide)

theorem poly_actualReplies (M : Str → Str) (hM : Poly M) :
    Poly (actualReplies M).input ∧ Poly (actualReplies M).aux ∧ Poly (actualReplies M).challenge := by
  refine ⟨poly_requestInputWord,poly_renderRequest M hM false,?_⟩
  exact Poly.ite poly_checkTarget
    (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const true) (poly_renderRequest M hM true))
    (OAI.MetricKMedian.Binary.Automatic.Poly.const (false,([] : Str)))

end PPSLattice.GarbRows

end FILE_GarbLocalReplies

section FILE_GarbGameBudgets

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows
open BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

private theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

private theorem untupAux_count_bound (cur w : Str) :
    (BeyondDS.untupAux cur w).length ≤ w.length := by
  match w with
  | [] => rfl
  | [_] => simp [BeyondDS.untupAux]
  | a :: b :: bits =>
    cases a <;> cases b
    · have h := untupAux_count_bound (false :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound [] bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound cur bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound (true :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
termination_by w.length

theorem activate_move_bound (A : RestrictedDec.Adversary) (n : ℕ) (st input : Str)
    (r : Str × Str) (hr : r ∈ (A.activate n st input).support) :
    r.1.length ≤ A.p.eval n ∧ r.2.length ≤ A.p.eval n := by
  obtain ⟨coin,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  simp [List.length_take]

theorem public_params_bound (move : Str) (j : ℕ) :
    BeyondDS.decNat ((BeyondDS.untup move).getD j []) ≤ move.length :=
  (BeyondDS.decNat_le_length _).trans (untup_field_length_le move j)

theorem decoded_circuit_outputs_le (code : Str) (C : RestrictedDec.Circuit)
    (h : RestrictedDec.decCircuit code=some C) : C.outs.length ≤ code.length := by
  unfold RestrictedDec.decCircuit at h
  dsimp only at h
  split at h
  · have h' := Option.some.inj h
    subst C
    have hb := (untupAux_count_bound [] ((BeyondDS.untup code).getD 1 [])).trans
        (untup_field_length_le code 1)
    simpa only [List.length_map,BeyondDS.untup] using hb
  · contradiction

theorem challenge_outputs_le (move : Str) (C : RestrictedDec.Circuit)
    (h : decGMove move=.circ (some C)) : C.outs.length ≤ move.length := by
  unfold decGMove at h
  dsimp only at h
  split at h
  · contradiction
  · contradiction
  · rename_i hTag
    exact (decoded_circuit_outputs_le _ C (GMove.circ.inj h)).trans
      (untup_field_length_le move 1)
  · contradiction

theorem compile_cells_le (s ell budget : ℕ) (C : RestrictedDec.Circuit)
    (hs : s ≤ budget) (he : ell ≤ budget) (hm : C.outs.length ≤ budget) :
    4*(FixedTopology.compile ell s C).1.length ≤ cellCap budget := by
  rw [FixedTopology.compile_gateCount,FixedTopology.baseGateCount_closedForm,cellCap]
  have h₁ : 2*ell+s+2 ≤ 4*budget+2 := by omega
  have h₂ : ell+s+1 ≤ 2*budget+1 := by omega
  exact Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.mul_le_mul hs h₁) (Nat.mul_le_mul h₂ hm))

end PPSLattice.GarbRows

end FILE_GarbGameBudgets

section FILE_HILLGuessCoins

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.HILLBridge

@[fun_prop] theorem poly_natSize : Poly Nat.size := by
  have hb : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
  have h : Poly (fun n : ℕ => n.bits.length) := Poly.comp Poly.list_length hb
  simpa only [Nat.size_eq_bits_len] using h

theorem two_pow_size_le (B : ℕ) : 2^B.size ≤ 2*(B+1) := by
  cases h : B.size with
  | zero => omega
  | succ k =>
    have hk : k < B.size := by rw [h]; omega
    have hb := Nat.lt_size.mp hk
    rw [pow_succ]
    omega

end PPSLattice.HILLBridge

end FILE_HILLGuessCoins

section FILE_HybridAverages

set_option autoImplicit false
open scoped BigOperators

namespace PPSLattice
namespace HybridAverages

/-- Polynomial loss in the number of hybrid positions preserves negligibility. -/
theorem negligible_mul_of_polyBounded {a : ℕ → ℕ} {v : ℕ → ℝ}
    (ha : NoisyOWMPC.PolyBounded a) (hv : NoisyOWMPC.Negligible v) :
    NoisyOWMPC.Negligible (fun n => (a n : ℝ) * v n) := by
  obtain ⟨d,hd⟩ := ha
  refine ⟨fun n => mul_nonneg (Nat.cast_nonneg _) (hv.1 n), ?_⟩
  intro c hc
  obtain ⟨N, hN⟩ := hv.2 (c+2*d) (by positivity)
  refine ⟨max N 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq : n+2 ≤ n*n := by nlinarith
  have hda : a n ≤ n^(2*d) := by
    calc
      _ ≤ (n+2)^d := hd n
      _ ≤ (n*n)^d := Nat.pow_le_pow_left hsq d
      _ = _ := by rw [← pow_two, pow_mul]
  have hcast : (a n : ℝ) ≤ (n : ℝ)^(2*d : ℕ) := by exact_mod_cast hda
  calc
    _ ≤ (n : ℝ)^(2*d : ℕ) * (n : ℝ)^(-(c+2*d)) :=
      mul_le_mul hcast (hN n hnN) (hv.1 n) (by positivity)
    _ = (n : ℝ)^((2*d : ℕ) + (-(c+2*d))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hnpos]
    _ = _ := by push_cast; congr 1; ring

end HybridAverages
end PPSLattice

end FILE_HybridAverages

section FILE_HILLStretchAveraging

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity

namespace PPSLattice.HILLBridge

theorem uniformFin_bind_mass (d : ℕ) (q : Fin (2^d) → PMF Bool) :
    (((PMF.uniformOfFintype (Fin (2^d))).bind q) true).toReal =
      (∑ i, ((q i) true).toReal)/((2^d : ℕ) : ℝ) := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,PMF.uniformOfFintype_apply,Fintype.card_fin,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro i hi
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

end PPSLattice.HILLBridge

end FILE_HILLStretchAveraging

section FILE_GuessAdvantage

open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice

/-- Turn the adversary's guess into a success bit for a fixed hidden bit. -/
def scoreGuess (bit : Bool) (guess : Bool) : Bool := decide (guess = bit)

/-- A random guess scores a random success bit for either challenge value. -/
theorem uniform_scoreGuess (bit : Bool) :
    (PMF.uniformOfFintype Bool).map (scoreGuess bit) = PMF.uniformOfFintype Bool := by
  apply PMF.ext
  intro b
  cases bit <;> cases b <;>
    simp [PMF.map_apply, tsum_fintype, scoreGuess]

private theorem bool_masses (p : PMF Bool) : p false + p true = 1 := by
  simpa [tsum_fintype, Fintype.sum_bool, add_comm] using p.tsum_coe

private theorem bool_masses_real (p : PMF Bool) : (p false).toReal + (p true).toReal = 1 := by
  rw [← ENNReal.toReal_add (p.apply_ne_top false) (p.apply_ne_top true), bool_masses]
  simp

/-- A uniform binary challenge has success advantage exactly half the difference in
acceptance probabilities of its two fixed-challenge experiments. -/
theorem guessAdvantage_eq_half (guesses : Bool → PMF Bool) :
    |(((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true).toReal -
        1 / 2| =
      |((guesses true) true).toReal - ((guesses false) true).toReal| / 2 := by
  have hfalse : ((guesses false).map (scoreGuess false)) true = guesses false false := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have htrue : ((guesses true).map (scoreGuess true)) true = guesses true true := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have hmix :
      ((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true =
        (2:ℝ≥0∞)⁻¹ * guesses false false + (2:ℝ≥0∞)⁻¹ * guesses true true := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, hfalse, htrue]
    simp [add_comm]
  rw [hmix, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul]
  · have hmass := bool_masses_real (guesses false)
    have htwo : ((2:ℝ≥0∞)⁻¹).toReal = 1/2 := by norm_num
    rw [htwo, show 1 / 2 * (guesses false false).toReal +
        1 / 2 * (guesses true true).toReal - 1 / 2 =
        ((guesses true true).toReal - (guesses false true).toReal) / 2 by linarith]
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses false).apply_ne_top false)
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses true).apply_ne_top true)

end PPSLattice

end FILE_GuessAdvantage

section FILE_GarbGameHybrid

set_option autoImplicit false
set_option maxHeartbeats 2300000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev ChallengeLaw := ℕ → ℕ → Str → Str → RestrictedDec.Circuit → PMF Str

/-- Replay the source garbling interaction with a specified challenge law.
All auxiliary circuit queries still use the real garbler. -/
noncomputable def runWithChallenge (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (challenge : ChallengeLaw) :
    ℕ → ℕ → Str → Str → Str → PMF Bool
  | 0,_,_,_,_ => PMF.uniformOfFintype Bool
  | fuel+1,phase,x,st,input =>
    (A.activate n st input).bind fun r =>
      match decGMove r.2 with
      | .query (some C) =>
        if circSize C ≤ s then
          (circuitLaw F n s ell raw C).bind fun out =>
            runWithChallenge F A n s ell raw challenge fuel phase x r.1 out
        else runWithChallenge F A n s ell raw challenge fuel phase x r.1 []
      | .query none => runWithChallenge F A n s ell raw challenge fuel phase x r.1 []
      | .input x' =>
        if phase=0 ∧ x'.length=ell then
          runWithChallenge F A n s ell raw challenge fuel 1 x' r.1 (inputBits n s ell raw x')
        else PMF.uniformOfFintype Bool
      | .circ (some C) =>
        if phase=1 ∧ circSize C ≤ s then
          (challenge s ell raw x C).bind fun out =>
            runWithChallenge F A n s ell raw challenge fuel 2 x r.1 out
        else PMF.uniformOfFintype Bool
      | .circ none => PMF.uniformOfFintype Bool
      | .guess b => if phase=2 then PMF.pure b else PMF.uniformOfFintype Bool

private theorem runWithChallenge_congr (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (law other : ChallengeLaw)
    (h : ∀ x C, x.length=ell → circSize C ≤ s → C.outs.length ≤ A.p.eval n →
      law s ell raw x C=other s ell raw x C)
    (fuel phase : ℕ) (x st input : Str) (hx : phase=1 → x.length=ell) :
    runWithChallenge F A n s ell raw law fuel phase x st input =
      runWithChallenge F A n s ell raw other fuel phase x st input := by
  induction fuel generalizing phase x st input with
  | zero => rfl
  | succ fuel ih =>
    rw [runWithChallenge,runWithChallenge]
    apply bind_congr_support
    intro r hr
    cases hm : decGMove r.2 with
    | query C =>
      cases C with
      | none => exact ih _ _ _ _ hx
      | some C =>
        change
          (if circSize C ≤ s then (circuitLaw F n s ell raw C).bind
            (runWithChallenge F A n s ell raw law fuel phase x r.1)
            else runWithChallenge F A n s ell raw law fuel phase x r.1 []) =
          (if circSize C ≤ s then (circuitLaw F n s ell raw C).bind
            (runWithChallenge F A n s ell raw other fuel phase x r.1)
            else runWithChallenge F A n s ell raw other fuel phase x r.1 [])
        by_cases hc : circSize C ≤ s
        · simp only [if_pos hc]
          congr 1
          funext out
          exact ih _ _ _ _ hx
        · rw [if_neg hc,if_neg hc,ih _ _ _ _ hx]
    | input x' =>
      change
        (if phase=0 ∧ x'.length=ell then
          runWithChallenge F A n s ell raw law fuel 1 x' r.1 (inputBits n s ell raw x')
          else PMF.uniformOfFintype Bool) =
        (if phase=0 ∧ x'.length=ell then
          runWithChallenge F A n s ell raw other fuel 1 x' r.1 (inputBits n s ell raw x')
          else PMF.uniformOfFintype Bool)
      by_cases hc : phase=0 ∧ x'.length=ell
      · simp only [if_pos hc,ih _ _ _ _ (fun _ => hc.2)]
      · simp only [if_neg hc]
    | circ C =>
      cases C with
      | none => rfl
      | some C =>
        change
          (if phase=1 ∧ circSize C ≤ s then
            (law s ell raw x C).bind (runWithChallenge F A n s ell raw law fuel 2 x r.1)
            else PMF.uniformOfFintype Bool) =
          (if phase=1 ∧ circSize C ≤ s then
            (other s ell raw x C).bind (runWithChallenge F A n s ell raw other fuel 2 x r.1)
            else PMF.uniformOfFintype Bool)
        by_cases hc : phase=1 ∧ circSize C ≤ s
        · simp only [if_pos hc]
          rw [h x C (hx hc.1) hc.2 ((challenge_outputs_le _ C hm).trans
            (activate_move_bound A n st input r hr).2)]
          congr 1
          funext out
          exact ih _ _ _ _ (by simp)
        · simp only [if_neg hc]
    | guess b => rfl

private theorem runWithChallenge_original (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (b : Bool) (fuel phase : ℕ) (x st input : Str) :
    runWithChallenge F A n s ell raw
      (fun s ell raw x C => if b then simulatorLaw F n s ell raw x (C.eval x)
        else circuitLaw F n s ell raw C) fuel phase x st input =
      (publicScheme F).run A n s ell raw b fuel phase x st input := by
  induction fuel generalizing phase x st input with
  | zero => rfl
  | succ fuel ih =>
    rw [runWithChallenge, PublicGarb.run]
    congr 1
    funext r
    cases decGMove r.2 with
    | query C => cases C <;> simp [publicScheme,ih]
    | input x' => simp [publicScheme,ih]
    | circ C => cases C <;> simp [publicScheme,ih]
    | guess b' => rfl

/-- One endpoint or intermediate hybrid viewed as an experiment returning the
adversary's guess, with the real setup and the original initial public bounds. -/
noncomputable def challengeGame (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (law : ChallengeLaw) : PMF Bool :=
  (A.activate n [] (BeyondDS.tup [])).bind fun r =>
    let fs := BeyondDS.untup r.2
    let s := BeyondDS.decNat (fs.getD 0 [])
    let ell := BeyondDS.decNat (fs.getD 1 [])
    if 1 ≤ s ∧ 1 ≤ ell then
      ((publicScheme F).setup n s ell).bind fun raw =>
        runWithChallenge F A n s ell raw law (A.p.eval n) 0 [] r.1 (encNat n)
    else PMF.uniformOfFintype Bool

noncomputable def hybridGame (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut : ℕ) : PMF Bool :=
  challengeGame F A n (fun s ell raw x C => cellChallenge F n s ell raw x C cut)

noncomputable def terminalGame (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) : PMF Bool :=
  challengeGame F A n
    (fun s ell raw x C => cellChallenge F n s ell raw x C (4*(FixedTopology.compile ell s C).1.length))

private theorem challengeGame_congr (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (law other : ChallengeLaw)
    (h : ∀ s ell raw x C, 1 ≤ ell → s ≤ A.p.eval n → ell ≤ A.p.eval n →
      x.length=ell → circSize C ≤ s → C.outs.length ≤ A.p.eval n →
      law s ell raw x C=other s ell raw x C) :
    challengeGame F A n law = challengeGame F A n other := by
  rw [challengeGame,challengeGame]
  apply bind_congr_support
  intro r hr
  dsimp only
  split
  · rename_i hs
    have hm := (activate_move_bound A n [] (BeyondDS.tup []) r hr).2
    congr 1
    funext raw
    exact runWithChallenge_congr F A n _ _ raw law other (fun x C => h _ _ raw x C hs.2
      ((public_params_bound r.2 0).trans hm) ((public_params_bound r.2 1).trans hm))
      _ _ [] _ _ (by simp)
  · rfl

noncomputable def originalGuessGame (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (b : Bool) : PMF Bool :=
  challengeGame F A n
    (fun s ell raw x C => if b then simulatorLaw F n s ell raw x (C.eval x)
      else circuitLaw F n s ell raw C)

theorem hybridGame_zero (F : PRFFamily) (A : RestrictedDec.Adversary) (n : ℕ) :
    hybridGame F A n 0 = originalGuessGame F A n false := by
  apply challengeGame_congr
  intro s ell raw x C he hs he' hx hC hm
  simpa using cellChallenge_zero F n s ell raw x C hx

theorem terminalGame_eq_sim (F : PRFFamily) (A : RestrictedDec.Adversary) (n : ℕ) :
    terminalGame F A n = originalGuessGame F A n true := by
  apply challengeGame_congr
  intro s ell raw x C he hs he' hx hC hm
  simpa [redactedCircuitLaw_eq_simulatorLaw] using cellChallenge_full F n s ell raw x C hx he hC

theorem hybridGame_eq_terminal (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut : ℕ) (hCut : cellCap (A.p.eval n) ≤ cut) :
    hybridGame F A n cut = terminalGame F A n := by
  apply challengeGame_congr
  intro s ell raw x C he hs he' hx hC hm
  exact cellChallenge_saturated F n s ell raw x C _ ((compile_cells_le s ell _ C hs he' hm).trans hCut)

theorem game_eq_mixture (F : PRFFamily) (A : RestrictedDec.Adversary) (n : ℕ) :
    (publicScheme F).game A n =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (originalGuessGame F A n b).map (fun guess => decide (guess=b)) := by
  unfold PublicGarb.game originalGuessGame challengeGame
  simp_rw [PMF.map_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (A.activate n [] (BeyondDS.tup []))]
  congr 1
  funext r
  split
  · simp only [PMF.map_bind,runWithChallenge_original]
  · simp only [show (fun b : Bool => (PMF.uniformOfFintype Bool).map
      (fun guess => decide (guess=b))) = (fun _ => PMF.uniformOfFintype Bool) from
      funext uniform_scoreGuess,PMF.bind_const]

/-- The mission success advantage is exactly half the endpoint difference
of its challenge-only hybrids. -/
theorem game_advantage_eq_hybrid (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut : ℕ) (hCut : cellCap (A.p.eval n) ≤ cut) :
    |(((publicScheme F).game A n) true).toReal - 1/2| =
      |((hybridGame F A n cut) true).toReal-((hybridGame F A n 0) true).toReal|/2 := by
  rw [game_eq_mixture,hybridGame_eq_terminal F A n cut hCut,terminalGame_eq_sim,hybridGame_zero]
  exact guessAdvantage_eq_half (originalGuessGame F A n)

end PPSLattice.GarbRows

end FILE_GarbGameHybrid

section FILE_PMFEventComposition

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

/-- Event probabilities under either law are at most the corresponding
probabilities under the other law plus the stated additive error. -/
def EventApprox {α : Type} (p q : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε ∧
    q.toOuterMeasure S ≤ p.toOuterMeasure S + ε

namespace EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

end EventApprox
end PPSLattice

end FILE_PMFEventComposition

section FILE_GarbNonceReplay

set_option autoImplicit false
set_option maxHeartbeats 3700000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open scoped ENNReal

noncomputable def sampleNonceOnline {σ : Type} {n : ℕ} (step : σ → Label n → PMF σ) :
    ℕ → σ → PMF σ
  | 0,st => PMF.pure st
  | k+1,st => (PMF.uniformOfFintype (Label n)).bind fun q =>
      (step st q).bind (sampleNonceOnline step k)

/-- Pre-sampling one nonce per activation is exact for a bounded adaptive
machine, including traces that discard some of their nonce slots. -/
theorem replayNonceTape_exact {σ : Type} {n : ℕ} (step : σ → Label n → PMF σ)
    (k : ℕ) (st : σ) :
    (nonceSupply n k).bind (fun tape => replayNonceTape step tape st) =
      sampleNonceOnline step k st := by
  induction k generalizing st with
  | zero => simp [nonceSupply,replayNonceTape,sampleNonceOnline]
  | succ k ih =>
    simp only [nonceSupply,PMF.bind_bind,PMF.bind_map,Function.comp_def,
      replayNonceTape,sampleNonceOnline]
    rw [PMF.bind_comm (nonceSupply n k) (PMF.uniformOfFintype (Label n))]
    congr 1
    funext q
    rw [PMF.bind_comm (nonceSupply n k) (step st q)]
    congr 1
    funext s
    exact ih s

private theorem event_mass_le_one {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ S)).trans_eq
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))

private theorem bind_restrict_error_one {α β : Type} (p : PMF α)
    (f g : α → PMF β) (bad : Set α) (h : ∀ x ∉ bad, f x=g x) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + p.toOuterMeasure bad := by
  classical
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply,← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ bad
  · rw [Set.indicator_of_mem hx]
    exact ((mul_le_mul_right (event_mass_le_one _ _) (p x)).trans_eq (mul_one _)).trans
      (by rw [add_comm]; exact le_self_add)
  · rw [h x hx,Set.indicator_of_notMem hx,add_zero]

/-- Two adaptive replay kernels that agree on every distinct nonce tape
differ only with the explicit birthday probability. -/
theorem nonceReplay_approx {β : Type} (n k : ℕ)
    (f g : List (Label n) → PMF β) (h : ∀ tape, tape.Nodup → f tape=g tape) :
    EventApprox ((nonceSupply n k).bind f) ((nonceSupply n k).bind g)
      ((k:ℝ≥0∞)^2/(2:ℝ≥0∞)^n) := by
  let bad : Set (List (Label n)) := {t | ¬ t.Nodup}
  have h' (t : List (Label n)) (ht : t ∉ bad) : f t=g t := h t (not_not.mp ht)
  intro S
  exact ⟨(bind_restrict_error_one _ f g bad h' S).trans
      (add_le_add_right (nonceSupply_collision n k) _),
    (bind_restrict_error_one _ g f bad (fun x hx => (h' x hx).symm) S).trans
      (add_le_add_right (nonceSupply_collision n k) _)⟩

end PPSLattice.GarbRows

end FILE_GarbNonceReplay

section FILE_GarbNonceGame

set_option autoImplicit false
set_option maxHeartbeats 2900000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open scoped ENNReal

private theorem online_nonce_stop (F : PRFFamily) (A : RestrictedDec.Adversary) (n s ell : ℕ)
    (raw : Str) (cut fuel : ℕ) (state : TranscriptState)
    (h : ∀ ph x st input, state ≠ .active ph x st input) :
    sampleNonceOnline (nonceStep F A n s ell raw cut) fuel state = PMF.pure state := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    cases state with
    | active ph x st input => exact (h ph x st input rfl).elim
    | guess b => simp only [sampleNonceOnline,nonceStep,PMF.pure_bind,ih,PMF.bind_const]
    | fallback => simp only [sampleNonceOnline,nonceStep,PMF.pure_bind,ih,PMF.bind_const]

private theorem online_nonce_kernel (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut fuel ph : ℕ) (x st input : Str) :
    (sampleNonceOnline (nonceStep F A n s ell raw cut) fuel (.active ph x st input)).bind readGuess =
      runWithChallenge F A n s ell raw
        (fun s ell raw x C => cellChallenge F n s ell raw x C cut) fuel ph x st input := by
  induction fuel generalizing ph x st input with
  | zero => simp only [sampleNonceOnline,PMF.pure_bind,runWithChallenge,readGuess]
  | succ fuel ih =>
    simp only [sampleNonceOnline,nonceStep,runWithChallenge,PMF.bind_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Label n)) (A.activate n st input)]
    congr 1
    funext r
    have hFallback := online_nonce_stop F A n s ell raw cut fuel TranscriptState.fallback (by simp)
    cases decGMove r.2 with
    | query C =>
      cases C with
      | none => simp only [PMF.pure_bind,PMF.bind_const,ih]
      | some C =>
        by_cases hc : circSize C ≤ s
        · simp only [if_pos hc]
          simp [circuitLaw,AvgPHETH.uniformDist,circuitWithNonce,PMF.bind_map,Function.comp_def,ih]
        · simp only [if_neg hc,PMF.pure_bind,PMF.bind_const,ih]
    | input x' =>
      by_cases hc : ph=0 ∧ x'.length=ell
      · simp only [if_pos hc,PMF.pure_bind,PMF.bind_const,ih]
      · simp only [if_neg hc,PMF.pure_bind,PMF.bind_const,hFallback,readGuess]
    | circ C =>
      cases C with
      | none => simp only [PMF.pure_bind,PMF.bind_const,hFallback,readGuess]
      | some C =>
        by_cases hc : ph=1 ∧ circSize C ≤ s
        · simp only [if_pos hc,PMF.bind_map,Function.comp_def,ih,cellChallenge_fromTape,PMF.bind_bind]
          simp only [AvgPHETH.uniformDist,PMF.bind_map,Function.comp_def]
        · simp only [if_neg hc,PMF.pure_bind,PMF.bind_const,hFallback,readGuess]
    | guess b =>
      have hGuess := online_nonce_stop F A n s ell raw cut fuel (TranscriptState.guess b) (by simp)
      by_cases hc : ph=2
      · simp only [if_pos hc,PMF.pure_bind,PMF.bind_const,hGuess,readGuess]
      · simp only [if_neg hc,PMF.pure_bind,PMF.bind_const,hFallback,readGuess]

/-- The guarded experiments for all cuts reuse the cap of one nonce per
activation, sampling it before seeing any adversarial input. -/
noncomputable def guardedGame (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut : ℕ) : PMF Bool :=
  (A.activate n [] (BeyondDS.tup [])).bind fun r =>
    let fs := BeyondDS.untup r.2
    let s := BeyondDS.decNat (fs.getD 0 [])
    let ell := BeyondDS.decNat (fs.getD 1 [])
    if 1 ≤ s ∧ 1 ≤ ell then
      ((publicScheme F).setup n s ell).bind fun raw =>
        (nonceSupply n (A.p.eval n)).bind fun tape =>
          if tape.Nodup then
            (replayNonceTape (nonceStep F A n s ell raw cut) tape (.active 0 [] r.1 (encNat n))).bind
              readGuess
          else PMF.pure false
    else PMF.uniformOfFintype Bool

theorem guardedGame_approx (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut : ℕ) :
    EventApprox (guardedGame F A n cut) (hybridGame F A n cut)
      (((A.p.eval n : ℕ) : ℝ≥0∞)^2/(2:ℝ≥0∞)^n) := by
  unfold guardedGame hybridGame challengeGame
  dsimp only
  apply EventApprox.bind_kernel
  intro r
  split
  · apply EventApprox.bind_kernel
    intro raw
    rw [← online_nonce_kernel F A n _ _ raw cut,← replayNonceTape_exact,PMF.bind_bind]
    exact nonceReplay_approx n _ _ _ (fun tape h => if_pos h)
  · exact EventApprox.refl _ _

end PPSLattice.GarbRows

end FILE_GarbNonceGame

section FILE_GarbChallengeSplit

set_option autoImplicit false
set_option maxHeartbeats 2600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- A valid challenge is the sole transition from phase one to phase two.
After that transition the interaction can still issue real auxiliary
queries, while the hybrid cut can no longer change a response. -/
theorem nonceStep_after_challenge (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut other : ℕ) (x st input : Str) (nonce : Label n) :
    nonceStep F A n s ell raw cut (.active 2 x st input) nonce =
      nonceStep F A n s ell raw other (.active 2 x st input) nonce := by
  unfold nonceStep
  congr 1

private theorem nonceOutcome_after_challenge (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut : ℕ) (x st input : Str) (nonce : Label n)
    (out : TranscriptState)
    (h : out ∈ (nonceStep F A n s ell raw cut (.active 2 x st input) nonce).support) :
    ∀ ph x' st' input', out = .active ph x' st' input' → ph=2 := by
  intro ph x' st' input' he
  subst out
  unfold nonceStep at h
  obtain ⟨move,_,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  cases hd : decGMove move.2 with
  | query C =>
    cases C with
    | none =>
      have hx : ph=2 ∧ x'=x ∧ st'=move.1 ∧ input'=[] := by simpa [hd] using hm
      exact hx.1
    | some C =>
      by_cases hc : circSize C ≤ s
      · simp only [hd,if_pos hc] at hm
        obtain ⟨w,_,hw⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        exact (TranscriptState.active.inj hw).1.symm
      · have hx : ph=2 ∧ x'=x ∧ st'=move.1 ∧ input'=[] := by simpa [hd,hc] using hm
        exact hx.1
  | input w => simp [hd] at hm
  | circ C => cases C <;> simp [hd] at hm
  | guess b => simp [hd] at hm

theorem replayNonceTape_after_challenge (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut other : ℕ) (tape : List (Label n))
    (x st input : Str) :
    replayNonceTape (nonceStep F A n s ell raw cut) tape (.active 2 x st input) =
      replayNonceTape (nonceStep F A n s ell raw other) tape (.active 2 x st input) := by
  have hTerminal (state : TranscriptState) (h : ∀ ph y st input, state ≠ .active ph y st input)
      (tape : List (Label n)) (k : ℕ) :
      replayNonceTape (nonceStep F A n s ell raw k) tape state = PMF.pure state := by
    induction tape with
    | nil => rfl
    | cons q qs ih =>
      cases state with
      | active ph y st input => exact (h ph y st input rfl).elim
      | guess b => simpa only [replayNonceTape,nonceStep,PMF.pure_bind] using ih
      | fallback => simpa only [replayNonceTape,nonceStep,PMF.pure_bind] using ih
  induction tape generalizing x st input with
  | nil => rfl
  | cons nonce tape ih =>
    rw [replayNonceTape,replayNonceTape,nonceStep_after_challenge F A n s ell raw cut other]
    apply bind_congr_support
    intro out hout
    cases out with
    | fallback => rw [hTerminal TranscriptState.fallback (by simp) tape cut,
        hTerminal TranscriptState.fallback (by simp) tape other]
    | guess b => rw [hTerminal (.guess b) (by simp) tape cut,
        hTerminal (.guess b) (by simp) tape other]
    | active ph x' st' input' =>
      have hp := nonceOutcome_after_challenge F A n s ell raw other x st input nonce _ hout
        ph x' st' input' rfl
      subst ph
      exact ih x' st' input'

theorem fallbackBefore_not_request {n : ℕ} (q : ChallengeStop n) :
    Sum.inr q ∉ (fallbackBefore n).support := by
  unfold fallbackBefore
  intro h
  obtain ⟨b,_,hb⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  contradiction

noncomputable def finishChallenge (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut : ℕ) : Bool ⊕ ChallengeStop n → PMF Bool
  | .inl b => PMF.pure b
  | .inr c =>
    (tapeChallenge F n s ell raw c.input (List.ofFn c.nonce) c.circuit cut).bind fun out =>
      (replayNonceTape (nonceStep F A n s ell raw 0) c.remaining (.active 2 c.input c.state out)).bind
        readGuess

/-- A change to the challenge law can be proved after the exact adaptive
prefix has chosen the circuit, retaining all later real oracle access. -/
theorem replayNonceTape_split (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut : ℕ) (nonces : List (Label n)) (ph : ℕ) (x st input : Str) :
    (replayNonceTape (nonceStep F A n s ell raw cut) nonces (.active ph x st input)).bind readGuess =
      (beforeChallenge F A n s ell raw nonces ph x st input).bind
        (finishChallenge F A n s ell raw cut) := by
  let k := finishChallenge F A n s ell raw cut
  have hf : (fallbackBefore n).bind k = PMF.uniformOfFintype Bool := by
    simp only [fallbackBefore,PMF.bind_map,k,finishChallenge,Function.comp_def,PMF.bind_pure]
  have hb (tape : List (Label n)) (q : TranscriptState) (hq : ∀ p x st w, q ≠ .active p x st w) :
      replayNonceTape (nonceStep F A n s ell raw cut) tape q = PMF.pure q := by
    induction tape with
    | nil => rfl
    | cons d tape ih =>
      cases q with
      | active p x st w => exact (hq p x st w rfl).elim
      | guess b => simpa only [replayNonceTape,nonceStep,PMF.pure_bind] using ih
      | fallback => simpa only [replayNonceTape,nonceStep,PMF.pure_bind] using ih
  change _ = (beforeChallenge F A n s ell raw nonces ph x st input).bind k
  induction nonces generalizing ph x st input with
  | nil => simpa only [replayNonceTape,PMF.pure_bind,readGuess,beforeChallenge] using hf.symm
  | cons nonce tape ih =>
    simp only [replayNonceTape,nonceStep,beforeChallenge,PMF.bind_bind]
    congr 1
    funext r
    have hFallback := hb tape TranscriptState.fallback (by simp)
    cases decGMove r.2 with
    | query C =>
      cases C with
      | none => simp only [PMF.pure_bind,ih]
      | some C =>
        by_cases h : circSize C ≤ s
        · simp only [if_pos h,PMF.bind_map,Function.comp_def,PMF.bind_bind,ih]
        · simp only [if_neg h,PMF.pure_bind,ih]
    | input x' =>
      by_cases h : ph=0 ∧ x'.length=ell
      · simp only [if_pos h,PMF.pure_bind,ih]
      · simp only [if_neg h,PMF.pure_bind,hFallback,readGuess,hf]
    | circ C =>
      cases C with
      | none => simp only [PMF.pure_bind,hFallback,readGuess,hf]
      | some C =>
        by_cases h : ph=1 ∧ circSize C ≤ s
        · simp only [if_pos h,PMF.bind_map,Function.comp_def,PMF.pure_bind,k,finishChallenge]
          congr 1
          funext w
          rw [replayNonceTape_after_challenge F A n s ell raw cut 0]
        · simp only [if_neg h,PMF.pure_bind,hFallback,readGuess,hf]
    | guess b =>
      by_cases h : ph=2
      · simp only [if_pos h,PMF.pure_bind,hb tape (.guess b) (by simp),k,finishChallenge,readGuess]
      · simp only [if_neg h,PMF.pure_bind,hFallback,readGuess,hf]

end PPSLattice.GarbRows

end FILE_GarbChallengeSplit

section FILE_GarbNativeRequests

set_option autoImplicit false
set_option maxHeartbeats 1550000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev PadReq := Str × ℕ × Row × Bool

private theorem poly_product_c {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    [Inhabited α] [Inhabited β] [Inhabited γ] {a : γ → List α} {b : γ → List β}
    (ha : Poly a) (hb : Poly b) : Poly (fun x => (a x).product (b x)) := by
  apply Poly.list_flatMap (f := fun γ a => (b γ).map (a, ·)) _ ha
  have hbr : Poly (fun p : γ × α => b p.1) := Poly.comp hb Poly.fst
  exact Poly.list_map (f := fun (p : γ × α) b => (p.2,b)) (by fun_prop) hbr

@[fun_prop] theorem poly_batchRequests :
    Poly (fun p : Str × List Str × ℕ => batchRequests p.1 p.2.1 p.2.2) := by
  unfold batchRequests
  have hp : Poly (fun p : Str × List Str × ℕ =>
      p.2.1.product ((boundedRange p.1 p.2.2).product allPorts)) :=
    poly_product_c (by fun_prop)
      (poly_product_c (by fun_prop) (OAI.MetricKMedian.Binary.Automatic.Poly.const allPorts))
  exact Poly.list_map (f := fun (p : Str × List Str × ℕ) (a : PadReq) =>
    nativeAddress a.1 (boundedReplicate p.1 a.2.1 true ++ [false]) a.2.2.1 a.2.2.2)
    (by fun_prop) hp

end PPSLattice.GarbRows

end FILE_GarbNativeRequests

section FILE_GarbMarkedCut

set_option autoImplicit false
set_option maxHeartbeats 1900000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem rowNumber_roundtrip (cut : ℕ) :
    rowNumber (rowOfNumber cut) = cut%4 := by
  have hLen : cut%4 < 4 := Nat.mod_lt _ (by decide)
  have h₂ : cut%2 = (cut%4)%2 := by omega
  unfold rowOfNumber rowNumber
  rw [h₂]
  interval_cases cut%4 <;> decide

theorem cellNumber_roundtrip (cut : ℕ) :
    cellNumber (cut/4) (rowOfNumber cut) = cut := by
  unfold cellNumber
  rw [rowNumber_roundtrip]
  omega

private theorem electedKey_none_rows {n : ℕ} (K : ℕ → WireKeys n) (x : Str)
    (gs : List FixedTopology.Gate) (cut : ℕ) (h : electedKey K x gs cut=none)
    (i : Fin gs.length) (r : Row) : cellNumber i.val r ≠ cut ∨ r=activeRowAt K x gs i := by
  by_cases hc : cellNumber i.val r=cut
  · obtain ⟨hi,hr⟩ := cellNumber_inj (hc.trans (cellNumber_roundtrip cut).symm)
    have hGate : cut/4 < gs.length := hi ▸ i.isLt
    have hI : i=(⟨cut/4,hGate⟩ : Fin gs.length) := Fin.ext hi
    simp only [electedKey,dif_pos hGate] at h
    right
    rw [hr,hI]
    by_contra hn
    rw [if_pos hn] at h
    contradiction
  · exact .inl hc

theorem hybridTrace_unchanged_when_unmarked {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate)
    (cut : ℕ) (rows : List (Table (n+1))) (h : electedKey K x gs cut=none) :
    hybridTraceFromRows F nonce K cut 0 x gs rows =
      hybridTraceFromRows F nonce K (cut+1) 0 x gs rows := by
  apply List.ext_getElem
  · simp only [hybridTraceFromRows_length]
  · intro k hk₁ hk₂
    let i : Fin gs.length := ⟨k,by simpa only [hybridTraceFromRows_length] using hk₁⟩
    rw [hybridTraceFromRows_index_zero F nonce K cut x gs rows i,
      hybridTraceFromRows_index_zero F nonce K (cut+1) x gs rows i]
    funext r
    exact hybridTableAt_adjacent_only F nonce K x gs cut i (rows.getD k (fun _ _ => false)) r
      (electedKey_none_rows K x gs cut h i r)

theorem electedKey_spec {n : ℕ} (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate)
    (cut : ℕ) (hs : FixedTopology.WellScoped x.length gs) (w : ℕ) (side : Bool)
    (h : electedKey K x gs cut=some (w,side)) :
    w < x.length+gs.length ∧
    (FixedTopology.run x gs).getD w false ≠ side ∧
    (∀ (i : Fin gs.length) (r : Row), w=x.length+i.val → cellNumber i.val r < cut) := by
  by_cases hGate : cut/4<gs.length
  · let i : Fin gs.length := ⟨cut/4,hGate⟩
    let r := rowOfNumber cut
    let chosen := portKeyAt K gs i r (hiddenPortAt K x gs i r)
    unfold electedKey at h
    rw [dif_pos hGate] at h
    change (if r ≠ activeRowAt K x gs i then some chosen else none) = _ at h
    by_cases hr : r ≠ activeRowAt K x gs i
    · have he : chosen=(w,side) := by simpa only [if_pos hr,Option.some.injEq] using h
      have hi := (hiddenPortAt_spec K x gs i r hs hr).1
      change chosen.1 < x.length+i.val at hi
      have hFull := oracleTargetInvariant K x gs i r hs hr
      change (FixedTopology.run x gs).getD chosen.1 false ≠ chosen.2 ∧ _ at hFull
      have hw : chosen.1=w := congrArg Prod.fst he
      have hb : chosen.2=side := congrArg Prod.snd he
      have hI := i.isLt
      refine ⟨by omega,by simpa only [hw,hb] using hFull.1,?_⟩
      intro q row hEq
      have hEarlier := hFull.2 q row (hw.trans hEq)
      change cellNumber q.val row < cellNumber (cut/4) (rowOfNumber cut) at hEarlier
      simpa only [cellNumber_roundtrip] using hEarlier
    · simp [hr] at h
  · simp [electedKey,hGate] at h

end PPSLattice.GarbRows

end FILE_GarbMarkedCut

section FILE_GarbExponentialRates

open Filter Asymptotics
open scoped Topology
set_option autoImplicit false

namespace PPSLattice

theorem polynomial_eval_le_monomial (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range 1]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by simpa [Finset.mem_range] using hi))

/-- Polynomially many trials of a probability at most `2⁻λ` incur negligible loss. -/
theorem polynomial_times_inverse_pow_two_negligible (p : Polynomial ℕ) :
    NoisyOWMPC.Negligible (fun lam => ((p.eval lam : ℕ) : ℝ) * ((2 : ℝ) ^ lam)⁻¹) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro c hc
  let d := p.natDegree
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLittle := isLittleO_rpow_exp_pos_mul_atTop ((d : ℝ) + c) hlog
  have hScaled := hLittle.const_mul_left ((p.eval 1 : ℕ) : ℝ)
  have he := hScaled.eventuallyLE.filter_mono tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have hl1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlpos : (0 : ℝ) < lam := by exact_mod_cast (Nat.zero_lt_of_lt hl1)
  have hExp : Real.exp (Real.log 2 * (lam : ℝ)) = (2 : ℝ) ^ lam := by
    simpa only [Real.rpow_natCast] using (Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)
      (lam : ℝ)).symm
  have h := hN lam (le_trans (le_max_left _ _) hlam)
  change ‖((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ ((d : ℝ) + c)‖ ≤
    ‖Real.exp (Real.log 2 * (lam : ℝ))‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    hExp, Real.rpow_add hlpos, Real.rpow_natCast, ← mul_assoc] at h
  have hPower : 0 < (lam : ℝ) ^ c := Real.rpow_pos_of_pos hlpos c
  have hTwo : 0 < (2 : ℝ) ^ lam := by positivity
  rw [Real.rpow_neg hlpos.le, ← one_div]
  apply (le_div_iff₀ hPower).mpr
  change (((p.eval lam : ℕ) : ℝ) * ((2 : ℝ)^lam)⁻¹) * (lam : ℝ)^c ≤ 1
  rw [mul_right_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hTwo).mpr
  have hp : ((p.eval lam : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ d := by
    exact_mod_cast polynomial_eval_le_monomial p lam hl1
  simpa using (mul_le_mul_of_nonneg_right hp hPower.le).trans h

end PPSLattice

end FILE_GarbExponentialRates

section FILE_GarbReplaySecurity

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity Polynomial

namespace PPSLattice.GarbRows

private theorem negligible_add {a b : ℕ → ℝ} (ha : NoisyOWMPC.Negligible a)
    (hb : NoisyOWMPC.Negligible b) : NoisyOWMPC.Negligible (fun n => a n+b n) := by
  refine ⟨fun n => add_nonneg (ha.1 n) (hb.1 n),?_⟩
  intro c hc
  obtain ⟨N,hN⟩ := ha.2 (c+1) (by positivity)
  obtain ⟨M,hM⟩ := hb.2 (c+1) (by positivity)
  refine ⟨max (max N M) 2,fun n hn => ?_⟩
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (le_max_right (max N M) 2).trans hn
  have hnpos : (0:ℝ) < n := by linarith
  have hN' : N ≤ n := (le_max_left N M).trans ((le_max_left (max N M) 2).trans hn)
  have hM' : M ≤ n := (le_max_right N M).trans ((le_max_left (max N M) 2).trans hn)
  have hg : (n:ℝ)^(-(c+1)) = (n:ℝ)^(-c) / n := by
    rw [show -(c+1) = -c+(-1) by ring,Real.rpow_add hnpos,Real.rpow_neg_one,div_eq_mul_inv]
  have hh : (n:ℝ)^(-c)/n ≤ (n:ℝ)^(-c)/2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hn2
  have hA := hN n hN'
  have hB := hM n hM'
  rw [hg] at hA hB
  dsimp only
  linarith

def replayLoss (A : RestrictedDec.Adversary) (n : ℕ) : ℕ :=
  2^(cellBits A n)*2^(wireSideBits A n)

/-- Compose a natural-coefficient polynomial bound with a power bound for the input size.
The lower bound on the base absorbs all fixed coefficients into one exponent. -/
private theorem replayUniformPowBoundOfPolynomial {ι : Type*}
    (p : Polynomial ℕ) (inputSize outputSize base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, inputSize a ≤ base a ^ d)
    (houtput : ∀ a, outputSize a ≤ p.eval (inputSize a)) :
    ∃ c : ℕ, ∀ a, outputSize a ≤ base a ^ c := by
  classical
  refine ⟨p.eval 1 + d*p.natDegree, ?_⟩
  intro a
  have hcap (i : ℕ) (hi : i ∈ Finset.range (p.natDegree+1)) :
      inputSize a ^ i ≤ base a ^ (d*p.natDegree) := by
    calc
      _ ≤ (base a ^ d)^i := Nat.pow_le_pow_left (hinput a) i
      _ ≤ (base a ^ d)^p.natDegree :=
        Nat.pow_le_pow_right (Nat.pow_pos ((by decide : 0 < 2).trans_le (hbase a)))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := (pow_mul (base a) d p.natDegree).symm
  have hsum : (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have hcoeff : p.eval 1 ≤ base a ^ p.eval 1 :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hbase a) _)
  calc
    outputSize a ≤ p.eval (inputSize a) := houtput a
    _ = ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * inputSize a ^ i :=
      Polynomial.eval_eq_sum_range _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * base a ^ (d*p.natDegree) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hcap i hi)
    _ = p.eval 1 * base a ^ (d*p.natDegree) := by rw [←Finset.sum_mul,hsum]
    _ ≤ base a ^ p.eval 1 * base a ^ (d*p.natDegree) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := (pow_add _ _ _).symm


private theorem replayLoss_polyBounded (A : RestrictedDec.Adversary) :
    NoisyOWMPC.PolyBounded (replayLoss A) := by
  let C : ℕ[X] := 4*(A.p*(4*A.p+2)+(2*A.p+1)*A.p)
  let D : ℕ[X] := 2*(A.p+C)
  let B : ℕ[X] := (2*(C+1))*(2*(D+1))
  obtain ⟨d,hd⟩ := replayUniformPowBoundOfPolynomial B (fun n : ℕ => n)
    (fun n => B.eval n) (fun n => n+2) 1 (fun _ => by omega) (fun _ => by simp) (fun _ => le_rfl)
  refine ⟨d,fun n => le_trans ?_ (hd n)⟩
  have hC : C.eval n = cellCap (A.p.eval n) := by simp [C,cellCap]
  have hD : 2*(A.p.eval n+cellCap (A.p.eval n)/4) ≤ D.eval n := by
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.div_le_self _ _) _)).trans_eq
      (by simp [D,hC])
  have h₁ := HILLBridge.two_pow_size_le (cellCap (A.p.eval n))
  have h₂ := (HILLBridge.two_pow_size_le (2*(A.p.eval n+cellCap (A.p.eval n)/4))).trans
    (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hD))
  simpa [replayLoss,cellBits,wireSideBits,B,hC] using Nat.mul_le_mul h₁ h₂

noncomputable def nonceLoss (A : RestrictedDec.Adversary) (n : ℕ) : ℝ :=
  2*((A.p.eval n : ℕ) : ℝ)^2/(2:ℝ)^n

private theorem nonceLoss_negligible (A : RestrictedDec.Adversary) :
    NoisyOWMPC.Negligible (nonceLoss A) := by
  convert polynomial_times_inverse_pow_two_negligible (2*A.p^2) using 2 with n
  simp [nonceLoss,div_eq_mul_inv,mul_assoc]

noncomputable def oracleBias (F : PRFFamily) (B : RestrictedDec.Adversary) (n : ℕ) : ℝ :=
  ((UniformPRF.realGame F B n) true).toReal-((UniformPRF.idealGame B n) true).toReal

/-- The runtime and signed law required of the two concrete prequery replays.
The first uses the marked pad and the second samples the marked row afresh.
The loss is only for the nonce collision guard and the two dyadic guesses. -/
def HasAveragedReplay (F : PRFFamily) (A : RestrictedDec.Adversary) : Prop :=
  ∃ usePad freshRow : RestrictedDec.Adversary, usePad.Valid ∧ freshRow.Valid ∧
    ∀ n : ℕ, 1 ≤ n →
      |(((hybridGame F A n 0) true).toReal-((hybridGame F A n (2^(cellBits A n))) true).toReal) /
          (replayLoss A n : ℝ) -
          (oracleBias F usePad n-oracleBias F freshRow n)| ≤ nonceLoss A n

/-- Once the two explicit native oracle replays are verified, their signed
difference gives the mission game with the exact real and simulated endpoints. -/
theorem security_of_averaged_replay (F : PRFFamily) (hF : UniformPRF.Secure F)
    (A : RestrictedDec.Adversary) (h : HasAveragedReplay F A) :
    NoisyOWMPC.Negligible fun n => |(((publicScheme F).game A n) true).toReal - 1/2| := by
  obtain ⟨usePad,freshRow,huse,hfresh,hReplay⟩ := h
  have hU : NoisyOWMPC.Negligible (fun n => |oracleBias F usePad n|) := hF usePad huse
  have hR : NoisyOWMPC.Negligible (fun n => |oracleBias F freshRow n|) := hF freshRow hfresh
  have hsmall := HybridAverages.negligible_mul_of_polyBounded (replayLoss_polyBounded A)
    (negligible_add (nonceLoss_negligible A) (negligible_add hU hR))
  refine ⟨fun n => abs_nonneg _,?_⟩
  intro c hc
  obtain ⟨N,hN⟩ := hsmall.2 c hc
  refine ⟨max N 1,fun n hn => ?_⟩
  have hn₁ := (le_max_right N 1).trans hn
  apply le_trans _ (hN n ((le_max_left N 1).trans hn))
  have hCap : cellCap (A.p.eval n) ≤ 2^(cellBits A n) :=
    (Nat.lt_size_self _).le
  dsimp only
  rw [game_advantage_eq_hybrid F A n _ hCap]
  let d : ℝ := ((hybridGame F A n 0) true).toReal -
    ((hybridGame F A n (2^(cellBits A n))) true).toReal
  let m := (replayLoss A n : ℝ)
  have hM : 0 < m := by dsimp only [m,replayLoss]; positivity
  have hTri : |d/m| ≤ nonceLoss A n+(|oracleBias F usePad n|+|oracleBias F freshRow n|) := by
    calc
      |d/m| = |(d/m-(oracleBias F usePad n-oracleBias F freshRow n))+
          (oracleBias F usePad n-oracleBias F freshRow n)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (hReplay n hn₁) (by rw [sub_eq_add_neg]; simpa only [abs_neg] using abs_add_le (oracleBias F usePad n) (-(oracleBias F freshRow n)))
  rw [abs_div,abs_of_pos hM] at hTri
  have hBound := (div_le_iff₀ hM).mp hTri
  rw [mul_comm] at hBound
  rw [abs_sub_comm]
  change |d|/2 ≤ _
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans hBound

end PPSLattice.GarbRows

end FILE_GarbReplaySecurity

section FILE_GarbNativeNonceReservoirLite

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem nonceWords_poly : Poly (fun p : Str × ℕ × Str => nonceWords p.1 p.2.1 p.2.2) := by
  let input (p : (Str × ℕ × Str) × ℕ) : Str × ℕ × ℕ := (p.1.2.2,BeyondDS.decNat p.1.1,p.2)
  have hp : Poly input := by unfold input; fun_prop
  let chunk (p : Str × ℕ × ℕ) := (p.1.drop (p.2.1*p.2.2)).take p.2.1
  have hc : Poly chunk := by
    unfold chunk
    have hProd : Poly (fun p : Str × ℕ × ℕ => p.2.1*p.2.2) := Poly.comp Poly.nat_mul Poly.snd
    exact Poly.comp poly_take (Poly.pair (Poly.comp poly_drop (Poly.pair Poly.fst hProd)) (by fun_prop))
  have hb : Poly (fun p : Str × ℕ × Str => boundedRange p.2.2 p.2.1) :=
    Poly.comp (f:=fun p : Str × ℕ => boundedRange p.1 p.2) poly_boundedRange
      (show Poly (fun p : Str × ℕ × Str => (p.2.2,p.2.1)) from by fun_prop)
  exact Poly.list_map (f:=fun (p : Str × ℕ × Str) i => chunk (input (p,i)))
    (as:=fun p => boundedRange p.2.2 p.2.1) (Poly.comp (f:=chunk) hc hp) hb

end PPSLattice.GarbRows

end FILE_GarbNativeNonceReservoirLite

section FILE_GarbNativeNonceGuard

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

private def allWireBits (bits : List Bool) := bits.foldl (fun a b => a && b) true

private theorem allWireBits_eq (bits : List Bool) : allWireBits bits = bits.all id := by
  have h (l : List Bool) (a : Bool) : l.foldl (fun a b => a && b) a = (a && l.all id) := by
    induction l generalizing a with
    | nil => simp
    | cons b bs ih => simp [List.foldl_cons,ih,Bool.and_assoc]
  simp [allWireBits,h]

private theorem allWireBits_poly : Poly allWireBits := by
  let step := Poly.bool_and.program
  let scanner := step.listFoldLinear false 0 (fun a b => by
    change (encodeBool (a && b)).length ≤ (encodeBool a).length + _
    simp [encodeBool])
  have start : Poly (fun w : List Bool => (w,true)) := Poly.pair Poly.identity (Automatic.Poly.const true)
  exact ⟨start.program.comp scanner⟩

private theorem polyIndexedAll {α : Type} [Coding α] (f : α × ℕ → Bool) (hf : Poly f)
    (range : α → List ℕ) (hr : Poly range) : Poly (fun p => (range p).all (fun i => f (p,i))) := by
  have hm := Poly.list_map (f:=fun p i => f (p,i)) hf hr
  have h : Poly (fun p => allWireBits ((range p).map (fun i => f (p,i)))) :=
    Poly.comp (f:=allWireBits) allWireBits_poly hm
  simpa [allWireBits_eq,List.all_map,Function.comp_def] using h

private theorem comparePositions_poly : Poly comparePositions := by
  unfold comparePositions
  have hSamePos : Poly (fun q : List Str × ℕ × ℕ => decide (q.2.1=q.2.2)) :=
    Poly.nat_eq_comp (by fun_prop) (by fun_prop)
  have hLeft : Poly (fun q : List Str × ℕ × ℕ => q.1.getD q.2.1 []) :=
    Poly.list_getD_comp [] Poly.fst (by fun_prop)
  have hRight : Poly (fun q : List Str × ℕ × ℕ => q.1.getD q.2.2 []) :=
    Poly.list_getD_comp [] Poly.fst (by fun_prop)
  have hEq := Poly.comp (f:=fun p : Str × Str => decide (p.1 = p.2)) poly_sameWord (Poly.pair hLeft hRight)
  exact Poly.comp (f:=fun p : Bool × Bool => p.1 || p.2) ⟨PolyProgram.boolOr⟩
    (Poly.pair hSamePos (Poly.comp (f:=Bool.not) Poly.bool_not hEq))

@[fun_prop] theorem wireNodup_poly : Poly wireNodup := by
  unfold wireNodup
  let pair (x : (List Str × ℕ) × ℕ) := comparePositions (x.1.1,x.1.2,x.2)
  have hp : Poly pair := Poly.comp (f:=comparePositions) comparePositions_poly
    (show Poly (fun x : (List Str × ℕ) × ℕ => (x.1.1,x.1.2,x.2)) by fun_prop)
  have hRange : Poly (fun x : List Str × ℕ => List.range x.1.length) := Poly.comp (f:=fun xs : List Str => List.range xs.length) Poly.list_indices Poly.fst
  exact polyIndexedAll _ (polyIndexedAll pair hp _ hRange) _ Poly.list_indices

end PPSLattice.GarbRows

end FILE_GarbNativeNonceGuard

section FILE_PPTComposition

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem poly_nat_power (k : ℕ) : Poly (fun n : ℕ => n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (OAI.MetricKMedian.Binary.Automatic.Poly.const (1 : ℕ) : Poly (fun _ : ℕ => 1))
  | succ k ih =>
    simp only [pow_succ]
    exact Poly.comp Poly.nat_mul (Poly.pair ih Poly.identity)

@[fun_prop] theorem poly_eval_nat (p : Polynomial ℕ) : Poly (fun n : ℕ => p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp Poly.nat_add (Poly.pair hp hq)
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have pa : Poly (fun _ : ℕ => a) := OAI.MetricKMedian.Binary.Automatic.Poly.const a
    have h : Poly ((fun z : ℕ × ℕ => z.1 * z.2) ∘ (fun b : ℕ => (a, b ^ n))) :=
      Poly.comp (f := fun z : ℕ × ℕ => z.1 * z.2) (g := fun b : ℕ => (a, b ^ n))
        Poly.nat_mul (Poly.pair pa (poly_nat_power n))
    exact h

@[fun_prop] private theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

@[fun_prop] private theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] private theorem poly_take_apply {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).take (n w)) :=
  Poly.comp poly_take (Poly.pair hf hn)

@[fun_prop] private theorem poly_drop_apply {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).drop (n w)) :=
  Poly.comp poly_drop (Poly.pair hf hn)

@[fun_prop] private theorem poly_cons_apply {α β : Type} [Coding α] [Coding β]
    {f : α → β} {as : α → List β} (hf : Poly f) (has : Poly as) : Poly (fun w => f w :: as w) :=
  Poly.comp Poly.list_cons (Poly.pair hf has)

end PPSLattice.FiniteCoins

end FILE_PPTComposition

section FILE_GarbNativeAnnouncement

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

private theorem announceField_poly (i : ℕ) : Poly (announceField i) :=
  Poly.list_getD_comp [] poly_untup (Automatic.Poly.const i)

@[fun_prop] theorem canonicalAnnouncement_poly : Poly canonicalAnnouncement := by
  have h₀ := Poly.comp (f:=canonicalUnary) poly_canonicalUnary
    (Poly.comp (announceField_poly 0) (Poly.snd : Poly (Prod.snd : Str × Str → Str)))
  have h₁ := Poly.comp (f:=canonicalUnary) poly_canonicalUnary
    (Poly.comp (announceField_poly 1) (Poly.snd : Poly (Prod.snd : Str × Str → Str)))
  exact Poly.pair Poly.fst (Poly.pair h₀ h₁)

private theorem firstAnnouncementStep_poly (A : RestrictedDec.Adversary) (hA : Poly A.f) :
    Poly (firstAnnouncementStep A) := by
  unfold firstAnnouncementStep
  dsimp only
  have hc : Poly (fun p : Str × Str => A.p.eval (BeyondDS.decNat p.1)) :=
    Poly.comp (f:=A.p.eval) (FiniteCoins.poly_eval_nat A.p) (Poly.comp BeyondDS.poly_decNat Poly.fst)
  have hWire : Poly (fun p : Str × Str => [canonicalUnary p.1,[],BeyondDS.tup [],p.2.take (A.p.eval (BeyondDS.decNat p.1))]) := by
    let P := Str × Str
    have hT : Poly (fun p : P => p.2.take (A.p.eval (BeyondDS.decNat p.1))) := Poly.comp poly_take (Poly.pair Poly.snd hc)
    let const (w : Str) : Poly (fun (_ : P) => w) := Automatic.Poly.const w
    let prepend {f : P → Str} {g : P → List Str} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x :: g x) :=
      Poly.comp (f:=fun q : Str × List Str => q.1::q.2) Poly.list_cons (Poly.pair hf hg)
    exact prepend (Poly.comp (f:=canonicalUnary) poly_canonicalUnary Poly.fst)
      (prepend (const []) (prepend (const (BeyondDS.tup [])) (prepend hT (Automatic.Poly.const []))))
  have hy := Poly.comp (f:=A.f) hA (Poly.comp (f:=BeyondDS.tup) poly_tup hWire)
  exact Poly.pair (Poly.comp poly_take (Poly.pair (Poly.comp (announceField_poly 0) hy) hc))
    (Poly.comp poly_take (Poly.pair (Poly.comp (announceField_poly 1) hy) hc))

@[fun_prop] theorem prepareAnnouncement_poly (A : RestrictedDec.Adversary) (hA : Poly A.f) :
    Poly (prepareAnnouncement A) := Poly.comp (f:=canonicalAnnouncement) canonicalAnnouncement_poly (firstAnnouncementStep_poly A hA)

end PPSLattice.GarbRows

end FILE_GarbNativeAnnouncement

section FILE_GarbReplayCandidate

set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

@[fun_prop] theorem poly_tapeSlice :
    Poly (fun p : Str × ℕ × ℕ => tapeSlice p.1 p.2.1 p.2.2) := by
  unfold tapeSlice
  fun_prop

end PPSLattice.GarbRows

end FILE_GarbReplayCandidate

section FILE_GarbBatchAdversary

set_option autoImplicit false
set_option maxHeartbeats 1800000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

theorem batchAdversary_valid (prepare : Str × Str → Str × List Str) (finish : Str × Memo → Bool)
    (budget : Polynomial ℕ) (hp : Poly prepare) (hf : Poly finish) :
    (batchAdversary prepare finish budget).Valid :=
  NativeTupleMachines.raw_of_poly (poly_batchStep prepare hp finish hf)

end PPSLattice.UniformPRF

end FILE_GarbBatchAdversary

section FILE_GarbReplayCandidateRuntime

set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

theorem straightReplay_poly (machine prf : Str → Str)
    (hm : Poly machine) (hp : Poly prf) : Poly (straightReplay machine prf) := by
  obtain ⟨hi,hq,hc⟩ := poly_actualReplies prf hp
  let fs (p : Str × Memo) := BeyondDS.untup p.1
  have hFs : Poly fs := by unfold fs; fun_prop
  let ctx (p : Str × Memo) := BeyondDS.tup ((fs p).take 12 ++ [memoWord p.2] ++ (fs p).drop 13)
  have hMemo : Poly (fun p : Str × Memo => memoWord p.2) :=
    Poly.comp (f := memoWord) poly_memoWord (by fun_prop)
  let pre (p : Str × Memo) := (fs p).take 12
  let suff (p : Str × Memo) := (fs p).drop 13
  have hPre : Poly pre := Poly.comp
    (f := fun q : List Str × ℕ => q.1.take q.2) poly_take
    (Poly.pair hFs (OAI.MetricKMedian.Binary.Automatic.Poly.const 12))
  have hSuff : Poly suff := Poly.comp
    (f := fun q : List Str × ℕ => q.1.drop q.2) poly_drop
    (Poly.pair hFs (OAI.MetricKMedian.Binary.Automatic.Poly.const 13))
  have hCons : Poly (fun p : Str × Memo => memoWord p.2 :: suff p) :=
    Poly.comp (f := fun q : Str × List Str => q.1::q.2) Poly.list_cons (Poly.pair hMemo hSuff)
  have hAppend : Poly (fun p : Str × Memo => pre p ++ (memoWord p.2 :: suff p)) :=
    Poly.comp (f := fun q : List Str × List Str => q.1++q.2) Poly.list_append (Poly.pair hPre hCons)
  have hTup := Poly.comp (f := BeyondDS.tup) (by fun_prop) hAppend
  have hCtx : Poly ctx := by
    simpa only [ctx,pre,suff,List.append_assoc,List.singleton_append] using hTup
  let args (p : Str × Memo) : Str × ReactiveTape.State :=
    ((fs p).getD 14 [],((ctx p,(fs p).getD 13 [],(fs p).getD 17 []),
      (false,false,(fs p).getD 15 []),(fs p).getD 16 []))
  have hArgs : Poly args := by unfold args; fun_prop
  have hReady : Poly (fun p : Str × Memo => ((fs p).getD 18 []).head?.getD false) := by fun_prop
  let step := localReplayStep machine (actualReplies prf)
  have hStep : Poly step := poly_localReplayStep machine hm _ hi hq hc
  have hRun : Poly (fun p : Str × Memo => ReactiveTape.run step (args p)) :=
    Poly.comp (f := ReactiveTape.run step) (ReactiveTape.run_poly step hStep) hArgs
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and (Poly.pair hReady hRun)

@[fun_prop] theorem poly_tapeSlice_comp {α : Type} [Coding α] {r : α → Str} {i k : α → ℕ}
    (hr : Poly r) (hi : Poly i) (hk : Poly k) : Poly (fun p => tapeSlice (r p) (i p) (k p)) :=
  Poly.comp (f := fun p : Str × ℕ × ℕ => tapeSlice p.1 p.2.1 p.2.2) poly_tapeSlice
    (Poly.pair hr (Poly.pair hi hk))

private theorem cellCap_poly : Poly cellCap := by
  unfold cellCap
  fun_prop

theorem prepareReplay_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (fresh : Bool) : Poly (prepareReplay A fresh) := by
  let work (data : (Str × Str) × (Str × Str × Str)) : Str × List Str :=
    let p := data.1
    let nField := p.1
    let n := BeyondDS.decNat nField
    let r := p.2
    let budget := A.p.eval n
    let pWord := boundedReplicate r budget true ++ [false]
    let gates := cellCap budget / 4
    let ce := (cellCap budget).size
    let we := (2*(budget+gates)).size
    let cutWord := tapeSlice r budget ce
    let wireWord := tapeSlice r (budget+ce) we
    let guess := decBin wireWord
    let side := decide (guess%2=1)
    let poolOffset := budget+ce+we
    let pool := nonceWords nField budget (tapeSlice r poolOffset (n*budget))
    let setupOffset := poolOffset+n*budget
    let setupTape := tapeSlice r setupOffset ((2*n+1)*budget)
    let keyOffset := setupOffset+(2*n+1)*budget
    let keyTape := tapeSlice r keyOffset ((2*n+1)*gates)
    let rowOffset := keyOffset+(2*n+1)*gates
    let rowTape := tapeSlice r rowOffset (4*(n+1)*gates)
    let localOffset := rowOffset+4*(n+1)*gates
    let block := budget+1+(2*n+1)*gates
    let localTape := tapeSlice r localOffset ((budget+1)*block)
    let b := budget+gates+2
    let clockLen := 64*(n+2)*b*b*b
    let clock := r.take clockLen
    let announcement := data.2
    let sField := announcement.2.1
    let ellField := announcement.2.2
    let ready := decide (1 ≤ n) && decide (1 ≤ BeyondDS.decNat sField) &&
      decide (1 ≤ BeyondDS.decNat ellField) && wireNodup pool
    let initial := replayFrame (encNat 0) (encNat 0) [] announcement.1 nField
    let context := BeyondDS.tup [nField,pWord,sField,ellField,boundedReplicate r (guess/2) true ++ [false],
      [side],BeyondDS.tup pool,setupTape,keyTape,rowTape,cutWord,[fresh],[],clock,
      r.take (budget+1),initial,localTape,r.take block,[ready]]
    (context,if ready then batchRequests clock pool gates else [])
  let budget (data : (Str × Str) × (Str × Str × Str)) := A.p.eval (BeyondDS.decNat data.1.1)
  have hBudget : Poly budget := Poly.comp (f := A.p.eval) (FiniteCoins.poly_eval_nat A.p) (by fun_prop)
  have hCap : Poly (fun data : (Str × Str) × (Str × Str × Str) => cellCap (budget data)) :=
    Poly.comp (f := cellCap) cellCap_poly hBudget
  have hSize : Poly Nat.size := HILLBridge.poly_natSize
  have hWork : Poly work := by
    change Poly (fun data => work data)
    unfold work
    dsimp only
    fun_prop
  have hId : Poly (fun p : Str × Str => p) := by fun_prop
  exact Poly.comp (f := work) hWork (Poly.pair hId (prepareAnnouncement_poly A hA))

end PPSLattice.GarbRows

end FILE_GarbReplayCandidateRuntime

section FILE_GarbGuessAverage

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.GarbRows

open scoped ENNReal

noncomputable def markedTest {d : ℕ}
    (p : PMF (Bool × Option (Fin (2^d)))) : PMF Bool :=
  p.map fun a => a.1 && a.2.isSome

theorem guessedSlot_mass (d : ℕ) (p : PMF (Bool × Option (Fin (2^d)))) :
    guessedSlot p true = ((2^d : ℕ) : ℝ≥0∞)⁻¹ * markedTest p true := by
  have h (a : Bool × Option (Fin (2^d))) :
      ((PMF.uniformOfFintype (Fin (2^d))).map (fun i => a.1 && decide (a.2=some i))) true =
        ((2^d : ℕ) : ℝ≥0∞)⁻¹ *
          (if true = (a.1 && a.2.isSome) then 1 else 0) := by
    obtain ⟨ok,slot⟩ := a
    cases ok <;> cases slot with
    | none => simp [PMF.map_apply]
    | some j => simp [PMF.map_apply,tsum_fintype,eq_comm]
  unfold guessedSlot
  change (((PMF.uniformOfFintype (Fin (2^d))).bind fun i =>
    p.bind fun a => PMF.pure (a.1 && decide (a.2=some i))) true) = _
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin (2^d))) p]
  change ((p.bind fun a =>
    (PMF.uniformOfFintype (Fin (2^d))).map (fun i => a.1 && decide (a.2=some i))) true) = _
  rw [PMF.bind_apply,markedTest,PMF.map_apply,← ENNReal.tsum_mul_left]
  simp only [h]
  congr 1
  funext a
  split <;> simp [mul_comm]

/-- Uniformly guessing one independently selected key slot incurs exactly
the cardinality of the guess space, even if the selected slot is adaptive. -/
theorem guessedSlot_real (d : ℕ) (p : PMF (Bool × Option (Fin (2^d)))) :
    (guessedSlot p true).toReal = (markedTest p true).toReal / ((2^d : ℕ) : ℝ) := by
  rw [guessedSlot_mass,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv,mul_comm]

/-- The untouched outcomes cancel in a signed adjacent-game difference. -/
theorem guessedSlot_gap (d : ℕ) (p q : PMF (Bool × Option (Fin (2^d))))
    (h : (p.map (fun a => a.1 && a.2.isNone)) true =
      (q.map (fun a => a.1 && a.2.isNone)) true) :
    (guessedSlot p true).toReal-(guessedSlot q true).toReal =
      (((p.map Prod.fst) true).toReal-((q.map Prod.fst) true).toReal)/((2^d : ℕ) : ℝ) := by
  have he (r : PMF (Bool × Option (Fin (2^d)))) :
      ((r.map Prod.fst) true).toReal = (markedTest r true).toReal +
        ((r.map (fun a => a.1 && a.2.isNone)) true).toReal := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    congr 1
    simp only [markedTest,PMF.map_apply,← ENNReal.tsum_add]
    congr 1
    funext a
    obtain ⟨a,b⟩ := a
    cases a <;> cases b <;> simp
  rw [guessedSlot_real,guessedSlot_real,he p,he q,h,← sub_div]
  congr 1
  ring

/-- The signed differences of the two randomized adjacent tests telescope
after the independent cell guess, without relying on an advantageous index. -/
theorem average_cells_gap (cutBits slotBits : ℕ) (games : ℕ → PMF Bool)
    (test₀ test₁ : Fin (2^cutBits) → PMF Bool)
    (h : ∀ i : Fin (2^cutBits), (test₀ i true).toReal-(test₁ i true).toReal =
      ((games i.val true).toReal-(games (i.val+1) true).toReal)/((2^slotBits : ℕ) : ℝ)) :
    (((PMF.uniformOfFintype (Fin (2^cutBits))).bind test₀) true).toReal -
      (((PMF.uniformOfFintype (Fin (2^cutBits))).bind test₁) true).toReal =
        ((games 0 true).toReal-(games (2^cutBits) true).toReal)/
          (((2^cutBits : ℕ) : ℝ)*((2^slotBits : ℕ) : ℝ)) := by
  classical
  have hTel (f : ℕ → ℝ) (m : ℕ) : (∑ i ∈ Finset.range m, (f i-f (i+1))) = f 0-f m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; ring
  rw [HILLBridge.uniformFin_bind_mass,HILLBridge.uniformFin_bind_mass,← sub_div,
    ← Finset.sum_sub_distrib]
  simp_rw [h,div_eq_mul_inv]
  rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun i =>
    (games i true).toReal-(games (i+1) true).toReal),hTel]
  ring

end PPSLattice.GarbRows

end FILE_GarbGuessAverage

section FILE_GarbMarkedGame

set_option autoImplicit false
set_option maxHeartbeats 8000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem beforeChallenge_support (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (tape : List (Label n)) (ph : ℕ) (x st input : Str)
    (hx : ph=1 → x.length=ell) (q : ChallengeStop n)
    (h : Sum.inr q ∈ (beforeChallenge F A n s ell raw tape ph x st input).support) :
    q.input.length=ell ∧ circSize q.circuit ≤ s ∧ q.circuit.outs.length ≤ A.p.eval n := by
  have hb := fallbackBefore_not_request q
  induction tape generalizing ph x st input with
  | nil => exact (hb h).elim
  | cons nonce tape ih =>
    rw [beforeChallenge] at h
    obtain ⟨r,hr,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    cases hm' : decGMove r.2 with
    | query C =>
      cases C with
      | none => exact ih _ _ _ _ hx (by simpa only [hm'] using hm)
      | some C =>
        by_cases hC : circSize C ≤ s
        · simp only [hm',if_pos hC] at hm
          obtain ⟨w,_,hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
          exact ih _ _ _ _ hx hw
        · exact ih _ _ _ _ hx (by simpa only [hm',if_neg hC] using hm)
    | input x' =>
      by_cases hk : ph=0 ∧ x'.length=ell
      · exact ih _ _ _ _ (fun _ => hk.2) (by simpa only [hm',if_pos hk] using hm)
      · exact (hb (by simpa only [hm',if_neg hk] using hm)).elim
    | circ C =>
      cases C with
      | none => exact (hb (by simpa only [hm'] using hm)).elim
      | some C =>
        by_cases hC : ph=1 ∧ circSize C ≤ s
        · simp only [hm',if_pos hC,PMF.support_pure,Set.mem_singleton_iff] at hm
          obtain rfl := Sum.inr.inj hm
          exact ⟨hx hC.1,hC.2,(challenge_outputs_le _ _ hm').trans
            (activate_move_bound A n st input r hr).2⟩
        · exact (hb (by simpa only [hm',if_neg hC] using hm)).elim
    | guess b =>
      by_cases hp : ph=2
      · simp [hm',hp] at hm
      · exact (hb (by simpa only [hm',if_neg hp] using hm)).elim

private theorem encodeMarkedSlot_some (b : ℕ) (w : ℕ × Bool) (h : wireSideRank w < 2^b) :
    encodeMarkedSlot b (some w) = some ⟨wireSideRank w,h⟩ := by
  simp [encodeMarkedSlot,h]

theorem finishMarked_forget (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut phaseCut bits : ℕ) (c : Bool ⊕ ChallengeStop n) :
    (finishMarked F A n s ell raw cut phaseCut bits c).map Prod.fst =
      finishChallenge F A n s ell raw phaseCut c := by
  cases c with
  | inl b => simp [finishMarked,finishChallenge,PMF.pure_map]
  | inr c =>
    simp only [finishMarked,finishChallenge,tapeChallenge,PMF.map_bind,PMF.map_comp,Function.comp_def,
      List.append_assoc]
    simp only [show (fun b : Bool => b) = id from rfl,PMF.map_id,PMF.bind_bind,PMF.bind_map,Function.comp_def]

/-- Paths where the cut does not mark a row have identical adjacent-game
behavior. Slot padding cannot discard a real marked row. -/
theorem finishMarked_unmarked_eq (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut bits : ℕ) (c : Bool ⊕ ChallengeStop n)
    (hScope : ∀ q, c=.inr q →
      FixedTopology.WellScoped q.input.length (FixedTopology.compile ell s q.circuit).1)
    (hCap : ∀ q, c=.inr q →
      2*(q.input.length+(FixedTopology.compile ell s q.circuit).1.length) ≤ 2^bits) :
    (finishMarked F A n s ell raw cut cut bits c).map (fun a => a.1 && a.2.isNone) =
      (finishMarked F A n s ell raw cut (cut+1) bits c).map (fun a => a.1 && a.2.isNone) := by
  cases c with
  | inl b => rfl
  | inr c =>
    let gs := FixedTopology.compile ell s c.circuit
    simp only [finishMarked,PMF.map_bind,PMF.map_comp,Function.comp_def]
    congr 1
    funext keys
    let K := fullKey n ell raw keys
    have hs := hScope c rfl
    have hc := hCap c rfl
    change 2*(c.input.length+gs.1.length) ≤ 2^bits at hc
    cases he : electedKey K c.input gs.1 cut with
    | none =>
      have ht := hybridTrace_unchanged_when_unmarked (F n) (List.ofFn c.nonce) K c.input gs.1 cut
      congr 1
      funext rand
      rw [ht _ he]
    | some pair =>
      obtain ⟨wire,side⟩ := pair
      have hw := (electedKey_spec K c.input gs.1 cut hs wire side he).1
      have hb : side.toNat ≤ 1 := by cases side <;> decide
      have hRank : wireSideRank (wire,side) < 2^bits := by change 2*wire+side.toNat < 2^bits; omega
      have hMark := encodeMarkedSlot_some bits (wire,side) hRank
      simp only [hMark,Option.isNone_some,Bool.and_false]
      simp only [show (fun _ : Bool => false) = Function.const _ false from rfl,
        PMF.map_const,PMF.bind_const]

theorem guardedMarkedGame_forget (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut phaseCut : ℕ) :
    (guardedMarkedGame F A n cut phaseCut).map Prod.fst = guardedGame F A n phaseCut := by
  unfold guardedMarkedGame guardedGame
  rw [PMF.map_bind]
  congr 1
  funext r
  dsimp only
  split
  · rw [PMF.map_bind]
    congr 1
    funext raw
    rw [PMF.map_bind]
    congr 1
    funext tape
    split
    · simp only [PMF.map_bind,finishMarked_forget,replayNonceTape_split]
    · simp only [PMF.pure_map]
  · simp only [PMF.map_comp,Function.comp_def]
    exact PMF.map_id _

/-- Routes for inactive cells beyond the chosen circuit and already active
rows have no contribution to the signed average. -/
theorem guardedMarkedGame_unmarked_eq (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut : ℕ) :
    ((guardedMarkedGame F A n cut cut).map (fun a => a.1 && a.2.isNone)) =
      ((guardedMarkedGame F A n cut (cut+1)).map (fun a => a.1 && a.2.isNone)) := by
  unfold guardedMarkedGame
  simp only [PMF.map_bind]
  apply bind_congr_support
  intro r hr
  split
  · rename_i hValid
    let s := BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 [])
    let ell := BeyondDS.decNat ((BeyondDS.untup r.2).getD 1 [])
    have hR := (activate_move_bound A n [] (BeyondDS.tup []) r hr).2
    have hS : s ≤ A.p.eval n := (public_params_bound r.2 0).trans hR
    have hE : ell ≤ A.p.eval n := (public_params_bound r.2 1).trans hR
    simp only [PMF.map_bind]
    apply congrArg (PMF.bind ((publicScheme F).setup n s ell))
    funext raw
    apply congrArg (PMF.bind (nonceSupply n (A.p.eval n)))
    funext tape
    by_cases hN : tape.Nodup
    · simp only [if_pos hN,PMF.map_bind]
      apply bind_congr_support
      intro out hOut
      apply finishMarked_unmarked_eq
      · intro q hq
        rw [hq] at hOut
        have hX := (beforeChallenge_support F A n s ell raw tape 0 [] r.1 (encNat n)
          (by simp) q hOut).1
        rw [hX]
        exact (FixedTopology.compile_wellScoped _ _ q.circuit hValid.2).1
      · intro q hq
        rw [hq] at hOut
        obtain ⟨hX,_,hm⟩ := beforeChallenge_support F A n s ell raw tape 0 [] r.1 (encNat n)
          (by simp) q hOut
        have hg := compile_cells_le s ell _ q.circuit hS hE hm
        have hGate : (FixedTopology.compile ell s q.circuit).1.length ≤ cellCap (A.p.eval n)/4 := by omega
        rw [hX]
        exact (Nat.mul_le_mul_left 2 (Nat.add_le_add hE hGate)).trans (Nat.lt_size_self _).le
    · simp only [if_neg hN]
  · rfl

theorem guardedGuessedSlot_adjacent (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut : ℕ) :
    (guessedSlot (guardedMarkedGame F A n cut cut) true).toReal -
       (guessedSlot (guardedMarkedGame F A n cut (cut+1)) true).toReal =
      ((guardedGame F A n cut true).toReal-(guardedGame F A n (cut+1) true).toReal) /
        ((2^(wireSideBits A n) : ℕ) : ℝ) := by
  have h := congrArg (fun p : PMF Bool => p true) (guardedMarkedGame_unmarked_eq F A n cut)
  rw [guessedSlot_gap _ _ _ h,guardedMarkedGame_forget,guardedMarkedGame_forget]

end PPSLattice.GarbRows

end FILE_GarbMarkedGame

section FILE_GarbReplayAssembly

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity
open scoped ENNReal

namespace PPSLattice.GarbRows

theorem averagedMarkedGame_gap (F : PRFFamily) (A : RestrictedDec.Adversary) (n : ℕ) :
    ((averagedMarkedGame F A n false) true).toReal-
      ((averagedMarkedGame F A n true) true).toReal =
    (((guardedGame F A n 0) true).toReal-
       ((guardedGame F A n (2^(cellBits A n))) true).toReal)/(replayLoss A n : ℝ) := by
  unfold averagedMarkedGame replayLoss
  simp only [Nat.cast_mul,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
  exact average_cells_gap (cellBits A n) (wireSideBits A n) (guardedGame F A n) _ _
    (fun i => guardedGuessedSlot_adjacent F A n i.val)

private theorem guardedRealError (F : PRFFamily) (A : RestrictedDec.Adversary) (n cut : ℕ) :
    |((guardedGame F A n cut) true).toReal-((hybridGame F A n cut) true).toReal| ≤
      ((A.p.eval n : ℕ) : ℝ)^2/(2:ℝ)^n := by
  let p := guardedGame F A n cut
  let q := hybridGame F A n cut
  let e : ℝ≥0∞ := ((A.p.eval n : ℕ) : ℝ≥0∞)^2/(2:ℝ≥0∞)^n
  have h := (guardedGame_approx F A n cut {true})
  simp only [PMF.toOuterMeasure_apply_singleton] at h
  change p true ≤ q true+e ∧ q true ≤ p true+e at h
  have he : e ≠ ⊤ := ENNReal.div_ne_top (by simp) (by positivity)
  have h₁ := (ENNReal.toReal_le_toReal (p.apply_ne_top true)
    (ENNReal.add_ne_top.mpr ⟨q.apply_ne_top true,he⟩)).mpr h.1
  have h₂ := (ENNReal.toReal_le_toReal (q.apply_ne_top true)
    (ENNReal.add_ne_top.mpr ⟨p.apply_ne_top true,he⟩)).mpr h.2
  rw [ENNReal.toReal_add (q.apply_ne_top true) he] at h₁
  rw [ENNReal.toReal_add (p.apply_ne_top true) he] at h₂
  change |(p true).toReal-(q true).toReal| ≤ _
  have hr : e.toReal = ((A.p.eval n : ℕ) : ℝ)^2/(2:ℝ)^n := by simp [e]
  rw [← hr,abs_le]
  constructor <;> linarith

/-- The two replay identities, proved separately for the actual PRF and the
lazy random-function oracle, imply the exact quantitative game certificate. -/
theorem averagedReplay_of_exact_games (F : PRFFamily) (A usePad freshRow : RestrictedDec.Adversary)
    (hUse : usePad.Valid) (hFresh : freshRow.Valid)
    (hReal₀ : ∀ n, 1 ≤ n → UniformPRF.realGame F usePad n=averagedMarkedGame F A n false)
    (hReal₁ : ∀ n, 1 ≤ n → UniformPRF.realGame F freshRow n=averagedMarkedGame F A n true)
    (hIdeal : ∀ n, 1 ≤ n → UniformPRF.idealGame usePad n=UniformPRF.idealGame freshRow n) :
    HasAveragedReplay F A := by
  refine ⟨usePad,freshRow,hUse,hFresh,fun n hn => ?_⟩
  let cap := 2^(cellBits A n)
  let m := (replayLoss A n : ℝ)
  let p (i : ℕ) := ((hybridGame F A n i) true).toReal
  let q (i : ℕ) := ((guardedGame F A n i) true).toReal
  let e := ((A.p.eval n : ℕ) : ℝ)^2/(2:ℝ)^n
  have hm : 1 ≤ m := by
    have hM : 0<replayLoss A n := by unfold replayLoss; positivity
    have hOne : 1 ≤ replayLoss A n := hM
    change (1 : ℝ) ≤ (replayLoss A n : ℝ)
    exact_mod_cast hOne
  have hGap : oracleBias F usePad n-oracleBias F freshRow n=(q 0-q cap)/m := by
    unfold oracleBias
    rw [hIdeal n hn,hReal₀ n hn,hReal₁ n hn]
    have h := averagedMarkedGame_gap F A n
    change _ = (q 0-q cap)/m at h
    linarith
  unfold nonceLoss
  change |(p 0-p cap)/m-(oracleBias F usePad n-oracleBias F freshRow n)| ≤ _
  rw [hGap]
  have hReorder : (p 0-p cap)/m-(q 0-q cap)/m = ((p 0-q 0)+(q cap-p cap))/m := by ring
  rw [hReorder,abs_div,abs_of_nonneg (by linarith : 0 ≤ m)]
  apply (div_le_self (abs_nonneg _) hm).trans
  have h₀ : |p 0-q 0| ≤ e := by rw [abs_sub_comm]; exact guardedRealError F A n 0
  have h₁ : |q cap-p cap| ≤ e := guardedRealError F A n cap
  calc
    _ ≤ |p 0-q 0|+|q cap-p cap| := abs_add_le _ _
    _ ≤ 2*e := by linarith
    _ = _ := by dsimp only [e]; ring

end PPSLattice.GarbRows

end FILE_GarbReplayAssembly

section FILE_GarbFinalReplayAssembly

open QAlgorithms.Complexity PPSLattice OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.GarbRows

open UniformPRF

theorem replayDistinguisher_valid (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (hF : Poly (prfWord F)) (hA : A.Valid) :
    (replayDistinguisher F A fresh).Valid := by
  have hp : Poly A.f := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hA
  exact batchAdversary_valid _ _ _ (prepareReplay_poly A hp fresh) (straightReplay_poly _ _ hp hF)

theorem pointAndPermuteGarb_of_exact_real_replay (F : PRFFamily)
    (hTime : Poly (prfWord F)) (hSecure : UniformPRF.Secure F)
    (hReal : ∀ (A : RestrictedDec.Adversary) (fresh : Bool) (n : ℕ), 1 ≤ n →
      UniformPRF.realGame F (replayDistinguisher F A fresh) n = averagedMarkedGame F A n fresh) :
    ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible (fun n => |(((publicScheme F).game A n) true).toReal - 1 / 2|) := by
  intro A hA
  apply security_of_averaged_replay F hSecure A
  apply averagedReplay_of_exact_games F A (replayDistinguisher F A false) (replayDistinguisher F A true)
    (replayDistinguisher_valid F A false hTime hA) (replayDistinguisher_valid F A true hTime hA)
  · exact hReal A false
  · exact hReal A true
  · exact prepareReplay_ideal_exact F A

end PPSLattice.GarbRows

end FILE_GarbFinalReplayAssembly

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice OAI.MetricKMedian.Binary.Automatic
theorem solution (F : GarbRows.PRFFamily)
    (hPoly : Poly (fun w : Str => List.ofFn
      (F (BeyondDS.decNat ((BeyondDS.untup w).getD 0 []))
        (GarbRows.readLabel (BeyondDS.decNat ((BeyondDS.untup w).getD 0 [])) ((BeyondDS.untup w).getD 1 []))
        ((BeyondDS.untup w).getD 2 [])))) (hSecure : UniformPRF.Secure F) :
    ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible
      (fun n => |(((GarbRows.publicScheme F).game A n) true).toReal - 1 / 2|) := by
  exact PPSLattice.GarbRows.pointAndPermuteGarb_of_exact_real_replay F hPoly hSecure
    (PPSLattice.GarbRows.prepareReplay_real_exact F)
