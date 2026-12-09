-- Prove2me | solution 1 for PPSLattice.pointAndPermuteGarb_isBlind_of_security
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:19:19.953569+00:00
-- url     : https://prove2.me/submissions/b79f9c11-c9db-4db9-a837-f113ba25625e

import Definitions.hex_42.hex_0d.Def_PPSLattice_PointAndPermuteGarb

set_option autoImplicit false
set_option maxHeartbeats 700000
open QAlgorithms.Complexity

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] private theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] private theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice.UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
private theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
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
private theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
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

end PPSLattice.UniformCoins

open PPSLattice.UniformCoins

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

theorem compileGates_size (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ))) :
    (compileGates base ws gs).1.length ≤ (2*(ws.length+gs.length+1)+1)*gs.length := by
  induction gs generalizing base ws with
  | nil => simp [compileGates]
  | cons g gs ih =>
    let k := nextWire base ws
    let cap := 2*(ws.length+(g::gs).length+1)+1
    have hcap : 2*((ws++[k]).length+gs.length+1)+1 = cap := by
      simp only [List.length_append, List.length_cons, List.length_nil, cap]
      omega
    have htail := ih (k+1) (ws++[k])
    rw [hcap] at htail
    have hstep : (compileGate base ws g).length ≤ cap := by
      simp only [length_compileGate, cap]
      omega
    change ((compileGate base ws g) ++ (compileGates (k+1) (ws++[k]) gs).1).length ≤
      cap*(g::gs).length
    simp only [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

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

theorem compile_size (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (compile ell s C).1.length ≤ (2*(ell+s+1)+1)*s + (ell+s+1)*C.outs.length := by
  let g := compileGates ell (List.range ell) (padded s C.gates)
  have hg : g.1.length ≤ (2*(ell+s+1)+1)*s := by
    simpa [g] using compileGates_size ell (List.range ell) (padded s C.gates)
  change (g.1 ++ (compileOutputs (ell+g.1.length) g.2 C.outs).1).length ≤ _
  simp only [List.length_append, compileOutputs_size]
  have hlen : g.2.length = ell+s := by simp [g]
  rw [hlen]
  exact Nat.add_le_add_right hg _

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

theorem decodeOutputWidth_garbledLength (lam ell s m : ℕ) :
    decodeOutputWidth lam ell s (garbledLength lam ell s m) = m := by
  have h : garbledLength lam ell s m =
      (lam+4*(lam+1)*baseGateCount ell s) + m*(4*(lam+1)*(ell+s+1)+1) := by
    simp only [garbledLength]
    ring
  rw [decodeOutputWidth, h, Nat.add_sub_cancel_left, Nat.mul_div_cancel]
  omega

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

namespace PPSLattice.GarbRows

theorem padAddress_inj {a b : Str} {g h : ℕ} {r s : Row} {p q : Bool}
    (e : padAddress a g r p = padAddress b h s q) : a = b ∧ g = h ∧ r = s ∧ p = q := by
  have z := congrArg BeyondDS.untup e
  have harg : a = b ∧ encNat g = encNat h ∧ r.1 = s.1 ∧ r.2 = s.2 ∧ p = q := by
    simpa [padAddress] using z
  obtain ⟨rfl, hg, hfst, hsnd, rfl⟩ := harg
  have hg' : g = h := by simpa using congrArg BeyondDS.decNat hg
  exact ⟨rfl,hg', Prod.ext hfst hsnd,rfl⟩

theorem xorLabel_cancel {n : ℕ} (a b : Label n) : xorLabel (xorLabel a b) b = a := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [xorLabel,ha,hb]

def xorEquiv {n : ℕ} (mask : Label n) : Label n ≃ Label n where
  toFun a := xorLabel a mask
  invFun a := xorLabel a mask
  left_inv a := xorLabel_cancel a mask
  right_inv a := xorLabel_cancel a mask

/-- The gate row addressed by the input labels decrypts exactly to the output label,
regardless of the choice of pad function. -/
theorem decrypt_row {n : ℕ} (label pad₁ pad₂ : Label n) :
    xorLabel (xorLabel (xorLabel (xorLabel label pad₁) pad₂) pad₂) pad₁ = label := by
  rw [xorLabel_cancel, xorLabel_cancel]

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

/-- Given the nonce and any earlier labels, the simulator's next gate table is exactly
uniform. A fresh output label supplies the randomness in the selected row. -/
theorem uniform_fill {n : ℕ} (r : Row) (mask : Label n) :
    ((PMF.uniformOfFintype (Label n)).bind fun u =>
      (PMF.uniformOfFintype ({q : Row // q ≠ r} → Label n)).map (fill r mask u)) =
      PMF.uniformOfFintype (Table n) := by
  have he := UniformCoins.map_equiv (fillEquiv r mask)
  rw [← UniformCoins.prod, PMF.map_bind] at he
  simp_rw [PMF.map_comp] at he
  exact he

/-- The output decoder mask contributes no information when the requested output
is independently uniform. -/
theorem uniform_decodeMask {m : ℕ} (mask : Label m) :
    (PMF.uniformOfFintype (Label m)).map (fun y => xorLabel y mask) =
      PMF.uniformOfFintype (Label m) :=
  UniformCoins.map_equiv (xorEquiv mask)

/-- Exact multi-gate blindness. The reachable row and mask may depend arbitrarily on
the earlier selected labels, including the fixed key and nonce in the initial state. -/
theorem blindTrace_eq_uniform {σ : Type} {n m : ℕ} (last : σ → Label m)
    (gs : List (SimGate σ n)) (state : σ) :
    blindTrace last gs state = uniformTrace n m gs.length := by
  induction gs generalizing state with
  | nil =>
    simp only [blindTrace, List.length_nil, uniformTrace]
    rw [show (fun y : Label m => ([],xorLabel y (last state))) =
      (fun z : Label m => (([] : List (Table n)),z)) ∘ (fun y => xorLabel y (last state)) from rfl,
      ← PMF.map_comp, uniform_decodeMask]
  | cons g gs ih =>
    have he := uniform_fill (g.row state) (g.mask state)
    simp only [blindTrace, ih, List.length_cons, uniformTrace]
    rw [← he, PMF.bind_bind]
    congr 1
    funext u
    simp [PMF.map, PMF.bind_bind]

@[simp] theorem wireLabel_seed {n : ℕ} (K : WireKeys n) (b : Bool) :
    seed (wireLabel K b) = K.key b := by
  funext i
  simp [seed, wireLabel]

@[simp] theorem wireLabel_color {n : ℕ} (K : WireKeys n) (b : Bool) :
    color (wireLabel K b) = xor b K.flip := by simp [color, wireLabel]

private theorem cancel_color (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> decide

theorem evalTable_realTable {n : ℕ} (F : PRFFunction n) (nonce : Str) (number : ℕ)
    (L R O : WireKeys n) (f : Bool → Bool → Bool) (a b : Bool) :
    evalTable F nonce number (realTable F nonce number L R O f) (wireLabel L a) (wireLabel R b)
      = wireLabel O (f a b) := by
  simp [evalTable, realTable, row, xorLabel_cancel]

@[simp] theorem tapeLabels_getD {n : ℕ} (K : ℕ → WireKeys n) (w : Str) (i : ℕ)
    (hi : i < w.length) :
    (tapeLabels K w).getD i (fun _ => false) = wireLabel (K i) (w.getD i false) := by
  simp [tapeLabels, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem tapeLabels_step {n : ℕ} (K : ℕ → WireKeys n) (w : Str) (g : FixedTopology.Gate) :
    tapeLabels K (FixedTopology.step w g) =
      tapeLabels K w ++ [wireLabel (K w.length) (g.table (w.getD g.left false) (w.getD g.right false))] := by
  simp [tapeLabels, FixedTopology.step, List.mapIdx_append]

/-- Perfect label-level correctness through every gate in a well-scoped topology.
The computation works for every choice of keys, masks, and nonce. -/
theorem evalTables_realTables {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (number : ℕ) (K : ℕ → WireKeys n) (w : Str) (gs : List FixedTopology.Gate)
    (h : FixedTopology.WellScoped w.length gs) :
    evalTables F nonce number (FixedTopology.shape gs) (realTables F nonce number w.length K gs)
      (tapeLabels K w) = tapeLabels K (FixedTopology.run w gs) := by
  induction gs generalizing number w with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hl,hr,ht⟩ := h
    simp only [FixedTopology.shape, List.map_cons, realTables, evalTables, tapeLabels_getD K w _ hl,
      tapeLabels_getD K w _ hr, evalTable_realTable, ← tapeLabels_step, FixedTopology.run_cons]
    simpa only [FixedTopology.step_length, FixedTopology.shape] using
      ih (number+1) (FixedTopology.step w g) (by simpa using ht)

/-- The wire's permutation bit decodes its clear Boolean output. -/
theorem evalOutputs_realOutputMasks {n : ℕ} (K : ℕ → WireKeys n) (w : Str)
    (outs : List ℕ) (h : ∀ j ∈ outs, j < w.length) :
    evalOutputs (tapeLabels K w) outs (realOutputMasks K outs) = FixedTopology.read w outs := by
  induction outs with
  | nil => rfl
  | cons j js ih =>
    have hj := h j (by simp)
    have hjs : ∀ a ∈ js, a < w.length := fun a ha => h a (by simp [ha])
    change xor (color ((tapeLabels K w).getD j (fun _ => false))) (K j).flip ::
      evalOutputs (tapeLabels K w) js (realOutputMasks K js) =
      w.getD j false :: FixedTopology.read w js
    rw [tapeLabels_getD K w j hj, wireLabel_color, cancel_color, ih hjs]

/-- The full decoded output of the compiled point-and-permute circuit is exactly the
mission's NAND circuit evaluator. The evaluator uses the public topology only. -/
theorem real_compiled_eval {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (ell s : ℕ) (C : RestrictedDec.Circuit) (x : Str)
    (hx : x.length = ell) (he : 0 < ell) (hsize : circSize C ≤ s) :
    let c := FixedTopology.compile ell s C
    let t := publicTopology ell s C.outs.length
    evalOutputs (evalTables F nonce 0 t.1 (realTables F nonce 0 ell K c.1)
      (tapeLabels K x)) t.2 (realOutputMasks K c.2) = C.eval x := by
  let c := FixedTopology.compile ell s C
  let t := publicTopology ell s C.outs.length
  have hsame : FixedTopology.sameTopology c = t :=
    FixedTopology.compile_sameTopology ell s C ⟨[],List.replicate C.outs.length 0⟩ (by simp)
  obtain ⟨hsc, hout⟩ := FixedTopology.compile_wellScoped ell s C he
  have hgate : t.1 = FixedTopology.shape c.1 := congrArg Prod.fst hsame.symm
  have hidx : t.2 = c.2 := congrArg Prod.snd hsame.symm
  change evalOutputs (evalTables F nonce 0 t.1 (realTables F nonce 0 ell K c.1)
      (tapeLabels K x)) t.2 (realOutputMasks K c.2) = C.eval x
  rw [hgate, hidx, ← hx, evalTables_realTables F nonce 0 K x c.1 (hx.symm ▸ hsc)]
  rw [evalOutputs_realOutputMasks K _ c.2 (fun j hj => by
    simpa [hx] using hout j hj)]
  exact FixedTopology.compile_eval ell s C x hx hsize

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

theorem uniformTrace_encode (n m size : ℕ) :
    (uniformTrace n m size).map encodeTrace = AvgPHETH.uniformDist (4*n*size+m) := by
  induction size with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    simp [uniformTrace, encodeTrace, AvgPHETH.uniformDist, PMF.map_comp, Function.comp_def]
  | succ size ih =>
    rw [uniformTrace, PMF.map_bind]
    simp only [PMF.map_comp]
    have he (t : Table n) :
        encodeTrace ∘ (fun b : List (Table n) × Label m => (t :: b.1,b.2)) =
          (fun v : Str => tableWord t ++ v) ∘ encodeTrace := by
      funext b
      simp [encodeTrace, List.append_assoc]
    simp only [he, ← PMF.map_comp, ih]
    rw [show 4*n*(size+1)+m = 4*n+(4*n*size+m) by ring,
      ← uniformDist_bind_append (4*n) (4*n*size+m), ← uniform_tableWord n]
    simp [PMF.map, PMF.bind_bind]

/-- Include the independently uniform nonce in the exact bitstring blindness law.
The arbitrary state may include the nonce and all selected input labels. -/
theorem blindWord_eq_uniform {σ : Type} {n m : ℕ} (last : σ → Label m)
    (gs : List (SimGate σ n)) (lam : ℕ) (init : Str → σ) :
    ((AvgPHETH.uniformDist lam).bind fun nonce =>
      (blindTrace last gs (init nonce)).map (fun p => nonce ++ encodeTrace p)) =
      AvgPHETH.uniformDist (lam+4*n*gs.length+m) := by
  simp only [blindTrace_eq_uniform]
  have h (nonce : Str) :
      (uniformTrace n m gs.length).map (fun p => nonce ++ encodeTrace p) =
        (AvgPHETH.uniformDist (4*n*gs.length+m)).map (nonce ++ ·) := by
    change (uniformTrace n m gs.length).map ((nonce ++ ·) ∘ encodeTrace) = _
    rw [← PMF.map_comp, uniformTrace_encode]
  simp only [h, uniformDist_bind_append]
  congr 1
  omega

theorem bind_traceFor {σ : Type} {n m : ℕ} (last : σ → Label m)
    (gs : List (SimGate σ n)) (state : σ) :
    ((PMF.uniformOfFintype (Label m)).bind fun y => traceFor last y gs state) =
      blindTrace last gs state := by
  induction gs generalizing state with
  | nil => rfl
  | cons g gs ih =>
    simp only [traceFor, blindTrace]
    rw [PMF.bind_comm]
    congr 1
    funext u
    rw [PMF.bind_comm]
    congr 1
    funext other
    rw [← ih (g.push state u), PMF.map_bind]

/-- For every fixed set of garbled input labels, mixing the simulator over an
independently uniform target output produces the exact uniform garbled word. -/
theorem bind_simBits {n : ℕ} (F : PRFFunction n) (wiring : List (ℕ × ℕ))
    (outs : List ℕ) (taggedInput : List (Label (n+1))) :
    ((PMF.uniformOfFintype (Label outs.length)).bind fun y => simBits F wiring outs taggedInput y) =
      AvgPHETH.uniformDist (n + 4*(n+1)*wiring.length + outs.length) := by
  unfold simBits
  rw [PMF.bind_comm]
  simp_rw [← PMF.map_bind, bind_traceFor]
  simpa using blindWord_eq_uniform (simOutput outs) (wiring.mapIdx (simGate F)) n
    (fun nonce => (nonce,taggedInput))

@[simp] theorem readLabel_ofFn_append {n : ℕ} (x : Label n) (rest : Str) :
    readLabel n (List.ofFn x ++ rest) = x := by
  funext i
  have hi : i.val < (List.ofFn x).length := by simp
  simp [readLabel, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

@[simp] theorem tableWord_length {n : ℕ} (T : Table n) : (tableWord T).length = 4*n := by
  simp [tableWord]

@[simp] theorem flatMap_tableWord_length {n : ℕ} (T : List (Table n)) :
    (T.flatMap tableWord).length = 4*n*T.length := by
  induction T with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.length_append, tableWord_length, ih, List.length_cons, Nat.mul_succ]
    omega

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

theorem realTables_size {n : ℕ} (F : PRFFunction n) (nonce : Str) (cnt base : ℕ)
    (K : ℕ → WireKeys n) (gs : List FixedTopology.Gate) :
    (realTables F nonce cnt base K gs).length = gs.length := by
  induction gs generalizing cnt base with
  | nil => rfl
  | cons g gs ih => simp [realTables, ih]

theorem compiledOuts_length (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (FixedTopology.compile ell s C).2.length = C.outs.length := by
  have h (base : ℕ) (ws os : List ℕ) : (FixedTopology.compileOutputs base ws os).2.length = os.length := by
    induction os generalizing base with
    | nil => rfl
    | cons o os ih => simp [FixedTopology.compileOutputs, ih]
  exact h _ _ _

theorem realBits_length {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (ell s : ℕ) (C : RestrictedDec.Circuit) (hn : nonce.length = n) :
    (realBits F nonce K ell s C).length = FixedTopology.garbledLength n ell s C.outs.length := by
  simp only [realBits, List.length_append, flatMap_tableWord_length, realTables_size,
    realOutputMasks, List.length_map, FixedTopology.compile_gateCount, compiledOuts_length,
    FixedTopology.garbledLength, hn]
  omega

/-- Bitstring-level perfect correctness for the fixed-topology compiled construction. -/
theorem evalBits_realBits {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (ell s : ℕ) (C : RestrictedDec.Circuit) (x : Str)
    (hn : nonce.length = n) (hx : x.length = ell) (he : 0 < ell) (hsize : circSize C ≤ s) :
    evalBits F ell s (tapeLabels K x) (realBits F nonce K ell s C) = C.eval x := by
  let c := FixedTopology.compile ell s C
  let T := publicTopology ell s C.outs.length
  let tables := realTables F nonce 0 ell K c.1
  let masks := realOutputMasks K c.2
  have hm := realBits_length F nonce K ell s C hn
  have hpayload : realBits F nonce K ell s C = nonce ++ (tables.flatMap tableWord ++ masks) := rfl
  have hsame : FixedTopology.sameTopology c = T :=
    FixedTopology.compile_sameTopology ell s C ⟨[],List.replicate C.outs.length 0⟩ (by simp)
  have hT : FixedTopology.shape c.1 = T.1 := congrArg Prod.fst hsame
  have hTlength : T.1.length = tables.length := by
    simpa [FixedTopology.shape, tables, realTables_size] using (congrArg List.length hT).symm
  unfold evalBits
  rw [hm, FixedTopology.decodeOutputWidth_garbledLength]
  change evalOutputs (evalTables F ((realBits F nonce K ell s C).take n) 0 T.1
      (readTables (n+1) T.1.length ((realBits F nonce K ell s C).drop n)) (tapeLabels K x))
    T.2 (((realBits F nonce K ell s C).drop n).drop (4*(n+1)*T.1.length)) = _
  have htake : (realBits F nonce K ell s C).take n = nonce := by
    rw [hpayload]
    exact (congrArg (fun j => (nonce ++ (tables.flatMap tableWord ++ masks)).take j) hn.symm).trans
      List.take_left
  have hdrop : (realBits F nonce K ell s C).drop n = tables.flatMap tableWord ++ masks := by
    rw [hpayload]
    exact (congrArg (fun j => (nonce ++ (tables.flatMap tableWord ++ masks)).drop j) hn.symm).trans
      List.drop_left
  rw [htake, hdrop, hTlength, readTables_encoded, ← flatMap_tableWord_length tables, List.drop_left]
  exact real_compiled_eval F nonce K ell s C x hx he hsize

theorem inputLabels_fullKey (n ell : ℕ) (raw internal x : Str) (hx : x.length = ell) :
    tapeLabels (fullKey n ell raw internal) x = tapeLabels (rawKey n raw) x := by
  apply List.ext_getElem
  · simp [tapeLabels]
  · intro j hj hk
    have h : j < x.length := by simpa [tapeLabels] using hj
    simp [tapeLabels, fullKey, hx ▸ h]

theorem bitsEval_encodeInput (F : PRFFamily) (n ell s : ℕ) (tagged : List (Label (n+1)))
    (ciphertext : Str) :
    bitsEval F ciphertext (encodeInput n ell s tagged) = evalBits (F n) ell s tagged ciphertext := by
  have hm : (readLabel (n+1)) ∘ List.ofFn = (id : Label (n+1) → Label (n+1)) := by
    funext a
    simpa using readLabel_ofFn_append a []
  unfold bitsEval encodeInput
  rw [BeyondDS.untup_tup_checked]
  simp only [List.getD_cons_zero, List.getD_cons_succ, BeyondDS.decNat_encNat_checked]
  simp [bitsEvalUsing, List.map_map, hm]

private theorem uniform_word_length (n : ℕ) (z : Str) (h : z ∈ (AvgPHETH.uniformDist n).support) :
    z.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact List.length_ofFn

theorem circuitLaw_length (F : PRFFamily) (n s ell : ℕ) (raw : Str) (C : RestrictedDec.Circuit)
    (Ct : Str) (h : Ct ∈ (circuitLaw F n s ell raw C).support) :
    Ct.length = FixedTopology.garbledLength n ell s C.outs.length := by
  obtain ⟨nonce, hn, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨internal, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact realBits_length (F n) nonce (fullKey n ell raw internal) ell s C (uniform_word_length n nonce hn)

theorem circuitLaw_correct (F : PRFFamily) (n s ell : ℕ) (raw : Str) (C : RestrictedDec.Circuit)
    (Ct x : Str) (h : Ct ∈ (circuitLaw F n s ell raw C).support)
    (hx : x.length = ell) (he : 0 < ell) (hc : circSize C ≤ s) :
    bitsEval F Ct (inputBits n s ell raw x) = C.eval x := by
  obtain ⟨nonce, hn, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨internal, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  rw [inputBits, bitsEval_encodeInput, ← inputLabels_fullKey n ell raw internal x hx]
  exact evalBits_realBits (F n) nonce (fullKey n ell raw internal) ell s C x
    (uniform_word_length n nonce hn) hx he hc

theorem publicTopology_outs (ell s m : ℕ) : (publicTopology ell s m).2.length = m := by
  simpa [publicTopology, FixedTopology.sameTopology] using
    compiledOuts_length ell s (⟨[], List.replicate m 0⟩ : RestrictedDec.Circuit)

theorem publicTopology_size (ell s m : ℕ) :
    (publicTopology ell s m).1.length =
      FixedTopology.baseGateCount ell s + (ell+s+1)*m := by
  simpa [publicTopology, FixedTopology.sameTopology, FixedTopology.shape] using
    FixedTopology.compile_gateCount ell s (⟨[], List.replicate m 0⟩ : RestrictedDec.Circuit)

private theorem simLaw_uniformTyped {n : ℕ} (F : PRFFunction n) (wiring : List (ℕ × ℕ))
    (outs : List ℕ) (tagged : List (Label (n+1))) (m : ℕ) (hm : m = outs.length) :
    ((AvgPHETH.uniformDist m).bind fun y => simBits F wiring outs tagged (readLabel outs.length y)) =
      AvgPHETH.uniformDist (n+4*(n+1)*wiring.length+m) := by
  subst m
  change ((PMF.uniformOfFintype (Label outs.length)).map List.ofFn).bind _ = _
  rw [PMF.bind_map]
  have hread (a : Label outs.length) : readLabel outs.length (List.ofFn a) = a := by
    simpa using readLabel_ofFn_append a []
  simpa only [Function.comp_def, hread] using bind_simBits F wiring outs tagged

theorem simulatorLaw_blind (F : PRFFamily) (n s ell m : ℕ) (raw x : Str) :
    ((AvgPHETH.uniformDist m).bind (simulatorLaw F n s ell raw x)) =
      AvgPHETH.uniformDist (FixedTopology.garbledLength n ell s m) := by
  let T := publicTopology ell s m
  let tagged := tapeLabels (rawKey n raw) x
  let law := fun (m : ℕ) (y : Str) =>
    simBits (F n) (publicTopology ell s m).1 (publicTopology ell s m).2 tagged
      (readLabel (publicTopology ell s m).2.length y)
  have h : ∀ (y : Label m), simulatorLaw F n s ell raw x (List.ofFn y) = law m (List.ofFn y) := by
    intro y
    change law (List.ofFn y).length (List.ofFn y) = law m (List.ofFn y)
    rw [List.length_ofFn]
  have replace :
      ((AvgPHETH.uniformDist m).bind (simulatorLaw F n s ell raw x)) =
        ((AvgPHETH.uniformDist m).bind (law m)) := by
    simp only [AvgPHETH.uniformDist, PMF.bind_map, Function.comp_def, h]
  rw [replace]
  have hl : T.2.length = m := publicTopology_outs ell s m
  have he := simLaw_uniformTyped (F n) T.1 T.2 tagged m hl.symm
  have hsize : n+4*(n+1)*T.1.length+m = FixedTopology.garbledLength n ell s m := by
    simp [T, FixedTopology.garbledLength, publicTopology_size]
  rwa [hsize] at he

/-- For the concrete construction, only the uniform runtime and computational game
security remain. All other public garbling obligations are already exact. -/
private theorem publicScheme_isBlind_of_game (F : PRFFamily)
    (security : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam => |(((publicScheme F).game A lam) true).toReal - 1 / 2|) :
    (publicScheme F).IsBlind := by
  refine ⟨?_, ?_, security, ?_⟩
  · intro lam s ell _ _ _ key _ C _ ct ht
    exact circuitLaw_length F lam s ell key C ct ht
  · intro lam s ell _ _ he key _ C hc x hx ct ht
    exact circuitLaw_correct F lam s ell key C ct x ht hx he hc
  · intro lam s ell _ _ _ key _ C _ x _
    exact simulatorLaw_blind F lam s ell C.outs.length key x

end PPSLattice.GarbRows

open PPSLattice

theorem solution (F : GarbRows.PRFFamily)
    (security : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam =>
        |(((GarbRows.publicScheme F).game A lam) true).toReal - 1 / 2|) :
    (GarbRows.publicScheme F).IsBlind :=
  GarbRows.publicScheme_isBlind_of_game F security
