-- Prove2me | solution 1 for QSampVerif.lemma_14_1
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T17:27:59.867247+00:00
-- url     : https://prove2.me/submissions/94299604-9bec-4749-8dc6-938ccc5b5a2e

import Definitions.hex_e0.hex_66.Def_QSampVerif_Resampler
import Theorems.hex_4f.hex_35.Thm_QSampVerif_resampler_encoding_polytime
import Theorems.hex_a3.hex_13.Thm_QSampVerif_runLayered_preserves_born_weight

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private def extendInstr {n : ℕ} (k : ℕ) : Instr n → Instr (n + k)
  | .h i => .h (Fin.castAdd k i)
  | .s i => .s (Fin.castAdd k i)
  | .t i => .t (Fin.castAdd k i)
  | .x i => .x (Fin.castAdd k i)
  | .cnot i j h => .cnot (Fin.castAdd k i) (Fin.castAdd k j)
      (fun h' => h (Fin.castAdd_injective n k h'))

private theorem support_extendInstr {n : ℕ} (k : ℕ) (g : Instr n) :
    (extendInstr k g).support = g.support.map (Fin.castAddEmb k) := by
  cases g <;> simp [extendInstr, Instr.support]

private def extendCircuit {n : ℕ} (k : ℕ) (c : Layered n) : Layered (n + k) :=
  c.map (List.map (extendInstr k))

private theorem layerOk_extend {n k : ℕ} {l : List (Instr n)} (hl : LayerOk l) :
    LayerOk (l.map (extendInstr k)) := by
  unfold LayerOk at *
  simpa only [List.pairwise_map, support_extendInstr, Finset.disjoint_map] using hl

/-- Run the target circuit on fresh wires and use the untouched input flag for the output. -/
def TargetCircuit.resampler (C : TargetCircuit) : Resampler C.outW.length where
  n := C.n + (C.outW.length + 1)
  inW := Fin.natAdd C.n
  circ := extendCircuit _ C.circ
  flagW := Fin.natAdd C.n 0
  outW := fun j => Fin.castAdd (C.outW.length + 1) (C.outW.get j)

private theorem castAdd_ne_natAdd {n k : ℕ} (i : Fin n) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd n j := by
  intro h
  have hval := congrArg Fin.val h
  change i.val = n + j.val at hval
  omega

theorem TargetCircuit.resampler_valid {C : TargetCircuit} (hC : C.Valid) :
    C.resampler.Valid := by
  refine ⟨Fin.natAdd_injective _ _, ?_, ?_, ?_⟩
  · exact (Fin.castAdd_injective _ _).comp (List.nodup_iff_injective_get.mp hC.1)
  · exact fun j => castAdd_ne_natAdd (C.outW.get j) 0
  · intro layer hLayer
    change layer ∈ extendCircuit _ C.circ at hLayer
    obtain ⟨original, hOriginal, rfl⟩ := List.mem_map.mp hLayer
    exact layerOk_extend (hC.2 _ hOriginal)

/-- Extend an amplitude vector by a fixed computational-basis state on extra wires. -/
private def appendState {n k : ℕ} (spectator : Bits k) (ψ : QState n) : QState (n + k) :=
  fun w =>
    if (fun i => w (Fin.natAdd n i)) = spectator then ψ (fun i => w (Fin.castAdd k i)) else 0

private theorem appendState_append {n k : ℕ} (spectator v : Bits k)
    (ψ : QState n) (w : Bits n) :
    appendState spectator ψ (Fin.append w v) = if v = spectator then ψ w else 0 := by
  simp [appendState]

private theorem update_append {n k : ℕ} (w : Bits n) (v : Bits k) (i : Fin n) (b : Bool) :
    Function.update (Fin.append w v) (Fin.castAdd k i) b =
      Fin.append (Function.update w i b) v := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun r => ?_) j
  · by_cases h : l = i
    · simp [h]
    · simp [h, (Fin.castAdd_injective n k).ne h]
  · simp [(castAdd_ne_natAdd i r).symm]

private theorem extend_apply1 {n k : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n)
    (v : Bits k) (ψ : QState n) :
    apply1 U (Fin.castAdd k i) (appendState v ψ) = appendState v (apply1 U i ψ) := by
  funext x
  obtain ⟨⟨w, v'⟩, rfl⟩ := (Fin.appendEquiv n k).surjective x
  change apply1 U (Fin.castAdd k i) (appendState v ψ) (Fin.append w v') =
    appendState v (apply1 U i ψ) (Fin.append w v')
  by_cases h : v' = v <;>
    simp [apply1, update_append, appendState_append, h]

private theorem extend_cnot {n k : ℕ} (i j : Fin n) (hij : i ≠ j)
    (v : Bits k) (ψ : QState n) :
    cnotState (Fin.castAdd k i) (Fin.castAdd k j) ((Fin.castAdd_injective n k).ne hij)
      (appendState v ψ) = appendState v (cnotState i j hij ψ) := by
  funext x
  obtain ⟨⟨w, v'⟩, rfl⟩ := (Fin.appendEquiv n k).surjective x
  change cnotState (Fin.castAdd k i) (Fin.castAdd k j) ((Fin.castAdd_injective n k).ne hij)
      (appendState v ψ) (Fin.append w v') =
    appendState v (cnotState i j hij ψ) (Fin.append w v')
  simp [cnotState, update_append, appendState_append]

private theorem extend_instr_apply {n k : ℕ} (g : Instr n) (v : Bits k) (ψ : QState n) :
    (extendInstr k g).apply (appendState v ψ) = appendState v (g.apply ψ) := by
  cases g <;> simp only [extendInstr, Instr.apply, extend_apply1]
  exact extend_cnot _ _ _ _ _

private theorem extend_runLayer {n k : ℕ} (l : List (Instr n)) (v : Bits k) (ψ : QState n) :
    runLayer (l.map (extendInstr k)) (appendState v ψ) = appendState v (runLayer l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    simp only [List.map_cons, runLayer, List.foldl_cons, extend_instr_apply]
    exact ih _

private theorem extend_runLayered {n k : ℕ} (c : Layered n) (v : Bits k) (ψ : QState n) :
    runLayered (extendCircuit k c) (appendState v ψ) = appendState v (runLayered c ψ) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    simp only [extendCircuit, List.map_cons, runLayered, List.foldl_cons, extend_runLayer]
    exact ih _

private theorem resampler_inputCfg (C : TargetCircuit) (z : Option (Qubits C.outW.length)) :
    C.resampler.inputCfg z = Fin.append (fun _ => false) (optBits z) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · simp [Resampler.inputCfg, TargetCircuit.resampler, fun j =>
      (castAdd_ne_natAdd (k := C.outW.length + 1) l j).symm]
  · simp [Resampler.inputCfg, TargetCircuit.resampler, Fin.natAdd_inj]

private theorem resampler_inputState (C : TargetCircuit) (z : Option (Qubits C.outW.length)) :
    (fun w => if w = C.resampler.inputCfg z then (1 : ℂ) else 0) =
      appendState (optBits z) (zeroState C.n) := by
  funext x
  let cfgEquiv : Bits C.n × Bits (C.outW.length + 1) ≃ Bits C.resampler.n :=
    Fin.appendEquiv C.n (C.outW.length + 1)
  obtain ⟨⟨w, v⟩, rfl⟩ := cfgEquiv.surjective x
  have hInput : C.resampler.inputCfg z = cfgEquiv ((fun _ => false), optBits z) :=
    resampler_inputCfg C z
  rw [hInput]
  have hEq : cfgEquiv (w, v) = cfgEquiv ((fun _ => false), optBits z) ↔
      w = (fun _ => false) ∧ v = optBits z :=
    by simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [show appendState (optBits z) (zeroState C.n) (cfgEquiv (w, v)) =
    (if v = optBits z then zeroState C.n w else 0) from appendState_append _ _ _ _]
  by_cases hv : v = optBits z <;> simp [hEq, hv, zeroState]

private theorem resampler_kernel (C : TargetCircuit) (z z' : Option (Qubits C.outW.length)) :
    C.resampler.kernel z z' =
      ∑ w : Qubits C.n, if C.resampler.readOut (Fin.append w (optBits z)) = z' then
        ‖runLayered C.circ (zeroState C.n) w‖ ^ 2 else 0 := by
  have hState : runLayered C.resampler.circ
      (fun v => if v = C.resampler.inputCfg z then 1 else 0) =
      (show QState C.resampler.n from appendState (optBits z)
        (runLayered C.circ (zeroState C.n))) := by
    rw [resampler_inputState]
    exact extend_runLayered C.circ (optBits z) (zeroState C.n)
  let cfgEquiv : Bits C.n × Bits (C.outW.length + 1) ≃ Bits C.resampler.n :=
    Fin.appendEquiv C.n (C.outW.length + 1)
  unfold Resampler.kernel
  rw [hState, ← cfgEquiv.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_eq_single (optBits z)]
  · change (if C.resampler.readOut (Fin.append w (optBits z)) = z' then
      ‖appendState (optBits z) (runLayered C.circ (zeroState C.n))
        (Fin.append w (optBits z))‖ ^ 2 else 0) = _
    rw [appendState_append, if_pos rfl]
  · intro v hv
    change (if C.resampler.readOut (Fin.append w v) = z' then
      ‖appendState (optBits z) (runLayered C.circ (zeroState C.n)) (Fin.append w v)‖ ^ 2
      else 0) = 0
    simp [appendState_append, hv]

private theorem resampler_kernel_some (C : TargetCircuit) (y : Qubits C.outW.length) :
    C.resampler.kernel (some y) = C.pushSomeQ := by
  funext z
  rw [resampler_kernel]
  cases z with
  | none => simp [Resampler.readOut, TargetCircuit.resampler, TargetCircuit.pushSomeQ, optBits]
  | some z =>
    simp [Resampler.readOut, TargetCircuit.resampler, TargetCircuit.pushSomeQ, optBits,
      TargetCircuit.outputDist, funext_iff]

private theorem runLayered_zero_weight {n : ℕ} (c : Layered n) :
    (∑ w, ‖runLayered c (zeroState n) w‖ ^ 2) = 1 := by
  rw [runLayered_preserves_born_weight, Fintype.sum_eq_single (fun _ => false)]
  · simp [zeroState]
  · intro w hw
    simp [zeroState, hw]

private theorem resampler_kernel_none (C : TargetCircuit) : C.resampler.kernel none = deltaNone := by
  funext z
  rw [resampler_kernel]
  cases z with
  | none =>
    simpa [Resampler.readOut, TargetCircuit.resampler, optBits, deltaNone] using
      runLayered_zero_weight C.circ
  | some z =>
    simp [Resampler.readOut, TargetCircuit.resampler, optBits, deltaNone]

private theorem apply_basis {m : ℕ} (R : Resampler m) (b : Option (Qubits m)) :
    R.apply (fun z => if z = b then 1 else 0) = R.kernel b := by
  funext z
  simp [Resampler.apply, ite_mul]

private theorem deltaNone_eq {m : ℕ} :
    (fun z : Option (Qubits m) => if z = none then (1 : ℝ) else 0) = deltaNone := by
  funext z
  cases z <;> rfl

theorem TargetCircuit.resampler_apply_none (C : TargetCircuit) :
    C.resampler.apply deltaNone = deltaNone := by
  rw [← deltaNone_eq, apply_basis, resampler_kernel_none, deltaNone_eq]

theorem TargetCircuit.resampler_apply_some (C : TargetCircuit) (y : Qubits C.outW.length) :
    C.resampler.apply (fun z => if z = some y then 1 else 0) = C.pushSomeQ :=
  (apply_basis _ _).trans (resampler_kernel_some C y)

private theorem resampler_apply (C : TargetCircuit) (ρ : Option (Qubits C.outW.length) → ℝ)
    (z : Option (Qubits C.outW.length)) :
    C.resampler.apply ρ z =
      ρ none * deltaNone z + (∑ y, ρ (some y)) * C.pushSomeQ z := by
  simp [Resampler.apply, Fintype.sum_option, resampler_kernel_none, resampler_kernel_some,
    Finset.sum_mul]

theorem TargetCircuit.resampler_apply_distribution (C : TargetCircuit)
    (ρ : Option (Qubits C.outW.length) → ℝ) (hρ : ∑ z, ρ z = 1) :
    C.resampler.apply ρ = fun z =>
      (∑ y, ρ (some y)) * C.pushSomeQ z + (1 - ∑ y, ρ (some y)) * deltaNone z := by
  rw [Fintype.sum_option] at hρ
  funext z
  rw [resampler_apply, show ρ none = 1 - ∑ y, ρ (some y) by linarith, add_comm]

theorem TargetCircuit.resampler_apply_accepted (C : TargetCircuit)
    (Y : Option (Qubits C.outW.length) → ℝ) :
    C.resampler.apply (fun z => if z = none then 0 else Y z) =
      fun z => (∑ y, Y (some y)) * C.pushSomeQ z := by
  funext z
  simp [resampler_apply]

private theorem encInstr_extend {n : ℕ} (k : ℕ) (g : Instr n) :
    encInstr (extendInstr k g) = encInstr g := by
  cases g <;> rfl

private theorem encCirc_extend {n : ℕ} (k : ℕ) (c : Layered n) :
    encCirc (extendCircuit k c) = encCirc c := by
  simp [encCirc, extendCircuit, encLayer, List.map_map, Function.comp_def, encInstr_extend]
  rfl

/-- The encoding of the resampling circuit reuses the two original circuit and output fields. -/
theorem TargetCircuit.resampler_encode (C : TargetCircuit) :
    C.resampler.encode = tup [unary (C.n + (C.outW.length + 1)),
      tup (List.ofFn fun j : Fin (C.outW.length + 1) => unary (C.n + j.val)),
      encCirc C.circ, unary C.n, wireList C.outW] := by
  simp [Resampler.encode, TargetCircuit.resampler, wireList, encCirc_extend]
  rw [List.ofFn_getElem_eq_map C.outW (fun i => unary i.val)]

end QSampVerif

open QSampVerif QAlgorithms QAlgorithms.Complexity

theorem solution :
    ∃ (R : (C : TargetCircuit) → Resampler C.outW.length) (f : Str → Str),
      PolyTimeComputable f ∧
      ∀ C : TargetCircuit, C.Valid →
        f C.encode = (R C).encode ∧ (R C).Valid ∧
        (R C).apply deltaNone = deltaNone ∧
        (∀ y : Qubits C.outW.length,
          (R C).apply (fun z => if z = some y then 1 else 0) = C.pushSomeQ) ∧
        (∀ ρ : Option (Qubits C.outW.length) → ℝ, (∀ z, 0 ≤ ρ z) → ∑ z, ρ z = 1 →
          (R C).apply ρ = fun z =>
            (∑ y, ρ (some y)) * C.pushSomeQ z + (1 - ∑ y, ρ (some y)) * deltaNone z) ∧
        (∀ Y : Option (Qubits C.outW.length) → ℝ,
          (R C).apply (fun z => if z = none then 0 else Y z) =
            fun z => (∑ y, Y (some y)) * C.pushSomeQ z) := by
  obtain ⟨f, hf, hEncode⟩ := resampler_encoding_polytime
  refine ⟨TargetCircuit.resampler, f, hf, ?_⟩
  intro C hC
  refine ⟨(hEncode C hC).trans C.resampler_encode.symm, C.resampler_valid hC,
    C.resampler_apply_none, C.resampler_apply_some, ?_, C.resampler_apply_accepted⟩
  intro ρ _ hρ
  exact C.resampler_apply_distribution ρ hρ
