-- Prove2me | solution 1 for QVolKLS.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:24:53.890748+00:00
-- url     : https://prove2.me/submissions/44c5946c-c96d-407b-8021-d87a8072ef56

import Definitions.hex_85.hex_5b.Def_QVolKLS_fourthMomentNorm
import Theorems.hex_66.hex_c5.Thm_FixedPointAA_Main_success_probability

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QVolKLS
open QAlgorithms
open scoped Matrix ComplexOrder

namespace L54

/-! ### Register layout: one ancilla wire followed by the `s` sample wires -/

/-- The ancilla wire. -/
def anc (s : ℕ) : Fin (1 + s) := Fin.castAdd s 0

/-- The sample wires. -/
def sysW (s : ℕ) : Fin s ↪ Fin (1 + s) :=
  ⟨Fin.natAdd 1, fun a b h => by simpa [Fin.ext_iff] using h⟩

/-- The ancilla wire as an embedding of `Fin 1`. -/
def ancW (s : ℕ) : Fin 1 ↪ Fin (1 + s) :=
  ⟨fun _ => anc s, fun a b _ => Subsingleton.elim a b⟩

lemma anc_not_mem (s : ℕ) : anc s ∉ Set.range (sysW s) := by
  rintro ⟨j, hj⟩
  have h1 : ((sysW s j : Fin (1 + s)) : ℕ) = 1 + j := rfl
  have h2 : ((anc s : Fin (1 + s)) : ℕ) = 0 := rfl
  rw [hj, h2] at h1
  omega

lemma wire_cases {s : ℕ} (a : Fin (1 + s)) : a = anc s ∨ ∃ j, a = sysW s j := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · left; simp [anc, Fin.fin_one_eq_zero i]
  · right; exact ⟨j, rfl⟩

/-- `|b⟩_anc ⊗ |x⟩`. -/
def jn {s : ℕ} (b : Bool) (x : Qubits s) : Qubits (1 + s) := joinReg (fun _ => b) x

@[simp] lemma jn_anc {s : ℕ} (b : Bool) (x : Qubits s) : jn b x (anc s) = b := by
  simp [jn, joinReg, anc]

@[simp] lemma jn_sys {s : ℕ} (b : Bool) (x : Qubits s) (j : Fin s) : jn b x (sysW s j) = x j := by
  show Fin.append (fun _ => b) x (Fin.natAdd 1 j) = x j
  exact Fin.append_right _ _ _

lemma jn_eta {s : ℕ} (z : Qubits (1 + s)) : jn (z (anc s)) (fun j => z (sysW s j)) = z := by
  funext a
  rcases wire_cases a with rfl | ⟨j, rfl⟩
  · simp
  · simp

lemma jn_inj {s : ℕ} {b b' : Bool} {x x' : Qubits s} (h : jn b x = jn b' x') : b = b' ∧ x = x' := by
  refine ⟨?_, ?_⟩
  · have := congrFun h (anc s); simpa using this
  · funext j; have := congrFun h (sysW s j); simpa using this

/-- The splitting equivalence. -/
def jnEquiv (s : ℕ) : Bool × Qubits s ≃ Qubits (1 + s) where
  toFun p := jn p.1 p.2
  invFun z := (z (anc s), fun j => z (sysW s j))
  left_inv p := by
    obtain ⟨b, x⟩ := p
    simp only [jn_anc, jn_sys]
  right_inv z := jn_eta z

lemma sum_split {s : ℕ} (F : Qubits (1 + s) → ℂ) :
    ∑ z, F z = ∑ b : Bool, ∑ x : Qubits s, F (jn b x) := by
  rw [← (jnEquiv s).sum_comp, Fintype.sum_prod_type]
  rfl

/-! ### Semantics of the two kinds of steps -/

lemma opApply_gate_anc {s : ℕ} (U : Matrix Bool Bool ℂ) (Φ : Qubits (1 + s) → ℂ) (b : Bool)
    (x : Qubits s) :
    opApply (embedOp (Gate.ofMatrix1 U).mat (ancW s)) Φ (jn b x) =
      ∑ b' : Bool, U b b' * Φ (jn b' x) := by
  unfold opApply
  rw [sum_split]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [embedOp, Matrix.of_apply, smul_eq_mul]
    rw [if_pos]
    · rfl
    · intro a ha
      rcases wire_cases a with rfl | ⟨j, rfl⟩
      · exact absurd ⟨(0 : Fin 1), rfl⟩ ha
      · simp
  · intro x' _ hx'
    simp only [embedOp, Matrix.of_apply, smul_eq_mul]
    rw [if_neg, zero_mul]
    intro h
    apply hx'
    funext j
    have := h (sysW s j) (by
      rintro ⟨i, hi⟩
      exact anc_not_mem s ⟨j, hi.symm.trans rfl⟩ |>.elim)
    simpa using this.symm
  · intro h; exact absurd (Finset.mem_univ x) h


/-- The controlled-call wires. -/
def cw (s : ℕ) : Fin (s + 1) ↪ Fin (1 + s) :=
  ⟨Fin.cons (anc s) (sysW s), Fin.cons_injective_iff.2 ⟨anc_not_mem s, (sysW s).injective⟩⟩

lemma jn_comp_cw {s : ℕ} (b : Bool) (x : Qubits s) :
    (jn b x) ∘ (cw s) = (Fin.cons b x : Qubits (s + 1)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cw]
  · simp [cw]

lemma opApply_cquery {s : ℕ} (R : Matrix (Qubits s) (Qubits s) ℂ) (Φ : Qubits (1 + s) → ℂ)
    (b : Bool) (x : Qubits s) :
    opApply (embedOp (controlledQubits R) (cw s)) Φ (jn b x) =
      if b then ∑ x', R x x' * Φ (jn true x') else Φ (jn false x) := by
  unfold opApply
  rw [sum_split]
  have hentry : ∀ b' x', embedOp (controlledQubits R) (cw s) (jn b x) (jn b' x') =
      controlled R (b, x) (b', x') := by
    intro b' x'
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos]
    · rw [jn_comp_cw, jn_comp_cw]
      simp [controlledQubits]
    · intro a ha
      exfalso; apply ha
      rcases wire_cases a with rfl | ⟨j, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  simp only [hentry, smul_eq_mul, controlled, Matrix.of_apply]
  cases b
  · simp [Matrix.one_apply]
  · simp

/-- A one-qubit gate on the ancilla, as a step. -/
def gstep (s : ℕ) (U : Matrix Bool Bool ℂ) (hU : Gate.ofMatrix1 U ∈ unitaryGateSet) :
    OracleStep unitaryGateSet (fun _ : Fin 2 => s) (1 + s) :=
  .gate ⟨Gate.ofMatrix1 U, hU, ancW s⟩

/-- A call to oracle `k` controlled on the ancilla, as a step. -/
def cq (s : ℕ) (k : Fin 2) : OracleStep unitaryGateSet (fun _ : Fin 2 => s) (1 + s) :=
  .query k false (some (anc s)) (sysW s) (fun c hc => by
    cases hc; exact anc_not_mem s)

lemma mat_gstep {s : ℕ} (U : Matrix Bool Bool ℂ) (hU : Gate.ofMatrix1 U ∈ unitaryGateSet)
    (orc : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ) :
    OracleStep.mat orc (gstep s U hU) = embedOp (Gate.ofMatrix1 U).mat (ancW s) := rfl

lemma mat_cq {s : ℕ} (k : Fin 2) (orc : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ) :
    OracleStep.mat orc (cq s k) = embedOp (controlledQubits (orc k)) (cw s) := rfl

/-! ### Running circuits -/

lemma opApply_eq_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (Φ : ι → ℂ) :
    opApply M Φ = M *ᵥ Φ := by
  funext y; simp [opApply, Matrix.mulVec, dotProduct]

lemma unitary_append {s : ℕ} (c1 c2 : OracleCircuit unitaryGateSet (fun _ : Fin 2 => s) (1 + s))
    (orc : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ) :
    OracleCircuit.unitary (c1 ++ c2) orc =
      OracleCircuit.unitary c2 orc * OracleCircuit.unitary c1 orc := by
  simp [OracleCircuit.unitary, List.map_append, List.reverse_append, List.prod_append]

lemma unitary_cons {s : ℕ} (st : OracleStep unitaryGateSet (fun _ : Fin 2 => s) (1 + s))
    (c : OracleCircuit unitaryGateSet (fun _ : Fin 2 => s) (1 + s))
    (orc : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ) :
    OracleCircuit.unitary (st :: c) orc = OracleCircuit.unitary c orc * OracleStep.mat orc st := by
  simp [OracleCircuit.unitary]

lemma unitary_nil {s : ℕ} (orc : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ) :
    OracleCircuit.unitary ([] : OracleCircuit unitaryGateSet (fun _ : Fin 2 => s) (1 + s)) orc = 1 := by
  simp [OracleCircuit.unitary]

lemma ext_jn {s : ℕ} {Φ Ψ : Qubits (1 + s) → ℂ} (h : ∀ b x, Φ (jn b x) = Ψ (jn b x)) : Φ = Ψ := by
  funext z
  rw [← jn_eta z]
  exact h _ _

lemma withZeroAnc_jn {s : ℕ} (ψ : Qubits s → ℂ) (b : Bool) (x : Qubits s) :
    withZeroAnc 1 ψ (jn b x) = if b then 0 else ψ x := by
  have h1 : (regSplit (jn b x)).1 = fun _ => b := by
    funext i
    have : i = 0 := Fin.fin_one_eq_zero i
    subst this
    exact jn_anc b x
  have h2 : (regSplit (jn b x)).2 = x := by
    funext j
    exact jn_sys b x j
  unfold withZeroAnc
  rw [h1, h2]
  cases b
  · simp
  · simp only [if_true]
    rw [if_neg]
    intro h
    have := congrFun h 0
    simp at this


/-! ### The gates -/

/-- The equivalence `Qubits 1 ≃ Bool`. -/
def q1Equiv : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun c := fun _ => c
  left_inv b := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv c := rfl

lemma ofMatrix1_mem {U : Matrix Bool Bool ℂ} (hU : U * star U = 1) :
    Gate.ofMatrix1 U ∈ unitaryGateSet := by
  show U.submatrix q1Equiv q1Equiv ∈ Matrix.unitaryGroup (Qubits 1) ℂ
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hU, Matrix.submatrix_one_equiv]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast this.ne'
  field_simp
  rw [sq, h]

lemma hadamard_unitary : hadamard * star hadamard = 1 := by
  have hc : (starRingEnd ℂ) ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [map_inv₀, Complex.conj_ofReal]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, hadamard, Fintype.sum_bool, Matrix.star_apply, hc, sqrt2_inv_sq] <;>
    ring

lemma hadamard_mem : Gate.ofMatrix1 hadamard ∈ unitaryGateSet := ofMatrix1_mem hadamard_unitary

/-- The phase gate in the `|±⟩` basis: `[[a, b], [b, a]]`, `a = (e+1)/2`, `b = (e-1)/2`. -/
noncomputable def Dm (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun x y => if x = y then (Complex.exp (φ * Complex.I) + 1) / 2
    else (Complex.exp (φ * Complex.I) - 1) / 2

lemma exp_mul_conj (φ : ℝ) :
    Complex.exp (φ * Complex.I) * (starRingEnd ℂ) (Complex.exp (φ * Complex.I)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : (φ : ℂ) * Complex.I + (starRingEnd ℂ) ((φ : ℂ) * Complex.I) = 0 := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [this, Complex.exp_zero]

lemma Dm_unitary (φ : ℝ) : Dm φ * star (Dm φ) = 1 := by
  have h := exp_mul_conj φ
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Dm, Fintype.sum_bool, Matrix.star_apply, map_div₀, map_ofNat] <;>
    · generalize Complex.exp (↑φ * Complex.I) = E at h ⊢
      linear_combination (1 / 2 : ℂ) * h

lemma Dm_mem (φ : ℝ) : Gate.ofMatrix1 (Dm φ) ∈ unitaryGateSet := ofMatrix1_mem (Dm_unitary φ)

lemma neg_mem : Gate.ofMatrix1 (-1 : Matrix Bool Bool ℂ) ∈ unitaryGateSet :=
  ofMatrix1_mem (by simp)


/-! ### The phased-reflection gadget -/

/-- `H · cR_k · D(φ) · cR_k · H` on the ancilla and sample register. -/
noncomputable def gadget (s : ℕ) (k : Fin 2) (φ : ℝ) :
    OracleCircuit unitaryGateSet (fun _ : Fin 2 => s) (1 + s) :=
  [gstep s hadamard hadamard_mem, cq s k, gstep s (Dm φ) (Dm_mem φ), cq s k,
    gstep s hadamard hadamard_mem]

lemma gate_val {s : ℕ} (U : Matrix Bool Bool ℂ) (hU : Gate.ofMatrix1 U ∈ unitaryGateSet)
    (orc : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ) (Φ : Qubits (1 + s) → ℂ) (b : Bool)
    (x : Qubits s) :
    (OracleStep.mat orc (gstep s U hU) *ᵥ Φ) (jn b x) = U b false * Φ (jn false x) +
      U b true * Φ (jn true x) := by
  rw [mat_gstep, ← opApply_eq_mulVec, opApply_gate_anc, Fintype.sum_bool]
  ring

lemma cq_val {s : ℕ} (k : Fin 2) (orc : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ)
    (Φ : Qubits (1 + s) → ℂ) (b : Bool) (x : Qubits s) :
    (OracleStep.mat orc (cq s k) *ᵥ Φ) (jn b x) =
      if b then (orc k *ᵥ fun x' => Φ (jn true x')) x else Φ (jn false x) := by
  rw [mat_cq, ← opApply_eq_mulVec, opApply_cquery]
  rfl

lemma gadget_apply {s : ℕ} (k : Fin 2) (φ : ℝ) (orc : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ)
    (hinv : ∀ v, orc k *ᵥ (orc k *ᵥ v) = v) (ψ : Qubits s → ℂ) :
    OracleCircuit.unitary (gadget s k φ) orc *ᵥ withZeroAnc 1 ψ =
      withZeroAnc 1 (fun x => (Complex.exp (φ * Complex.I) + 1) / 2 * ψ x +
        (Complex.exp (φ * Complex.I) - 1) / 2 * (orc k *ᵥ ψ) x) := by
  set R := orc k with hR
  set M1 := OracleStep.mat orc (gstep s hadamard hadamard_mem)
  set M2 := OracleStep.mat orc (cq s k)
  set M3 := OracleStep.mat orc (gstep s (Dm φ) (Dm_mem φ))
  have hU : OracleCircuit.unitary (gadget s k φ) orc = M1 * M2 * M3 * M2 * M1 := by
    simp [gadget, OracleCircuit.unitary, M1, M2, M3, Matrix.mul_assoc]
  rw [hU]
  simp only [← Matrix.mulVec_mulVec]
  set c : ℂ := ((Real.sqrt 2)⁻¹ : ℂ) with hc
  have hc2 : c * c = 1 / 2 := sqrt2_inv_sq
  have hHf : ∀ b, hadamard b false = c := fun b => by simp [hadamard, hc]
  have hHtt : hadamard true true = -c := by simp [hadamard, hc]
  have hHft : hadamard false true = c := by simp [hadamard, hc]
  set e := Complex.exp (φ * Complex.I) with he
  have hDff : Dm φ false false = (e + 1) / 2 := by simp [Dm, he]
  have hDtt : Dm φ true true = (e + 1) / 2 := by simp [Dm, he]
  have hDft : Dm φ false true = (e - 1) / 2 := by simp [Dm, he]
  have hDtf : Dm φ true false = (e - 1) / 2 := by simp [Dm, he]
  obtain ⟨V1, hV1⟩ : ∃ V : Qubits s → ℂ, V = c • ψ := ⟨_, rfl⟩
  have h0 : ∀ b x, withZeroAnc 1 ψ (jn b x) = if b then 0 else ψ x := withZeroAnc_jn ψ
  have h1 : ∀ b x, (M1 *ᵥ withZeroAnc 1 ψ) (jn b x) = V1 x := by
    intro b x
    rw [gate_val, h0, h0, hHf]
    simp [hV1]
  have h1f : (fun x' => (M1 *ᵥ withZeroAnc 1 ψ) (jn true x')) = V1 := funext fun x' => h1 true x'
  have h2 : ∀ b x, (M2 *ᵥ (M1 *ᵥ withZeroAnc 1 ψ)) (jn b x) = if b then (R *ᵥ V1) x else V1 x := by
    intro b x
    rw [cq_val, h1f, h1]
  have h3 : ∀ b x, (M3 *ᵥ (M2 *ᵥ (M1 *ᵥ withZeroAnc 1 ψ))) (jn b x) =
      Dm φ b false * V1 x + Dm φ b true * (R *ᵥ V1) x := by
    intro b x
    rw [gate_val, h2, h2]
    simp
  obtain ⟨W, hW⟩ : ∃ W : Qubits s → ℂ, W = (Dm φ true false) • V1 + (Dm φ true true) • (R *ᵥ V1) :=
    ⟨_, rfl⟩
  have h3f : (fun x' => (M3 *ᵥ (M2 *ᵥ (M1 *ᵥ withZeroAnc 1 ψ))) (jn true x')) = W := by
    funext x'; rw [h3, hW]; simp
  have hRW : R *ᵥ W = (Dm φ true false) • (R *ᵥ V1) + (Dm φ true true) • V1 := by
    rw [hW, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hinv]
  have h4 : ∀ b x, (M2 *ᵥ (M3 *ᵥ (M2 *ᵥ (M1 *ᵥ withZeroAnc 1 ψ)))) (jn b x) =
      if b then (Dm φ true false) * (R *ᵥ V1) x + (Dm φ true true) * V1 x
      else Dm φ false false * V1 x + Dm φ false true * (R *ᵥ V1) x := by
    intro b x
    rw [cq_val, h3f, hRW, h3]
    cases b <;> simp
  have hRV1 : R *ᵥ V1 = c • (R *ᵥ ψ) := by rw [hV1, Matrix.mulVec_smul]
  have hV1x : ∀ x, V1 x = c * ψ x := fun x => by rw [hV1]; rfl
  have hRV1x : ∀ x, (R *ᵥ V1) x = c * (R *ᵥ ψ) x := fun x => by rw [hRV1]; rfl
  apply ext_jn
  intro b x
  rw [gate_val, h4, h4, withZeroAnc_jn]
  rw [hV1x, hRV1x, hDff, hDtt, hDft, hDtf]
  cases b
  · rw [hHf, hHft]
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
    linear_combination (((e + 1) / 2 * ψ x + (e - 1) / 2 * (R *ᵥ ψ) x) * 2) * hc2
  · rw [hHf, hHtt]
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
    ring


/-! ### System-level action -/

/-- `ψ ↦ ψ + (z - 1)|q⟩⟨q|ψ⟩`. -/
noncomputable def refl {s : ℕ} (q : Qubits s → ℂ) (z : ℂ) (ψ : Qubits s → ℂ) : Qubits s → ℂ :=
  fun x => ψ x + (z - 1) * q x * ∑ y, star (q y) * ψ y

lemma qsampleRefl_mulVec {s : ℕ} (π : Qubits s → ℝ) (ψ : Qubits s → ℂ) (x : Qubits s) :
    (qsampleRefl π *ᵥ ψ) x = 2 * qsample π x * (∑ y, star (qsample π y) * ψ y) - ψ x := by
  simp only [Matrix.mulVec, dotProduct, qsampleRefl, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Complex.star_def]; ring
  · simp

lemma gadget_refl {s : ℕ} (π : Qubits s → ℝ) (z : ℂ) (ψ : Qubits s → ℂ) :
    (fun x => (z + 1) / 2 * ψ x + (z - 1) / 2 * (qsampleRefl π *ᵥ ψ) x) = refl (qsample π) z ψ := by
  funext x
  rw [qsampleRefl_mulVec, refl]
  ring

lemma qsample_norm {s : ℕ} {π : Qubits s → ℝ} (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1) :
    ∑ y, star (qsample π y) * qsample π y = 1 := by
  have : ∀ y, star (qsample π y) * qsample π y = ((π y : ℝ) : ℂ) := fun y => by
    simp only [qsample, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hπ y)]
  simp only [this]
  rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]

lemma qsampleRefl_invol {s : ℕ} {π : Qubits s → ℝ} (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1)
    (v : Qubits s → ℂ) : qsampleRefl π *ᵥ (qsampleRefl π *ᵥ v) = v := by
  have hn := qsample_norm hπ h1
  set q := qsample π
  set w := ∑ y, star (q y) * v y with hw
  have h1v : qsampleRefl π *ᵥ v = fun x => 2 * q x * w - v x := funext fun x => qsampleRefl_mulVec π v x
  have hw2 : ∑ y, star (q y) * (2 * q y * w - v y) = w := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have : ∑ y, star (q y) * (2 * q y * w) = 2 * w * ∑ y, star (q y) * q y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [this, hn, ← hw]; ring
  funext x
  rw [h1v, qsampleRefl_mulVec, hw2]
  ring

/-! ### Transport to `Fin N` -/

/-- Enumeration of the sample space. -/
noncomputable def eF (s : ℕ) : Qubits s ≃ Fin (Fintype.card (Qubits s)) := Fintype.equivFin _

/-- A vector on `Qubits s` as a vector on `Fin N`. -/
noncomputable def toF {s : ℕ} (v : Qubits s → ℂ) : Fin (Fintype.card (Qubits s)) → ℂ :=
  fun i => v ((eF s).symm i)

/-- A vector on `Fin N` as a vector on `Qubits s`. -/
noncomputable def ofF {s : ℕ} (w : Fin (Fintype.card (Qubits s)) → ℂ) : Qubits s → ℂ :=
  fun x => w (eF s x)

lemma ofF_toF {s : ℕ} (v : Qubits s → ℂ) : ofF (toF v) = v := by
  funext x; simp [ofF, toF]

lemma toF_ofF {s : ℕ} (w : Fin (Fintype.card (Qubits s)) → ℂ) : toF (ofF w) = w := by
  funext i; simp [ofF, toF]

lemma dot_toF {s : ℕ} (u v : Qubits s → ℂ) :
    star (toF u) ⬝ᵥ toF v = ∑ y, star (u y) * v y := by
  simp only [dotProduct, Pi.star_apply, toF]
  exact (eF s).symm.sum_comp (fun y => star (u y) * v y)

lemma toF_refl {s : ℕ} (q : Qubits s → ℂ) (z : ℂ) (ψ : Qubits s → ℂ) :
    toF (refl q z ψ) =
      (1 - (1 - z) • Matrix.vecMulVec (toF q) (star (toF q))) *ᵥ toF ψ := by
  funext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  rw [dot_toF]
  simp only [toF, refl]
  ring

lemma refl_ofF {s : ℕ} (q : Qubits s → ℂ) (z : ℂ) (w : Fin (Fintype.card (Qubits s)) → ℂ) :
    refl q z (ofF w) =
      ofF ((1 - (1 - z) • Matrix.vecMulVec (toF q) (star (toF q))) *ᵥ w) := by
  have h := toF_refl q z (ofF w)
  rw [toF_ofF] at h
  rw [← h, ofF_toF]


/-! ### The iterates and the full circuit -/

/-- The negation gate on the ancilla (a global sign). -/
noncomputable def negStep (s : ℕ) : OracleStep unitaryGateSet (fun _ : Fin 2 => s) (1 + s) :=
  gstep s (-1) neg_mem

lemma negStep_apply {s : ℕ} (orc : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ)
    (ψ : Qubits s → ℂ) :
    OracleStep.mat orc (negStep s) *ᵥ withZeroAnc 1 ψ = withZeroAnc 1 (-ψ) := by
  apply ext_jn
  intro b x
  rw [negStep, gate_val, withZeroAnc_jn, withZeroAnc_jn, withZeroAnc_jn]
  cases b <;> simp

/-- The oracles `R_π` (index `0`) and `R_ν` (index `1`). -/
noncomputable def orcOf {s : ℕ} (π ν : Qubits s → ℝ) : (k : Fin 2) → Matrix (Qubits s) (Qubits s) ℂ :=
  fun k => if k = 0 then qsampleRefl π else qsampleRefl ν

/-- One iterate `-(S_s(α) S_t(β))`. -/
noncomputable def iterC (s : ℕ) (α β : ℝ) :
    OracleCircuit unitaryGateSet (fun _ : Fin 2 => s) (1 + s) :=
  gadget s 1 β ++ gadget s 0 (-α) ++ [negStep s]

lemma iterC_apply {s : ℕ} {π ν : Qubits s → ℝ} (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (hν : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) (α β : ℝ) (ψ : Qubits s → ℂ) :
    OracleCircuit.unitary (iterC s α β) (orcOf π ν) *ᵥ withZeroAnc 1 ψ =
      withZeroAnc 1 (-(refl (qsample π) (Complex.exp (((-α : ℝ) : ℂ) * Complex.I))
        (refl (qsample ν) (Complex.exp ((β : ℂ) * Complex.I)) ψ))) := by
  have ho0 : orcOf π ν 0 = qsampleRefl π := by simp [orcOf]
  have ho1 : orcOf π ν 1 = qsampleRefl ν := by simp [orcOf]
  rw [iterC, unitary_append, unitary_append, unitary_cons, unitary_nil, Matrix.one_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [gadget_apply 1 β (orcOf π ν) (by rw [ho1]; exact qsampleRefl_invol hν hν1), ho1,
    gadget_refl]
  rw [gadget_apply 0 (-α) (orcOf π ν) (by rw [ho0]; exact qsampleRefl_invol hπ hπ1), ho0,
    gadget_refl]
  rw [negStep_apply]

/-- `l` iterates, the first acting first. -/
noncomputable def circ (s : ℕ) (α β : ℕ → ℝ) :
    ℕ → OracleCircuit unitaryGateSet (fun _ : Fin 2 => s) (1 + s)
  | 0 => []
  | j + 1 => circ s α β j ++ iterC s (α (j + 1)) (β (j + 1))

lemma circ_apply {s : ℕ} {π ν : Qubits s → ℝ} (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (hν : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) (α β : ℕ → ℝ) (j : ℕ) :
    OracleCircuit.unitary (circ s α β j) (orcOf π ν) *ᵥ withZeroAnc 1 (qsample π) =
      withZeroAnc 1 (ofF (FixedPointAA.Main.seqOp (toF (qsample π)) (toF (qsample ν)) α β j *ᵥ
        toF (qsample π))) := by
  induction j with
  | zero =>
    simp only [circ, unitary_nil, Matrix.one_mulVec, FixedPointAA.Main.seqOp, ofF_toF]
  | succ j ih =>
    rw [circ, unitary_append, ← Matrix.mulVec_mulVec, ih, iterC_apply hπ hπ1 hν hν1]
    congr 1
    rw [refl_ofF, refl_ofF]
    simp only [FixedPointAA.Main.seqOp, FixedPointAA.Main.G, FixedPointAA.Main.Ss,
      FixedPointAA.Main.St, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.neg_mul]
    funext x
    simp only [ofF, Pi.neg_apply, Complex.ofReal_neg, neg_mul]

/-! ### Query counting -/

lemma count_gadget {s : ℕ} (k k' : Fin 2) (φ : ℝ) :
    (gadget s k' φ).countP (OracleStep.IsQueryTo k) = if k' = k then 2 else 0 := by
  by_cases h : k' = k
  · subst h; simp [gadget, gstep, cq, OracleStep.IsQueryTo, List.countP_cons]
  · simp [gadget, gstep, cq, OracleStep.IsQueryTo, List.countP_cons, h]

lemma count_iterC {s : ℕ} (k : Fin 2) (α β : ℝ) :
    (iterC s α β).countP (OracleStep.IsQueryTo k) = 2 := by
  rw [iterC, List.countP_append, List.countP_append, count_gadget, count_gadget]
  have hn : [negStep s].countP (OracleStep.IsQueryTo k) = 0 := by
    simp [negStep, gstep, OracleStep.IsQueryTo]
  rw [hn]
  fin_cases k <;> simp

lemma count_circ {s : ℕ} (α β : ℕ → ℝ) (k : Fin 2) (j : ℕ) :
    (circ s α β j).queryCount k = 2 * j := by
  induction j with
  | zero => simp [circ, OracleCircuit.queryCount]
  | succ j ih =>
    unfold OracleCircuit.queryCount at ih ⊢
    rw [circ, List.countP_append, ih, count_iterC]
    ring


/-! ### The fixed-point bound `P_L ≥ 1 - δ²` -/

open FixedPointAA.Main in
lemma arcosh_le_log {x : ℝ} (hx : 1 ≤ x) : Real.arcosh x ≤ Real.log (2 * x) := by
  unfold Real.arcosh
  have h1 : Real.sqrt (x ^ 2 - 1) ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h2 : 0 < x + Real.sqrt (x ^ 2 - 1) := by
    have := Real.sqrt_nonneg (x ^ 2 - 1); linarith
  exact Real.log_le_log h2 (by linarith)

lemma chebT_abs_le (L : ℕ) {y : ℝ} (h0 : -1 ≤ y) (h1 : y ≤ 1) :
    |FixedPointAA.Main.chebT L y| ≤ 1 := by
  unfold FixedPointAA.Main.chebT
  rw [← Real.cos_arccos h0 h1, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

lemma gammaInv_le (L : ℕ) (hL : 0 < L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    FixedPointAA.Main.gammaInv L δ ≤ Real.exp ((Real.log (2 / δ) / L) ^ 2 / 2) := by
  unfold FixedPointAA.Main.gammaInv
  refine (Real.cosh_le_exp_half_sq _).trans ?_
  apply Real.exp_le_exp.2
  have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have ha0 : 0 ≤ Real.arcosh (1 / δ) := Real.arcosh_nonneg h1
  have ha1 : Real.arcosh (1 / δ) ≤ Real.log (2 / δ) := by
    have := arcosh_le_log h1
    rwa [show 2 * (1 / δ) = 2 / δ by ring] at this
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h3 : Real.arcosh (1 / δ) / L ≤ Real.log (2 / δ) / L := div_le_div_of_nonneg_right ha1 hL'.le
  have h4 : 0 ≤ Real.arcosh (1 / δ) / L := div_nonneg ha0 hL'.le
  have h5 : (Real.arcosh (1 / δ) / L) ^ 2 ≤ (Real.log (2 / δ) / L) ^ 2 := pow_le_pow_left₀ h4 h3 2
  linarith

lemma PL_ge (l : ℕ) {lam δ f0 : ℝ} (hf0 : 0 < f0) (hlam : f0 ≤ lam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hl : Real.log (2 / δ) / Real.sqrt f0 ≤ l) :
    1 - δ ^ 2 ≤ FixedPointAA.Main.PL (2 * l + 1) lam δ := by
  unfold FixedPointAA.Main.PL
  set L : ℕ := 2 * l + 1 with hL
  have hL0 : 0 < L := by omega
  set y := FixedPointAA.Main.gammaInv L δ * Real.sqrt (1 - lam) with hy
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hsf : 0 < Real.sqrt f0 := Real.sqrt_pos.2 hf0
  have hg0 : 0 ≤ FixedPointAA.Main.gammaInv L δ := by
    unfold FixedPointAA.Main.gammaInv; exact (Real.cosh_pos _).le
  have hy0 : 0 ≤ y := mul_nonneg hg0 (Real.sqrt_nonneg _)
  -- `log(2/δ)/L ≤ √f0 / 2`
  have hLr : (L : ℝ) = 2 * l + 1 := by rw [hL]; push_cast; ring
  have hq : Real.log (2 / δ) / L ≤ Real.sqrt f0 / 2 := by
    rw [div_le_iff₀ (by rw [hLr]; positivity)]
    have := (div_le_iff₀ hsf).1 hl
    rw [hLr]; nlinarith
  have hq0 : 0 ≤ Real.log (2 / δ) / L := div_nonneg hlog.le (by positivity)
  have hq2 : (Real.log (2 / δ) / L) ^ 2 ≤ f0 / 4 := by
    have := pow_le_pow_left₀ hq0 hq 2
    have e : (Real.sqrt f0 / 2) ^ 2 = f0 / 4 := by rw [div_pow, Real.sq_sqrt hf0.le]; norm_num
    linarith
  have hgam : FixedPointAA.Main.gammaInv L δ ≤ Real.exp (f0 / 8) :=
    (gammaInv_le L hL0 hδ0 hδ1).trans (Real.exp_le_exp.2 (by linarith))
  have hsq : Real.sqrt (1 - lam) ≤ Real.exp (-f0 / 2) := by
    rw [Real.exp_half]
    apply Real.sqrt_le_sqrt
    have := Real.add_one_le_exp (-f0)
    linarith
  have hy1 : y ≤ 1 := by
    calc y ≤ Real.exp (f0 / 8) * Real.exp (-f0 / 2) :=
          mul_le_mul hgam hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(3 * f0 / 8)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hT := chebT_abs_le L (by linarith) hy1
  have hT2 : FixedPointAA.Main.chebT L y ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (FixedPointAA.Main.chebT L y)]
  nlinarith [sq_nonneg δ]


/-! ### Norm preservation -/

lemma star_dot_swap {N : ℕ} (u v : Fin N → ℂ) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]

lemma reflM_mulVec {N : ℕ} (u v : Fin N → ℂ) (z : ℂ) :
    (1 - (1 - z) • Matrix.vecMulVec u (star u)) *ᵥ v = v - ((1 - z) * (star u ⬝ᵥ v)) • u := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

lemma reflM_norm {N : ℕ} (u v : Fin N → ℂ) (z : ℂ) (hu : star u ⬝ᵥ u = 1) (hz : star z * z = 1) :
    star ((1 - (1 - z) • Matrix.vecMulVec u (star u)) *ᵥ v) ⬝ᵥ
      ((1 - (1 - z) • Matrix.vecMulVec u (star u)) *ᵥ v) = star v ⬝ᵥ v := by
  rw [reflM_mulVec]
  set w := star u ⬝ᵥ v with hw
  have hvu : star v ⬝ᵥ u = star w := by rw [hw, star_dot_swap]
  set c := (1 - z) * w with hc
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  rw [hvu, ← hw, hu]
  rw [hc, star_mul]
  have hz' : star (1 - z) = 1 - star z := by simp
  rw [hz']
  linear_combination (w * star w) * hz

lemma exp_conj_mul (x : ℝ) : star (Complex.exp ((x : ℂ) * Complex.I)) *
    Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [mul_comm]; exact exp_mul_conj x

lemma seqOp_norm {N : ℕ} (sv T : Fin N → ℂ) (hs : star sv ⬝ᵥ sv = 1) (hT : star T ⬝ᵥ T = 1)
    (α β : ℕ → ℝ) (j : ℕ) (v : Fin N → ℂ) :
    star (FixedPointAA.Main.seqOp sv T α β j *ᵥ v) ⬝ᵥ (FixedPointAA.Main.seqOp sv T α β j *ᵥ v) =
      star v ⬝ᵥ v := by
  induction j with
  | zero => simp [FixedPointAA.Main.seqOp]
  | succ j ih =>
    simp only [FixedPointAA.Main.seqOp, FixedPointAA.Main.G, FixedPointAA.Main.Ss,
      FixedPointAA.Main.St, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.neg_mul, star_neg,
      neg_dotProduct, dotProduct_neg, neg_neg]
    have e : -((α (j + 1) : ℂ)) * Complex.I = ((-(α (j + 1)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, reflM_norm sv _ _ hs (exp_conj_mul _), reflM_norm T _ _ hT (exp_conj_mul _), ih]


/-! ### Trace distance of pure states -/

section TD

open scoped MatrixOrder

lemma trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hB0 : 0 ≤ B := hB.nonneg
  have hS : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB0
  have hSh : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  rw [← hS, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have := hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [hSh] at this
  exact this.trace_nonneg

/-- `‖P₁ − P₂‖₁ ≤ tr P₁ + tr P₂` for positive semidefinite `P₁, P₂`. -/
lemma traceNorm_psd_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P1 P2 : Matrix ι ι ℂ}
    (h1 : P1.PosSemidef) (h2 : P2.PosSemidef) :
    traceNorm (P1 - P2) ≤ P1.trace.re + P2.trace.re := by
  set X := P1 - P2 with hXdef
  have hX : X.IsHermitian := h1.1.sub h2.1
  have hsa : IsSelfAdjoint X := hX
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ X) := fun f =>
    (Matrix.finite_real_spectrum (A := X)).continuousOn f
  set sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1 with hsgn
  set S := cfc sgn X with hS
  have hnorm : traceNorm X = (X * S).trace.re := by
    unfold traceNorm
    have hXX : Xᴴ * X = X ^ 2 := by rw [hX.eq, sq]
    rw [hXX, ← cfc_pow_id (R := ℝ) X 2, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X]
    have hXS : X * S = cfc (fun x : ℝ => x * sgn x) X := by
      rw [hS, cfc_mul (fun x : ℝ => x) sgn X (hcont _) (hcont _), cfc_id' ℝ X]
    rw [hXS]
    congr 2
    refine cfc_congr fun x _ => ?_
    simp only [Function.comp, hsgn]
    rw [Real.sqrt_sq_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have h1S : (1 - S).PosSemidef := by
    have e : 1 - S = cfc (fun x : ℝ => (fun _ : ℝ => (1 : ℝ)) x - sgn x) X := by
      rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) sgn X (hcont _) (hcont _), cfc_const_one ℝ X]
    rw [e]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ => ?_)
    simp only [hsgn]
    split_ifs <;> norm_num
  have h1S' : (1 + S).PosSemidef := by
    have e : 1 + S = cfc (fun x : ℝ => (fun _ : ℝ => (1 : ℝ)) x + sgn x) X := by
      rw [cfc_add (a := X) (f := fun _ : ℝ => (1 : ℝ)) (g := sgn) (hf := hcont _) (hg := hcont _),
        cfc_const_one ℝ X]
    rw [e]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ => ?_)
    simp only [hsgn]
    split_ifs <;> norm_num
  rw [hnorm, hXdef, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have a1 := trace_mul_nonneg h1 h1S
  have a2 := trace_mul_nonneg h2 h1S'
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub] at a1
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add] at a2
  have b1 := (Complex.nonneg_iff.mp a1).1
  have b2 := (Complex.nonneg_iff.mp a2).1
  simp only [Complex.sub_re, Complex.add_re] at b1 b2
  linarith


lemma pureDensity_eq {ι : Type*} (v : ι → ℂ) : QVolKLS.pureDensity v = Matrix.vecMulVec v (star v) := by
  ext i j; simp [QVolKLS.pureDensity, Matrix.vecMulVec]

lemma pureDensity_psd {ι : Type*} [Fintype ι] (v : ι → ℂ) : (QVolKLS.pureDensity v).PosSemidef := by
  rw [pureDensity_eq]; exact Matrix.posSemidef_vecMulVec_self_star v

lemma pureDensity_trace {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (QVolKLS.pureDensity v).trace.re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, QVolKLS.pureDensity, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma traceDist_pure_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℂ)
    (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hb : ∑ i, ‖b i‖ ^ 2 = 1) :
    traceDist (QVolKLS.pureDensity a) (QVolKLS.pureDensity b) ≤ Real.sqrt (∑ i, ‖a i - b i‖ ^ 2) := by
  set D := ∑ i, ‖a i - b i‖ ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq2' : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    have h := norm_add_le x y
    nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]
  have hab : ∑ i, ‖a i + b i‖ ^ 2 ≤ 4 := by
    calc ∑ i, ‖a i + b i‖ ^ 2 ≤ ∑ i, (2 * ‖a i‖ ^ 2 + 2 * ‖b i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hsq2' _ _
      _ = 2 * ∑ i, ‖a i‖ ^ 2 + 2 * ∑ i, ‖b i‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 4 := by rw [ha, hb]; norm_num
  have hbound : ∀ t : ℝ, 0 < t →
      traceDist (QVolKLS.pureDensity a) (QVolKLS.pureDensity b) ≤ t ^ 2 + D / (4 * t ^ 2) := by
    intro t ht
    set x' : ι → ℂ := fun i => ((t / 2 : ℝ) : ℂ) * (a i + b i) +
      ((1 / (2 * t) : ℝ) : ℂ) * (a i - b i) with hx'
    set y' : ι → ℂ := fun i => ((t / 2 : ℝ) : ℂ) * (a i + b i) -
      ((1 / (2 * t) : ℝ) : ℂ) * (a i - b i) with hy'
    have hpol : QVolKLS.pureDensity a - QVolKLS.pureDensity b = QVolKLS.pureDensity x' - QVolKLS.pureDensity y' := by
      ext P Q
      simp only [QVolKLS.pureDensity, Matrix.sub_apply, Matrix.of_apply]
      simp only [hx', hy', map_add, map_sub, map_mul, Complex.conj_ofReal]
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      field_simp
      ring
    have hle := traceNorm_psd_sub_le (pureDensity_psd x') (pureDensity_psd y')
    rw [pureDensity_trace, pureDensity_trace] at hle
    have hpar : ∑ i, ‖x' i‖ ^ 2 + ∑ i, ‖y' i‖ ^ 2 =
        2 * ((t / 2) ^ 2 * ∑ i, ‖a i + b i‖ ^ 2) +
          2 * ((1 / (2 * t)) ^ 2 * ∑ i, ‖a i - b i‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hx', hy']
      set A : ℂ := ((t / 2 : ℝ) : ℂ) * (a q + b q)
      set B : ℂ := ((1 / (2 * t) : ℝ) : ℂ) * (a q - b q)
      have hA : ‖A‖ ^ 2 = (t / 2) ^ 2 * ‖a q + b q‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hB : ‖B‖ ^ 2 = (1 / (2 * t)) ^ 2 * ‖a q - b q‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hp' : ‖A + B‖ ^ 2 + ‖A - B‖ ^ 2 = 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_add, Complex.normSq_sub]
        ring
      rw [hp', hA, hB]
    unfold traceDist
    rw [hpol]
    have h4 : (t / 2) ^ 2 * ∑ i, ‖a i + b i‖ ^ 2 ≤ (t / 2) ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    have e3 : (1 / (2 * t)) ^ 2 * ∑ i, ‖a i - b i‖ ^ 2 = D / (4 * t ^ 2) := by
      rw [hD]; field_simp; ring
    have : traceNorm (QVolKLS.pureDensity x' - QVolKLS.pureDensity y') ≤
        2 * ((t / 2) ^ 2 * 4) + 2 * (D / (4 * t ^ 2)) := by
      rw [← e3]; linarith
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hsD := Real.sqrt_nonneg D
  have hδη : 0 < Real.sqrt D + η := by linarith
  set t := Real.sqrt ((Real.sqrt D + η) / 2) with ht
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = (Real.sqrt D + η) / 2 := Real.sq_sqrt (by linarith)
  have hb := hbound t htpos
  rw [ht2] at hb
  have hDsq : D = Real.sqrt D ^ 2 := (Real.sq_sqrt hD0).symm
  have hfrac : D / (4 * ((Real.sqrt D + η) / 2)) ≤ (Real.sqrt D + η) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hDsq, hsD, hη]
  linarith


lemma pureDensity_smul {ι : Type*} (c : ℂ) (hc : star c * c = 1) (a : ι → ℂ) :
    QVolKLS.pureDensity (fun i => c * a i) = QVolKLS.pureDensity a := by
  ext i j
  simp only [QVolKLS.pureDensity, Matrix.of_apply, map_mul]
  have : (starRingEnd ℂ) c * c = 1 := hc
  linear_combination (a i * (starRingEnd ℂ) (a j)) * this

lemma traceDist_close {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℂ)
    (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hb : ∑ i, ‖b i‖ ^ 2 = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : 1 - δ ^ 2 ≤ ‖∑ i, star (b i) * a i‖ ^ 2) :
    traceDist (QVolKLS.pureDensity a) (QVolKLS.pureDensity b) ≤ Real.sqrt 2 * δ := by
  set w := ∑ i, star (b i) * a i with hw
  have hwpos : 0 < ‖w‖ := by
    by_contra hcon
    have h0 : ‖w‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
    rw [h0] at h
    nlinarith
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
  set c : ℂ := star w / (‖w‖ : ℂ) with hc
  have hcc : star c * c = 1 := by
    rw [hc, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have hcn : ‖c‖ = 1 := by
    have : ‖c‖ ^ 2 = 1 := by
      have h2 := congrArg Complex.re hcc
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
      exact_mod_cast h2
    nlinarith [norm_nonneg c]
  set a' : ι → ℂ := fun i => c * a i with ha'
  have ha'n : ∑ i, ‖a' i‖ ^ 2 = 1 := by
    simp only [ha', norm_mul, hcn, one_mul]; exact ha
  have hw' : ∑ i, star (b i) * a' i = (‖w‖ : ℂ) := by
    have : ∑ i, star (b i) * a' i = c * w := by
      rw [hw, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [ha']; ring
    rw [this, hc, div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    field_simp
    push_cast; ring
  have hD : ∑ i, ‖a' i - b i‖ ^ 2 = 2 - 2 * ‖w‖ := by
    have hterm : ∀ i, ‖a' i - b i‖ ^ 2 = ‖a' i‖ ^ 2 + ‖b i‖ ^ 2 - 2 * (star (b i) * a' i).re := by
      intro i
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
        Complex.star_def, mul_comm ((starRingEnd ℂ) (b i)) (a' i)]
    simp only [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha'n, hb, ← Finset.mul_sum,
      ← Complex.re_sum, hw', Complex.ofReal_re]
    ring
  have hwge : 1 - δ ^ 2 ≤ ‖w‖ := by
    by_cases h1 : 1 ≤ ‖w‖
    · nlinarith [sq_nonneg δ]
    · rw [not_le] at h1
      nlinarith [norm_nonneg w]
  have hDle : ∑ i, ‖a' i - b i‖ ^ 2 ≤ 2 * δ ^ 2 := by rw [hD]; linarith
  rw [← pureDensity_smul c hcc a]
  calc traceDist (QVolKLS.pureDensity a') (QVolKLS.pureDensity b)
      ≤ Real.sqrt (∑ i, ‖a' i - b i‖ ^ 2) := traceDist_pure_le a' b ha'n hb
    _ ≤ Real.sqrt (2 * δ ^ 2) := Real.sqrt_le_sqrt hDle
    _ = Real.sqrt 2 * δ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hδ0]

end TD

/-! ### Assembly -/

lemma sum_norm_ofF {s : ℕ} (v : Fin (Fintype.card (Qubits s)) → ℂ) :
    ∑ x, ‖ofF v x‖ ^ 2 = (star v ⬝ᵥ v).re := by
  have h1 : ∑ x, ‖ofF v x‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    simp only [ofF]
    exact (eF s).sum_comp (fun i => ‖v i‖ ^ 2)
  rw [h1]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma dot_ofF {s : ℕ} (u : Qubits s → ℂ) (v : Fin (Fintype.card (Qubits s)) → ℂ) :
    ∑ x, star (u x) * ofF v x = star (toF u) ⬝ᵥ v := by
  rw [← dot_toF, toF_ofF]

lemma qsample_sq_sum {s : ℕ} {π : Qubits s → ℝ} (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1) :
    ∑ x, ‖qsample π x‖ ^ 2 = 1 := by
  have : ∀ x, ‖qsample π x‖ ^ 2 = π x := fun x => by
    simp only [qsample, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (hπ x)
  simp only [this]; exact h1

lemma query_arith {f0 ε : ℝ} (hf0 : 0 < f0) (hf1 : f0 ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (4 * ⌈Real.log (2 / (ε / 2)) / Real.sqrt f0⌉₊ : ℝ) ≤
      20 * f0 ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) := by
  have hsf : 0 < Real.sqrt f0 := Real.sqrt_pos.2 hf0
  have hsf1 : Real.sqrt f0 ≤ 1 := Real.sqrt_le_one.mpr hf1
  have hrp : f0 ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt f0 := by
    rw [Real.rpow_neg hf0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrp]
  have h2 : Real.log 2 < Real.log (1 / ε) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hε0]; linarith)
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL : Real.log (2 / (ε / 2)) = Real.log 4 + Real.log (1 / ε) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; field_simp; norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog3 : Real.log (2 / (ε / 2)) ≤ 3 * Real.log (1 / ε) := by
    rw [hL, h4]; linarith
  have hlogpos : 0 < Real.log (1 / ε) := by linarith
  have hx0 : 0 ≤ Real.log (2 / (ε / 2)) / Real.sqrt f0 := by
    rw [hL, h4]; exact div_nonneg (by linarith) hsf.le
  have hceil := Nat.ceil_lt_add_one hx0
  have hinv : 1 ≤ 1 / Real.sqrt f0 := by rw [le_div_iff₀ hsf]; linarith
  have hA : Real.log (2 / (ε / 2)) / Real.sqrt f0 ≤ 3 * Real.log (1 / ε) * (1 / Real.sqrt f0) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hlog3 (by positivity)
  have hB : (1 : ℝ) ≤ 2 * Real.log (1 / ε) * (1 / Real.sqrt f0) := by
    have : (1 : ℝ) ≤ 2 * Real.log (1 / ε) := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 2 * Real.log (1 / ε) * (1 / Real.sqrt f0) := mul_le_mul this hinv zero_le_one (by linarith)
  nlinarith

end L54

open QVolKLS
open QAlgorithms

/-- R. Zhang, arXiv:2610.04987 (held version, sha256 eee7a45e…), **Lemma 5.4 (Qsample conversion
[YLC14])**, p.42.

There is an absolute `C > 0` such that for every sample register of `s` qubits (sample space
`Ω = {0,1}^s`), every known `0 < f₀ ≤ 1` and every `0 < ε < 1/2` there is one circuit, using at most
`C f₀^{−1/2} log(1/ε)` calls to the controlled qsample reflections `R_π`, `R_ν`, such that for all
probability laws `π`, `ν` on `Ω` with `|⟨π|ν⟩|² ≥ f₀` it maps the supplied qsample `|0^a⟩ ⊗ |π⟩_S`
to `|0^a⟩ ⊗ |ν̃⟩_S` with `d_tr(|ν̃⟩⟨ν̃|, |ν⟩⟨ν|) ≤ ε`.

**Formalization Note.** The circuit uses arbitrary unitary gates (`unitaryGateSet`; the lemma counts
reflections only) and two oracles of arity `s`: oracle `0` is `R_π`, oracle `1` is `R_ν`; plain,
inverse and controlled calls each count one. It is chosen from `s`, `f₀`, `ε` before `π` and `ν`,
which it sees only through the oracles. Workspace (`a` qubits, first wires) starts and ends in
`|0⟩`. A law on any finite set is placed on `Ω` with zero weight on unused labels. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f0 ε : ℝ), 0 < f0 → f0 ≤ 1 → 0 < ε → ε < 1 / 2 →
      ∃ (a : ℕ) (c : OracleCircuit unitaryGateSet (fun _ : Fin 2 => s) (a + s)),
        ((c.queryCount 0 + c.queryCount 1 : ℕ) : ℝ) ≤ C * f0 ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) ∧
        ∀ π ν : Qubits s → ℝ, (∀ x, 0 ≤ π x) → ∑ x, π x = 1 → (∀ x, 0 ≤ ν x) → ∑ x, ν x = 1 →
          f0 ≤ ‖∑ x, qsample π x * qsample ν x‖ ^ 2 →
          ∃ νt : Qubits s → ℂ,
            opApply (c.unitary (fun k => if k = 0 then qsampleRefl π else qsampleRefl ν))
                (withZeroAnc a (qsample π)) = withZeroAnc a νt ∧
            traceDist (pureDensity νt) (pureDensity (qsample ν)) ≤ ε := by
  refine ⟨20, by norm_num, ?_⟩
  intro s f0 ε hf0 hf1 hε0 hε1
  set δ : ℝ := ε / 2 with hδ
  set l : ℕ := ⌈Real.log (2 / δ) / Real.sqrt f0⌉₊ with hl
  refine ⟨1, L54.circ s (FixedPointAA.Main.alpha l δ) (FixedPointAA.Main.beta l δ) l, ?_, ?_⟩
  · rw [L54.count_circ, L54.count_circ]
    have := L54.query_arith hf0 hf1 hε0 hε1
    push_cast
    rw [hl, hδ]
    linarith
  · intro π ν hπ hπ1 hν hν1 hf
    set sF := L54.toF (qsample π) with hsF
    set TF := L54.toF (qsample ν) with hTF
    set v := FixedPointAA.Main.seqOp sF TF (FixedPointAA.Main.alpha l δ)
      (FixedPointAA.Main.beta l δ) l *ᵥ sF with hv
    refine ⟨L54.ofF v, ?_, ?_⟩
    · rw [L54.opApply_eq_mulVec]
      exact L54.circ_apply hπ hπ1 hν hν1 _ _ l
    · have hs : star sF ⬝ᵥ sF = 1 := by rw [hsF, L54.dot_toF]; exact L54.qsample_norm hπ hπ1
      have hT : star TF ⬝ᵥ TF = 1 := by rw [hTF, L54.dot_toF]; exact L54.qsample_norm hν hν1
      have hlam_eq : ‖star TF ⬝ᵥ sF‖ ^ 2 = ‖∑ x, qsample π x * qsample ν x‖ ^ 2 := by
        rw [hTF, hsF, L54.dot_toF]
        congr 2
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [qsample, Complex.star_def, Complex.conj_ofReal]
        ring
      have hlam0 : 0 < ‖star TF ⬝ᵥ sF‖ ^ 2 := by rw [hlam_eq]; linarith
      have hδ0 : 0 < δ := by rw [hδ]; linarith
      have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
      have hsp := FixedPointAA.Main.success_probability sF TF hs hT _ rfl hlam0 l δ hδ0 hδ1
      have hPL := L54.PL_ge (lam := ‖star TF ⬝ᵥ sF‖ ^ 2) l hf0 (by rw [hlam_eq]; exact hf) hδ0 hδ1
        (Nat.le_ceil _)
      have hnorm : ∑ x, ‖L54.ofF v x‖ ^ 2 = 1 := by
        rw [L54.sum_norm_ofF, hv, L54.seqOp_norm sF TF hs hT, hs, Complex.one_re]
      have hclose : 1 - δ ^ 2 ≤ ‖∑ x, star (qsample ν x) * L54.ofF v x‖ ^ 2 := by
        rw [L54.dot_ofF, ← hTF, hv, hsp]; exact hPL
      have := L54.traceDist_close (L54.ofF v) (qsample ν) hnorm (L54.qsample_sq_sum hν hν1)
        hδ0.le (by rw [hδ]; linarith) hclose
      refine this.trans ?_
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [hδ]
      nlinarith
