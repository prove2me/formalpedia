-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.theorem_5_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-11-28T06:37:39.894803+00:00
-- url     : https://prove2.me/submissions/e4d96865-54a5-4bfa-b79b-2878b5265d60
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Theorems.hex_b9.hex_8e.Thm_QuantumLTF_Membership_Supplement_theorem_5_2
import Theorems.hex_c1.hex_31.Thm_QuantumLTF_Membership_Supplement_theorem_5_3
import Theorems.hex_14.hex_2e.Thm_QuantumLTF_Membership_Supplement_theorem_5_4_coherent
import Theorems.hex_80.hex_e0.Thm_QuantumLTF_Membership_Supplement_theorem_5_6
import Theorems.hex_f7.hex_ec.Thm_QuantumLTF_Membership_Supplement_main_parameter_certificate_58
import Theorems.hex_71.hex_f2.Thm_QuantumLTF_Membership_Supplement_corollary_5_5
import Theorems.hex_97.hex_cc.Thm_QuantumLTF_Membership_Supplement_probMixed_pad_stability
import Theorems.hex_a0.hex_81.Thm_QuantumLTF_Membership_Supplement_dirTensorPow_state
import Theorems.hex_5a.hex_5f.Thm_QuantumLTF_Membership_Supplement_tomography_process_unitary


section Sec0

open QAlgorithms

namespace QuantumLTF.Membership.S58

section Embed

variable {k n : ℕ}

/-- `y` and `z` agree off the range of `w`. -/
def AgreeOff (w : Fin k ↪ Fin n) (y z : Qubits n) : Prop :=
  ∀ a : Fin n, a ∉ Set.range w → y a = z a

/-- Replace the part of `z` on the wires `w` by `u`. -/
noncomputable def setPart (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) : Qubits n := by
  classical
  exact fun v => if h : v ∈ Set.range w then u (w.invOfMemRange ⟨v, h⟩) else z v

theorem setPart_emb (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) (a : Fin k) :
    setPart z w u (w a) = u a := by
  unfold setPart
  rw [dif_pos ⟨a, rfl⟩]
  congr 1
  apply w.injective
  rw [Function.Embedding.left_inv_of_invOfMemRange]

theorem setPart_off (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) {v : Fin n}
    (h : v ∉ Set.range w) : setPart z w u v = z v := by
  unfold setPart
  rw [dif_neg h]

theorem setPart_comp (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) :
    setPart z w u ∘ w = u := funext (setPart_emb z w u)

theorem agreeOff_setPart (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) :
    AgreeOff w (setPart z w u) z := fun _ h => setPart_off z w u h

theorem eq_of_comp_agree {w : Fin k ↪ Fin n} {y z : Qubits n} (h1 : y ∘ w = z ∘ w)
    (h2 : AgreeOff w y z) : y = z := by
  funext v
  by_cases hv : v ∈ Set.range w
  · obtain ⟨a, rfl⟩ := hv
    exact congrFun h1 a
  · exact h2 v hv

theorem eq_setPart_iff {w : Fin k ↪ Fin n} {y z : Qubits n} {u : Qubits k} :
    y = setPart z w u ↔ y ∘ w = u ∧ AgreeOff w y z := by
  constructor
  · rintro rfl
    exact ⟨setPart_comp z w u, agreeOff_setPart z w u⟩
  · rintro ⟨h1, h2⟩
    apply eq_of_comp_agree
    · rw [h1, setPart_comp]
    · intro a ha
      rw [h2 a ha, setPart_off z w u ha]

theorem setPart_setPart (z : Qubits n) (w : Fin k ↪ Fin n) (u u' : Qubits k) :
    setPart (setPart z w u) w u' = setPart z w u' := by
  apply eq_of_comp_agree
  · rw [setPart_comp, setPart_comp]
  · intro a ha
    rw [setPart_off _ w u' ha, setPart_off _ w u' ha, setPart_off _ w u ha]

theorem setPart_self (z : Qubits n) (w : Fin k ↪ Fin n) : setPart z w (z ∘ w) = z := by
  symm; rw [eq_setPart_iff]; exact ⟨rfl, fun _ _ => rfl⟩

theorem embedOp_of_agree (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    {y z : Qubits n} (h : AgreeOff w y z) : embedOp M w y z = M (y ∘ w) (z ∘ w) := by
  unfold embedOp
  rw [Matrix.of_apply]
  exact if_pos h

theorem embedOp_of_not_agree (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    {y z : Qubits n} (h : ¬ AgreeOff w y z) : embedOp M w y z = 0 := by
  unfold embedOp
  rw [Matrix.of_apply]
  exact if_neg h

/-- Basis vector as a plain function. -/
noncomputable abbrev bv (z : Qubits n) : Qubits n → ℂ := Pi.single z 1

theorem mat_ext_bv {A B : Matrix (Qubits n) (Qubits n) ℂ}
    (h : ∀ z, A.mulVec (bv z) = B.mulVec (bv z)) : A = B := by
  ext y z
  have := congrFun (h z) y
  simpa [Matrix.mulVec_single_one] using this

/-- Column formula for an embedded operator. -/
theorem embedOp_mulVec_bv (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (z : Qubits n) :
    (embedOp M w).mulVec (bv z) = ∑ u, M u (z ∘ w) • bv (setPart z w u) := by
  rw [Matrix.mulVec_single_one]
  funext y
  simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bv,
    Pi.single_apply]
  by_cases h : AgreeOff w y z
  · rw [embedOp_of_agree M w h]
    rw [Finset.sum_eq_single (y ∘ w)]
    · rw [if_pos ((eq_setPart_iff).2 ⟨rfl, h⟩), mul_one]
    · intro u _ hu
      rw [if_neg, mul_zero]
      intro hy
      exact hu ((eq_setPart_iff.1 hy).1).symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [embedOp_of_not_agree M w h]
    symm
    apply Finset.sum_eq_zero
    intro u _
    rw [if_neg, mul_zero]
    intro hy
    exact h (eq_setPart_iff.1 hy).2

theorem embedOp_mul (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  apply mat_ext_bv
  intro z
  rw [← Matrix.mulVec_mulVec, embedOp_mulVec_bv, embedOp_mulVec_bv, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, embedOp_mulVec_bv, setPart_comp, setPart_setPart,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u' _
  rw [← Finset.sum_smul, Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem agreeOff_trans_iff {m : ℕ} (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) (y z : Qubits n) :
    AgreeOff (w.trans e) y z ↔ AgreeOff e y z ∧ AgreeOff w (y ∘ e) (z ∘ e) := by
  constructor
  · intro h
    refine ⟨fun a ha => h a ?_, fun b hb => h (e b) ?_⟩
    · rintro ⟨c, rfl⟩; exact ha ⟨w c, rfl⟩
    · rintro ⟨c, hc⟩
      apply hb
      exact ⟨c, e.injective hc⟩
  · rintro ⟨h1, h2⟩ a ha
    by_cases hae : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hae
      apply h2 b
      rintro ⟨c, rfl⟩
      exact ha ⟨c, rfl⟩
    · exact h1 a hae

theorem embedOp_trans {m : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin m)
    (e : Fin m ↪ Fin n) : embedOp M (w.trans e) = embedOp (embedOp M w) e := by
  ext y z
  by_cases h : AgreeOff (w.trans e) y z
  · obtain ⟨h1, h2⟩ := (agreeOff_trans_iff w e y z).1 h
    rw [embedOp_of_agree M _ h, embedOp_of_agree _ e h1, embedOp_of_agree M w h2]
    rfl
  · rw [embedOp_of_not_agree M _ h]
    by_cases h1 : AgreeOff e y z
    · rw [embedOp_of_agree _ e h1, embedOp_of_not_agree]
      intro h2
      exact h ((agreeOff_trans_iff w e y z).2 ⟨h1, h2⟩)
    · rw [embedOp_of_not_agree _ e h1]

end Embed

/-! ### Oracle circuits: append, relabel -/

section Circ

variable {S : Set Gate} {r : ℕ} {a : Fin r → ℕ}

theorem unitary_nil {n : ℕ} (orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ) :
    OracleCircuit.unitary ([] : OracleCircuit S a n) orc = 1 := by
  simp [OracleCircuit.unitary]

theorem unitary_append {n : ℕ} (c₁ c₂ : OracleCircuit S a n)
    (orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ) :
    OracleCircuit.unitary (c₁ ++ c₂) orc = c₂.unitary orc * c₁.unitary orc := by
  simp [OracleCircuit.unitary, List.map_append, List.reverse_append, List.prod_append]

theorem unitary_cons {n : ℕ} (s : OracleStep S a n) (c : OracleCircuit S a n)
    (orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ) :
    OracleCircuit.unitary (s :: c) orc = c.unitary orc * s.mat orc := by
  simp [OracleCircuit.unitary]

theorem queryCount_append {n : ℕ} (c₁ c₂ : OracleCircuit S a n) (k : Fin r) :
    (c₁ ++ c₂).queryCount k = c₁.queryCount k + c₂.queryCount k := by
  simp [OracleCircuit.queryCount, List.countP_append]

theorem gateCount_append {n : ℕ} (c₁ c₂ : OracleCircuit S a n) :
    (c₁ ++ c₂).gateCount = c₁.gateCount + c₂.gateCount := by
  simp [OracleCircuit.gateCount, List.countP_append]

/-- Relabel the wires of a step along `e`, dropping any control. -/
def relabelStep {m n : ℕ} (e : Fin m ↪ Fin n) : OracleStep S a m → OracleStep S a n
  | .gate g => .gate ⟨g.gate, g.mem, g.wires.trans e⟩
  | .query k adj _ wires _ => .query k adj none (wires.trans e) (by simp)

def relabel {m n : ℕ} (c : OracleCircuit S a m) (e : Fin m ↪ Fin n) : OracleCircuit S a n :=
  c.map (relabelStep e)

theorem relabel_append {m n : ℕ} (c₁ c₂ : OracleCircuit S a m) (e : Fin m ↪ Fin n) :
    relabel (c₁ ++ c₂) e = relabel c₁ e ++ relabel c₂ e := by
  simp [relabel]

theorem relabel_unitary {m n : ℕ} (c : OracleCircuit S a m) (e : Fin m ↪ Fin n)
    (hc : QuantumLTF.Membership.Uncontrolled c)
    (orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ) :
    (relabel c e).unitary orc = embedOp (c.unitary orc) e := by
  induction c with
  | nil => simp [relabel, unitary_nil, embedOp_one]
  | cons s c ih =>
    have hc' : QuantumLTF.Membership.Uncontrolled c := fun st hst => hc st (List.mem_cons_of_mem _ hst)
    have hs := hc s List.mem_cons_self
    change OracleCircuit.unitary (relabelStep e s :: relabel c e) orc = _
    rw [unitary_cons, unitary_cons, ih hc', embedOp_mul]
    congr 1
    cases s with
    | gate g => simp only [relabelStep, OracleStep.mat]; exact embedOp_trans _ _ _
    | query k adj ctl wires hcw =>
      simp only at hs
      subst hs
      simp only [relabelStep, OracleStep.mat]
      exact embedOp_trans _ _ _

theorem relabel_queryCount {m n : ℕ} (c : OracleCircuit S a m) (e : Fin m ↪ Fin n) (k : Fin r) :
    (relabel c e).queryCount k = c.queryCount k := by
  unfold relabel OracleCircuit.queryCount
  rw [List.countP_map]
  congr 1
  funext s
  cases s <;> rfl

theorem relabel_gateCount {m n : ℕ} (c : OracleCircuit S a m) (e : Fin m ↪ Fin n) :
    (relabel c e).gateCount = c.gateCount := by
  unfold relabel OracleCircuit.gateCount
  rw [List.countP_map]
  congr 1
  funext s
  cases s <;> rfl

theorem relabel_uncontrolled {m n : ℕ} (c : OracleCircuit S a m) (e : Fin m ↪ Fin n) :
    QuantumLTF.Membership.Uncontrolled (relabel c e) := by
  intro st hst
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 hst
  cases s <;> simp [relabelStep]

end Circ

theorem agreeOff_symm {k n : ℕ} {w : Fin k ↪ Fin n} {y z : Qubits n} (h : AgreeOff w y z) :
    AgreeOff w z y := fun a ha => (h a ha).symm

theorem embedOp_star {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (star M) w = star (embedOp M w) := by
  ext y z
  rw [Matrix.star_apply]
  by_cases h : AgreeOff w y z
  · rw [embedOp_of_agree _ w h, embedOp_of_agree _ w (agreeOff_symm h), Matrix.star_apply]
  · rw [embedOp_of_not_agree _ w h, embedOp_of_not_agree _ w (fun h' => h (agreeOff_symm h')),
      star_zero]

theorem single_unitary {S : Set Gate} {r : ℕ} {ar : Fin r → ℕ} {n : ℕ} (s : OracleStep S ar n)
    (orc : (k : Fin r) → Matrix (Qubits (ar k)) (Qubits (ar k)) ℂ) :
    OracleCircuit.unitary [s] orc = s.mat orc := by
  simp [OracleCircuit.unitary]

theorem uncontrolled_append {S : Set Gate} {r : ℕ} {ar : Fin r → ℕ} {M : ℕ}
    {c₁ c₂ : OracleCircuit S ar M}
    (h₁ : Uncontrolled c₁) (h₂ : Uncontrolled c₂) : Uncontrolled (c₁ ++ c₂) := by
  intro st hst
  rcases List.mem_append.1 hst with h | h
  · exact h₁ st h
  · exact h₂ st h

/-! ### Inverse circuits -/

section Inv

variable {r : ℕ} {ar : Fin r → ℕ}

theorem star_gate_mem {g : Gate} (h : g ∈ gates12) : (⟨g.arity, star g.mat⟩ : Gate) ∈ gates12 :=
  ⟨Unitary.star_mem h.1, h.2.1, h.2.2⟩

def invStep {M : ℕ} : OracleStep gates12 ar M → OracleStep gates12 ar M
  | .gate g => .gate ⟨⟨g.gate.arity, star g.gate.mat⟩, star_gate_mem g.mem, g.wires⟩
  | .query k adj ctl w h => .query k (!adj) ctl w h

/-- The inverse circuit `c⁻`. -/
def invC {M : ℕ} (c : OracleCircuit gates12 ar M) : OracleCircuit gates12 ar M :=
  (c.map invStep).reverse

theorem invC_unitary {M : ℕ} (c : OracleCircuit gates12 ar M) (hc : Uncontrolled c)
    (orc : (k : Fin r) → Matrix (Qubits (ar k)) (Qubits (ar k)) ℂ) :
    (invC c).unitary orc = star (c.unitary orc) := by
  induction c with
  | nil => simp [invC, unitary_nil]
  | cons s c ih =>
    have hc' : Uncontrolled c := fun st hst => hc st (List.mem_cons_of_mem _ hst)
    have hs := hc s List.mem_cons_self
    have e : invC (s :: c) = invC c ++ [invStep s] := by simp [invC]
    rw [e, unitary_append, single_unitary, ih hc', unitary_cons, star_mul]
    congr 1
    cases s with
    | gate g => simp only [invStep, OracleStep.mat]; exact embedOp_star _ _
    | query k adj ctl w h =>
      simp only at hs; subst hs
      simp only [invStep, OracleStep.mat]
      rw [← embedOp_star]
      congr 1
      cases adj <;> simp

theorem invC_counts {M : ℕ} (c : OracleCircuit gates12 ar M) (hc : Uncontrolled c)
    (k : Fin r) :
    Uncontrolled (invC c) ∧ (invC c).queryCount k = c.queryCount k ∧
    (invC c).gateCount = c.gateCount := by
  refine ⟨?_, ?_, ?_⟩
  · intro st hst
    simp only [invC, List.mem_reverse, List.mem_map] at hst
    obtain ⟨s, hs, rfl⟩ := hst
    have := hc s hs
    cases s with
    | gate g => trivial
    | query k adj ctl w h => simpa [invStep] using this
  · simp only [invC, OracleCircuit.queryCount, List.countP_reverse, List.countP_map]
    congr 1; funext s; cases s <;> rfl
  · simp only [invC, OracleCircuit.gateCount, List.countP_reverse, List.countP_map]
    congr 1; funext s; cases s <;> rfl

end Inv

/-! ### Substitution -/

section Subst

variable {k u m : ℕ}

/-- Replace each oracle call of a step by `d` (or `d⁻` for an inverse call) on the call's wires. -/
def substStep (d : OracleCircuit gates12 (fun _ : Fin 1 => u) k) :
    OracleStep gates12 (fun _ : Fin 1 => k) m → OracleCircuit gates12 (fun _ : Fin 1 => u) m
  | .gate g => [.gate g]
  | .query _ adj _ e _ => relabel (if adj then invC d else d) e

/-- Substitute the circuit `d` (on `k` wires, calling an oracle of arity `u`) for every call of the
oracle of `c` (arity `k`); inverse calls become `d⁻`. -/
def subst (c : OracleCircuit gates12 (fun _ : Fin 1 => k) m)
    (d : OracleCircuit gates12 (fun _ : Fin 1 => u) k) :
    OracleCircuit gates12 (fun _ : Fin 1 => u) m :=
  c.flatMap (substStep d)

theorem substStep_unitary (d : OracleCircuit gates12 (fun _ : Fin 1 => u) k) (hd : Uncontrolled d)
    (O : Matrix (Qubits u) (Qubits u) ℂ) (s : OracleStep gates12 (fun _ : Fin 1 => k) m)
    (hs : Uncontrolled [s]) :
    ((substStep d s).unitary fun _ => O) = s.mat fun _ => d.unitary fun _ => O := by
  cases s with
  | gate g => simp only [substStep]; rw [single_unitary]; rfl
  | query j adj ctl e h =>
    have hctl : ctl = none := hs _ List.mem_cons_self
    subst hctl
    simp only [substStep]
    rw [relabel_unitary _ _ (by split_ifs; exacts [(invC_counts d hd 0).1, hd])]
    simp only [OracleStep.mat]
    congr 1
    cases adj
    · simp
    · simp only [if_true]; exact invC_unitary d hd _

theorem subst_unitary (c : OracleCircuit gates12 (fun _ : Fin 1 => k) m) (hc : Uncontrolled c)
    (d : OracleCircuit gates12 (fun _ : Fin 1 => u) k) (hd : Uncontrolled d)
    (O : Matrix (Qubits u) (Qubits u) ℂ) :
    (subst c d).unitary (fun _ => O) = c.unitary (fun _ => d.unitary (fun _ => O)) := by
  induction c with
  | nil => simp [subst, unitary_nil]
  | cons s c ih =>
    have hc' : Uncontrolled c := fun st hst => hc st (List.mem_cons_of_mem _ hst)
    have hs : Uncontrolled [s] := fun st hst => by
      simp at hst; subst hst; exact hc _ List.mem_cons_self
    have e : subst (s :: c) d = substStep d s ++ subst c d := by simp [subst]
    rw [e, unitary_append, ih hc', substStep_unitary d hd O s hs, unitary_cons]

theorem subst_counts (c : OracleCircuit gates12 (fun _ : Fin 1 => k) m) (hc : Uncontrolled c)
    (d : OracleCircuit gates12 (fun _ : Fin 1 => u) k) (hd : Uncontrolled d) :
    Uncontrolled (subst c d) ∧ (subst c d).queryCount 0 = c.queryCount 0 * d.queryCount 0 ∧
    (subst c d).gateCount = c.gateCount + c.queryCount 0 * d.gateCount := by
  induction c with
  | nil => exact ⟨fun st hst => by simp [subst] at hst, by simp [subst, OracleCircuit.queryCount],
      by simp [subst, OracleCircuit.gateCount, OracleCircuit.queryCount]⟩
  | cons s c ih =>
    have hc' : Uncontrolled c := fun st hst => hc st (List.mem_cons_of_mem _ hst)
    obtain ⟨u1, q1, g1⟩ := ih hc'
    have e : subst (s :: c) d = substStep d s ++ subst c d := by simp [subst]
    have hsplit : (s :: c) = [s] ++ c := rfl
    rw [e, hsplit, queryCount_append, gateCount_append, queryCount_append, gateCount_append, q1, g1]
    cases s with
    | gate g =>
      refine ⟨uncontrolled_append (fun st hst => ?_) u1, ?_, ?_⟩
      · simp [substStep] at hst; subst hst; trivial
      · simp [substStep, OracleCircuit.queryCount, OracleStep.IsQueryTo]
      · simp [substStep, OracleCircuit.gateCount, OracleCircuit.queryCount,
          OracleStep.IsQueryTo]; ring
    | query j adj ctl e' h =>
      have hk : j = 0 := Subsingleton.elim _ _
      subst hk
      have hI := invC_counts d hd 0
      have e1 : OracleCircuit.queryCount [OracleStep.query (S := gates12)
          (a := fun _ : Fin 1 => k) 0 adj ctl e' h] 0 = 1 := by
        simp [OracleCircuit.queryCount, OracleStep.IsQueryTo]
      have e2 : OracleCircuit.gateCount [OracleStep.query (S := gates12)
          (a := fun _ : Fin 1 => k) 0 adj ctl e' h] = 0 := by simp [OracleCircuit.gateCount]
      refine ⟨uncontrolled_append (relabel_uncontrolled _ _) u1, ?_, ?_⟩
      · simp only [substStep]
        rw [relabel_queryCount, e1]
        cases adj
        · simp only [Bool.false_eq_true, if_false]; ring
        · simp only [if_true]; rw [hI.2.1]; ring
      · simp only [substStep]
        rw [relabel_gateCount, e1, e2]
        cases adj
        · simp only [Bool.false_eq_true, if_false]; ring
        · simp only [if_true]; rw [hI.2.2]; ring

end Subst

end QuantumLTF.Membership.S58


end Sec0

section Sec1

/-!
# S58_S3 Bridge: generic measurement / probability infrastructure for Theorem 5.8's model

Namespace `QuantumLTF.Membership.S58` (core machinery in `QuantumLTF.Membership.S58.B`).
See STATEMENTS.md for the list of exported statements.
-/

/-! ### Part A -/

open QAlgorithms QuantumLTF.Membership.Supplement
open scoped ComplexConjugate

namespace QuantumLTF.Membership.S58.B

section Core

variable {k n : ℕ}

/-- `y` and `z` agree off the range of `w`. -/
def AgreeOff (w : Fin k ↪ Fin n) (y z : Qubits n) : Prop :=
  ∀ a : Fin n, a ∉ Set.range w → y a = z a

/-- Replace the part of `z` on the wires `w` by `u`. -/
noncomputable def setPart (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) : Qubits n := by
  classical
  exact fun v => if h : v ∈ Set.range w then u (w.invOfMemRange ⟨v, h⟩) else z v

theorem setPart_emb (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) (a : Fin k) :
    setPart z w u (w a) = u a := by
  unfold setPart
  rw [dif_pos ⟨a, rfl⟩]
  congr 1
  apply w.injective
  rw [Function.Embedding.left_inv_of_invOfMemRange]

theorem setPart_off (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) {v : Fin n}
    (h : v ∉ Set.range w) : setPart z w u v = z v := by
  unfold setPart
  rw [dif_neg h]

theorem setPart_comp (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) :
    setPart z w u ∘ w = u := funext (setPart_emb z w u)

theorem agreeOff_setPart (z : Qubits n) (w : Fin k ↪ Fin n) (u : Qubits k) :
    AgreeOff w (setPart z w u) z := fun _ h => setPart_off z w u h

theorem eq_of_comp_agree {w : Fin k ↪ Fin n} {y z : Qubits n} (h1 : y ∘ w = z ∘ w)
    (h2 : AgreeOff w y z) : y = z := by
  funext v
  by_cases hv : v ∈ Set.range w
  · obtain ⟨a, rfl⟩ := hv
    exact congrFun h1 a
  · exact h2 v hv

theorem setPart_setPart (z : Qubits n) (w : Fin k ↪ Fin n) (u u' : Qubits k) :
    setPart (setPart z w u) w u' = setPart z w u' := by
  apply eq_of_comp_agree
  · rw [setPart_comp, setPart_comp]
  · intro a ha
    rw [setPart_off _ w u' ha, setPart_off _ w u' ha, setPart_off _ w u ha]

theorem setPart_self (z : Qubits n) (w : Fin k ↪ Fin n) : setPart z w (z ∘ w) = z := by
  apply eq_of_comp_agree
  · rw [setPart_comp]
  · exact agreeOff_setPart z w _

theorem embedOp_of_agree (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    {y z : Qubits n} (h : AgreeOff w y z) : embedOp M w y z = M (y ∘ w) (z ∘ w) := by
  unfold embedOp
  rw [Matrix.of_apply]
  exact if_pos h

theorem embedOp_of_not_agree (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    {y z : Qubits n} (h : ¬ AgreeOff w y z) : embedOp M w y z = 0 := by
  unfold embedOp
  rw [Matrix.of_apply]
  exact if_neg h

/-- The complement configurations: strings that are `false` on the wires `w`. -/
abbrev Comp (w : Fin k ↪ Fin n) := {c : Qubits n // c ∘ w = fun _ => false}

/-- Glue a configuration `u` on the wires `w` with a complement configuration. -/
noncomputable def glue (w : Fin k ↪ Fin n) (u : Qubits k) (c : Comp w) : Qubits n :=
  setPart c.1 w u

/-- The splitting of a register along a wire embedding. -/
noncomputable def glueEquiv (w : Fin k ↪ Fin n) : Qubits k × Comp w ≃ Qubits n where
  toFun p := glue w p.1 p.2
  invFun z := (z ∘ w, ⟨setPart z w (fun _ => false), setPart_comp _ _ _⟩)
  left_inv := by
    rintro ⟨u, c, hc⟩
    simp only [glue]
    refine Prod.ext (setPart_comp _ _ _) (Subtype.ext ?_)
    simp only
    rw [setPart_setPart, ← hc, setPart_self]
  right_inv := by
    intro z
    simp only [glue]
    rw [setPart_setPart, setPart_self]

theorem glue_comp (w : Fin k ↪ Fin n) (u : Qubits k) (c : Comp w) : glue w u c ∘ w = u :=
  setPart_comp _ _ _

theorem glue_off (w : Fin k ↪ Fin n) (u : Qubits k) (c : Comp w) {v : Fin n}
    (h : v ∉ Set.range w) : glue w u c v = c.1 v := setPart_off _ _ _ h

theorem glue_inj (w : Fin k ↪ Fin n) {u u' : Qubits k} {c c' : Comp w}
    (h : glue w u c = glue w u' c') : u = u' ∧ c = c' :=
  Prod.mk.inj ((glueEquiv w).injective h)

theorem agreeOff_glue (w : Fin k ↪ Fin n) (u u' : Qubits k) (c c' : Comp w) :
    AgreeOff w (glue w u c) (glue w u' c') ↔ c = c' := by
  constructor
  · intro h
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      have h1 := congrFun c.2 b
      have h2 := congrFun c'.2 b
      simp only [Function.comp_apply] at h1 h2
      rw [h1, h2]
    · have := h a ha
      rwa [glue_off w u c ha, glue_off w u' c' ha] at this
  · rintro rfl a ha
    rw [glue_off w u c ha, glue_off w u' c ha]

theorem sum_split {M : Type*} [AddCommMonoid M] (w : Fin k ↪ Fin n) (f : Qubits n → M) :
    ∑ z, f z = ∑ c : Comp w, ∑ u : Qubits k, f (glue w u c) := by
  rw [← (glueEquiv w).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem embedOp_glue (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (u u' : Qubits k) (c c' : Comp w) :
    embedOp M w (glue w u c) (glue w u' c') = if c = c' then M u u' else 0 := by
  by_cases h : c = c'
  · rw [if_pos h, embedOp_of_agree M w ((agreeOff_glue w u u' c c').2 h), glue_comp, glue_comp]
  · rw [if_neg h, embedOp_of_not_agree M w (fun h' => h ((agreeOff_glue w u u' c c').1 h'))]

open Classical in
noncomputable instance (w : Fin k ↪ Fin n) (y z : Qubits n) : Decidable (AgreeOff w y z) :=
  Classical.dec _

/-- Slice of a vector at the complement configuration `c`. -/
noncomputable def slice (w : Fin k ↪ Fin n) (Ψ : Qubits n → ℂ) (c : Comp w) : Qubits k → ℂ :=
  fun u => Ψ (glue w u c)

theorem embedOp_mulVec_slice (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (Ψ : Qubits n → ℂ) (c : Comp w) :
    slice w ((embedOp M w).mulVec Ψ) c = M.mulVec (slice w Ψ c) := by
  funext u
  simp only [slice, Matrix.mulVec, dotProduct]
  rw [sum_split w]
  simp only [embedOp_glue, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]


/-- Reduced density matrix of the (unnormalized) vector `Ψ` on the wires `w`: the partial trace
over all other wires (same shape as `measChannelOut`). -/
noncomputable def redDM (w : Fin k ↪ Fin n) (Ψ : Qubits n → ℂ) :
    Matrix (Qubits k) (Qubits k) ℂ :=
  Matrix.of fun y y' => ∑ z : Qubits n, ∑ z' : Qubits n,
    if z ∘ w = y ∧ z' ∘ w = y' ∧ AgreeOff w z z' then Ψ z * conj (Ψ z') else 0

theorem redDM_apply (w : Fin k ↪ Fin n) (Ψ : Qubits n → ℂ) (y y' : Qubits k) :
    redDM w Ψ y y' = ∑ c : Comp w, slice w Ψ c y * conj (slice w Ψ c y') := by
  unfold redDM
  rw [Matrix.of_apply, sum_split w]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [sum_split w]
    simp only [glue_comp, agreeOff_glue, true_and, slice]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single y']
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro c' _ hc'
      apply Finset.sum_eq_zero
      intro u' _
      simp [Ne.symm hc']
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro z' _
    simp [glue_comp, hb]
  · simp


theorem redDM_eq_sum (w : Fin k ↪ Fin n) (Ψ : Qubits n → ℂ) :
    redDM w Ψ = ∑ c : Comp w, Matrix.vecMulVec (slice w Ψ c) (star (slice w Ψ c)) := by
  ext y y'
  rw [redDM_apply, Matrix.sum_apply]
  simp [Matrix.vecMulVec_apply]

theorem act_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (z : ι) :
    act A ψ z = (A.mulVec (fun i => ψ i)) z := rfl

theorem prob_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (z : ι) :
    prob ψ z = ‖ψ z‖ ^ 2 := by
  unfold prob
  rw [ket, EuclideanSpace.inner_single_left]
  simp

theorem probEvent_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι)
    (P : ι → Prop) [DecidablePred P] :
    probEvent ψ P = ∑ z, if P z then ‖ψ z‖ ^ 2 else 0 := by
  unfold probEvent
  rw [Finset.sum_filter]
  simp [prob_eq]

/-- **(a) Subsystem measurement, general wires.** -/
theorem probEvent_embedOp_eq_probMixed (T : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (Ψ : EuclideanSpace ℂ (Qubits n)) (P : Qubits k → Prop) [DecidablePred P] :
    probEvent (act (embedOp T w) Ψ) (fun z => P (z ∘ w)) =
      probMixed T (redDM w (fun z => Ψ z)) P := by
  classical
  rw [probEvent_eq_sum, sum_split w]
  have h1 : ∀ (c : Comp w) (u : Qubits k),
      act (embedOp T w) Ψ (glue w u c) =
        (T.mulVec (slice w (fun z => Ψ z) c)) u := by
    intro c u
    rw [act_apply, ← embedOp_mulVec_slice]
    rfl
  simp only [glue_comp, h1]
  unfold probMixed
  rw [Finset.sum_filter, redDM_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply]
    rw [← Matrix.star_mulVec]
    simp [Complex.mul_conj, Complex.sq_norm]
  · simp


/-- The first `N` wires of an embedding of `N + e` wires. -/
def leftEmb {N e M : ℕ} (w : Fin (N + e) ↪ Fin M) : Fin N ↪ Fin M :=
  (⟨Fin.castAdd e, Fin.castAdd_injective N e⟩ : Fin N ↪ Fin (N + e)).trans w

/-- **Padding.** If the wires `w (natAdd N j)` are in `|0⟩` in `Ψ`, the reduced state on `w` is
`padDensity` of the reduced state on the first `N` wires. -/
theorem redDM_pad {N e M : ℕ} (w : Fin (N + e) ↪ Fin M) (Ψ : Qubits M → ℂ)
    (hΨ : ∀ z, Ψ z ≠ 0 → ∀ j : Fin e, z (w (Fin.natAdd N j)) = false) :
    redDM w Ψ = padDensity e (redDM (leftEmb w) Ψ) := by
  ext z z'
  unfold padDensity redDM
  simp only [Matrix.of_apply]
  by_cases hz : (∀ j : Fin e, z (Fin.natAdd N j) = false) ∧ (∀ j : Fin e, z' (Fin.natAdd N j) = false)
  · rw [if_pos hz]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    by_cases hf : Ψ x * conj (Ψ x') = 0
    · simp [hf]
    · have hx : Ψ x ≠ 0 := fun h => hf (by simp [h])
      have hx' : Ψ x' ≠ 0 := fun h => hf (by simp [h])
      have h1 := hΨ x hx
      have h2 := hΨ x' hx'
      have key : (x ∘ w = z ∧ x' ∘ w = z' ∧ AgreeOff w x x') ↔
          (x ∘ (leftEmb w) = (fun i => z (Fin.castAdd e i)) ∧
            x' ∘ (leftEmb w) = (fun i => z' (Fin.castAdd e i)) ∧ AgreeOff (leftEmb w) x x') := by
        constructor
        · rintro ⟨a, b, c⟩
          refine ⟨?_, ?_, ?_⟩
          · funext i; exact congrFun a (Fin.castAdd e i)
          · funext i; exact congrFun b (Fin.castAdd e i)
          · intro v hv
            by_cases hvw : v ∈ Set.range w
            · obtain ⟨i, rfl⟩ := hvw
              induction i using Fin.addCases with
              | left i => exact absurd ⟨i, rfl⟩ hv
              | right j => rw [h1 j, h2 j]
            · exact c v hvw
        · rintro ⟨a, b, c⟩
          refine ⟨?_, ?_, ?_⟩
          · funext i
            induction i using Fin.addCases with
            | left i => exact congrFun a i
            | right j => simp only [Function.comp_apply]; rw [h1 j, hz.1 j]
          · funext i
            induction i using Fin.addCases with
            | left i => exact congrFun b i
            | right j => simp only [Function.comp_apply]; rw [h2 j, hz.2 j]
          · intro v hv
            apply c v
            rintro ⟨i, rfl⟩
            exact hv ⟨Fin.castAdd e i, rfl⟩
      simp only [key]
  · rw [if_neg hz]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => ?_
    split_ifs with hc
    · obtain ⟨a, b, -⟩ := hc
      by_contra hf
      have hx : Ψ x ≠ 0 := fun h => hf (by simp [h])
      have hx' : Ψ x' ≠ 0 := fun h => hf (by simp [h])
      apply hz
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := congrFun a (Fin.natAdd N j)
        simp only [Function.comp_apply] at this
        rw [← this]; exact hΨ x hx j
      · have := congrFun b (Fin.natAdd N j)
        simp only [Function.comp_apply] at this
        rw [← this]; exact hΨ x' hx' j
    · rfl

end Core
end QuantumLTF.Membership.S58.B


/-! ### Part B -/

open QAlgorithms QuantumLTF.Membership.Supplement
open scoped ComplexConjugate

namespace QuantumLTF.Membership.S58.B

section Trans

variable {k n : ℕ}

theorem agreeOff_trans_iff {m : ℕ} (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) (y z : Qubits n) :
    AgreeOff (w.trans e) y z ↔ AgreeOff e y z ∧ AgreeOff w (y ∘ e) (z ∘ e) := by
  constructor
  · intro h
    refine ⟨fun a ha => h a ?_, fun b hb => h (e b) ?_⟩
    · rintro ⟨c, rfl⟩; exact ha ⟨w c, rfl⟩
    · rintro ⟨c, hc⟩
      apply hb
      exact ⟨c, e.injective hc⟩
  · rintro ⟨h1, h2⟩ a ha
    by_cases hae : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hae
      apply h2 b
      rintro ⟨c, rfl⟩
      exact ha ⟨c, rfl⟩
    · exact h1 a hae

theorem glue_comp_trans {o : ℕ} (v : Fin o ↪ Fin k) (w : Fin k ↪ Fin n) (u : Qubits k)
    (c : Comp w) : glue w u c ∘ ⇑(v.trans w) = u ∘ v := by
  funext i
  exact congrFun (glue_comp w u c) (v i)

theorem redDM_trans {o : ℕ} (v : Fin o ↪ Fin k) (w : Fin k ↪ Fin n) (Ψ : Qubits n → ℂ) :
    redDM (v.trans w) Ψ = ∑ c : Comp w, redDM v (slice w Ψ c) := by
  ext y y'
  simp only [redDM, Matrix.of_apply, Matrix.sum_apply]
  rw [sum_split w]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_split w]
  simp only [glue_comp_trans, agreeOff_trans_iff, agreeOff_glue, glue_comp, slice]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [Ne.symm hc']
  · simp


theorem redDM_smul (w : Fin k ↪ Fin n) (a : ℂ) (Ψ : Qubits n → ℂ) :
    redDM w (fun z => a * Ψ z) = (a * conj a) • redDM w Ψ := by
  ext y y'
  simp only [redDM, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  split_ifs
  · simp only [map_mul]; ring
  · simp

theorem redDM_zero (w : Fin k ↪ Fin n) : redDM w (0 : Qubits n → ℂ) = 0 := by
  ext y y'
  simp [redDM]

/-- Zero-extension of a vector on the wires `κ`. -/
noncomputable def padF {m M : ℕ} (κ : Fin m ↪ Fin M) (Φ : Qubits m → ℂ) : Qubits M → ℂ :=
  fun z => if (∀ j : Fin M, j ∉ Set.range κ → z j = false) then Φ (z ∘ κ) else 0

/-- The all-false complement configuration. -/
def zeroC {m M : ℕ} (κ : Fin m ↪ Fin M) : Comp κ := ⟨fun _ => false, rfl⟩

theorem glue_zero_iff {m M : ℕ} (κ : Fin m ↪ Fin M) (u : Qubits m) (c : Comp κ) :
    (∀ j : Fin M, j ∉ Set.range κ → glue κ u c j = false) ↔ c = zeroC κ := by
  constructor
  · intro h
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ Set.range κ
    · obtain ⟨b, rfl⟩ := ha
      exact congrFun c.2 b
    · rw [← glue_off κ u c ha]; exact h a ha
  · rintro rfl j hj
    rw [glue_off κ u _ hj]; rfl

theorem slice_padF {m M : ℕ} (κ : Fin m ↪ Fin M) (Φ : Qubits m → ℂ) (c : Comp κ) :
    slice κ (padF κ Φ) c = if c = zeroC κ then Φ else 0 := by
  classical
  funext u
  simp only [slice, padF, glue_comp]
  by_cases h : c = zeroC κ
  · rw [if_pos ((glue_zero_iff κ u c).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((glue_zero_iff κ u c).1 h')), if_neg h]; rfl

theorem funext_slice {m M : ℕ} (κ : Fin m ↪ Fin M) {Ψ Ψ' : Qubits M → ℂ}
    (h : ∀ c, slice κ Ψ c = slice κ Ψ' c) : Ψ = Ψ' := by
  funext z
  obtain ⟨p, rfl⟩ := (glueEquiv κ).surjective z
  exact congrFun (h p.2) p.1


theorem mulVec_embedOp_padF {m M : ℕ} (κ : Fin m ↪ Fin M) (L : Matrix (Qubits m) (Qubits m) ℂ)
    (Φ : Qubits m → ℂ) :
    (embedOp L κ).mulVec (padF κ Φ) = padF κ (L.mulVec Φ) := by
  apply funext_slice κ
  intro c
  rw [embedOp_mulVec_slice, slice_padF, slice_padF]
  split_ifs
  · rfl
  · simp

theorem redDM_padF_trans {m M o : ℕ} (κ : Fin m ↪ Fin M) (out : Fin o ↪ Fin m)
    (Φ : Qubits m → ℂ) : redDM (out.trans κ) (padF κ Φ) = redDM out Φ := by
  rw [redDM_trans]
  simp only [slice_padF]
  simp [apply_ite (redDM out), redDM_zero]

theorem mulVec_preserves_zero {m M e : ℕ} (κ : Fin m ↪ Fin M) (f : Fin e ↪ Fin M)
    (hd : ∀ i j, κ i ≠ f j) (L : Matrix (Qubits m) (Qubits m) ℂ) (Ψ : Qubits M → ℂ)
    (hΨ : ∀ z, Ψ z ≠ 0 → ∀ j, z (f j) = false) :
    ∀ z, (embedOp L κ).mulVec Ψ z ≠ 0 → ∀ j, z (f j) = false := by
  intro z hz j
  simp only [Matrix.mulVec, dotProduct] at hz
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have h1 : embedOp L κ z x ≠ 0 := left_ne_zero_of_mul hx
  have h2 : Ψ x ≠ 0 := right_ne_zero_of_mul hx
  have hag : AgreeOff κ z x := by
    by_contra h
    exact h1 (embedOp_of_not_agree L κ h)
  rw [hag (f j) (by rintro ⟨i, hi⟩; exact hd i j hi), hΨ x h2 j]

/-! ### Post-selection -/

/-- The part of `Ψ` on which the flag wires `f` read a string in `good`. -/
noncomputable def goodPart {r : ℕ} (f : Fin r ↪ Fin n) (good : Set (Qubits r))
    (Ψ : Qubits n → ℂ) : Qubits n → ℂ :=
  fun z => by classical exact if z ∘ f ∈ good then Ψ z else 0

/-- `L` does not change the wires `f`. -/
def KeepsWires {r : ℕ} (f : Fin r ↪ Fin n) (L : Matrix (Qubits n) (Qubits n) ℂ) : Prop :=
  ∀ z z', L z z' ≠ 0 → z ∘ f = z' ∘ f

theorem keepsWires_embedOp {r m : ℕ} (f : Fin r ↪ Fin n) (w : Fin m ↪ Fin n)
    (hd : ∀ i j, w i ≠ f j) (L : Matrix (Qubits m) (Qubits m) ℂ) : KeepsWires f (embedOp L w) := by
  intro z z' h
  have hag : AgreeOff w z z' := by
    by_contra h'
    exact h (embedOp_of_not_agree L w h')
  funext j
  exact hag (f j) (by rintro ⟨i, hi⟩; exact hd i j hi)

theorem keepsWires_mul {r : ℕ} (f : Fin r ↪ Fin n) {A B : Matrix (Qubits n) (Qubits n) ℂ}
    (hA : KeepsWires f A) (hB : KeepsWires f B) : KeepsWires f (A * B) := by
  intro z z' h
  simp only [Matrix.mul_apply] at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hA z x (left_ne_zero_of_mul hx)).trans (hB x z' (right_ne_zero_of_mul hx))

theorem mulVec_goodPart {r : ℕ} (f : Fin r ↪ Fin n) (good : Set (Qubits r))
    (L : Matrix (Qubits n) (Qubits n) ℂ) (hL : KeepsWires f L) (Ψ : Qubits n → ℂ) :
    L.mulVec (goodPart f good Ψ) = goodPart f good (L.mulVec Ψ) := by
  classical
  funext z
  simp only [Matrix.mulVec, dotProduct, goodPart]
  by_cases hz : z ∘ f ∈ good
  · simp only [hz, if_true]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : L z x = 0
    · simp [hx]
    · rw [if_pos (by rw [← hL z x hx]; exact hz)]
  · simp only [hz, if_false]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : L z x = 0
    · simp [hx]
    · rw [if_neg (by rw [← hL z x hx]; exact hz), mul_zero]

theorem norm_goodPart_le {r : ℕ} (f : Fin r ↪ Fin n) (good : Set (Qubits r))
    (Ψ : Qubits n → ℂ) (z : Qubits n) : ‖goodPart f good Ψ z‖ ≤ ‖Ψ z‖ := by
  classical
  simp only [goodPart]
  split_ifs <;> simp

/-- **(b1) Deferred post-selection.** If `L` keeps the flag wires, restricting the input to the good
flag values can only decrease the probability of any event after `L`. -/
theorem probEvent_goodPart_le {r : ℕ} (f : Fin r ↪ Fin n) (good : Set (Qubits r))
    (L : Matrix (Qubits n) (Qubits n) ℂ) (hL : KeepsWires f L)
    (Ψ : EuclideanSpace ℂ (Qubits n)) (E : Qubits n → Prop) [DecidablePred E] :
    probEvent (act L (WithLp.toLp 2 (goodPart f good (fun z => Ψ z)))) E ≤ probEvent (act L Ψ) E := by
  rw [probEvent_eq_sum, probEvent_eq_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h : act L (WithLp.toLp 2 (goodPart f good (fun z => Ψ z))) z =
      goodPart f good (fun z' => act L Ψ z') z := by
    rw [act_apply]
    have := congrFun (mulVec_goodPart f good L hL (fun z => Ψ z)) z
    exact this
  split_ifs
  · rw [h]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_goodPart_le f good _ z) 2
  · exact le_refl _

end Trans
end QuantumLTF.Membership.S58.B


/-! ### Part C -/

open QAlgorithms QuantumLTF.Membership.Supplement
open scoped ComplexConjugate

namespace QuantumLTF.Membership.S58.B

section Embed

variable {k n : ℕ}

theorem embedOp_mul (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext z z'
  obtain ⟨⟨u, c⟩, rfl⟩ := (glueEquiv w).surjective z
  obtain ⟨⟨u', c'⟩, rfl⟩ := (glueEquiv w).surjective z'
  change embedOp (A * B) w (glue w u c) (glue w u' c') =
    (embedOp A w * embedOp B w) (glue w u c) (glue w u' c')
  rw [Matrix.mul_apply, sum_split w, embedOp_glue]
  simp only [embedOp_glue, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq, Matrix.mul_apply]


theorem embedOp_one (w : Fin k ↪ Fin n) : embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext z z'
  obtain ⟨⟨u, c⟩, rfl⟩ := (glueEquiv w).surjective z
  obtain ⟨⟨u', c'⟩, rfl⟩ := (glueEquiv w).surjective z'
  change embedOp 1 w (glue w u c) (glue w u' c') = (1 : Matrix (Qubits n) (Qubits n) ℂ) (glue w u c) (glue w u' c')
  rw [embedOp_glue]
  simp only [Matrix.one_apply]
  by_cases h : glue w u c = glue w u' c'
  · obtain ⟨h1, h2⟩ := glue_inj w h
    simp [h, h1, h2]
  · by_cases h2 : c = c'
    · subst h2
      have : u ≠ u' := fun e => h (by rw [e])
      simp [h, this]
    · simp [h, h2]

theorem embedOp_star (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (star M) w = star (embedOp M w) := by
  ext z z'
  obtain ⟨⟨u, c⟩, rfl⟩ := (glueEquiv w).surjective z
  obtain ⟨⟨u', c'⟩, rfl⟩ := (glueEquiv w).surjective z'
  change embedOp (star M) w (glue w u c) (glue w u' c') = star (embedOp M w) (glue w u c) (glue w u' c')
  rw [Matrix.star_apply, embedOp_glue, embedOp_glue]
  by_cases h : c = c'
  · subst h; simp [Matrix.star_apply]
  · simp [h, Ne.symm h]

theorem embedOp_mem_unitary {M : Matrix (Qubits k) (Qubits k) ℂ} (w : Fin k ↪ Fin n)
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [← embedOp_star, ← embedOp_mul, hM, embedOp_one]

end Embed


section Coh

variable {m r : ℕ}

/-- The first `m` wires of `m + r`. -/
def castEmb (m r : ℕ) : Fin m ↪ Fin (m + r) := ⟨Fin.castAdd r, Fin.castAdd_injective m r⟩

theorem sum_append {M : Type*} [AddCommMonoid M] (f : Qubits (m + r) → M) :
    ∑ z, f z = ∑ x : Qubits m, ∑ t : Qubits r, f (Fin.append x t) := by
  rw [← (Fin.appendEquiv m r).sum_comp, Fintype.sum_prod_type]
  rfl

theorem append_inj_iff {x x' : Qubits m} {t t' : Qubits r} :
    (Fin.append x t : Qubits (m + r)) = Fin.append x' t' ↔ x = x' ∧ t = t' := by
  constructor
  · intro h
    have := (Fin.appendEquiv m r).injective (a₁ := (x, t)) (a₂ := (x', t')) h
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩; rfl

theorem comp_castAdd_append (x : Qubits m) (t : Qubits r) :
    (fun i => (Fin.append x t : Qubits (m + r)) (Fin.castAdd r i)) = x := by
  funext i; simp

theorem comp_natAdd_append (x : Qubits m) (t : Qubits r) :
    (fun j => (Fin.append x t : Qubits (m + r)) (Fin.natAdd m j)) = t := by
  funext j; simp

/-- Controlled unitary `Σ_t W t ⊗ |t⟩⟨t|`: `W t` on the first `m` wires, controlled by the last
`r` wires being `t`. -/
noncomputable def ctrlW (W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ) :
    Matrix (Qubits (m + r)) (Qubits (m + r)) ℂ :=
  Matrix.of fun y z =>
    if (fun j => y (Fin.natAdd m j)) = (fun j => z (Fin.natAdd m j)) then
      W (fun j => z (Fin.natAdd m j)) (fun i => y (Fin.castAdd r i)) (fun i => z (Fin.castAdd r i))
    else 0

theorem ctrlW_append (W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ) (x x' : Qubits m)
    (s t : Qubits r) :
    ctrlW W (Fin.append x s) (Fin.append x' t) = if s = t then W t x x' else 0 := by
  simp only [ctrlW, Matrix.of_apply, comp_castAdd_append, comp_natAdd_append]

/-- Copy the measured wires into the record register: `|x, t⟩ ↦ |x, t ⊕ x∘meas⟩`. -/
def cpMap (meas : Fin r ↪ Fin m) (x : Qubits m) (t : Qubits r) : Qubits r :=
  fun j => Bool.xor (t j) (x (meas j))

theorem cpMap_cpMap (meas : Fin r ↪ Fin m) (x : Qubits m) (t : Qubits r) :
    cpMap meas x (cpMap meas x t) = t := by
  funext j; simp [cpMap]

theorem cpMap_eq_false_iff (meas : Fin r ↪ Fin m) (x : Qubits m) (t : Qubits r) :
    cpMap meas x t = (fun _ => false) ↔ x ∘ meas = t := by
  constructor
  · intro h; funext j
    have := congrFun h j
    simp only [cpMap] at this
    simp only [Function.comp_apply]
    revert this
    cases t j <;> cases x (meas j) <;> simp
  · rintro rfl; funext j; simp [cpMap]

noncomputable def cpOp (meas : Fin r ↪ Fin m) : Matrix (Qubits (m + r)) (Qubits (m + r)) ℂ :=
  Matrix.of fun y z =>
    if y = Fin.append (fun i => z (Fin.castAdd r i)) (cpMap meas (fun i => z (Fin.castAdd r i))
      (fun j => z (Fin.natAdd m j))) then 1 else 0

theorem cpOp_append (meas : Fin r ↪ Fin m) (x x' : Qubits m) (s t : Qubits r) :
    cpOp meas (Fin.append x s) (Fin.append x' t) = if x = x' ∧ s = cpMap meas x' t then 1 else 0 := by
  simp only [cpOp, Matrix.of_apply, comp_castAdd_append, comp_natAdd_append, append_inj_iff]

/-- The coherent unitary: apply `V`, copy the measured wires to a record register, apply `W t`
controlled on the record. -/
noncomputable def cohUnitary (V : Matrix (Qubits m) (Qubits m) ℂ)
    (W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ) (meas : Fin r ↪ Fin m) :
    Matrix (Qubits (m + r)) (Qubits (m + r)) ℂ :=
  ctrlW W * cpOp meas * embedOp V (castEmb m r)


theorem mulVec_ctrlW (W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ) (v : Qubits (m + r) → ℂ)
    (x : Qubits m) (t : Qubits r) :
    (ctrlW W).mulVec v (Fin.append x t) = (W t).mulVec (fun x' => v (Fin.append x' t)) x := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_append]
  simp only [ctrlW_append, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem mulVec_cpOp (meas : Fin r ↪ Fin m) (v : Qubits (m + r) → ℂ) (x : Qubits m)
    (t : Qubits r) :
    (cpOp meas).mulVec v (Fin.append x t) = v (Fin.append x (cpMap meas x t)) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_append]
  simp only [cpOp_append, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single (cpMap meas x t)]
    · simp [cpMap_cpMap]
    · intro b _ hb
      have : ¬ t = cpMap meas x b := by
        intro h; apply hb; rw [h, cpMap_cpMap]
      simp [this]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro t' _
    simp [Ne.symm hb]
  · simp

theorem padKet_eq_padF (e : ℕ) {N : ℕ} (ψ : EuclideanSpace ℂ (Qubits N)) :
    (fun z => padKet e ψ z) = padF (castEmb N e) (fun u => ψ u) := by
  funext z
  simp only [padKet, padF]
  have hiff : (∀ j : Fin e, z (Fin.natAdd N j) = false) ↔
      (∀ j : Fin (N + e), j ∉ Set.range (castEmb N e) → z j = false) := by
    constructor
    · intro h j hj
      induction j using Fin.addCases with
      | left i => exact absurd ⟨i, rfl⟩ hj
      | right j => exact h j
    · intro h j
      apply h
      rintro ⟨i, hi⟩
      have : (i : ℕ) = N + j := by
        have := congrArg Fin.val hi
        simpa [castEmb] using this
      have := i.isLt
      omega
  by_cases h : ∀ j : Fin e, z (Fin.natAdd N j) = false
  · rw [if_pos h, if_pos (hiff.1 h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

theorem append_zero_iff (x : Qubits m) (t : Qubits r) :
    (∀ j : Fin (m + r), j ∉ Set.range (castEmb m r) → (Fin.append x t : Qubits (m + r)) j = false) ↔
      t = fun _ => false := by
  constructor
  · intro h
    funext j
    have := h (Fin.natAdd m j) (by
      rintro ⟨i, hi⟩
      have : (i : ℕ) = m + j := by
        have := congrArg Fin.val hi
        simpa [castEmb] using this
      have := i.isLt
      omega)
    simpa using this
  · rintro rfl j hj
    induction j using Fin.addCases with
    | left i => exact absurd ⟨i, rfl⟩ hj
    | right j => simp

theorem append_comp_castEmb (x : Qubits m) (t : Qubits r) :
    (Fin.append x t : Qubits (m + r)) ∘ (castEmb m r) = x := by
  funext i; simp [castEmb]

/-- The pure state produced by the coherent circuit. -/
theorem cohUnitary_apply (V : Matrix (Qubits m) (Qubits m) ℂ)
    (W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ) (meas : Fin r ↪ Fin m)
    (ψ : EuclideanSpace ℂ (Qubits m)) (x : Qubits m) (t : Qubits r) :
    act (cohUnitary V W meas) (padKet r ψ) (Fin.append x t) =
      Matrix.mulVec (W t) (fun z => if z ∘ meas = t then (act V ψ) z else 0) x := by
  rw [act_apply]
  have h1 : (fun i => (padKet r ψ) i) = padF (castEmb m r) (fun u => ψ u) := padKet_eq_padF r ψ
  simp only [cohUnitary]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, mulVec_embedOp_padF, mulVec_ctrlW]
  congr 1
  funext x'
  rw [mulVec_cpOp]
  simp only [padF, append_zero_iff, append_comp_castEmb, cpMap_eq_false_iff]
  rfl


theorem agreeOff_castEmb_append (x x' : Qubits m) (s t : Qubits r) :
    AgreeOff (castEmb m r) (Fin.append x s : Qubits (m + r)) (Fin.append x' t) ↔ s = t := by
  constructor
  · intro h
    funext j
    have := h (Fin.natAdd m j) (by
      rintro ⟨i, hi⟩
      have : (i : ℕ) = m + j := by
        have := congrArg Fin.val hi
        simpa [castEmb] using this
      have := i.isLt
      omega)
    simpa using this
  · rintro rfl j hj
    induction j using Fin.addCases with
    | left i => exact absurd ⟨i, rfl⟩ hj
    | right j => simp

/-- **(c) Deferred classically-controlled channel.** The channel `measChannelOut` is the reduced
state on the output wires of the pure state obtained from `padKet r ψ` by the coherent unitary
`cohUnitary V W meas`. -/
theorem measChannelOut_eq_redDM {o : ℕ} (V : Matrix (Qubits m) (Qubits m) ℂ)
    (W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ) (meas : Fin r ↪ Fin m) (out : Fin o ↪ Fin m)
    (ψ : EuclideanSpace ℂ (Qubits m)) :
    measChannelOut V W meas out ψ =
      redDM (out.trans (castEmb m r)) (fun z => act (cohUnitary V W meas) (padKet r ψ) z) := by
  ext y y'
  simp only [measChannelOut, redDM, Matrix.of_apply]
  rw [sum_append]
  have hc := cohUnitary_apply V W meas ψ
  have hcomp : ∀ (x : Qubits m) (t : Qubits r),
      (Fin.append x t : Qubits (m + r)) ∘ ⇑(out.trans (castEmb m r)) = x ∘ out := by
    intro x t; funext i; simp [castEmb]
  have hag : ∀ x x' : Qubits m, AgreeOff out x x' ↔
      ∀ j, (∀ i, out i ≠ j) → x j = x' j := by
    intro x x'
    simp only [AgreeOff, Set.mem_range, not_exists]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
  rw [sum_append]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single t]
  · simp only [agreeOff_trans_iff, agreeOff_castEmb_append, hcomp, hc, hag, append_comp_castEmb,
      true_and]
  · intro t' _ ht'
    simp [agreeOff_trans_iff, agreeOff_castEmb_append, Ne.symm ht']
  · simp


theorem one_append (x x' : Qubits m) (s s' : Qubits r) :
    (1 : Matrix (Qubits (m + r)) (Qubits (m + r)) ℂ) (Fin.append x s) (Fin.append x' s') =
      if x = x' ∧ s = s' then 1 else 0 := by
  simp only [Matrix.one_apply, append_inj_iff]

theorem ctrlW_mem_unitary (W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ)
    (hW : ∀ t, W t ∈ Matrix.unitaryGroup (Qubits m) ℂ) :
    ctrlW W ∈ Matrix.unitaryGroup (Qubits (m + r)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  obtain ⟨⟨x, s⟩, rfl⟩ := (Fin.appendEquiv m r).surjective y
  obtain ⟨⟨x', s'⟩, rfl⟩ := (Fin.appendEquiv m r).surjective y'
  change (ctrlW W * star (ctrlW W)) (Fin.append x s) (Fin.append x' s') =
    (1 : Matrix (Qubits (m + r)) (Qubits (m + r)) ℂ) (Fin.append x s) (Fin.append x' s')
  rw [one_append, Matrix.mul_apply, sum_append]
  simp only [Matrix.star_apply, ctrlW_append]
  rw [Finset.sum_comm, Finset.sum_eq_single s]
  · by_cases hs : s' = s
    · subst hs
      have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (hW s')) x) x'
      rw [Matrix.mul_apply] at this
      simp only [Matrix.star_apply] at this
      simp only [if_true]
      rw [this, Matrix.one_apply]
      by_cases hx : x = x' <;> simp [hx]
    · have h1 : ¬ s = s' := fun h => hs h.symm
      simp [hs, h1]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro a _
    simp [Ne.symm ht]
  · simp

theorem cpOp_mem_unitary (meas : Fin r ↪ Fin m) :
    cpOp meas ∈ Matrix.unitaryGroup (Qubits (m + r)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  obtain ⟨⟨x, s⟩, rfl⟩ := (Fin.appendEquiv m r).surjective y
  obtain ⟨⟨x', s'⟩, rfl⟩ := (Fin.appendEquiv m r).surjective y'
  change (cpOp meas * star (cpOp meas)) (Fin.append x s) (Fin.append x' s') =
    (1 : Matrix (Qubits (m + r)) (Qubits (m + r)) ℂ) (Fin.append x s) (Fin.append x' s')
  rw [one_append, Matrix.mul_apply, sum_append]
  simp only [Matrix.star_apply, cpOp_append]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single (cpMap meas x s)]
    · by_cases hx : x = x'
      · subst hx
        by_cases hs : s = s'
        · subst hs; simp [cpMap_cpMap]
        · have h2 : ¬ s' = s := fun h => hs h.symm
          simp [hs, h2, cpMap_cpMap]
      · simp [hx, Ne.symm hx]
    · intro t _ ht
      have : ¬ s = cpMap meas x t := by
        intro h; apply ht; rw [h, cpMap_cpMap]
      simp [this]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro t _
    simp [Ne.symm ha]
  · simp

theorem cohUnitary_mem_unitary {V : Matrix (Qubits m) (Qubits m) ℂ}
    {W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ} (meas : Fin r ↪ Fin m)
    (hV : V ∈ Matrix.unitaryGroup (Qubits m) ℂ) (hW : ∀ t, W t ∈ Matrix.unitaryGroup (Qubits m) ℂ) :
    cohUnitary V W meas ∈ Matrix.unitaryGroup (Qubits (m + r)) ℂ :=
  mul_mem (mul_mem (ctrlW_mem_unitary W hW) (cpOp_mem_unitary meas)) (embedOp_mem_unitary _ hV)

end Coh

end QuantumLTF.Membership.S58.B


/-! ### Part D -/

open QAlgorithms QuantumLTF.Membership.Supplement
open scoped ComplexConjugate

namespace QuantumLTF.Membership.S58

/-! ## Section B interfaces (agent S1's stated statements) -/

/-- The empty embedding (no measured wire). -/
def emb0 {M : ℕ} : Fin 0 ↪ Fin M := ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- The reduced density matrix of `Ψ` on the wires `out` (partial trace over all other wires).
Defined through `measChannelOut` with no measurement and no correction. -/
noncomputable def redDens {M N : ℕ} (out : Fin N ↪ Fin M) (Ψ : EuclideanSpace ℂ (Qubits M)) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  measChannelOut (1 : Matrix (Qubits M) (Qubits M) ℂ) (fun _ : Qubits 0 => 1) emb0 out Ψ

theorem measChannelOut_r0_eq_redDM {M N : ℕ} (V : Matrix (Qubits M) (Qubits M) ℂ)
    (out : Fin N ↪ Fin M) (ψ : EuclideanSpace ℂ (Qubits M)) :
    measChannelOut V (fun _ : Qubits 0 => 1) emb0 out ψ =
      B.redDM out (fun z => act V ψ z) := by
  have hcomp : ∀ (z : Qubits M) (t : Qubits 0), z ∘ ⇑(emb0 : Fin 0 ↪ Fin M) = t :=
    fun z t => funext fun i => i.elim0
  have hag : ∀ x x' : Qubits M, B.AgreeOff out x x' ↔
      ∀ j, (∀ i, out i ≠ j) → x j = x' j := by
    intro x x'
    simp only [B.AgreeOff, Set.mem_range, not_exists]
  ext y y'
  simp only [measChannelOut, B.redDM, Matrix.of_apply, hag]
  rw [Fintype.sum_subsingleton _ (fun _ : Fin 0 => false)]
  have hd2 : ∀ z : Qubits M, z ∘ ⇑(emb0 : Fin 0 ↪ Fin M) = fun _ => false :=
    fun z => funext fun i => i.elim0
  simp only [hd2, if_true, Matrix.one_mulVec]


theorem redDens_eq_redDM {M N : ℕ} (out : Fin N ↪ Fin M) (Ψ : EuclideanSpace ℂ (Qubits M)) :
    redDens out Ψ = B.redDM out (fun z => Ψ z) := by
  unfold redDens
  rw [measChannelOut_r0_eq_redDM]
  have : act (1 : Matrix (Qubits M) (Qubits M) ℂ) Ψ = Ψ := by
    unfold act; simp
  rw [this]

/-- `measChannelOut` with `r = 0` is the reduced state of `V ψ`. -/
theorem measChannelOut_r0 {M N : ℕ} (V : Matrix (Qubits M) (Qubits M) ℂ)
    (out : Fin N ↪ Fin M) (ψ : EuclideanSpace ℂ (Qubits M)) :
    measChannelOut V (fun _ : Qubits 0 => 1) emb0 out ψ = redDens out (act V ψ) := by
  rw [measChannelOut_r0_eq_redDM, redDens_eq_redDM]

/-- Reduced states of unit vectors are Hermitian with trace `1`. -/
theorem redDens_herm_trace {M N : ℕ} (out : Fin N ↪ Fin M) (Ψ : EuclideanSpace ℂ (Qubits M))
    (hΨ : ‖Ψ‖ = 1) : (redDens out Ψ).IsHermitian ∧ (redDens out Ψ).trace = 1 := by
  rw [redDens_eq_redDM, B.redDM_eq_sum]
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ext y y'
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have h1 : ∑ z : Qubits M, ‖Ψ z‖ ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq Ψ
      rw [hΨ] at this
      simpa using this.symm
    rw [B.sum_split out] at h1
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_comm]
    have h2 : ∀ (c : B.Comp out) (y : Qubits N),
        B.slice out (fun z => Ψ.ofLp z) c y * star (B.slice out (fun z => Ψ.ofLp z) c y) =
          ((‖Ψ (B.glue out y c)‖ ^ 2 : ℝ) : ℂ) := by
      intro c y
      simp only [B.slice]
      change _ * (starRingEnd ℂ) _ = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [h2]
    simp only [← Complex.ofReal_sum]
    rw [h1]; simp


/-- `Ψ` extended by zeros (on the wires outside `κ`) from a state `Φ` on the wires `κ`. -/
noncomputable def padEmb {m M : ℕ} (κ : Fin m ↪ Fin M) (Φ : EuclideanSpace ℂ (Qubits m)) :
    EuclideanSpace ℂ (Qubits M) :=
  WithLp.toLp 2 fun z => if (∀ j : Fin M, j ∉ Set.range κ → z j = false) then Φ (z ∘ κ) else 0

theorem padEmb_apply {m M : ℕ} (κ : Fin m ↪ Fin M) (Φ : EuclideanSpace ℂ (Qubits m)) (z : Qubits M) :
    padEmb κ Φ z = B.padF κ (fun u => Φ u) z := rfl

theorem act_embedOp_padEmb {m M : ℕ} (κ : Fin m ↪ Fin M) (L : Matrix (Qubits m) (Qubits m) ℂ)
    (Φ : EuclideanSpace ℂ (Qubits m)) :
    act (embedOp L κ) (padEmb κ Φ) = padEmb κ (act L Φ) := by
  ext z
  have := congrFun (B.mulVec_embedOp_padF κ L (fun u => Φ u)) z
  exact this

/-- Tracing out untouched zero wires: reduced state of the padded state on wires `out ∘ κ`
is the reduced state of `Φ` on `out`. -/
theorem redDens_padEmb {m M N : ℕ} (κ : Fin m ↪ Fin M) (out : Fin N ↪ Fin m)
    (Φ : EuclideanSpace ℂ (Qubits m)) :
    redDens (out.trans κ) (padEmb κ Φ) = redDens out Φ := by
  rw [redDens_eq_redDM, redDens_eq_redDM]
  exact B.redDM_padF_trans κ out (fun u => Φ u)

/-- `padKet` is `padEmb` along `castAdd`. -/
theorem padKet_eq_padEmb {N : ℕ} (e : ℕ) (ψ : EuclideanSpace ℂ (Qubits N)) :
    padKet e ψ = padEmb (⟨Fin.castAdd e, Fin.castAdd_injective N e⟩ : Fin N ↪ Fin (N + e)) ψ := by
  ext z
  exact congrFun (B.padKet_eq_padF e ψ) z

/-- Embedding `Fin (N + e) ↪ Fin M` from two disjoint embeddings. -/
def appendEmb {M N e : ℕ} (out : Fin N ↪ Fin M) (f : Fin e ↪ Fin M)
    (hd : ∀ i j, out i ≠ f j) : Fin (N + e) ↪ Fin M where
  toFun := Fin.addCases out f
  inj' := by
    intro x y h
    induction x using Fin.addCases with
    | left i =>
      induction y using Fin.addCases with
      | left i' =>
        simp only [Fin.addCases_left] at h
        rw [out.injective h]
      | right j' =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (hd _ _)
    | right j =>
      induction y using Fin.addCases with
      | left i' =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (hd _ _)
      | right j' =>
        simp only [Fin.addCases_right] at h
        rw [f.injective h]

theorem appendEmb_castAdd {M N e : ℕ} (out : Fin N ↪ Fin M) (f : Fin e ↪ Fin M)
    (hd : ∀ i j, out i ≠ f j) (i : Fin N) : appendEmb out f hd (Fin.castAdd e i) = out i := by
  show Fin.addCases out f (Fin.castAdd e i) = out i
  simp

theorem appendEmb_natAdd {M N e : ℕ} (out : Fin N ↪ Fin M) (f : Fin e ↪ Fin M)
    (hd : ∀ i j, out i ≠ f j) (j : Fin e) : appendEmb out f hd (Fin.natAdd N j) = f j := by
  show Fin.addCases out f (Fin.natAdd N j) = f j
  simp

/-- **Subsystem probability = `probMixed` of the reduced state.**  `L` acts on the wires `out ⊔ f`
(`f` = fresh wires, in `|0⟩` in `Ψ`); an event depending only on those wires has the same probability
as `probMixed L (padDensity e ρ)` with `ρ` the reduced state of `Ψ` on `out`. -/
theorem prob_embed_reduced {M N e : ℕ} (out : Fin N ↪ Fin M) (f : Fin e ↪ Fin M)
    (hd : ∀ i j, out i ≠ f j) (Ψ : EuclideanSpace ℂ (Qubits M))
    (hΨ : ∀ z, Ψ z ≠ 0 → ∀ j, z (f j) = false)
    (L : Matrix (Qubits (N + e)) (Qubits (N + e)) ℂ)
    (P : Qubits (N + e) → Prop) [DecidablePred P] :
    probEvent (act (embedOp L (appendEmb out f hd)) Ψ) (fun z => P (z ∘ appendEmb out f hd)) =
      probMixed L (padDensity e (redDens out Ψ)) P := by
  rw [B.probEvent_embedOp_eq_probMixed]
  have h1 : B.redDM (appendEmb out f hd) (fun z => Ψ z) =
      padDensity e (B.redDM (B.leftEmb (appendEmb out f hd)) (fun z => Ψ z)) := by
    apply B.redDM_pad
    intro z hz j
    rw [appendEmb_natAdd]
    exact hΨ z hz j
  have h2 : B.leftEmb (appendEmb out f hd) = out := by
    ext i
    exact congrArg Fin.val (appendEmb_castAdd out f hd i)
  rw [h1, h2, redDens_eq_redDM]

/-- A unitary acting on wires `κ` keeps the wires `f` (disjoint from `κ`) in `|0⟩`. -/
theorem embedOp_preserves_zero {m M e : ℕ} (κ : Fin m ↪ Fin M) (f : Fin e ↪ Fin M)
    (hd : ∀ i j, κ i ≠ f j) (L : Matrix (Qubits m) (Qubits m) ℂ) (Ψ : EuclideanSpace ℂ (Qubits M))
    (hΨ : ∀ z, Ψ z ≠ 0 → ∀ j, z (f j) = false) :
    ∀ z, act (embedOp L κ) Ψ z ≠ 0 → ∀ j, z (f j) = false :=
  B.mulVec_preserves_zero κ f hd L (fun z => Ψ z) hΨ

theorem probEvent_pure_eq_probMixed {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (P : ι → Prop) [DecidablePred P] :
    probEvent (act U ψ) P =
      probMixed U (Matrix.of fun x y => ψ x * (starRingEnd ℂ) (ψ y)) P := by
  unfold probMixed
  rw [B.probEvent_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · have hA : (Matrix.of fun x y => ψ.ofLp x * (starRingEnd ℂ) (ψ.ofLp y) : Matrix ι ι ℂ) =
        Matrix.vecMulVec (fun i => ψ i) (star (fun i => ψ i)) := by
      ext x y; simp [Matrix.vecMulVec_apply]
    rw [hA, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply,
      ← Matrix.star_mulVec]
    change _ = (_ * (starRingEnd ℂ) _).re
    rw [Complex.mul_conj, B.act_apply]
    simp [Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  · rfl


theorem probEvent_embedOp_slices {k n : ℕ} (T : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (Ψ : EuclideanSpace ℂ (Qubits n)) (P : Qubits k → Prop) [DecidablePred P] :
    probEvent (act (embedOp T w) Ψ) (fun z => P (z ∘ w)) =
      ∑ c : B.Comp w, probEvent (act T (WithLp.toLp 2 (B.slice w (fun z => Ψ z) c))) P := by
  rw [B.probEvent_eq_sum, B.sum_split w]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [B.probEvent_eq_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : act (embedOp T w) Ψ (B.glue w u c) = (T.mulVec (B.slice w (fun z => Ψ z) c)) u := by
    rw [B.act_apply, ← B.embedOp_mulVec_slice]
    rfl
  simp only [B.glue_comp, h1]
  rfl

/-- The complement configurations of the first `m` wires of `m + b` are the tail strings. -/
def tailEquiv (m b : ℕ) : B.Comp (B.castEmb m b) ≃ Qubits b where
  toFun c := fun j => c.1 (Fin.natAdd m j)
  invFun s := ⟨Fin.append (fun _ => false) s, by funext i; simp [B.castEmb]⟩
  left_inv := by
    intro c
    apply Subtype.ext
    funext j
    induction j using Fin.addCases with
    | left i =>
      have h := congrFun c.2 i
      simp only [Function.comp_apply] at h
      simp
      exact h
    | right j => simp
  right_inv := by
    intro s; funext j; simp

theorem glue_castEmb (m b : ℕ) (x : Qubits m) (c : B.Comp (B.castEmb m b)) :
    B.glue (B.castEmb m b) x c = Fin.append x (tailEquiv m b c) := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    have := congrFun (B.glue_comp (B.castEmb m b) x c) i
    simpa [B.castEmb] using this
  | right j =>
    rw [B.glue_off (B.castEmb m b) x c (by
      rintro ⟨i, hi⟩
      have : (i : ℕ) = m + j := by
        have := congrArg Fin.val hi
        simpa [B.castEmb] using this
      have := i.isLt
      omega)]
    simp [tailEquiv]

/-- **Probability splits over an untouched block.**  `L` acts on the first `m` wires of `m + b`;
the event looks at the first `m` wires only.  Then the probability is the sum over the basis states
`s` of the untouched block of the probability for the slice `Ψ(·, s)`. -/
theorem probEvent_castAdd_split {m b : ℕ} (L : Matrix (Qubits m) (Qubits m) ℂ)
    (Ψ : EuclideanSpace ℂ (Qubits (m + b))) (P : Qubits m → Prop) [DecidablePred P] :
    probEvent (act (embedOp L (⟨Fin.castAdd b, Fin.castAdd_injective m b⟩ : Fin m ↪ Fin (m + b))) Ψ)
        (fun z => P (fun i => z (Fin.castAdd b i))) =
      ∑ s : Qubits b, probEvent (act L (WithLp.toLp 2 fun x : Qubits m => Ψ (Fin.append x s))) P := by
  have h := probEvent_embedOp_slices L (B.castEmb m b) Ψ P
  refine Eq.trans h ?_
  refine Fintype.sum_equiv (tailEquiv m b) _ _ fun c => ?_
  have : B.slice (B.castEmb m b) (fun z => Ψ z) c = fun x => Ψ (Fin.append x (tailEquiv m b c)) := by
    funext x
    simp only [B.slice, glue_castEmb]
  rw [this]

end QuantumLTF.Membership.S58


/-! ### Part E -/

open QAlgorithms QuantumLTF.Membership.Supplement
open scoped ComplexConjugate

namespace QuantumLTF.Membership.S58.B

section Aux

variable {k n : ℕ}

theorem act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  unfold act
  simp [Matrix.mulVec_mulVec]

theorem padF_padF {a b M : ℕ} (κ0 : Fin a ↪ Fin b) (κ1 : Fin b ↪ Fin M) (Φ : Qubits a → ℂ) :
    padF κ1 (padF κ0 Φ) = padF (κ0.trans κ1) Φ := by
  funext z
  simp only [padF]
  have hiff : (∀ j : Fin M, j ∉ Set.range κ1 → z j = false) ∧
      (∀ j : Fin b, j ∉ Set.range κ0 → (z ∘ κ1) j = false) ↔
      (∀ j : Fin M, j ∉ Set.range (κ0.trans κ1) → z j = false) := by
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hj1 : j ∈ Set.range κ1
      · obtain ⟨j', rfl⟩ := hj1
        apply h2 j'
        rintro ⟨i, hi⟩
        exact hj ⟨i, by simp [hi]⟩
      · exact h1 j hj1
    · intro h
      refine ⟨fun j hj => h j ?_, fun j hj => h (κ1 j) ?_⟩
      · rintro ⟨i, rfl⟩; exact hj ⟨κ0 i, rfl⟩
      · rintro ⟨i, hi⟩
        exact hj ⟨i, κ1.injective hi⟩
  by_cases h1 : ∀ j : Fin M, j ∉ Set.range κ1 → z j = false
  · by_cases h2 : ∀ j : Fin b, j ∉ Set.range κ0 → (z ∘ κ1) j = false
    · rw [if_pos h1, if_pos h2, if_pos (hiff.1 ⟨h1, h2⟩)]; rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h3 => h2 (hiff.2 h3).2)]
  · rw [if_neg h1, if_neg (fun h3 => h1 (hiff.2 h3).1)]

theorem sum_sq_padF {m M : ℕ} (κ : Fin m ↪ Fin M) (Φ : Qubits m → ℂ) :
    ∑ z, ‖padF κ Φ z‖ ^ 2 = ∑ u, ‖Φ u‖ ^ 2 := by
  rw [sum_split κ]
  have : ∀ (c : Comp κ) (u : Qubits m), padF κ Φ (glue κ u c) = (if c = zeroC κ then Φ else 0) u := by
    intro c u
    exact congrFun (slice_padF κ Φ c) u
  simp only [this]
  simp only [apply_ite (fun f : Qubits m → ℂ => ∑ u, ‖f u‖ ^ 2)]
  simp

theorem padDensity_smul {N : ℕ} (e : ℕ) (a : ℂ) (ρ : Matrix (Qubits N) (Qubits N) ℂ) :
    padDensity e (a • ρ) = a • padDensity e ρ := by
  ext z z'
  simp only [padDensity, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem probMixed_smul {ι : Type} [Fintype ι] [DecidableEq ι] (U ρ : Matrix ι ι ℂ) (s : ℝ)
    (P : ι → Prop) [DecidablePred P] :
    probMixed U ((s : ℂ) • ρ) P = s * probMixed U ρ P := by
  unfold probMixed
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

/-- The last `e` wires of an embedding of `N + e` wires. -/
def rightEmb {N e M : ℕ} (w : Fin (N + e) ↪ Fin M) : Fin e ↪ Fin M :=
  (⟨Fin.natAdd N, Fin.natAdd_injective e N⟩ : Fin e ↪ Fin (N + e)).trans w

end Aux

end QuantumLTF.Membership.S58.B


/-! ### Part F -/

open QAlgorithms QuantumLTF.Membership.Supplement
open scoped ComplexConjugate

namespace QuantumLTF.Membership.S58.B

/-- The embedding of the first `N` wires into the `(N + e4) + r` wires of the stage. -/
def iotaE (N e4 r : ℕ) : Fin N ↪ Fin ((N + e4) + r) :=
  (castEmb N e4).trans (castEmb (N + e4) r)

theorem iotaE_apply {N e4 r : ℕ} (i : Fin N) : iotaE N e4 r i = Fin.castAdd r (Fin.castAdd e4 i) := rfl

section Slices

variable {N e m1 M : ℕ} (w1 : Fin (N + e) ↪ Fin M) (wc : Fin m1 ↪ Fin M) (ι : Fin N ↪ Fin m1)

variable (hwc1 : ∀ i : Fin N, wc (ι i) = w1 (Fin.castAdd e i))
  (hwc2 : ∀ a : Fin m1, (∀ i : Fin N, a ≠ ι i) →
    ∀ b : Fin (N + e), wc a ≠ w1 b)

include hwc1 hwc2

theorem w1_tail_notin (j : Fin e) : w1 (Fin.natAdd N j) ∉ Set.range wc := by
  rintro ⟨a, ha⟩
  by_cases h : ∃ i : Fin N, a = ι i
  · obtain ⟨i, rfl⟩ := h
    rw [hwc1] at ha
    have := w1.injective ha
    have h2 := congrArg Fin.val this
    simp at h2
    have := i.isLt
    omega
  · exact hwc2 a (fun i hi => h ⟨i, hi⟩) _ ha

/-- A string that vanishes off the range of `w1` after gluing. -/
theorem glue_zero_off_w1_iff (u : Qubits m1) (c : Comp wc) :
    (∀ v : Fin M, v ∉ Set.range w1 → glue wc u c v = false) ↔
      (∀ a : Fin m1, a ∉ Set.range ι → u a = false) ∧
      (∀ v : Fin M, v ∉ Set.range w1 → v ∉ Set.range wc → c.1 v = false) := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun v hv hv' => ?_⟩
    · have h1 := h (wc a) (by
        rintro ⟨b, hb⟩
        exact hwc2 a (fun i hi => ha ⟨i, hi.symm⟩) b hb.symm)
      have h2 := congrFun (glue_comp wc u c) a
      simp only [Function.comp_apply] at h2
      rw [← h2]; exact h1
    · rw [← glue_off wc u c hv']; exact h v hv
  · rintro ⟨h1, h2⟩ v hv
    by_cases hv' : v ∈ Set.range wc
    · obtain ⟨a, rfl⟩ := hv'
      have h3 := congrFun (glue_comp wc u c) a
      simp only [Function.comp_apply] at h3
      rw [h3]
      apply h1 a
      rintro ⟨i, hi⟩
      apply hv
      refine ⟨Fin.castAdd e i, ?_⟩
      rw [← hwc1 i]
      rw [hi]
    · rw [glue_off wc u c hv']
      exact h2 v hv hv'

theorem glue_comp_w1 (u : Qubits m1) (c : Comp wc) :
    glue wc u c ∘ w1 =
      Fin.append (fun i : Fin N => u (ι i)) (fun j : Fin e => c.1 (w1 (Fin.natAdd N j))) := by
  funext b
  induction b using Fin.addCases with
  | left i =>
    simp only [Function.comp_apply, Fin.append_left]
    rw [← hwc1 i]
    exact congrFun (glue_comp wc u c) _
  | right j =>
    simp only [Function.comp_apply, Fin.append_right]
    exact glue_off wc u c (w1_tail_notin w1 wc ι hwc1 hwc2 j)

end Slices


section Slices2

variable {N e m1 r3 M : ℕ} (w1 : Fin (N + e) ↪ Fin M) (wc : Fin m1 ↪ Fin M) (ι : Fin N ↪ Fin m1)
  (hwc1 : ∀ i : Fin N, wc (ι i) = w1 (Fin.castAdd e i))
  (hwc2 : ∀ a : Fin m1, (∀ i : Fin N, a ≠ ι i) →
    ∀ b : Fin (N + e), wc a ≠ w1 b)

include hwc1 hwc2 in
theorem slice_good (flag : Fin r3 ↪ Fin e) (good : Set (Qubits r3))
    (ψ : EuclideanSpace ℂ (Qubits (N + e))) (Ft : Qubits N → ℂ) (χ : Qubits e → ℂ) (P : ℝ)
    (hψ : ∀ (x : Qubits N) (s : Qubits e), s ∘ flag ∈ good →
      ψ (Fin.append x s) = (Real.sqrt P : ℂ) * Ft x * χ s) :
    ∃ κ : Comp wc → ℂ, ∀ (c : Comp wc) (u : Qubits m1),
      goodPart (flag.trans (rightEmb w1)) good (padF w1 (fun y => ψ y)) (glue wc u c) =
        κ c * padF ι Ft u := by
  classical
  refine ⟨fun c => if (∀ v : Fin M, v ∉ Set.range w1 → v ∉ Set.range wc → c.1 v = false) ∧
      ((fun j : Fin e => c.1 (w1 (Fin.natAdd N j))) ∘ flag ∈ good) then
        (Real.sqrt P : ℂ) * χ (fun j : Fin e => c.1 (w1 (Fin.natAdd N j))) else 0, ?_⟩
  intro c u
  have hglue := glue_comp_w1 w1 wc ι hwc1 hwc2 u c
  have hfw : (glue wc u c) ∘ ⇑(flag.trans (rightEmb w1)) =
      (fun j : Fin e => c.1 (w1 (Fin.natAdd N j))) ∘ flag := by
    funext j
    have := congrFun hglue (Fin.natAdd N (flag j))
    simpa [rightEmb] using this
  have hz := glue_zero_off_w1_iff w1 wc ι hwc1 hwc2 u c
  simp only [goodPart, padF]
  by_cases hg : (fun j : Fin e => c.1 (w1 (Fin.natAdd N j))) ∘ flag ∈ good
  · rw [hfw, if_pos hg]
    by_cases hA : (∀ a : Fin m1, a ∉ Set.range ι → u a = false)
    · by_cases hC : (∀ v : Fin M, v ∉ Set.range w1 → v ∉ Set.range wc → c.1 v = false)
      · rw [if_pos (hz.2 ⟨hA, hC⟩), if_pos hA, if_pos ⟨hC, hg⟩, hglue]
        rw [hψ _ _ hg]
        have e1 : (u ∘ ⇑ι) = fun i => u (ι i) := rfl
        rw [e1]
        ring
      · rw [if_neg (fun h => hC (hz.1 h).2), if_neg (fun h => hC h.1)]
        simp
    · rw [if_neg (fun h => hA (hz.1 h).1), if_neg hA]
      simp
  · rw [hfw, if_neg hg, if_neg (fun h => hg h.2)]
    simp

end Slices2


section Norms

open Classical in
theorem sum_sq_good {N e r3 M : ℕ} (w1 : Fin (N + e) ↪ Fin M) (flag : Fin r3 ↪ Fin e)
    (good : Set (Qubits r3)) (ψ : EuclideanSpace ℂ (Qubits (N + e))) :
    ∑ z, ‖goodPart (flag.trans (rightEmb w1)) good (padF w1 (fun y => ψ y)) z‖ ^ 2 =
      probEvent ψ (fun z => (fun j : Fin e => z (Fin.natAdd N j)) ∘ flag ∈ good) := by
  rw [sum_split w1, probEvent_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hfw : ∀ c : Comp w1, (glue w1 u c) ∘ ⇑(flag.trans (rightEmb w1)) =
      (fun j : Fin e => u (Fin.natAdd N j)) ∘ flag := by
    intro c
    funext j
    have := congrFun (glue_comp w1 u c) (Fin.natAdd N (flag j))
    simpa [rightEmb] using this
  have hp : ∀ c : Comp w1, padF w1 (fun y => ψ y) (glue w1 u c) = if c = zeroC w1 then ψ u else 0 := by
    intro c
    have := congrFun (slice_padF w1 (fun y => ψ y) c) u
    simp only [slice] at this
    rw [this]
    split_ifs <;> rfl
  simp only [goodPart, hfw, hp]
  by_cases hg : (fun j : Fin e => u (Fin.natAdd N j)) ∘ flag ∈ good
  · simp only [if_pos hg]
    simp [apply_ite (fun x : ℂ => ‖x‖ ^ 2)]
  · simp [hg]

end Norms

end QuantumLTF.Membership.S58.B


/-! ### Part G -/

open QAlgorithms QuantumLTF.Membership.Supplement
open scoped ComplexConjugate

namespace QuantumLTF.Membership.S58

theorem padKet_padKet_eq_padF {N e4 r : ℕ} (Ft : EuclideanSpace ℂ (Qubits N)) :
    (fun z => padKet r (padKet e4 Ft) z) = B.padF (B.iotaE N e4 r) (fun x => Ft x) := by
  rw [B.padKet_eq_padF r (padKet e4 Ft)]
  have : (fun u => (padKet e4 Ft) u) = B.padF (B.castEmb N e4) (fun x => Ft x) :=
    B.padKet_eq_padF e4 Ft
  rw [this, B.padF_padF]
  rfl

theorem sum_sq_kappa {N e m1 r3 M : ℕ} (w1 : Fin (N + e) ↪ Fin M) (wc : Fin m1 ↪ Fin M) (ι : Fin N ↪ Fin m1)
    (flag : Fin r3 ↪ Fin e) (good : Set (Qubits r3))
    (ψ : EuclideanSpace ℂ (Qubits (N + e))) (Ft : EuclideanSpace ℂ (Qubits N)) (P : ℝ)
    (hFt : ‖Ft‖ = 1) (κ : B.Comp wc → ℂ)
    (hκ : ∀ (c : B.Comp wc) (u : Qubits m1),
      B.goodPart (flag.trans (B.rightEmb w1)) good (B.padF w1 (fun y => ψ y)) (B.glue wc u c) =
        κ c * B.padF ι (fun x => Ft x) u)
    (hP : P = by classical exact probEvent ψ (fun z => (fun j : Fin e => z (Fin.natAdd N j)) ∘ flag ∈ good)) :
    ∑ c, ‖κ c‖ ^ 2 = P := by
  classical
  have h1 := B.sum_sq_good w1 flag good ψ
  rw [← hP] at h1  -- may need adjustment
  have h2 : ∑ z, ‖B.goodPart (flag.trans (B.rightEmb w1)) good (B.padF w1 (fun y => ψ y)) z‖ ^ 2 =
      ∑ c, ‖κ c‖ ^ 2 := by
    rw [B.sum_split wc]
    have hn : ∑ u : Qubits N, ‖Ft u‖ ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq Ft
      rw [hFt] at this
      simpa using this.symm
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hκ, norm_mul, mul_pow]
    rw [← Finset.mul_sum, B.sum_sq_padF, hn, mul_one]
  rw [← h2, h1]


open Classical in
/-- **Deferred post-selection + subsystem measurement (assembly bound), generic stage unitary.** -/
theorem pipeline_bound_gen
    {N e r3 m1 o e6 M : ℕ}
    (w1 : Fin (N + e) ↪ Fin M) (flag : Fin r3 ↪ Fin e) (good : Set (Qubits r3))
    (ψ : EuclideanSpace ℂ (Qubits (N + e))) (Ft : EuclideanSpace ℂ (Qubits N))
    (χ : EuclideanSpace ℂ (Qubits e)) (P : ℝ) (hFt : ‖Ft‖ = 1)
    (hP : P = probEvent ψ (fun z => (fun j : Fin e => z (Fin.natAdd N j)) ∘ flag ∈ good))
    (hψ : ∀ (x : Qubits N) (s : Qubits e), s ∘ flag ∈ good →
      ψ (Fin.append x s) = (Real.sqrt P : ℂ) * Ft x * χ s)
    (wc : Fin m1 ↪ Fin M) (ι : Fin N ↪ Fin m1) (wT : Fin (o + e6) ↪ Fin M)
    (hwc1 : ∀ i : Fin N, wc (ι i) = w1 (Fin.castAdd e i))
    (hwc2 : ∀ a : Fin m1, (∀ i : Fin N, a ≠ ι i) → ∀ b : Fin (N + e), wc a ≠ w1 b)
    (out : Fin o ↪ Fin m1)
    (hwT1 : ∀ i : Fin o, wT (Fin.castAdd e6 i) = wc (out i))
    (hwT2 : ∀ (j : Fin e6) (a : Fin m1), wT (Fin.natAdd o j) ≠ wc a)
    (hwT3 : ∀ (j : Fin e6) (b : Fin (N + e)), wT (Fin.natAdd o j) ≠ w1 b)
    (G0 : Matrix (Qubits m1) (Qubits m1) ℂ)
    (T : Matrix (Qubits (o + e6)) (Qubits (o + e6)) ℂ)
    (E : Qubits (o + e6) → Prop) [DecidablePred E] :
    P * probMixed T (padDensity e6
        (B.redDM out (fun z => (act G0 (WithLp.toLp 2 (B.padF ι (fun x => Ft x)))) z))) E ≤
      probEvent (act (embedOp T wT * embedOp G0 wc) (padEmb w1 ψ))
        (fun z => E (z ∘ wT)) := by
  have hP0 : 0 ≤ P := by
    rw [hP, B.probEvent_eq_sum]
    exact Finset.sum_nonneg fun z _ => by split_ifs <;> positivity
  set fw : Fin r3 ↪ Fin M := flag.trans (B.rightEmb w1) with hfw
  set G := embedOp G0 wc with hG
  have hdisjc : ∀ (a : Fin m1) (j : Fin r3), wc a ≠ fw j := fun a j h =>
    B.w1_tail_notin w1 wc ι hwc1 hwc2 (flag j) ⟨a, h⟩
  have hdisjT : ∀ (i : Fin (o + e6)) (j : Fin r3), wT i ≠ fw j := by
    intro i j
    induction i using Fin.addCases with
    | left i => rw [hwT1]; exact hdisjc _ _
    | right i' => exact hwT3 i' _
  have hK : B.KeepsWires fw (embedOp T wT * G) :=
    B.keepsWires_mul fw (B.keepsWires_embedOp fw wT hdisjT T)
      (B.keepsWires_embedOp fw wc hdisjc _)
  have h2 := B.probEvent_goodPart_le fw good (embedOp T wT * G) hK (padEmb w1 ψ)
    (fun z => E (z ∘ wT))
  refine le_trans (le_of_eq ?_) h2
  obtain ⟨κ, hκ⟩ := B.slice_good w1 wc ι hwc1 hwc2 flag good ψ (fun x => Ft x) (fun s => χ s) P hψ
  have hκ' : ∀ (c : B.Comp wc) (u : Qubits m1),
      B.goodPart fw good (B.padF w1 (fun y => ψ y)) (B.glue wc u c) =
        κ c * B.padF ι (fun x => Ft x) u := hκ
  have hsum : ∑ c, ‖κ c‖ ^ 2 = P := sum_sq_kappa w1 wc ι flag good ψ Ft P hFt κ hκ hP
  set Γe : EuclideanSpace ℂ (Qubits M) :=
    WithLp.toLp 2 (B.goodPart fw good (fun z => padEmb w1 ψ z)) with hΓe
  rw [B.act_mul]
  have step1 := B.probEvent_embedOp_eq_probMixed T wT (act G Γe) E
  rw [step1]
  have hΓ : ∀ z, Γe z ≠ 0 → ∀ j : Fin e6, z (B.rightEmb wT j) = false := by
    intro z hz j
    have hz' : B.goodPart fw good (fun z => padEmb w1 ψ z) z ≠ 0 := hz
    have hz2 : padEmb w1 ψ z ≠ 0 := by
      intro h0
      apply hz'
      simp only [B.goodPart]
      split_ifs
      · exact h0
      · rfl
    have hz3 : B.padF w1 (fun y => ψ y) z ≠ 0 := hz2
    by_contra hcon
    apply hz3
    simp only [B.padF]
    rw [if_neg]
    intro hall
    exact hcon (hall (wT (Fin.natAdd o j)) (fun ⟨b, hb⟩ => hwT3 j b hb.symm))
  have hzero : ∀ z, (act G Γe) z ≠ 0 → ∀ j : Fin e6, z (wT (Fin.natAdd o j)) = false := by
    intro z hz j
    exact B.mulVec_preserves_zero wc (B.rightEmb wT) (fun i j h => hwT2 j i h.symm)
      G0 (fun z => Γe z) hΓ z hz j
  have hpad := B.redDM_pad wT (fun z => (act G Γe) z) hzero
  have hleft : B.leftEmb wT = out.trans wc :=
    DFunLike.ext _ _ fun i => hwT1 i
  rw [hpad, hleft, B.redDM_trans]
  have hterm : ∀ c : B.Comp wc,
      B.redDM out (B.slice wc (fun z => (act G Γe) z) c) =
        (κ c * conj (κ c)) •
          B.redDM out (fun z => (act G0 (WithLp.toLp 2 (B.padF ι (fun x => Ft x)))) z) := by
    intro c
    have h1 : B.slice wc (fun z => (act G Γe) z) c = G0.mulVec (B.slice wc (fun z => Γe z) c) := by
      rw [← B.embedOp_mulVec_slice]; rfl
    have h2 : B.slice wc (fun z => Γe z) c = κ c • B.padF ι (fun x => Ft x) := by
      funext u
      exact hκ' c u
    rw [h1, h2, Matrix.mulVec_smul]
    have : (κ c • G0.mulVec (B.padF ι fun x => Ft x)) =
        fun z => κ c * (fun z => (act G0 (WithLp.toLp 2 (B.padF ι (fun x => Ft x)))) z) z := by
      funext z
      rfl
    rw [this, B.redDM_smul]
  simp only [hterm]
  rw [← Finset.sum_smul]
  have hc : ∑ c, κ c * conj (κ c) = (P : ℂ) := by
    rw [← hsum]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [hc, B.padDensity_smul, B.probMixed_smul]

open Classical in
/-- **Coherent classically-controlled stage** (`cohUnitary`): the assembly bound for the
deferred-measurement form of Theorem 5.4. -/
theorem postselected_pipeline_bound
    {N e r3 e4 r o e6 M : ℕ}
    (w1 : Fin (N + e) ↪ Fin M) (flag : Fin r3 ↪ Fin e) (good : Set (Qubits r3))
    (ψ : EuclideanSpace ℂ (Qubits (N + e))) (Ft : EuclideanSpace ℂ (Qubits N))
    (χ : EuclideanSpace ℂ (Qubits e)) (P : ℝ) (hFt : ‖Ft‖ = 1)
    (hP : P = probEvent ψ (fun z => (fun j : Fin e => z (Fin.natAdd N j)) ∘ flag ∈ good))
    (hψ : ∀ (x : Qubits N) (s : Qubits e), s ∘ flag ∈ good →
      ψ (Fin.append x s) = (Real.sqrt P : ℂ) * Ft x * χ s)
    (wc : Fin ((N + e4) + r) ↪ Fin M) (wT : Fin (o + e6) ↪ Fin M)
    (hwc1 : ∀ i : Fin N, wc (Fin.castAdd r (Fin.castAdd e4 i)) = w1 (Fin.castAdd e i))
    (hwc2 : ∀ a : Fin ((N + e4) + r), (∀ i : Fin N, a ≠ Fin.castAdd r (Fin.castAdd e4 i)) →
      ∀ b : Fin (N + e), wc a ≠ w1 b)
    (out : Fin o ↪ Fin (N + e4))
    (hwT1 : ∀ i : Fin o, wT (Fin.castAdd e6 i) = wc (Fin.castAdd r (out i)))
    (hwT2 : ∀ (j : Fin e6) (a : Fin ((N + e4) + r)), wT (Fin.natAdd o j) ≠ wc a)
    (hwT3 : ∀ (j : Fin e6) (b : Fin (N + e)), wT (Fin.natAdd o j) ≠ w1 b)
    (V : Matrix (Qubits (N + e4)) (Qubits (N + e4)) ℂ)
    (W : Qubits r → Matrix (Qubits (N + e4)) (Qubits (N + e4)) ℂ) (meas : Fin r ↪ Fin (N + e4))
    (T : Matrix (Qubits (o + e6)) (Qubits (o + e6)) ℂ)
    (E : Qubits (o + e6) → Prop) [DecidablePred E] :
    P * probMixed T (padDensity e6 (measChannelOut V W meas out (padKet e4 Ft))) E ≤
      probEvent (act (embedOp T wT * embedOp (B.cohUnitary V W meas) wc) (padEmb w1 ψ))
        (fun z => E (z ∘ wT)) := by
  have h := pipeline_bound_gen w1 flag good ψ Ft χ P hFt hP hψ wc (B.iotaE N e4 r) wT hwc1 hwc2
    (out.trans (B.castEmb (N + e4) r)) hwT1 hwT2 hwT3 (B.cohUnitary V W meas) T E
  have hΦ : (WithLp.toLp 2 (B.padF (B.iotaE N e4 r) (fun x => Ft x)) :
      EuclideanSpace ℂ (Qubits ((N + e4) + r))) = padKet r (padKet e4 Ft) := by
    ext z
    exact (congrFun (padKet_padKet_eq_padF (e4 := e4) (r := r) Ft) z).symm
  rw [hΦ, ← B.measChannelOut_eq_redDM] at h
  exact h

open Classical in
/-- **Deferred-measurement form without classical control** (`r = 0`): the stage is a single
unitary `V` on `N + e4` wires; the reduced state of `V (Ft ⊗ 0)` on `out` is `redDens`. -/
theorem postselected_pipeline_bound_r0
    {N e r3 e4 o e6 M : ℕ}
    (w1 : Fin (N + e) ↪ Fin M) (flag : Fin r3 ↪ Fin e) (good : Set (Qubits r3))
    (ψ : EuclideanSpace ℂ (Qubits (N + e))) (Ft : EuclideanSpace ℂ (Qubits N))
    (χ : EuclideanSpace ℂ (Qubits e)) (P : ℝ) (hFt : ‖Ft‖ = 1)
    (hP : P = probEvent ψ (fun z => (fun j : Fin e => z (Fin.natAdd N j)) ∘ flag ∈ good))
    (hψ : ∀ (x : Qubits N) (s : Qubits e), s ∘ flag ∈ good →
      ψ (Fin.append x s) = (Real.sqrt P : ℂ) * Ft x * χ s)
    (wc : Fin (N + e4) ↪ Fin M) (wT : Fin (o + e6) ↪ Fin M)
    (hwc1 : ∀ i : Fin N, wc (Fin.castAdd e4 i) = w1 (Fin.castAdd e i))
    (hwc2 : ∀ a : Fin (N + e4), (∀ i : Fin N, a ≠ Fin.castAdd e4 i) →
      ∀ b : Fin (N + e), wc a ≠ w1 b)
    (out : Fin o ↪ Fin (N + e4))
    (hwT1 : ∀ i : Fin o, wT (Fin.castAdd e6 i) = wc (out i))
    (hwT2 : ∀ (j : Fin e6) (a : Fin (N + e4)), wT (Fin.natAdd o j) ≠ wc a)
    (hwT3 : ∀ (j : Fin e6) (b : Fin (N + e)), wT (Fin.natAdd o j) ≠ w1 b)
    (V : Matrix (Qubits (N + e4)) (Qubits (N + e4)) ℂ)
    (T : Matrix (Qubits (o + e6)) (Qubits (o + e6)) ℂ)
    (E : Qubits (o + e6) → Prop) [DecidablePred E] :
    P * probMixed T (padDensity e6 (redDens out (act V (padKet e4 Ft)))) E ≤
      probEvent (act (embedOp T wT * embedOp V wc) (padEmb w1 ψ))
        (fun z => E (z ∘ wT)) := by
  have h := pipeline_bound_gen w1 flag good ψ Ft χ P hFt hP hψ wc (B.castEmb N e4) wT hwc1 hwc2
    out hwT1 hwT2 hwT3 V T E
  have hΦ : (WithLp.toLp 2 (B.padF (B.castEmb N e4) (fun x => Ft x)) :
      EuclideanSpace ℂ (Qubits (N + e4))) = padKet e4 Ft := by
    ext z
    exact (congrFun (B.padKet_eq_padF e4 Ft) z).symm
  rw [hΦ, ← redDens_eq_redDM] at h
  exact h

theorem sum_norm_sq_eq_dot {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    ((∑ z, ‖x z‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change _ = (starRingEnd ℂ) (x z) * x z
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem act_norm_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) : ‖act U v‖ = ‖v‖ := by
  have h1 : ∀ w : EuclideanSpace ℂ ι, ‖w‖ ^ 2 = ∑ z, ‖w z‖ ^ 2 := fun w => EuclideanSpace.norm_sq_eq w
  have h2 : (∑ z, ‖act U v z‖ ^ 2 : ℝ) = ∑ z, ‖v z‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [sum_norm_sq_eq_dot, sum_norm_sq_eq_dot]
    have hu : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
    change star (U.mulVec (fun i => v i)) ⬝ᵥ U.mulVec (fun i => v i) = _
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    change _ ⬝ᵥ ((star U * U).mulVec _) = _
    rw [hu, Matrix.one_mulVec]
  have h3 : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by rw [h1, h1, h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

theorem norm_padKet {N : ℕ} (e : ℕ) (ψ : EuclideanSpace ℂ (Qubits N)) : ‖padKet e ψ‖ = ‖ψ‖ := by
  have h1 : ∀ {ι : Type} [Fintype ι] (w : EuclideanSpace ℂ ι), ‖w‖ ^ 2 = ∑ z, ‖w z‖ ^ 2 :=
    fun w => EuclideanSpace.norm_sq_eq w
  have h2 : ∑ z, ‖padKet e ψ z‖ ^ 2 = ∑ u, ‖ψ u‖ ^ 2 := by
    have := B.sum_sq_padF (B.castEmb N e) (fun u => ψ u)
    have e1 : (fun z => padKet e ψ z) = B.padF (B.castEmb N e) (fun u => ψ u) := B.padKet_eq_padF e ψ
    simp only [e1]
    exact this
  have h3 : ‖padKet e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [h1, h1, h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- `measChannelOut` of a unit vector under unitary data is a Hermitian matrix of trace `1`. -/
theorem measChannelOut_herm_trace {m r o : ℕ} {V : Matrix (Qubits m) (Qubits m) ℂ}
    {W : Qubits r → Matrix (Qubits m) (Qubits m) ℂ} (meas : Fin r ↪ Fin m) (out : Fin o ↪ Fin m)
    (hV : V ∈ Matrix.unitaryGroup (Qubits m) ℂ) (hW : ∀ t, W t ∈ Matrix.unitaryGroup (Qubits m) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits m)) (hψ : ‖ψ‖ = 1) :
    (measChannelOut V W meas out ψ).IsHermitian ∧ (measChannelOut V W meas out ψ).trace = 1 := by
  have h := redDens_herm_trace (out.trans (B.castEmb m r))
    (act (B.cohUnitary V W meas) (padKet r ψ)) (by
      rw [act_norm_unitary (B.cohUnitary_mem_unitary meas hV hW), norm_padKet, hψ])
  rw [redDens_eq_redDM, ← B.measChannelOut_eq_redDM] at h
  exact h

end QuantumLTF.Membership.S58



end Sec1

section Sec2

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement

namespace QuantumLTF.Membership.S58

section P1

theorem zeroKet_eq_padEmb {m M : ℕ} (κ : Fin m ↪ Fin M) : zeroKet M = padEmb κ (zeroKet m) := by
  ext z
  rw [padEmb_apply]
  simp only [B.padF, zeroKet, ket, PiLp.single_apply]
  by_cases hz : z = fun _ => false
  · subst hz; simp
  · have h1 : ¬ (∀ j : Fin M, j ∉ Set.range κ → z j = false) ∨ ¬ (z ∘ κ = fun _ => false) := by
      by_contra hcon
      push_neg at hcon
      apply hz; funext j
      by_cases hj : j ∈ Set.range κ
      · obtain ⟨i, rfl⟩ := hj; exact congrFun hcon.2 i
      · exact hcon.1 j hj
    rw [if_neg hz]
    by_cases h : ∀ j : Fin M, j ∉ Set.range κ → z j = false
    · rw [if_pos h, if_neg]
      exact h1.resolve_left (not_not.2 h)
    · rw [if_neg h]

theorem act_embedOp_zeroKet {m M : ℕ} (L : Matrix (Qubits m) (Qubits m) ℂ) (κ : Fin m ↪ Fin M) :
    act (embedOp L κ) (zeroKet M) = padEmb κ (act L (zeroKet m)) := by
  rw [zeroKet_eq_padEmb κ, act_embedOp_padEmb]

/-! plain circuits -/

def relabelApp {S : Set Gate} {m M : ℕ} (φ : Fin m ↪ Fin M) (g : GateApp S m) : GateApp S M :=
  ⟨g.gate, g.mem, g.wires.trans φ⟩

def relabelC {S : Set Gate} {m M : ℕ} (φ : Fin m ↪ Fin M) (c : Circuit S m) : Circuit S M :=
  c.map (relabelApp φ)

theorem cunitary_nil {S : Set Gate} {m : ℕ} : Circuit.unitary ([] : Circuit S m) = 1 := by
  simp [Circuit.unitary]

theorem cunitary_cons {S : Set Gate} {m : ℕ} (g : GateApp S m) (c : Circuit S m) :
    Circuit.unitary (g :: c) = c.unitary * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

theorem relabelC_unitary {S : Set Gate} {m M : ℕ} (φ : Fin m ↪ Fin M) (c : Circuit S m) :
    (relabelC φ c).unitary = embedOp c.unitary φ := by
  induction c with
  | nil => simp [relabelC, cunitary_nil, embedOp_one]
  | cons g c ih =>
    have : relabelC φ (g :: c) = relabelApp φ g :: relabelC φ c := rfl
    rw [this, cunitary_cons, cunitary_cons, ih, embedOp_mul]
    congr 1
    exact embedOp_trans _ _ _

theorem relabelC_size {S : Set Gate} {m M : ℕ} (φ : Fin m ↪ Fin M) (c : Circuit S m) :
    (relabelC φ c).size = c.size := by
  simp [relabelC, Circuit.size]

theorem circuit_unitary_mem {S : Set Gate} (hS : ∀ g ∈ S, g.IsUnitary) {m : ℕ} (c : Circuit S m) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
  induction c with
  | nil => rw [cunitary_nil]; exact one_mem _
  | cons g c ih =>
    rw [cunitary_cons]
    exact mul_mem ih (B.embedOp_mem_unitary _ (hS _ g.mem))

def toOracle {S : Set Gate} {r : ℕ} (a : Fin r → ℕ) {m : ℕ} (c : Circuit S m) :
    OracleCircuit S a m :=
  c.map OracleStep.gate

theorem toOracle_spec {S : Set Gate} {r : ℕ} (a : Fin r → ℕ) {m : ℕ} (c : Circuit S m)
    (orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ) :
    (toOracle a c).unitary orc = c.unitary ∧ (toOracle a c).gateCount = c.size ∧
    (∀ k, (toOracle a c).queryCount k = 0) ∧ Uncontrolled (toOracle a c) := by
  induction c with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [toOracle, unitary_nil, cunitary_nil]
    · simp [toOracle, OracleCircuit.gateCount, Circuit.size]
    · intro k; simp [toOracle, OracleCircuit.queryCount]
    · intro st hst; simp [toOracle] at hst
  | cons g c ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e : toOracle a (g :: c) = OracleStep.gate g :: toOracle a c := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e, unitary_cons, cunitary_cons, h1]; rfl
    · rw [e]; simp only [OracleCircuit.gateCount, List.countP_cons] at h2 ⊢
      simp [h2, Circuit.size]
    · intro k; rw [e]; simp only [OracleCircuit.queryCount, List.countP_cons] at h3 ⊢
      simp [h3 k, OracleStep.IsQueryTo]
    · intro st hst
      rw [e] at hst
      rcases List.mem_cons.1 hst with rfl | h
      · trivial
      · exact h4 st h

end P1

end QuantumLTF.Membership.S58

end Sec2

section Sec3

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement

namespace QuantumLTF.Membership.S58

section P2

/-- Embedding `Fin (N + a') ↪ Fin (N + a)`: identity on the first `N` wires, `ι` on the last ones. -/
def sumEmb (N : ℕ) {a' a : ℕ} (ι : Fin a' ↪ Fin a) : Fin (N + a') ↪ Fin (N + a) where
  toFun := Fin.addCases (fun i => Fin.castAdd a i) (fun j => Fin.natAdd N (ι j))
  inj' := by
    intro x y h
    induction x using Fin.addCases with
    | left i =>
      induction y using Fin.addCases with
      | left i' => simp at h; simp [h]
      | right j' =>
        simp [Fin.ext_iff] at h
        have := (ι j').isLt
        omega
    | right j =>
      induction y using Fin.addCases with
      | left i' =>
        simp [Fin.ext_iff] at h
        have := (ι j).isLt
        omega
      | right j' =>
        simp only [Fin.addCases_right, Fin.natAdd_inj] at h
        rw [ι.injective h]

theorem sumEmb_castAdd (N : ℕ) {a' a : ℕ} (ι : Fin a' ↪ Fin a) (i : Fin N) :
    sumEmb N ι (Fin.castAdd a' i) = Fin.castAdd a i := by
  exact Fin.addCases_left (motive := fun _ => Fin (N + a)) (left := fun i => Fin.castAdd a i)
    (right := fun j => Fin.natAdd N (ι j)) i

theorem sumEmb_natAdd (N : ℕ) {a' a : ℕ} (ι : Fin a' ↪ Fin a) (j : Fin a') :
    sumEmb N ι (Fin.natAdd N j) = Fin.natAdd N (ι j) := by
  exact Fin.addCases_right (motive := fun _ => Fin (N + a)) (left := fun i => Fin.castAdd a i)
    (right := fun j => Fin.natAdd N (ι j)) j

theorem lift_list {α β : Type*} (f : β → α) (P : β → Prop) (c : List α)
    (h : ∀ s ∈ c, ∃ s', P s' ∧ f s' = s) : ∃ c' : List β, (∀ s ∈ c', P s) ∧ c'.map f = c := by
  induction c with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons s c ih =>
    obtain ⟨s', hP, hs⟩ := h s List.mem_cons_self
    obtain ⟨c', hc', hm⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨s' :: c', ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hP
      · exact hc' t ht
    · simp [hs, hm]

theorem liftEmb {k m n : ℕ} (e : Fin m ↪ Fin n) (w : Fin k ↪ Fin n)
    (h : ∀ i, w i ∈ Set.range e) : ∃ w' : Fin k ↪ Fin m, w'.trans e = w := by
  classical
  let f : Fin k → Fin m := fun i => Function.Embedding.invOfMemRange e (⟨w i, h i⟩ : Set.range e)
  have hf : ∀ i, e (f i) = w i := fun i =>
    Function.Embedding.left_inv_of_invOfMemRange e (⟨w i, h i⟩ : Set.range e)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro i j hij
    apply w.injective
    rw [← hf i, ← hf j, hij]
  · ext i
    exact congrArg Fin.val (hf i)

variable {N a : ℕ}

def stepWires : OracleStep gates12 (fun _ : Fin 1 => N) (N + a) → Finset (Fin (N + a))
  | .gate g => Finset.univ.image g.wires
  | .query _ _ _ w _ => Finset.univ.image w

def wset (c : OracleCircuit gates12 (fun _ : Fin 1 => N) (N + a)) : Finset (Fin (N + a)) :=
  c.foldr (fun s acc => stepWires s ∪ acc) ∅

theorem mem_wset {c : OracleCircuit gates12 (fun _ : Fin 1 => N) (N + a)}
    {s : OracleStep gates12 (fun _ : Fin 1 => N) (N + a)} (hs : s ∈ c) {x : Fin (N + a)}
    (hx : x ∈ stepWires s) : x ∈ wset c := by
  induction c with
  | nil => simp at hs
  | cons t c ih =>
    simp only [wset, List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.1 hs with rfl | h
    · exact Or.inl hx
    · exact Or.inr (ih h)

theorem card_wset (c : OracleCircuit gates12 (fun _ : Fin 1 => N) (N + a)) :
    (wset c).card ≤ 2 * c.gateCount + N * c.queryCount 0 := by
  induction c with
  | nil => simp [wset, OracleCircuit.gateCount, OracleCircuit.queryCount]
  | cons s c ih =>
    have h1 : (wset (s :: c)).card ≤ (stepWires s).card + (wset c).card := by
      simp only [wset, List.foldr_cons]
      exact Finset.card_union_le _ _
    cases s with
    | gate g =>
      have h2 : (stepWires (OracleStep.gate g : OracleStep gates12 (fun _ : Fin 1 => N) (N + a))).card ≤ 2 := by
        simp only [stepWires]
        calc _ ≤ (Finset.univ : Finset (Fin g.gate.arity)).card := Finset.card_image_le
          _ = g.gate.arity := by simp
          _ ≤ 2 := g.mem.2.2
      simp only [OracleCircuit.gateCount, OracleCircuit.queryCount, List.countP_cons] at ih ⊢
      simp [OracleStep.IsQueryTo]
      omega
    | query k adj ctl w hc =>
      have h2 : (stepWires (OracleStep.query k adj ctl w hc : OracleStep gates12 (fun _ : Fin 1 => N) (N + a))).card ≤ N := by
        simp only [stepWires]
        calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
          _ = N := by simp
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      simp only [OracleCircuit.gateCount, OracleCircuit.queryCount, List.countP_cons] at ih ⊢
      simp [OracleStep.IsQueryTo]
      nlinarith

/-- **Ancilla compression.** -/
theorem exists_compress_ancillas
    (c : OracleCircuit gates12 (fun _ : Fin 1 => N) (N + a)) (hc : Uncontrolled c) :
    ∃ (a' : ℕ) (ι : Fin a' ↪ Fin a) (c' : OracleCircuit gates12 (fun _ : Fin 1 => N) (N + a')),
      Uncontrolled c' ∧ a' ≤ 2 * c.gateCount + N * c.queryCount 0 ∧
      relabel c' (sumEmb N ι) = c := by
  classical
  let anc : Finset (Fin a) := Finset.univ.filter (fun j => Fin.natAdd N j ∈ wset c)
  have hcard : anc.card ≤ (wset c).card := by
    apply Finset.card_le_card_of_injOn (fun j => Fin.natAdd N j)
    · intro j hj
      simp only [anc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
      exact hj
    · intro i _ j _ h
      simpa using h
  let ι : Fin anc.card ↪ Fin a := (anc.orderEmbOfFin rfl).toEmbedding
  have hrange : Set.range ι = ↑anc := Finset.range_orderEmbOfFin anc rfl
  have hwire : ∀ s ∈ c, ∀ x ∈ stepWires s, x ∈ Set.range (sumEmb N ι) := by
    intro s hs x hx
    have hxw := mem_wset hs hx
    induction x using Fin.addCases with
    | left i => exact ⟨Fin.castAdd anc.card i, sumEmb_castAdd N ι i⟩
    | right j =>
      have hj : j ∈ anc := by simp [anc, hxw]
      rw [← Finset.mem_coe, ← hrange] at hj
      obtain ⟨k, hk⟩ := hj
      exact ⟨Fin.natAdd N k, by rw [sumEmb_natAdd, hk]⟩
  have hstep : ∀ s ∈ c, ∃ s' : OracleStep gates12 (fun _ : Fin 1 => N) (N + anc.card),
      Uncontrolled [s'] ∧ relabelStep (sumEmb N ι) s' = s := by
    intro s hs
    have hs' := hc s hs
    cases s with
    | gate g =>
      obtain ⟨w', hw'⟩ := liftEmb (sumEmb N ι) g.wires
        (fun i => hwire _ hs _ (by simp [stepWires]))
      refine ⟨.gate ⟨g.gate, g.mem, w'⟩, ?_, ?_⟩
      · intro st hst; simp at hst; subst hst; trivial
      · simp only [relabelStep, relabelApp, hw']
    | query k adj ctl w hcw =>
      simp only at hs'
      subst hs'
      obtain ⟨w', hw'⟩ := liftEmb (sumEmb N ι) w
        (fun i => hwire _ hs _ (by simp [stepWires]))
      refine ⟨.query k adj none w' (by simp), ?_, ?_⟩
      · intro st hst; simp at hst; subst hst; rfl
      · simp only [relabelStep, hw']
  obtain ⟨c', hc'P, hc'm⟩ := lift_list (relabelStep (sumEmb N ι)) (fun s' => Uncontrolled [s']) c hstep
  refine ⟨anc.card, ι, c', ?_, ?_, hc'm⟩
  · intro st hst
    exact hc'P st hst st List.mem_cons_self
  · calc anc.card ≤ (wset c).card := hcard
      _ ≤ _ := card_wset c

end P2

end QuantumLTF.Membership.S58

end Sec3

section Sec4

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example

namespace QuantumLTF.Membership.S58

section P3

/-- Extend a string on `a'` ancilla wires to `a` wires along `ι` by `false`. -/
noncomputable def extA {a' a : ℕ} (ι : Fin a' ↪ Fin a) (s : Qubits a') : Qubits a :=
  setPart (fun _ => false) ι s

theorem extA_emb {a' a : ℕ} (ι : Fin a' ↪ Fin a) (s : Qubits a') (j : Fin a') :
    extA ι s (ι j) = s j := setPart_emb _ ι s j

theorem extA_off {a' a : ℕ} (ι : Fin a' ↪ Fin a) (s : Qubits a') {j : Fin a}
    (h : j ∉ Set.range ι) : extA ι s j = false := setPart_off _ ι s h

theorem extA_false {a' a : ℕ} (ι : Fin a' ↪ Fin a) : extA ι (fun _ => false) = fun _ => false := by
  funext j
  by_cases h : j ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := h; exact extA_emb ι _ i
  · exact extA_off ι _ h

theorem stage1 {n q D a : ℕ} {η : ℝ}
    (c52 : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (n * q + 1 + a))
    (F0 : EuclideanSpace ℂ (Qubits (n * q + a)))
    (hu : Uncontrolled c52) (hq : c52.queryCount 0 = 1)
    (hspec : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
      ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
        ∃ Fw : EuclideanSpace ℂ (Qubits (n * q + a)), ‖Fw‖ = 1 ∧
          (∀ (r : Qubits (n * q)) (y : Bool) (s : Qubits a),
            act (c52.unitary fun _ => U) (zeroKet (n * q + 1 + a))
                (Fin.append (Fin.snoc (α := fun _ => Bool) r y) s) =
              (1 / Real.sqrt 2 : ℂ) *
                (if y then Fw (Fin.append r s) else F0 (Fin.append r s))) ∧
          projDist n q a D w Fw ≤ η) :
    ∃ (a' : ℕ) (c' : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (n * q + 1 + a')),
      Uncontrolled c' ∧ a' ≤ 2 * c52.gateCount + (n * q + 1) ∧
      c'.gateCount = c52.gateCount ∧ c'.queryCount 0 = 1 ∧
      ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
        ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
          (c'.unitary fun _ => U) ∈ Matrix.unitaryGroup (Qubits (n * q + 1 + a')) ℂ ∧
          ∃ F0' Fw' : EuclideanSpace ℂ (Qubits (n * q + a')),
            (∀ (x : Qubits (n * q)) (y : Bool) (s : Qubits a'),
              act (c'.unitary fun _ => U) (zeroKet (n * q + 1 + a'))
                  (Fin.append (Fin.snoc (α := fun _ => Bool) x y) s) =
                (1 / Real.sqrt 2 : ℂ) *
                  (if y then Fw' (Fin.append x s) else F0' (Fin.append x s))) ∧
            projDist n q a' D w Fw' ≤ η := by
  obtain ⟨a', ι, c', hu', ha', hrel⟩ := exists_compress_ancillas (N := n * q + 1) (a := a) c52 hu
  refine ⟨a', c', hu', ?_, ?_, ?_, ?_⟩
  · rw [hq] at ha'; simpa using ha'
  · rw [← hrel]; exact (relabel_gateCount _ _).symm
  · rw [← hrel] at hq; rwa [relabel_queryCount] at hq
  · intro w hw U hU
    refine ⟨?_, ?_⟩
    · have := tomography_process_unitary c' hu' ([] : Circuit gatesRev _) (fun _ => U) (fun _ => hU.1)
      simpa [cunitary_nil] using this
    · obtain ⟨Fw, hFw1, hamp, hproj⟩ := hspec w hw U hU
      let e := sumEmb (n * q + 1) ι
      let ext : Qubits (n * q + a') → Qubits (n * q + a) := fun u =>
        Fin.append (fun i : Fin (n * q) => u (Fin.castAdd a' i)) (extA ι (fun j : Fin a' => u (Fin.natAdd (n * q) j)))
      refine ⟨WithLp.toLp 2 fun u => F0 (ext u), WithLp.toLp 2 fun u => Fw (ext u), ?_, ?_⟩
      · intro x y s
        have h1 := hamp x y (extA ι s)
        have hU1 : c52.unitary (fun _ => U) = embedOp (c'.unitary fun _ => U) e := by
          rw [← hrel, relabel_unitary c' e hu']
        rw [hU1, act_embedOp_zeroKet, padEmb_apply] at h1
        simp only [B.padF] at h1
        have hvan : ∀ b : Fin (n * q + 1 + a), b ∉ Set.range e →
            (Fin.append (Fin.snoc (α := fun _ => Bool) x y) (extA ι s)) b = false := by
          intro b hb
          induction b using Fin.addCases with
          | left i => exact absurd ⟨Fin.castAdd a' i, sumEmb_castAdd _ ι i⟩ hb
          | right j =>
            rw [Fin.append_right]
            apply extA_off
            rintro ⟨k, hk⟩
            exact hb ⟨Fin.natAdd (n * q + 1) k, by rw [sumEmb_natAdd, hk]⟩
        rw [if_pos hvan] at h1
        have hcomp : (Fin.append (Fin.snoc (α := fun _ => Bool) x y) (extA ι s)) ∘ e =
            Fin.append (Fin.snoc (α := fun _ => Bool) x y) s := by
          funext b
          induction b using Fin.addCases with
          | left i =>
            simp only [Function.comp]
            show _ = _
            rw [show e (Fin.castAdd a' i) = Fin.castAdd a i from sumEmb_castAdd _ ι i]
            simp
          | right j =>
            simp only [Function.comp]
            rw [show e (Fin.natAdd (n * q + 1) j) = Fin.natAdd (n * q + 1) (ι j) from sumEmb_natAdd _ ι j]
            simp [extA_emb]
        rw [hcomp] at h1
        rw [h1]
        have e1 : ext (Fin.append x s) = Fin.append x (extA ι s) := by
          simp [ext]
        simp only [e1]
      · have key : projDist n q a' D w (WithLp.toLp 2 fun u => Fw (ext u)) =
            projDist n q a D w Fw := by
          unfold projDist
          congr 1
          apply Finset.sum_congr rfl
          intro α _
          have e2 : ext (Fin.append (flatReg n q fun i => natToBits q (α i)) (fun _ : Fin a' => false)) =
              Fin.append (flatReg n q fun i => natToBits q (α i)) (fun _ : Fin a => false) := by
            have := extA_false ι
            simp [ext, this]
          simp only [e2]
        rw [key]; exact hproj

end P3

end QuantumLTF.Membership.S58

end Sec4

section Sec5

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example

namespace QuantumLTF.Membership.S58

section P4

def castEmb' (m b : ℕ) : Fin m ↪ Fin (m + b) := ⟨Fin.castAdd b, Fin.castAdd_injective m b⟩

def natEmb' (m b : ℕ) : Fin b ↪ Fin (m + b) :=
  ⟨Fin.natAdd m, fun i j h => by simpa [Fin.ext_iff] using h⟩


def lfN (N e4 e56 e53 : ℕ) : Fin N ↪ Fin (((N + e4) + e56) + e53) :=
  (castEmb' N e4).trans ((castEmb' (N + e4) e56).trans (castEmb' ((N + e4) + e56) e53))
def lf53 (N e4 e56 e53 : ℕ) : Fin e53 ↪ Fin (((N + e4) + e56) + e53) := natEmb' ((N + e4) + e56) e53
def lwc (N e4 e56 e53 : ℕ) : Fin (N + e4) ↪ Fin (((N + e4) + e56) + e53) :=
  (castEmb' (N + e4) e56).trans (castEmb' ((N + e4) + e56) e53)
def lf56 (N e4 e56 e53 : ℕ) : Fin e56 ↪ Fin (((N + e4) + e56) + e53) :=
  (natEmb' (N + e4) e56).trans (castEmb' ((N + e4) + e56) e53)

theorem val_lfN (N e4 e56 e53 : ℕ) (i : Fin N) : (lfN N e4 e56 e53 i).val = i.val := by
  simp [lfN, castEmb']
theorem val_lf53 (N e4 e56 e53 : ℕ) (j : Fin e53) : (lf53 N e4 e56 e53 j).val = N + e4 + e56 + j.val := by
  show (Fin.natAdd ((N + e4) + e56) j).val = _
  simp
theorem val_lwc (N e4 e56 e53 : ℕ) (a : Fin (N + e4)) : (lwc N e4 e56 e53 a).val = a.val := by
  simp [lwc, castEmb']
theorem val_lf56 (N e4 e56 e53 : ℕ) (j : Fin e56) : (lf56 N e4 e56 e53 j).val = N + e4 + j.val := by
  show (Fin.castAdd e53 (Fin.natAdd (N + e4) j)).val = _
  simp

open Classical in
theorem layout58 {N K s e53 e4 e56 : ℕ}
    (c3 : OracleCircuit gates12 (fun _ : Fin 1 => N + 1) (N + e53)) (hc3 : Uncontrolled c3)
    (V : Circuit gates12 (N + e4)) (out : Fin (K * s) ↪ Fin (N + e4))
    (cq56 : OracleCircuit gates12 (fun _ : Fin 1 => N + 1) (K * s + e56))
    (hcq56 : Uncontrolled cq56) (pp56 : Circuit gatesRev (K * s + e56)) :
    ∃ (M : ℕ) (wT : Fin (K * s + e56) ↪ Fin M)
      (cq : OracleCircuit gates12 (fun _ : Fin 1 => N + 1) M),
      Uncontrolled cq ∧ cq.queryCount 0 = c3.queryCount 0 + cq56.queryCount 0 ∧
      cq.gateCount = c3.gateCount + V.size + cq56.gateCount ∧
      (relabelC wT pp56).size = pp56.size ∧
      ∀ (U : Matrix (Qubits (N + 1)) (Qubits (N + 1)) ℂ) {r3 : ℕ}
        (flag : Fin r3 ↪ Fin e53) (good : Set (Qubits r3))
        (Ft : EuclideanSpace ℂ (Qubits (N))) (χ : EuclideanSpace ℂ (Qubits e53)) (P : ℝ)
        (hFt : ‖Ft‖ = 1)
        (hP : P = probEvent (act (c3.unitary fun _ => U) (zeroKet (N + e53)))
          (fun z => (fun j : Fin e53 => z (Fin.natAdd (N) j)) ∘ flag ∈ good))
        (hψ : ∀ (x : Qubits (N)) (s : Qubits e53), s ∘ flag ∈ good →
          act (c3.unitary fun _ => U) (zeroKet (N + e53)) (Fin.append x s) =
            (Real.sqrt P : ℂ) * Ft x * χ s)
        (E : Qubits (K * s + e56) → Prop) [DecidablePred E],
        P * probMixed (pp56.unitary * cq56.unitary fun _ => U)
            (padDensity e56 (redDens out (act V.unitary (padKet e4 Ft)))) E ≤
          probEvent (act ((relabelC wT pp56).unitary * cq.unitary fun _ => U) (zeroKet M))
            (fun z => E (z ∘ wT)) := by
  classical
  have hd1 : ∀ i j, lfN N e4 e56 e53 i ≠ lf53 N e4 e56 e53 j := by
    intro i j h
    have := congrArg Fin.val h
    rw [val_lfN, val_lf53] at this
    have := i.isLt
    omega
  let w1 : Fin (N + e53) ↪ Fin (((N + e4) + e56) + e53) := appendEmb _ _ hd1
  have hd2 : ∀ i j, ((out.trans (lwc N e4 e56 e53)) i) ≠ lf56 N e4 e56 e53 j := by
    intro i j h
    have := congrArg Fin.val h
    have hi := (out i).isLt
    rw [Function.Embedding.trans_apply, val_lwc, val_lf56] at this
    omega
  let wc := lwc N e4 e56 e53
  let wT : Fin (K * s + e56) ↪ Fin (((N + e4) + e56) + e53) := appendEmb _ _ hd2
  refine ⟨_, wT, relabel c3 w1 ++ toOracle _ (relabelC wc V) ++ relabel cq56 wT, ?_, ?_, ?_, ?_, ?_⟩
  · refine uncontrolled_append (uncontrolled_append (relabel_uncontrolled _ _)
      (toOracle_spec _ _ (fun _ => 1)).2.2.2) (relabel_uncontrolled _ _)
  · rw [queryCount_append, queryCount_append, relabel_queryCount, relabel_queryCount,
      (toOracle_spec _ _ (fun _ => 1)).2.2.1]
    simp
  · rw [gateCount_append, gateCount_append, relabel_gateCount, relabel_gateCount,
      (toOracle_spec _ _ (fun _ => 1)).2.1, relabelC_size]
  · exact relabelC_size _ _
  · intro U r3 flag good Ft χ P hFt hP hψ E _
    have hU : (relabel c3 w1 ++ toOracle (fun _ : Fin 1 => N + 1) (relabelC wc V) ++ relabel cq56 wT).unitary
        (fun _ => U) =
        embedOp (cq56.unitary fun _ => U) wT * embedOp V.unitary wc * embedOp (c3.unitary fun _ => U) w1 := by
      rw [unitary_append, unitary_append, relabel_unitary _ _ hc3, relabel_unitary _ _ hcq56,
        (toOracle_spec _ _ _).1, relabelC_unitary]
      simp only [mul_assoc]
    have hmul : embedOp pp56.unitary wT * (embedOp (cq56.unitary fun _ => U) wT * embedOp V.unitary wc) *
        embedOp (c3.unitary fun _ => U) w1 =
        (embedOp (pp56.unitary * cq56.unitary fun _ => U) wT * embedOp V.unitary wc) *
          embedOp (c3.unitary fun _ => U) w1 := by
      rw [embedOp_mul]; simp only [mul_assoc]
    rw [hU, relabelC_unitary, ← mul_assoc, hmul, B.act_mul, act_embedOp_zeroKet]
    set ψ := act (c3.unitary fun _ => U) (zeroKet (N + e53)) with hψdef
    have hw1c : ∀ i : Fin N, w1 (Fin.castAdd e53 i) = lfN N e4 e56 e53 i := fun i =>
      appendEmb_castAdd _ _ hd1 i
    have hw1n : ∀ j : Fin e53, w1 (Fin.natAdd N j) = lf53 N e4 e56 e53 j := fun j =>
      appendEmb_natAdd _ _ hd1 j
    have hwTc : ∀ i : Fin (K * s), wT (Fin.castAdd e56 i) = wc (out i) := fun i =>
      appendEmb_castAdd _ _ hd2 i
    have hwTn : ∀ j : Fin e56, wT (Fin.natAdd (K * s) j) = lf56 N e4 e56 e53 j := fun j =>
      appendEmb_natAdd _ _ hd2 j
    have hwc1 : ∀ i : Fin N, wc (Fin.castAdd e4 i) = w1 (Fin.castAdd e53 i) := by
      intro i
      apply Fin.ext
      rw [hw1c, val_lfN]
      simp only [wc]
      rw [val_lwc]; simp
    have hwc2 : ∀ a : Fin (N + e4), (∀ i : Fin N, a ≠ Fin.castAdd e4 i) →
        ∀ b : Fin (N + e53), wc a ≠ w1 b := by
      intro a ha b h
      have h1 := congrArg Fin.val h
      simp only [wc] at h1
      rw [val_lwc] at h1
      have ha' := a.isLt
      induction b using Fin.addCases with
      | left i =>
        rw [hw1c, val_lfN] at h1
        exact ha i (Fin.ext (by simpa using h1))
      | right j =>
        rw [hw1n, val_lf53] at h1
        omega
    have hwT2 : ∀ (j : Fin e56) (a : Fin (N + e4)), wT (Fin.natAdd (K * s) j) ≠ wc a := by
      intro j a h
      have h1 := congrArg Fin.val h
      rw [hwTn, val_lf56] at h1
      simp only [wc] at h1
      rw [val_lwc] at h1
      have := a.isLt
      omega
    have hwT3 : ∀ (j : Fin e56) (b : Fin (N + e53)), wT (Fin.natAdd (K * s) j) ≠ w1 b := by
      intro j b h
      have h1 := congrArg Fin.val h
      rw [hwTn, val_lf56] at h1
      have := j.isLt
      induction b using Fin.addCases with
      | left i =>
        rw [hw1c, val_lfN] at h1
        have := i.isLt
        omega
      | right j' =>
        rw [hw1n, val_lf53] at h1
        omega
    have key := postselected_pipeline_bound_r0 (e4 := e4) (e6 := e56) w1 flag good ψ Ft χ P hFt hP hψ
      wc wT hwc1 hwc2 out hwTc hwT2 hwT3 V.unitary (pp56.unitary * cq56.unitary fun _ => U) E
    convert key using 3

end P4

end QuantumLTF.Membership.S58

end Sec5

section Sec6

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example

open scoped ComplexOrder

namespace QuantumLTF.Membership.S58

section P5

open Classical in
theorem transfer58 {n K D q s e4 e56 : ℕ} (hK : 1 ≤ K) (hD : 2 * K + 1 ≤ D) (hDq : D ≤ 2 ^ q)
    (hs : n ≤ 2 ^ s)
    (V : Circuit gates12 (n * q + e4)) (out : Fin (K * s) ↪ Fin (n * q + e4))
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1)
    (hexact : measChannelOut V.unitary (fun _ : Qubits 0 => 1)
      (⟨fun i => i.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin (n * q + e4)) out
      (padKet e4 (bandKet n q K w)) = dirTensorPow s K w)
    (Ft : EuclideanSpace ℂ (Qubits (n * q))) (hFt : ‖Ft‖ = 1) (ξ : ℝ)
    (hξ : ‖Ft - bandKet n q K w‖ ≤ ξ)
    (T : Matrix (Qubits (K * s + e56)) (Qubits (K * s + e56)) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (Qubits (K * s + e56)) ℂ)
    (E : Qubits (K * s + e56) → Prop)
    (h56 : probMixed T (padDensity e56 (dirTensorPow s K w)) E ≥ 73 / 96) :
    probMixed T (padDensity e56 (redDens out (act V.unitary (padKet e4 Ft)))) E ≥ 73 / 96 - ξ := by
  have hV : V.unitary ∈ Matrix.unitaryGroup (Qubits (n * q + e4)) ℂ :=
    circuit_unitary_mem (fun g hg => hg.1) V
  have hW : ∀ t : Qubits 0, (1 : Matrix (Qubits (n * q + e4)) (Qubits (n * q + e4)) ℂ) ∈
      Matrix.unitaryGroup (Qubits (n * q + e4)) ℂ := fun _ => one_mem _
  have hcor := corollary_5_5 (s := s) (e := e4) (r := 0) hK hD hDq V.unitary (fun _ => 1) hV hW
    (⟨fun i => i.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin (n * q + e4)) out w hw Ft hFt ξ hξ hexact
  have hr0 : measChannelOut V.unitary (fun _ : Qubits 0 => 1)
      (⟨fun i => i.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin (n * q + e4)) out (padKet e4 Ft) =
      redDens out (act V.unitary (padKet e4 Ft)) := measChannelOut_r0 _ _ _
  rw [hr0] at hcor
  have hnorm : ‖act V.unitary (padKet e4 Ft)‖ = 1 := by
    rw [act_norm_unitary hV, norm_padKet, hFt]
  obtain ⟨hH, hTr⟩ := redDens_herm_trace out _ hnorm
  have hst := dirTensorPow_state (K := K) hs w hw
  have hstab := probMixed_pad_stability T hT (redDens out (act V.unitary (padKet e4 Ft)))
    (dirTensorPow s K w) hH hst.1.isHermitian (by rw [hTr, hst.2.1]) E
  have h1 := (abs_le.1 (hstab.trans hcor)).1
  linarith

end P5

end QuantumLTF.Membership.S58

end Sec6

section Sec7

namespace QuantumLTF.Membership.S58

section P6

theorem log_le_B {x c X : ℝ} {p : ℕ} (hX : 1 ≤ Real.log X) (hX1 : 1 ≤ X) (hx : 0 < x) (hc : 1 ≤ c)
    (h : x ≤ c * X ^ p) : Real.log x ≤ (Real.log c + p) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have h1 : Real.log x ≤ Real.log (c * X ^ p) := Real.log_le_log hx h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  nlinarith

theorem hbig_lem {c0 X x coef : ℝ} {p : ℕ} (hLg : 1 ≤ Real.log X) (hX1 : 1 ≤ X) (hc0big : 1 ≤ c0)
    (hx : 0 < x) (hp : p ≤ 12) (hcoef : coef ≤ c0) (hc : 0 ≤ coef) (h : x ≤ coef * X ^ p) :
    Real.log x ≤ (Real.log c0 + 12) * Real.log X := by
  have h1 : x ≤ c0 * X ^ 12 := by
    calc x ≤ coef * X ^ p := h
      _ ≤ c0 * X ^ 12 :=
        mul_le_mul hcoef (pow_le_pow_right₀ hX1 hp) (by positivity) (by linarith)
  have := log_le_B (p := 12) hLg hX1 hx hc0big h1
  simpa using this

/-- Basic facts on `X = n/ε` and `K`. -/
theorem basic58 (c1 : ℝ) (hc1 : 1 ≤ c1) (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (K : ℕ) (hK : K = ⌈c1 * n / ε ^ 2⌉₊) :
    4 ≤ (n : ℝ) / ε ∧ (n : ℝ) ≤ n / ε ∧ 1 ≤ Real.log ((n : ℝ) / ε) ∧ 0 ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / ε) ∧ 0 ≤ Real.log (1 / ε) ∧
    Real.log (1 / ε) ≤ Real.log ((n : ℝ) / ε) ∧ 1 ≤ K ∧ (K : ℝ) ≤ (c1 + 1) * ((n : ℝ) / ε) ^ 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hX4 : 4 ≤ (n : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hX1 : 1 ≤ (n : ℝ) / ε := by linarith
  have hnX : (n : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hLg : 1 ≤ Real.log ((n : ℝ) / ε) := by
    have h4 : Real.log 4 ≤ Real.log ((n : ℝ) / ε) := Real.log_le_log (by norm_num) hX4
    have h22 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlogn' : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / ε) := Real.log_le_log (by linarith) hnX
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hlogε' : Real.log (1 / ε) ≤ Real.log ((n : ℝ) / ε) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hε0 hε0]; nlinarith
  have hKpos : 0 < c1 * n / ε ^ 2 := by positivity
  have hK1 : 1 ≤ K := by
    rw [hK]; exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hKpos))
  have hKle : (K : ℝ) ≤ (c1 + 1) * ((n : ℝ) / ε) ^ 2 := by
    have h1 : (K : ℝ) < c1 * n / ε ^ 2 + 1 := by rw [hK]; exact Nat.ceil_lt_add_one hKpos.le
    have h2 : (n : ℝ) / ε ^ 2 ≤ ((n : ℝ) / ε) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) < ε ^ 2 := by positivity
      have h5 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h5 this.le
    have h3 : (1 : ℝ) ≤ ((n : ℝ) / ε) ^ 2 := one_le_pow₀ hX1
    have h4 : c1 * n / ε ^ 2 = c1 * ((n : ℝ) / ε ^ 2) := by ring
    nlinarith
  exact ⟨hX4, hnX, hLg, hlogn, hlogn', hlogε, hlogε', hK1, hKle⟩

/-- Bound for `2^q`. -/
theorem pow_q_bound (c1 c2 : ℝ) (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2) (n : ℕ) (hn1 : (1 : ℝ) ≤ n) (X : ℝ)
    (hX1 : 1 ≤ X) (hnX : (n : ℝ) ≤ X) (K q : ℕ) (hK1R : (1 : ℝ) ≤ K)
    (hKle : (K : ℝ) ≤ (c1 + 1) * X ^ 2)
    (hq : q = ⌈Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ))⌉₊) :
    (2 : ℝ) ^ q ≤ 2 * (c2 * (c1 + 1) ^ 4 * X ^ 12) := by
  have hVge : (1 : ℝ) ≤ c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ) := by
    have a1 : (1 : ℝ) ≤ (n : ℝ) ^ (13 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have a2 : (1 : ℝ) ≤ (K : ℝ) ^ (49 / 16 : ℝ) := Real.one_le_rpow hK1R (by norm_num)
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hq2 : (2 : ℝ) ^ q ≤ 2 * (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ)) := by
    have hlt : (q : ℝ) < Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ)) + 1 := by
      rw [hq]; exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hVge)
    have : (2 : ℝ) ^ (q : ℝ) ≤
        (2 : ℝ) ^ (Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ)) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_natCast] at this
    simpa [mul_comm] using this
  have hV4 : c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ) ≤ c2 * (c1 + 1) ^ 4 * X ^ 12 := by
    have a1 : (n : ℝ) ^ (13 / 4 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have a2 : (K : ℝ) ^ (49 / 16 : ℝ) ≤ (K : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hK1R (by norm_num)
    have a3 : (n : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) hnX 4
    have a4 : (K : ℝ) ^ 4 ≤ ((c1 + 1) * X ^ 2) ^ 4 := pow_le_pow_left₀ (by linarith) hKle 4
    have a5 : ((c1 + 1) * X ^ 2) ^ 4 = (c1 + 1) ^ 4 * X ^ 8 := by ring
    have a6 : (0 : ℝ) ≤ (n : ℝ) ^ (13 / 4 : ℝ) := by positivity
    have a7 : (0 : ℝ) ≤ (K : ℝ) ^ (49 / 16 : ℝ) := by positivity
    calc c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ)
        ≤ c2 * X ^ 4 * ((c1 + 1) ^ 4 * X ^ 8) := by
          have : (n : ℝ) ^ (13 / 4 : ℝ) ≤ X ^ 4 := a1.trans a3
          have : (K : ℝ) ^ (49 / 16 : ℝ) ≤ (c1 + 1) ^ 4 * X ^ 8 := a2.trans (a4.trans_eq a5)
          gcongr
      _ = c2 * (c1 + 1) ^ 4 * X ^ 12 := by ring
  calc (2 : ℝ) ^ q ≤ _ := hq2
    _ ≤ 2 * (c2 * (c1 + 1) ^ 4 * X ^ 12) := by gcongr

/-- the constant `c0` dominates the coefficients -/
theorem coef_facts (c1 c2 A : ℝ) (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2) (hA : 0 < A) :
    let c0 := 8 * c2 * (c1 + 1) ^ 4 * (1 / A + 1)
    1 ≤ c0 ∧ 3 * (c1 + 1) ≤ c0 ∧ 4 * (c1 + 1) * (1 / A) ≤ c0 ∧ 2 ≤ c0 ∧ 4 * (c1 + 1) ≤ c0 ∧
      2 * c2 * (c1 + 1) ^ 4 ≤ c0 := by
  intro c0
  have hP1 : 1 ≤ c1 + 1 := by linarith
  have hP4 : c1 + 1 ≤ (c1 + 1) ^ 4 := by
    calc c1 + 1 = (c1 + 1) ^ 1 := (pow_one _).symm
      _ ≤ (c1 + 1) ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
  have hT1 : c1 + 1 ≤ c2 * (c1 + 1) ^ 4 := by
    calc c1 + 1 ≤ (c1 + 1) ^ 4 := hP4
      _ = 1 * (c1 + 1) ^ 4 := (one_mul _).symm
      _ ≤ c2 * (c1 + 1) ^ 4 := mul_le_mul_of_nonneg_right hc2 (by positivity)
  have hu0 : 0 ≤ 1 / A := by positivity
  have hTu : (c1 + 1) * (1 / A) ≤ (c2 * (c1 + 1) ^ 4) * (1 / A) :=
    mul_le_mul_of_nonneg_right hT1 hu0
  have hc0' : c0 = 8 * ((c2 * (c1 + 1) ^ 4) * (1 / A)) + 8 * (c2 * (c1 + 1) ^ 4) := by
    show 8 * c2 * (c1 + 1) ^ 4 * (1 / A + 1) = _; ring
  rw [hc0']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hT1, hTu, hu0, hc2, hP1]

theorem analytic58 (c1 c2 A : ℝ) (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2) (hA : 0 < A) (hA1 : A ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ), 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∀ K q : ℕ, K = ⌈c1 * n / ε ^ 2⌉₊ →
        q = ⌈Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ))⌉₊ →
        1 ≤ K ∧ 1 ≤ Real.log (n / ε) ∧ 0 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ Real.log (n / ε) ∧
        0 ≤ Real.log (1 / ε) ∧ Real.log (1 / ε) ≤ Real.log (n / ε) ∧
        Real.log ((2 : ℝ) ^ q) ≤ B * Real.log (n / ε) ∧ (q : ℝ) ≤ 2 * B * Real.log (n / ε) ∧
        Real.log ((n : ℝ) * (2 * K + 1)) ≤ B * Real.log (n / ε) ∧
        Real.log (4 * n / (A / (K : ℝ) ^ (1 / 4 : ℝ))) ≤ B * Real.log (n / ε) ∧
        0 ≤ Real.log (4 * n / (A / (K : ℝ) ^ (1 / 4 : ℝ))) ∧
        Real.log ((n : ℝ) + 1) ≤ B * Real.log (n / ε) ∧
        Real.log (((K : ℝ) + 1) * ((n : ℝ) + 1)) ≤ B * Real.log (n / ε) := by
  obtain ⟨hc0big, hk3, hk4, hk2, hk4', hk2q⟩ := coef_facts c1 c2 A hc1 hc2 hA
  refine ⟨Real.log (8 * c2 * (c1 + 1) ^ 4 * (1 / A + 1)) + 12, by
    have := Real.log_nonneg hc0big; linarith, ?_⟩
  intro n hn ε hε0 hε1 K q hK hq
  obtain ⟨hX4, hnX, hLg, hlogn, hlogn', hlogε, hlogε', hK1, hKle⟩ :=
    basic58 c1 hc1 n hn ε hε0 hε1 K hK
  generalize hXdef : (n : ℝ) / ε = X at *
  generalize hc0def : 8 * c2 * (c1 + 1) ^ 4 * (1 / A + 1) = c0 at *
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hH := fun {x coef : ℝ} {p : ℕ} (hx : 0 < x) (hp : p ≤ 12) (hcoef : coef ≤ c0) (hc : 0 ≤ coef)
    (h : x ≤ coef * X ^ p) => hbig_lem hLg hX1 hc0big hx hp hcoef hc h
  have hpq := pow_q_bound c1 c2 hc1 hc2 n hn1 X hX1 hnX K q hK1R hKle hq
  have h2q : Real.log ((2 : ℝ) ^ q) ≤ (Real.log c0 + 12) * Real.log X :=
    hH (by positivity) le_rfl hk2q (by positivity) (hpq.trans_eq (by ring))
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hqle : (q : ℝ) ≤ 2 * (Real.log c0 + 12) * Real.log X := by
    rw [Real.log_pow] at h2q
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hlog2.le hq0
    linarith
  have hKq : (K : ℝ) ^ (1 / 4 : ℝ) ≤ K := by
    calc (K : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hK1R (by norm_num)
      _ = K := Real.rpow_one _
  have hKq0 : 0 < (K : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have heq : 4 * (n : ℝ) / (A / (K : ℝ) ^ (1 / 4 : ℝ)) = 4 * n * (K : ℝ) ^ (1 / 4 : ℝ) / A := by
    field_simp
  have hKq1 : (1 : ℝ) ≤ (K : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hK1R (by norm_num)
  have hX0 : 0 < X := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨hK1, hLg, hlogn, hlogn', hlogε, hlogε', h2q, hqle, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : 0 < (n : ℝ) * (2 * K + 1) := by positivity
    refine hH hx (p := 3) (by norm_num) hk3 (by positivity) ?_
    calc (n : ℝ) * (2 * K + 1) ≤ X * (3 * ((c1 + 1) * X ^ 2)) := by
          apply mul_le_mul hnX _ (by positivity) (by linarith)
          linarith [hKle, hK1R]
      _ = 3 * (c1 + 1) * X ^ 3 := by ring
  · rw [heq]
    have hx : 0 < 4 * (n : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ) / A := by positivity
    refine hH hx (p := 3) (by norm_num) hk4 (by positivity) ?_
    rw [div_eq_mul_one_div]
    calc 4 * (n : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ) * (1 / A)
        ≤ 4 * X * ((c1 + 1) * X ^ 2) * (1 / A) := by
          have : (K : ℝ) ^ (1 / 4 : ℝ) ≤ (c1 + 1) * X ^ 2 := hKq.trans hKle
          have h0 : (0 : ℝ) ≤ 1 / A := by positivity
          gcongr
      _ = 4 * (c1 + 1) * (1 / A) * X ^ 3 := by ring
  · apply Real.log_nonneg
    rw [heq, le_div_iff₀ hA]
    nlinarith
  · refine hH (by positivity) (p := 1) (by norm_num) hk2 (by norm_num) ?_
    rw [pow_one]; linarith
  · refine hH (by positivity) (p := 3) (by norm_num) hk4' (by positivity) ?_
    calc ((K : ℝ) + 1) * ((n : ℝ) + 1) ≤ (2 * ((c1 + 1) * X ^ 2)) * (2 * X) := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · linarith [hKle, hK1R]
          · linarith
      _ = 4 * (c1 + 1) * X ^ 3 := by ring

end P6

end QuantumLTF.Membership.S58

end Sec7

section Sec8

namespace QuantumLTF.Membership.S58

section P7

theorem gA {n κ qr L B lq lD lη C52' C53 ℓ : ℝ}
    {g52 g53 q53 ap : ℝ}
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hn : 1 ≤ n) (hκ : 1 ≤ κ)
    (hlq0 : 0 ≤ lq) (hlq : lq ≤ B * L) (hlD : lD ≤ B * L)
    (hlη0 : 0 ≤ lη) (hlη : lη ≤ B * L) (hqle : qr ≤ 2 * B * L)
    (hC52 : 0 ≤ C52') (hC53 : 0 ≤ C53) (hℓ : 0 ≤ ℓ)
    (hg52 : g52 ≤ C52' * n * lq ^ 3 * lη) (hg52' : 0 ≤ g52)
    (hap : ap ≤ 2 * g52 + n * qr + 1)
    (hg53 : g53 ≤ C53 * κ * ℓ * (n * (lq + lD) + ap))
    (hq53 : q53 ≤ C53 * κ * ℓ) :
    g53 + q53 * g52 ≤
      C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4) * (n * κ) * L ^ 4 := by
  have hLpos : 0 < L := by linarith
  have hn0 : 0 ≤ n := by linarith
  have h52 : g52 ≤ C52' * B ^ 4 * n * L ^ 4 := by
    have e1 : lq ^ 3 ≤ (B * L) ^ 3 := pow_le_pow_left₀ hlq0 hlq 3
    calc g52 ≤ C52' * n * lq ^ 3 * lη := hg52
      _ ≤ C52' * n * (B * L) ^ 3 * (B * L) := by gcongr
      _ = C52' * B ^ 4 * n * L ^ 4 := by ring
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hnL : n * L ≤ n * L ^ 4 := by
    apply mul_le_mul_of_nonneg_left _ hn0
    calc L = L ^ 1 := (pow_one _).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have e4 : 1 ≤ n * L ^ 4 := one_le_mul_of_one_le_of_one_le hn hL4
  have hap' : ap ≤ (2 * C52' * B ^ 4 + 2 * B + 1) * n * L ^ 4 := by
    have e1 : n * qr ≤ n * (2 * B * L) := mul_le_mul_of_nonneg_left hqle hn0
    have e2 : n * (2 * B * L) = 2 * B * (n * L) := by ring
    have e3 : 2 * B * (n * L) ≤ 2 * B * (n * L ^ 4) := mul_le_mul_of_nonneg_left hnL (by linarith)
    have e5 : 2 * g52 ≤ 2 * (C52' * B ^ 4 * n * L ^ 4) := by linarith
    have e6 : (2 * C52' * B ^ 4 + 2 * B + 1) * n * L ^ 4 =
        2 * (C52' * B ^ 4 * n * L ^ 4) + 2 * B * (n * L ^ 4) + n * L ^ 4 := by ring
    rw [e6]
    linarith
  have hlogsum : n * (lq + lD) ≤ 2 * B * (n * L ^ 4) := by
    have : lq + lD ≤ 2 * (B * L) := by linarith
    calc n * (lq + lD) ≤ n * (2 * (B * L)) := mul_le_mul_of_nonneg_left this hn0
      _ = 2 * B * (n * L) := by ring
      _ ≤ 2 * B * (n * L ^ 4) := mul_le_mul_of_nonneg_left hnL (by linarith)
  have hκ0 : 0 ≤ κ := by linarith
  have h53 : g53 ≤ C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1)) * (n * κ) * L ^ 4 := by
    have e1 : n * (lq + lD) + ap ≤ (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1)) * (n * L ^ 4) := by
      have e6 : (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1)) * (n * L ^ 4) =
          2 * B * (n * L ^ 4) + (2 * C52' * B ^ 4 + 2 * B + 1) * n * L ^ 4 := by ring
      rw [e6]; linarith
    have e2 : 0 ≤ C53 * κ * ℓ := by positivity
    calc g53 ≤ C53 * κ * ℓ * (n * (lq + lD) + ap) := hg53
      _ ≤ C53 * κ * ℓ * ((2 * B + (2 * C52' * B ^ 4 + 2 * B + 1)) * (n * L ^ 4)) :=
          mul_le_mul_of_nonneg_left e1 e2
      _ = C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1)) * (n * κ) * L ^ 4 := by ring
  have h53' : q53 * g52 ≤ C53 * ℓ * (C52' * B ^ 4) * (n * κ) * L ^ 4 := by
    calc q53 * g52 ≤ (C53 * κ * ℓ) * (C52' * B ^ 4 * n * L ^ 4) :=
          mul_le_mul hq53 h52 hg52' (by positivity)
      _ = C53 * ℓ * (C52' * B ^ 4) * (n * κ) * L ^ 4 := by ring
  have e7 : C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4) * (n * κ) * L ^ 4 =
      C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1)) * (n * κ) * L ^ 4 +
      C53 * ℓ * (C52' * B ^ 4) * (n * κ) * L ^ 4 := by ring
  rw [e7]; linarith

theorem gB {n Kr L B lq lD l1 l2 C54 : ℝ} {K54 : ℕ} {V : ℝ}
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hn : 1 ≤ n) (hKr : 0 ≤ Kr)
    (hlq0 : 0 ≤ lq) (hlq : lq ≤ B * L) (hlD0 : 0 ≤ lD) (hlD : lD ≤ B * L)
    (hl10 : 0 ≤ l1) (hl1 : l1 ≤ B * L) (hl20 : 0 ≤ l2) (hl2 : l2 ≤ B * L) (hC54 : 0 ≤ C54)
    (hV : V ≤ C54 * n * (lq + lD) + C54 * (n + Kr * l1) * l2 ^ K54) :
    V ≤ C54 * (2 * B + B ^ (K54 + 1)) * (n + Kr) * L ^ (K54 + 1) := by
  have hn0 : 0 ≤ n := by linarith
  have hpow2 : l2 ^ K54 ≤ (B * L) ^ K54 := pow_le_pow_left₀ hl20 hl2 K54
  have hLK : L ≤ L ^ (K54 + 1) := by
    calc L = L ^ 1 := (pow_one _).symm
      _ ≤ L ^ (K54 + 1) := pow_le_pow_right₀ hL (by omega)
  have hBL1 : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hB hL
  have e1 : lq + lD ≤ 2 * (B * L) := by linarith
  have e2 : n * (lq + lD) ≤ 2 * B * ((n + Kr) * L ^ (K54 + 1)) := by
    calc n * (lq + lD) ≤ n * (2 * (B * L)) := mul_le_mul_of_nonneg_left e1 hn0
      _ = 2 * B * (n * L) := by ring
      _ ≤ 2 * B * ((n + Kr) * L ^ (K54 + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        calc n * L ≤ (n + Kr) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ ≤ (n + Kr) * L ^ (K54 + 1) := mul_le_mul_of_nonneg_left hLK (by linarith)
  have e3 : (n + Kr * l1) ≤ (n + Kr) * (B * L) := by
    have h1 : Kr * l1 ≤ Kr * (B * L) := mul_le_mul_of_nonneg_left hl1 hKr
    have h2 : n * 1 ≤ n * (B * L) := mul_le_mul_of_nonneg_left hBL1 hn0
    calc n + Kr * l1 ≤ n * (B * L) + Kr * (B * L) := by linarith
      _ = (n + Kr) * (B * L) := by ring
  have e4 : (n + Kr * l1) * l2 ^ K54 ≤ B ^ (K54 + 1) * ((n + Kr) * L ^ (K54 + 1)) := by
    calc (n + Kr * l1) * l2 ^ K54 ≤ ((n + Kr) * (B * L)) * (B * L) ^ K54 := by
          apply mul_le_mul e3 hpow2 (by positivity) (by positivity)
      _ = B ^ (K54 + 1) * ((n + Kr) * L ^ (K54 + 1)) := by ring
  calc V ≤ C54 * n * (lq + lD) + C54 * (n + Kr * l1) * l2 ^ K54 := hV
    _ = C54 * (n * (lq + lD)) + C54 * ((n + Kr * l1) * l2 ^ K54) := by ring
    _ ≤ C54 * (2 * B * ((n + Kr) * L ^ (K54 + 1))) +
        C54 * (B ^ (K54 + 1) * ((n + Kr) * L ^ (K54 + 1))) := by gcongr
    _ = C54 * (2 * B + B ^ (K54 + 1)) * (n + Kr) * L ^ (K54 + 1) := by ring

theorem gC {n ε L logn log1ε C56' : ℝ} {K56 : ℕ} {g56 : ℝ}
    (hL : 1 ≤ L) (hn : 1 ≤ n) (hε : 0 < ε) (hC56 : 0 ≤ C56')
    (hg56 : g56 ≤ C56' * (n / ε ^ 2) * (1 + log1ε) * logn ^ K56)
    (hlogn0 : 0 ≤ logn) (hlogn : logn ≤ L) (hl1ε0 : 0 ≤ log1ε) (hl1ε : log1ε ≤ L) :
    g56 ≤ 2 * C56' * (n / ε ^ 2) * L ^ (K56 + 1) := by
  have e1 : logn ^ K56 ≤ L ^ K56 := pow_le_pow_left₀ hlogn0 hlogn K56
  have e2 : (1 + log1ε) ≤ 2 * L := by linarith
  have e3 : 0 ≤ n / ε ^ 2 := by
    have : 0 ≤ n := by linarith
    positivity
  calc g56 ≤ C56' * (n / ε ^ 2) * (1 + log1ε) * logn ^ K56 := hg56
    _ ≤ C56' * (n / ε ^ 2) * (2 * L) * L ^ K56 := by gcongr
    _ = 2 * C56' * (n / ε ^ 2) * L ^ (K56 + 1) := by ring

theorem gate_final {n ε κ Kr L Y C52' C53 ℓ C54 C56' R B : ℝ}
    {K54 K56 : ℕ} {g52 g53 q53 V g56 : ℝ}
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hn : 1 ≤ n) (hκ : 1 ≤ κ) (hKr : 0 ≤ Kr)
    (hC52 : 0 ≤ C52') (hC53 : 0 ≤ C53) (hℓ : 0 ≤ ℓ) (hC54 : 0 ≤ C54) (hC56 : 0 ≤ C56') (hR : 0 ≤ R)
    (hε : 0 < ε)
    (hA : g53 + q53 * g52 ≤
      C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4) * (n * κ) * L ^ 4)
    (hBV : V ≤ C54 * (2 * B + B ^ (K54 + 1)) * (n + Kr) * L ^ (K54 + 1))
    (hCg : g56 ≤ 2 * C56' * (n / ε ^ 2) * L ^ (K56 + 1))
    (hmain : n * κ + Kr ≤ R * Y) (hY0 : 0 ≤ Y) (hY : n / ε ^ 2 ≤ Y) :
    g53 + q53 * g52 + V + g56 ≤
      ((C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * R +
        C54 * (2 * B + B ^ (K54 + 1)) * R + 2 * C56') * Y * L ^ (K54 + K56 + 5) := by
  have hn0 : 0 ≤ n := by linarith
  have hnk : n ≤ n * κ := le_mul_of_one_le_right hn0 hκ
  have hnK : n + Kr ≤ R * Y := by linarith
  have hnK2 : n * κ ≤ R * Y := by linarith
  have hL4E : L ^ 4 ≤ L ^ (K54 + K56 + 5) := pow_le_pow_right₀ hL (by omega)
  have hLK54 : L ^ (K54 + 1) ≤ L ^ (K54 + K56 + 5) := pow_le_pow_right₀ hL (by omega)
  have hLK56 : L ^ (K56 + 1) ≤ L ^ (K54 + K56 + 5) := pow_le_pow_right₀ hL (by omega)
  have hD3 : 0 ≤ C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4) := by positivity
  have hDv : 0 ≤ C54 * (2 * B + B ^ (K54 + 1)) := by positivity
  have hLn : 0 ≤ L := by linarith
  have t1 : g53 + q53 * g52 ≤
      (C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * (R * Y) *
        L ^ (K54 + K56 + 5) := by
    refine hA.trans ?_
    apply mul_le_mul _ hL4E (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hnK2 hD3
  have t2 : V ≤ (C54 * (2 * B + B ^ (K54 + 1))) * (R * Y) * L ^ (K54 + K56 + 5) := by
    refine hBV.trans ?_
    apply mul_le_mul _ hLK54 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hnK hDv
  have t3 : g56 ≤ (2 * C56') * Y * L ^ (K54 + K56 + 5) := by
    refine hCg.trans ?_
    apply mul_le_mul _ hLK56 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hY (by positivity)
  have : g53 + q53 * g52 + V + g56 ≤
      (C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * (R * Y) *
        L ^ (K54 + K56 + 5) + (C54 * (2 * B + B ^ (K54 + 1))) * (R * Y) * L ^ (K54 + K56 + 5) +
        (2 * C56') * Y * L ^ (K54 + K56 + 5) := by linarith
  refine this.trans (le_of_eq ?_)
  ring

end P7

end QuantumLTF.Membership.S58

end Sec8

section Sec9

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example
open scoped ComplexOrder

namespace QuantumLTF.Membership.S58

theorem pow_q_lower (c1 c2 c56 : ℝ) (hc1 : 1 ≤ c1) (hc56 : 0 < c56) (hc : c56 ≤ c2) (n : ℕ)
    (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (K q : ℕ) (hK : K = ⌈c1 * n / ε ^ 2⌉₊)
    (hq : q = ⌈Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ))⌉₊) :
    c56 * (n : ℝ) ^ 2 / ε ^ 2 ≤ (2 : ℝ) ^ q := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKpos0 : 0 < c1 * n / ε ^ 2 := by positivity
  have hKge : c1 * n / ε ^ 2 ≤ K := by rw [hK]; exact Nat.le_ceil _
  have hKone : 1 ≤ K := by
    rw [hK]; exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hKpos0))
  have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hKone
  have hK1 : 1 / ε ^ 2 ≤ (K : ℝ) := by
    refine le_trans ?_ hKge
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hc2 : 0 < c2 := lt_of_lt_of_le hc56 hc
  have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (13 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hK2 : (K : ℝ) ≤ (K : ℝ) ^ (49 / 16 : ℝ) := by
    calc (K : ℝ) = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hK1R (by norm_num)
  have hV : c56 * (n : ℝ) ^ 2 / ε ^ 2 ≤ c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ) := by
    have e1 : c56 * (n : ℝ) ^ 2 / ε ^ 2 = c56 * (n : ℝ) ^ 2 * (1 / ε ^ 2) := by ring
    rw [e1]
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    calc c56 * (n : ℝ) ^ 2 * (1 / ε ^ 2) ≤ c2 * (n : ℝ) ^ 2 * (K : ℝ) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hc this) hK1 (by positivity) (by positivity)
      _ ≤ c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ) := by gcongr
  have hVpos : 0 < c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ) := by positivity
  have hqge : Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ)) ≤ q := by
    rw [hq]; exact Nat.le_ceil _
  have : (2 : ℝ) ^ (Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ))) ≤
      (2 : ℝ) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hqge
  rw [Real.rpow_logb (by norm_num) (by norm_num) hVpos, Real.rpow_natCast] at this
  exact hV.trans this

end QuantumLTF.Membership.S58

end Sec9

section Sec10

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example
open scoped ComplexOrder

namespace QuantumLTF.Membership.S58

set_option maxHeartbeats 1600000 in
open Classical in
theorem main58 :
    ∃ c1₀ c2₀ : ℝ, 0 < c1₀ ∧ 0 < c2₀ ∧ ∀ c1 c2 : ℝ, c1₀ ≤ c1 → c2₀ ≤ c2 →
      ∃ (C : ℝ) (K' : ℕ), 0 < C ∧
        ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
          let K : ℕ := ⌈c1 * n / ε ^ 2⌉₊
          let q : ℕ := ⌈Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ))⌉₊
          ∃ (m : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) m) (pp : Circuit gatesRev m)
            (ℓo fo : ℕ) (ov : Fin n → (Fin ℓo ↪ Fin m)),
            Uncontrolled cq ∧
            (cq.queryCount 0 : ℝ) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε ∧
            (cq.gateCount : ℝ) ≤
              C * ((n : ℝ) ^ (5 / 4 : ℝ) / Real.sqrt ε + n / ε ^ 2) * Real.log (n / ε) ^ K' ∧
            (pp.size : ℝ) ≤ C * (n / ε) ^ K' ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
              open Classical in
              probEvent (act (pp.unitary * cq.unitary fun _ => U) (zeroKet m))
                (fun z =>
                  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => readFp (ov i) fo z
                  v ≠ 0 ∧ ‖‖v‖⁻¹ • v - w‖ ≤ ε) ≥ 2 / 3 := by
  obtain ⟨C52, hC52, C52', hC52', h52⟩ := theorem_5_2
  obtain ⟨C53, hC53, h53⟩ := theorem_5_3
  obtain ⟨C54, hC54, K54, h54⟩ := theorem_5_4_coherent
  obtain ⟨C56, c56, hC56, hc56, C56', hC56', K56, h56⟩ := theorem_5_6
  obtain ⟨A, hA0, hA1, hAband, hcert⟩ := main_parameter_certificate_58
  obtain ⟨c1c, c2c, hc1c, hc2c, hcert2⟩ := hcert C52 hC52.le
  refine ⟨max c1c (max C56 1), max c2c (max c56 1), lt_max_of_lt_left hc1c,
    lt_max_of_lt_left hc2c, ?_⟩
  intro c1 c2 hc1 hc2
  have hc1c' : c1c ≤ c1 := le_trans (le_max_left _ _) hc1
  have hc1C : C56 ≤ c1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc1
  have hc11 : 1 ≤ c1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc1
  have hc2c' : c2c ≤ c2 := le_trans (le_max_left _ _) hc2
  have hc2C : c56 ≤ c2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc2
  have hc21 : 1 ≤ c2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc2
  obtain ⟨R, hR, hmain⟩ := hcert2 c1 c2 hc1c' hc2c'
  obtain ⟨B, hB1, hanal⟩ := analytic58 c1 c2 A hc11 hc21 hA0 (by linarith)
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.log (1 / (1 / 48 : ℝ)) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by rw [hℓdef]; exact Real.log_nonneg (by norm_num)
  refine ⟨((C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * R +
        C54 * (2 * B + B ^ (K54 + 1)) * R + 2 * C56') + max (C53 * ℓ) 1 * R + C56' + 1,
    K54 + K56 + 5, by positivity, ?_⟩
  intro n hn ε hε0 hε1
  dsimp only
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num) hn)
  obtain ⟨⟨hD2, hη0, hη1, hlogD, hb1, hb2, hb3, hb4, hb5⟩, hqry, hgate⟩ :=
    hmain (n : ℝ) ε hn1 hε0 hε1
  generalize hKdef : ⌈c1 * (n : ℝ) / ε ^ 2⌉₊ = K at *
  generalize hqdef : ⌈Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ))⌉₊ = q at *
  obtain ⟨hKpos, hLg, hlogn0, hlogn, hl1ε0, hl1ε, hlq, hqle, hlD, hlη, hlη0, hl1, hl2⟩ :=
    hanal n hn ε hε0 hε1 K q hKdef.symm hqdef.symm
  generalize hη : A / (K : ℝ) ^ (1 / 4 : ℝ) = η at *
  -- 5.2
  have h52' := h52 n (2 * K + 1) η (by omega) hη0 hη1 (by push_cast; exact hlogD) q
    (by push_cast; exact hb1) (by push_cast; exact hb2) hb3 hb4 (by push_cast; exact hb5)
  obtain ⟨a, c52, F0, hu52, hf52, hq52, hg52, hspec52⟩ := h52'
  have hDq : 2 * K + 1 ≤ 2 ^ q := by
    have : (2 * (K : ℝ) + 1) ≤ (2 : ℝ) ^ q := by
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
      have h1 : (2 * (K : ℝ) + 1 + 1) ≤ (n : ℝ) ^ 2 * (2 * (K : ℝ) + 1 + 1) :=
        le_mul_of_one_le_left (by positivity) h2
      have hb1' : 64 * (n : ℝ) ^ 2 * (2 * (K : ℝ) + 1 + 1) ≤ (2 : ℝ) ^ q := by
        have := hb1; push_cast at this; exact this
      linarith
    exact_mod_cast this
  obtain ⟨a', c', hu', ha', hgc', hqc', hspec1⟩ := stage1 (D := 2 * K + 1) (η := η) c52 F0 hu52 hq52 hspec52
  -- 5.3
  obtain ⟨e53, r53, c53, flag, good, hu53, hq53, hg53, hspec53⟩ :=
    h53 n K (2 * K + 1) q a' (1 / 48) hKpos le_rfl hDq (by norm_num) (by norm_num)
  have htol : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
      η ≤ (1 / 48 : ℝ) * Real.sqrt (bandWeight w K) / 4 := by
    intro w hw
    have := hAband n K hKpos w hw
    rw [← hη]; linarith
  -- substitution
  obtain ⟨hu3, hq3, hg3⟩ := subst_counts c53 hu53 c' hu'
  -- 5.4
  obtain ⟨s, e4, V, out, hs, hV, hspec54⟩ := h54 n K (2 * K + 1) q hKpos le_rfl hDq
  -- 5.6
  have hKC : C56 * (n : ℝ) / ε ^ 2 ≤ (K : ℝ) := by
    calc C56 * (n : ℝ) / ε ^ 2 ≤ c1 * (n : ℝ) / ε ^ 2 := by gcongr
      _ ≤ (K : ℝ) := by rw [← hKdef]; exact Nat.le_ceil _
  have hqc : c56 * (n : ℝ) ^ 2 / ε ^ 2 ≤ (2 : ℝ) ^ q :=
    pow_q_lower c1 c2 c56 hc11 hc56 hc2C n (by omega) ε hε0 K q hKdef.symm hqdef.symm
  obtain ⟨e56, cq56, pp56, ℓo, fo, ov56, hu56, hf56, hq56, hg56, hpp56, hspec56⟩ :=
    h56 n hn ε hε0 (by linarith) K hKC q hqc s hs
  obtain ⟨M, wT, cq, hucq, hqcq, hgcq, hpps, hprob⟩ :=
    layout58 (subst c53 c') hu3 V out cq56 hu56 pp56
  have hB0 : 0 < B := by linarith
  have hnR0 : (0 : ℝ) < n := by linarith
  have hκ0 : 0 < (K : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < K := by exact_mod_cast hKpos
    positivity
  have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have hκ1 : (1 : ℝ) ≤ (K : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hK1R (by norm_num)
  have hX1 : (1 : ℝ) ≤ (n : ℝ) / ε := by
    rw [one_le_div hε0]; linarith
  have hY0 : 0 ≤ (n : ℝ) ^ (5 / 4 : ℝ) / Real.sqrt ε + n / ε ^ 2 := by positivity
  have hY : (n : ℝ) / ε ^ 2 ≤ (n : ℝ) ^ (5 / 4 : ℝ) / Real.sqrt ε + n / ε ^ 2 := by
    have : 0 ≤ (n : ℝ) ^ (5 / 4 : ℝ) / Real.sqrt ε := by positivity
    linarith
  have hG0 : 0 ≤ (C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * R +
        C54 * (2 * B + B ^ (K54 + 1)) * R + 2 * C56' := by positivity
  have hmax0 : 0 ≤ max (C53 * ℓ) 1 * R := by positivity
  refine ⟨M, cq, relabelC wT pp56, ℓo, fo, fun i => (ov56 i).trans wT, hucq, ?_, ?_, ?_, ?_⟩
  · -- queries
    rw [hqcq, hq3, hqc']
    simp only [mul_one]
    push_cast
    have e1 : (c53.queryCount 0 : ℝ) ≤ C53 * (K : ℝ) ^ (1 / 4 : ℝ) * ℓ := by rw [hℓdef]; exact hq53
    have e2 : (cq56.queryCount 0 : ℝ) ≤ 3 := by exact_mod_cast hq56
    have e3 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε := by positivity
    have hm1 := le_max_left (C53 * ℓ) 1
    have hm2 := le_max_right (C53 * ℓ) 1
    have e4 : C53 * (K : ℝ) ^ (1 / 4 : ℝ) * ℓ + 3 ≤ max (C53 * ℓ) 1 * ((K : ℝ) ^ (1 / 4 : ℝ) + 3) := by
      have t1 := mul_le_mul_of_nonneg_right hm1 hκ0.le
      have t2 := mul_le_mul_of_nonneg_right hm2 (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    have e5 : max (C53 * ℓ) 1 * ((K : ℝ) ^ (1 / 4 : ℝ) + 3) ≤
        max (C53 * ℓ) 1 * (R * (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε) :=
      mul_le_mul_of_nonneg_left hqry (by positivity)
    have e6 : max (C53 * ℓ) 1 * (R * (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε) =
        (max (C53 * ℓ) 1 * R) * ((n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε) := by ring
    have e7 : (max (C53 * ℓ) 1 * R) * ((n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε) ≤
        (((C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * R +
        C54 * (2 * B + B ^ (K54 + 1)) * R + 2 * C56') + max (C53 * ℓ) 1 * R + C56' + 1) *
          ((n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε) :=
      mul_le_mul_of_nonneg_right (by linarith) e3
    have e8 : (((C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * R +
        C54 * (2 * B + B ^ (K54 + 1)) * R + 2 * C56') + max (C53 * ℓ) 1 * R + C56' + 1) *
          ((n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε) =
        (((C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * R +
        C54 * (2 * B + B ^ (K54 + 1)) * R + 2 * C56') + max (C53 * ℓ) 1 * R + C56' + 1) *
          (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε := by ring
    linarith
  · -- gates
    rw [hgcq, hg3, hgc']
    push_cast
    have hg53' : (c53.gateCount : ℝ) ≤ C53 * (K : ℝ) ^ (1 / 4 : ℝ) * ℓ *
        ((n : ℝ) * (Real.log ((2 : ℝ) ^ q) + Real.log ((n : ℝ) * ((2 * K + 1 : ℕ) : ℝ))) + a') := by
      rw [hℓdef]; exact hg53
    have hq53' : (c53.queryCount 0 : ℝ) ≤ C53 * (K : ℝ) ^ (1 / 4 : ℝ) * ℓ := by
      rw [hℓdef]; exact hq53
    have hlD' : Real.log ((n : ℝ) * ((2 * K + 1 : ℕ) : ℝ)) ≤ B * Real.log ((n : ℝ) / ε) := by
      push_cast; exact hlD
    have hlD0 : 0 ≤ Real.log ((n : ℝ) * ((2 * K + 1 : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      push_cast
      exact one_le_mul_of_one_le_of_one_le hn1 (by linarith)
    have hlq0 : 0 ≤ Real.log ((2 : ℝ) ^ q) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have hap : (a' : ℝ) ≤ 2 * (c52.gateCount : ℝ) + n * q + 1 := by
      have := (Nat.cast_le (α := ℝ)).2 ha'
      push_cast at this
      linarith
    have hl10 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hl20 : 0 ≤ Real.log (((K : ℝ) + 1) * ((n : ℝ) + 1)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    have hgA := gA (n := (n : ℝ)) (κ := (K : ℝ) ^ (1 / 4 : ℝ)) (qr := q) (L := Real.log ((n : ℝ) / ε))
      (B := B) (lq := Real.log ((2 : ℝ) ^ q)) (lD := Real.log ((n : ℝ) * ((2 * K + 1 : ℕ) : ℝ)))
      (lη := Real.log (4 * n / η)) (C52' := C52') (C53 := C53) (ℓ := ℓ)
      (g52 := c52.gateCount) (g53 := c53.gateCount) (q53 := c53.queryCount 0) (ap := a')
      hLg hB1 hn1 hκ1 hlq0 hlq hlD' hlη0 hlη hqle hC52'.le hC53.le hℓ0 hg52 (Nat.cast_nonneg _) hap
      hg53' hq53'
    have hgB := gB (n := (n : ℝ)) (Kr := K) (L := Real.log ((n : ℝ) / ε)) (B := B)
      (lq := Real.log ((2 : ℝ) ^ q)) (lD := Real.log ((n : ℝ) * ((2 * K + 1 : ℕ) : ℝ)))
      (l1 := Real.log ((n : ℝ) + 1)) (l2 := Real.log (((K : ℝ) + 1) * ((n : ℝ) + 1)))
      (C54 := C54) (K54 := K54) (V := V.size) hLg hB1 hn1 (Nat.cast_nonneg _) hlq0 hlq hlD0 hlD'
      hl10 hl1 hl20 hl2 hC54.le hV
    have hgC := gC (n := (n : ℝ)) (ε := ε) (L := Real.log ((n : ℝ) / ε)) (logn := Real.log n)
      (log1ε := Real.log (1 / ε)) (C56' := C56') (K56 := K56) (g56 := cq56.gateCount) hLg hn1 hε0
      hC56'.le hg56 hlogn0 hlogn hl1ε0 hl1ε
    have hfin := gate_final (n := (n : ℝ)) (ε := ε) (κ := (K : ℝ) ^ (1 / 4 : ℝ)) (Kr := K)
      (L := Real.log ((n : ℝ) / ε)) (Y := (n : ℝ) ^ (5 / 4 : ℝ) / Real.sqrt ε + n / ε ^ 2)
      (C52' := C52') (C53 := C53) (ℓ := ℓ) (C54 := C54) (C56' := C56') (R := R) (B := B)
      (K54 := K54) (K56 := K56) (g52 := c52.gateCount) (g53 := c53.gateCount)
      (q53 := c53.queryCount 0) (V := V.size) (g56 := cq56.gateCount)
      hLg hB1 hn1 hκ1 (Nat.cast_nonneg _) hC52'.le hC53.le hℓ0 hC54.le hC56'.le hR.le hε0
      hgA hgB hgC hgate hY0 hY
    refine hfin.trans ?_
    have hYL : 0 ≤ ((n : ℝ) ^ (5 / 4 : ℝ) / Real.sqrt ε + n / ε ^ 2) *
        Real.log ((n : ℝ) / ε) ^ (K54 + K56 + 5) := by positivity
    have : ((C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * R +
        C54 * (2 * B + B ^ (K54 + 1)) * R + 2 * C56') ≤
        (((C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * R +
        C54 * (2 * B + B ^ (K54 + 1)) * R + 2 * C56') + max (C53 * ℓ) 1 * R + C56' + 1) := by
      linarith
    calc _ = ((C53 * ℓ * (2 * B + (2 * C52' * B ^ 4 + 2 * B + 1) + C52' * B ^ 4)) * R +
        C54 * (2 * B + B ^ (K54 + 1)) * R + 2 * C56') *
        (((n : ℝ) ^ (5 / 4 : ℝ) / Real.sqrt ε + n / ε ^ 2) *
          Real.log ((n : ℝ) / ε) ^ (K54 + K56 + 5)) := by ring
      _ ≤ _ := by
        refine le_trans (mul_le_mul_of_nonneg_right this hYL) (le_of_eq ?_)
        ring
  · -- pp
    rw [hpps]
    have hpow : (n / ε : ℝ) ^ K56 ≤ (n / ε) ^ (K54 + K56 + 5) :=
      pow_le_pow_right₀ hX1 (by omega)
    have hpow0 : 0 ≤ ((n : ℝ) / ε) ^ (K54 + K56 + 5) := by positivity
    calc (pp56.size : ℝ) ≤ C56' * (n / ε) ^ K56 := by
          have := hpp56
          exact this
      _ ≤ C56' * (n / ε) ^ (K54 + K56 + 5) := mul_le_mul_of_nonneg_left hpow hC56'.le
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hpow0
          linarith
  · -- probability
    intro w hw U hU
    obtain ⟨hAU, F0', Fw', hamp, hproj⟩ := hspec1 w hw U hU
    have hproj' : projDist n q a' (2 * K + 1) w Fw' ≤
        (1 / 48 : ℝ) * Real.sqrt (bandWeight w K) / 4 := hproj.trans (htol w hw)
    have key53 := hspec53 w hw _ hAU F0' Fw' hamp hproj'
    dsimp only at key53
    obtain ⟨hP, Ft, χ, hFt, hχ, hFtd, hψ⟩ := key53
    have hsu : (subst c53 c').unitary (fun _ => U) =
        c53.unitary (fun _ => c'.unitary (fun _ => U)) := subst_unitary c53 hu53 c' hu' U
    have hT : pp56.unitary * cq56.unitary (fun _ => U) ∈
        Matrix.unitaryGroup (Qubits (K * s + e56)) ℂ :=
      tomography_process_unitary cq56 hu56 pp56 (fun _ => U) (fun _ => hU.1)
    have h56' := hspec56 w hw 0 (dirTensorPow s K w) (dirTensorPow_state hs w hw)
      (by simp [traceNorm]) U hU
    have htr := transfer58 (D := 2 * K + 1) hKpos le_rfl hDq hs V out w hw (hspec54 w hw) Ft hFt
      (1 / 48) hFtd _ hT
      (fun z => let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => readFp (ov56 i) fo z
                v ≠ 0 ∧ ‖‖v‖⁻¹ • v - w‖ ≤ ε) (by simpa using h56')
    have hpr := hprob U flag good Ft χ _ hFt (by rw [hsu]) (by rw [hsu]; exact hψ)
      (fun z => let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => readFp (ov56 i) fo z
                v ≠ 0 ∧ ‖‖v‖⁻¹ • v - w‖ ≤ ε)
    have hP0 : 0 ≤ probEvent (act (c53.unitary fun _ => c'.unitary fun _ => U) (zeroKet (n * q + e53)))
        (fun z => (fun j : Fin e53 => z (Fin.natAdd (n * q) j)) ∘ flag ∈ good) := by
      refine le_trans ?_ hP
      norm_num
    have hmul := mul_le_mul hP htr (by norm_num) hP0
    have h23 : (2 : ℝ) / 3 ≤ (1 - (1 / 48 : ℝ) ^ 2 / 16) * (73 / 96 - 1 / 48) := by norm_num
    refine le_trans (le_trans h23 hmul) (le_trans (le_of_eq ?_) hpr)
    convert rfl

end QuantumLTF.Membership.S58

end Sec10

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example in
theorem solution :
    ∃ c1₀ c2₀ : ℝ, 0 < c1₀ ∧ 0 < c2₀ ∧ ∀ c1 c2 : ℝ, c1₀ ≤ c1 → c2₀ ≤ c2 →
      ∃ (C : ℝ) (K' : ℕ), 0 < C ∧
        ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
          let K : ℕ := ⌈c1 * n / ε ^ 2⌉₊
          let q : ℕ := ⌈Real.logb 2 (c2 * (n : ℝ) ^ (13 / 4 : ℝ) * (K : ℝ) ^ (49 / 16 : ℝ))⌉₊
          ∃ (m : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) m) (pp : Circuit gatesRev m)
            (ℓo fo : ℕ) (ov : Fin n → (Fin ℓo ↪ Fin m)),
            Uncontrolled cq ∧
            (cq.queryCount 0 : ℝ) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt ε ∧
            (cq.gateCount : ℝ) ≤
              C * ((n : ℝ) ^ (5 / 4 : ℝ) / Real.sqrt ε + n / ε ^ 2) * Real.log (n / ε) ^ K' ∧
            (pp.size : ℝ) ≤ C * (n / ε) ^ K' ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
              open Classical in
              probEvent (act (pp.unitary * cq.unitary fun _ => U) (zeroKet m))
                (fun z =>
                  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => readFp (ov i) fo z
                  v ≠ 0 ∧ ‖‖v‖⁻¹ • v - w‖ ≤ ε) ≥ 2 / 3 :=
  QuantumLTF.Membership.S58.main58

