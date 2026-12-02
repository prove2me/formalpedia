-- Prove2me | solution 1 for GL2QFT.Circuits.branchTrivialChar_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T13:32:07.682973+00:00
-- url     : https://prove2.me/submissions/6372c16a-858b-4cea-a555-a4de9bef5f6c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_26.hex_e1.Thm_GL2QFT_Circuits_branchExceptionalMerge_uniform
import Theorems.hex_c0.hex_9c.Thm_GL2QFT_Circuits_branchRootRatio_uniform

/-!
# Reduction of the trivial-character branching circuit

`B₀ = Z · G · (H ⊗ 1) · π₁`: merge the two exceptional inputs (`branchExceptionalMerge_uniform`),
apply a Hadamard gate to the selector qubit, map `(c, t)` to the `c`-th root ratio of
`X² − X + t` (`branchRootRatio_uniform`), and apply `Z` to the split/nonsplit flag.

The gate lemmas and the polynomial-time printer bridge of the first part are adapted from
dmitry, Prove2Me submission b21c5de7-7614-4c40-845e-0dfba8fad98f, and marozols, submission
80849078-bad2-4210-b1f7-6725ef84a215 (`GL2QFT.Circuits.bruhatFieldCoordinates_uniform`),
Apache-2.0.  The lemmas on the roots of `X² − X + t` are those of the accepted reduction of
`GL2QFT.Circuits.stage_Bgate_uniform`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section

open Classical

namespace BTC

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

lemma circUnitary_nil (n : ℕ) : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary]

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i : ι) :
    (act A (ket i) : EuclideanSpace ℂ ι) = WithLp.toLp 2 (fun j => A j i) := by
  apply WithLp.ofLp_injective
  funext j
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire1 i) ↔ a ≠ i := by
    intro a
    constructor
    · intro h heq; apply h; exact ⟨0, by rw [wire1_apply, heq]⟩
    · intro h ⟨b, hb⟩; rw [wire1_apply] at hb; exact h hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire1_apply]
  change (if ∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a then M (y i) (z i) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (fun a ha => h1 a ((hrange a).mp ha)), if_pos h1]
  · rw [if_neg (fun h => h1 fun a ha => h a ((hrange a).mpr ha)), if_neg h1]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (phaseS.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [phaseS]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [phaseS, Matrix.diagonal, hne]
    · rfl

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  change embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_f : Function.update q i false = y ↔ y i = false := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    have hy_t : Function.update q i true = y ↔ y i = true := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    cases hyi : y i
    · have hf : Function.update q i false = y := hy_f.mpr hyi
      have ht : Function.update q i true ≠ y := fun h => by have := hy_t.mp h; simp_all
      rw [if_pos hf, if_neg ht]; cases hqi : q i <;> simp
    · have hf : Function.update q i false ≠ y := fun h => by have := hy_f.mp h; simp_all
      have ht : Function.update q i true = y := hy_t.mpr hyi
      rw [if_neg hf, if_pos ht]; cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hf : Function.update q i false ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    have ht : Function.update q i true ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    rw [if_neg hf, if_neg ht]; simp

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]; simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun j => n + j)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]

def decodeBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBits bs

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [decodeBits]
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · have hb : b = false := by cases b <;> [rfl; exact absurd h0 (by simp [Nat.bit])]
      subst hb; simp at h0; subst h0; simp [decodeBits]
    · rw [Nat.bits_append_bit n b (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [decodeBits, ih, Nat.bit_val]
      cases b <;> simp <;> ring

lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le

lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq

section PolyTimeBuilders
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma poly_natAdd_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x + b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair ha hb)

lemma poly_natSub_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x - b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair ha hb)

lemma poly_natMul_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x * b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair ha hb)

lemma poly_boolAnd_comp {α : Type} [Automatic.Coding α] {a b : α → Bool}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x && b x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair ha hb)

lemma poly_boolNot_comp {α : Type} [Automatic.Coding α] {a : α → Bool}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => !a x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not ha

lemma poly_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x ++ b x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair ha hb)

lemma poly_cons_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    {a : α → β} {b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x :: b x) :=
  Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair ha hb)

lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

lemma poly_comp_fst {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    {f : α → γ} (hf : Automatic.Poly f) : Automatic.Poly (fun x : α × β => f x.1) :=
  Automatic.Poly.comp hf Automatic.Poly.fst

lemma decodeBits_eq_foldl (bs : List Bool) :
    decodeBits bs = bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decodeBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    cases b <;> simp <;> ring

lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) :=
    poly_natAdd_comp
      (poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst)
      (Automatic.Poly.ite Automatic.Poly.snd (Automatic.Poly.const 1) (Automatic.Poly.const 0))
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  rcases poly_listReverse (α := Bool) with ⟨Prev⟩
  rcases (Automatic.Poly.const (0 : ℕ) : Automatic.Poly fun _ : List Bool => (0 : ℕ)) with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr decodeBits (fun bs => (decodeBits_eq_foldl bs).symm)⟩

lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool}
    (hbs : Automatic.Poly bs) : Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

lemma poly_prodList : Automatic.Poly prodList := by
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases (Automatic.Poly.nat_mul : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2)) with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  rcases (Automatic.Poly.identity : Automatic.Poly (fun as : List ℕ => as)) with ⟨Pid⟩
  rcases (Automatic.Poly.const (1 : ℕ) : Automatic.Poly (fun _ : List ℕ => (1 : ℕ))) with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ}
    (has : Automatic.Poly as) : Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ acc, (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

lemma poly_binEndAfter_pair :
    Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && !Nat.bodd x.2 && !x.1.1[x.2]?.getD false) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd)))
      (poly_boolNot_comp
        (Automatic.Poly.list_getD_comp false
          (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
  exact Automatic.Poly.list_head_comp 0 (Automatic.Poly.list_filter hpred hidx)

lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

lemma poly_parseBinFrom_pair :
    Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && decide (x.2 < binEndAfter x.1.1 x.1.2) && Nat.bodd x.2) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (Automatic.Poly.nat_lt_comp Automatic.Poly.snd
          (poly_binEndAfter_comp
            (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst)
            (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))))
      (poly_natBodd_comp Automatic.Poly.snd)
  have hget : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ => x.1.1[x.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false
      (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd
  exact poly_decodeBits_comp (Automatic.Poly.list_map hget (Automatic.Poly.list_filter hpred hidx))

lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0

def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0

def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)

def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))

def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

lemma poly_pRaw : Automatic.Poly pRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_pEndRaw : Automatic.Poly pEndRaw :=
  poly_binEndAfter_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_rRaw : Automatic.Poly rRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity
    (poly_natAdd_comp poly_pEndRaw (Automatic.Poly.const 2))

lemma poly_qRaw : Automatic.Poly qRaw := by
  unfold qRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  exact poly_prodList_comp (Automatic.Poly.list_map (Automatic.Poly.comp poly_pRaw Automatic.Poly.fst) hfilt)

lemma poly_labWRaw : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma encData_length_ge_p_bits (D : FieldData) : D.p.bits.length ≤ D.encData.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  rw [hsuf, List.length_append, List.length_append, encBin_length]; omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) : pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw; rw [qRaw_encData]
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q * D.q := Nat.mul_le_mul hq hq
  have hle : D.labW ≤ (D.q * D.q - 1).bits.length := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide), sq]
    have hlt := natBits_length_le_iff.mp (le_refl (D.q * D.q - 1).bits.length)
    omega
  have hge : (D.q * D.q - 1).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
    change D.q ^ 2 ≤ 2 ^ D.labW at hp
    rw [sq] at hp; omega
  omega

def fuelTake (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))

def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool := ((fuelTake fuel n).map (fun _ => true)) ++ [false]

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

lemma flatMap_const_length {α β : Type} (xs : List α) (c : List β) :
    (xs.flatMap (fun _ => c)).length = xs.length * c.length := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma poly_fuelTake : Automatic.Poly (fun p : List ℕ × ℕ => fuelTake p.1 p.2) := by
  unfold fuelTake
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
    Automatic.Poly.fst

lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel
  exact poly_append_comp (Automatic.Poly.list_map (Automatic.Poly.const true) poly_fuelTake) (Automatic.Poly.const [false])

lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_encNatFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pn).comp Pe).congr _ (fun _ => rfl)⟩

lemma poly_encRawInstrFuel : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel
  have hF : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hg1 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h12 := poly_append_comp (poly_encNatFuel_comp hF hg1) (poly_encNatFuel_comp hF hg21)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (poly_append_comp h12 (poly_encNatFuel_comp hF hg22)) h12

lemma poly_encRawLayerFuel : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel
  have hF : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hgs : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2) := Automatic.Poly.snd
  have hlen : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.length) :=
    Automatic.Poly.comp Automatic.Poly.list_length hgs
  have hmap : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.flatMap (encRawInstrFuel p.1)) :=
    Automatic.Poly.list_flatMap
      (Automatic.Poly.comp poly_encRawInstrFuel
        (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
      hgs
  exact poly_append_comp (poly_encNatFuel_comp hF hlen) hmap

lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ}
    {gs : α → List (ℕ × ℕ × ℕ)} (hf : Automatic.Poly fuel) (hgs : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) := by
  rcases hf with ⟨Pf⟩; rcases hgs with ⟨Pgs⟩; rcases poly_encRawLayerFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pgs).comp Pe).congr _ (fun _ => rfl)⟩

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) : encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel fuelTake encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by apply List.ext_getElem <;> simp
  rw [hrep]

def toRawInstr {n : ℕ} : Instr n → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | s i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | t i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | x i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq h4, encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]; rw [encNatFuel_eq hc, List.flatMap_map]; congr 1
  induction c with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g, ih (by simp at hc; omega)]

lemma labW_le_two_encData_sq (D : FieldData) : D.labW ≤ 2 * D.encData.length ^ 2 := by
  have hp : D.p < 2 ^ D.p.bits.length := natBits_length_le_iff.mp le_rfl
  have hq : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < 2 ^ (D.p.bits.length * D.r)
    rw [Nat.pow_mul]; exact Nat.pow_lt_pow_left hp (by have := D.hr; omega)
  have hq2 : D.q ^ 2 < 2 ^ (2 * D.p.bits.length * D.r) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (D.p.bits.length * D.r) * 2 ^ (D.p.bits.length * D.r) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * D.p.bits.length * D.r) := by rw [← Nat.pow_add]; ring_nf
  have hclog : D.labW ≤ 2 * D.p.bits.length * D.r := by
    unfold FieldData.labW; rw [Nat.clog_le_iff_le_pow (by decide)]; exact le_of_lt hq2
  have hmul_len := Nat.mul_le_mul (encData_length_ge_p_bits D) (encData_length_ge_r D)
  calc D.labW ≤ 2 * D.p.bits.length * D.r := hclog
    _ = 2 * (D.p.bits.length * D.r) := Nat.mul_assoc 2 _ _
    _ ≤ 2 * (D.encData.length * D.encData.length) := Nat.mul_le_mul_left 2 hmul_len
    _ = 2 * D.encData.length ^ 2 := by rw [sq]

end PolyTimeBuilders

section Top
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

def fa (xs : List Bool) : List Bool := true :: true :: xs
def fb (xs : List Bool) : List Bool := (fa xs).flatMap fun _ => fa xs
def fc (xs : List Bool) : List Bool := (fb xs).flatMap fun _ => fb xs
def fd (xs : List Bool) : List Bool := (fc xs).flatMap fun _ => fc xs
def fe (xs : List Bool) : List Bool := (fd xs).flatMap fun _ => fd xs
def cube64 : List ℕ :=
  (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64
def fuelBig (xs : List Bool) : List ℕ := (fe xs).flatMap fun _ => cube64
def fuelI (xs : List Bool) : List ℕ := List.range (fuelBig xs).length

lemma fuelBig_length (xs : List Bool) : (fuelBig xs).length = 262144 * (xs.length + 2) ^ 16 := by
  unfold fuelBig fe fd fc fb fa cube64
  simp only [flatMap_const_length, List.length_range, List.length_cons]
  ring

lemma poly_fuelI : Automatic.Poly fuelI := by
  have ha : Automatic.Poly fa :=
    poly_cons_comp (Automatic.Poly.const true)
      (poly_cons_comp (Automatic.Poly.const true) Automatic.Poly.identity)
  have hb : Automatic.Poly fb :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fa xs) (poly_comp_fst ha) ha
  have hc : Automatic.Poly fc :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fb xs) (poly_comp_fst hb) hb
  have hd : Automatic.Poly fd :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fc xs) (poly_comp_fst hc) hc
  have he : Automatic.Poly fe :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fd xs) (poly_comp_fst hd) hd
  have hbig : Automatic.Poly fuelBig :=
    Automatic.Poly.list_flatMap (f := fun (_ : List Bool) (_ : Bool) => cube64)
      (Automatic.Poly.const cube64) he
  exact poly_list_indices_comp hbig

lemma labW_pos (D : FieldData) : 0 < D.labW := Nat.lt_of_lt_of_le (digitW_pos D) (digitW_le_labW D)

end Top

end BTC

namespace BTC

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

section Gates
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### Exact gate lists as uniform implementations -/

lemma embedVec_eq_sum {X : Type} [Fintype X] {n : ℕ} (c : X → Qubits n)
    (ψ : EuclideanSpace ℂ X) : embedVec c ψ = ∑ x : X, ψ x • ket (c x) := by
  apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
  simp [embedVec, ket_apply, eq_comm]

/-- A circuit whose action on every encoded basis state is the corresponding column of `Φ`
implements `Φ` exactly. -/
lemma implements_of_act_ket {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (Φ : Matrix Y X ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x, act U (ket (cin x)) = ∑ y : Y, Φ y x • ket (cout y)) :
    Implements U cin cout Φ ε := by
  intro ψ
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) := by
    rw [embedVec_eq_sum, embedVec_eq_sum, act_sum]
    simp only [act_smul, h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

lemma fuel_ge (xs : List Bool) : 262144 ≤ (fuelBig xs).length := by
  rw [fuelBig_length]
  have : 1 ≤ (xs.length + 2) ^ 16 := Nat.one_le_pow _ _ (by omega)
  omega

/-- A fixed gate list, printed on a polynomial-time computable number of wires, that implements
`Φ D` exactly is a uniform implementation. -/
theorem gates_uniform {P : FieldData → Prop} {X Y : FieldData → Type} [∀ D, Fintype (X D)]
    [∀ D, Fintype (Y D)] {inW outW : FieldData → ℕ}
    (cin : ∀ D, X D → Qubits (inW D)) (cout : ∀ D, Y D → Qubits (outW D))
    (Φ : ∀ D, Matrix (Y D) (X D) ℂ) (W : FieldData → ℕ) (WRaw : List Bool → ℕ)
    (hWP : Automatic.Poly WRaw) (gs : List (ℕ × ℕ × ℕ)) (hgs : gs.length ≤ 262144)
    (circ : ∀ D, List (Instr (W D)))
    (hWeq : ∀ D, P D → ∀ k, WRaw (D.encData ++ encNat k) = W D)
    (hWle : ∀ D, P D → ∀ k, W D ≤ (fuelBig (D.encData ++ encNat k)).length)
    (hin : ∀ D, P D → inW D ≤ W D) (hout : ∀ D, P D → outW D ≤ W D)
    (hraw : ∀ D, P D → (circ D).map toRawInstr = gs)
    (himp : ∀ D, P D → ∀ k : ℕ, Implements (circUnitary (circ D))
        (fun x => padTo (W D) (cin D x)) (fun y => padTo (W D) (cout D y)) (Φ D)
        ((1 / 2 : ℝ) ^ k)) :
    UniformlyImplementsOn P cin cout Φ := by
  refine ⟨fun D _ => W D, fun D _ => circ D,
    fun xs => encNatFuel (fuelI xs) (WRaw xs) ++ encRawLayerFuel (fuelI xs) gs,
    gs.length, polyTime_of_automatic_str (poly_append_comp (poly_encNatFuel_comp poly_fuelI hWP)
      (poly_encRawLayerFuel_comp poly_fuelI (Automatic.Poly.const gs))),
    fun D hD k => ?_, fun D hD k => ?_, fun D hD k => ⟨hin D hD, hout D hD, himp D hD k⟩⟩
  · have hW := hWle D hD k
    have hF := fuel_ge (D.encData ++ encNat k)
    have hlen : (circ D).length = gs.length := by rw [← hraw D hD, List.length_map]
    dsimp only [fuelI]
    rw [hWeq D hD k, encNatFuel_eq hW, ← hraw D hD,
      encRawLayerFuel_eq (by omega) hW _ (by omega)]
  · have hlen : (circ D).length = gs.length := by rw [← hraw D hD, List.length_map]
    rw [hlen]
    calc gs.length = gs.length * 1 := (Nat.mul_one _).symm
      _ ≤ gs.length * (Nat.log 2 D.q + k + 2) ^ gs.length :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))

/-- Bits of a padded code with one leading Boolean wire. -/
lemma pad_bool_apply {B : Type} {m n : ℕ} (cb : B → Qubits m) (b : Bool) (v : B) (i : Fin n) :
    padTo n (boolAppCode cb (b, v)) i =
      if i.val = 0 then b else (if h : i.val - 1 < m then cb v ⟨i.val - 1, h⟩ else false) := by
  simp only [padTo, boolAppCode]
  by_cases h0 : i.val = 0
  · have hlt : i.val < 1 + m := by omega
    rw [dif_pos hlt, if_pos h0]
    have he : (⟨i.val, hlt⟩ : Fin (1 + m)) = Fin.castAdd m (⟨0, by omega⟩ : Fin 1) :=
      Fin.ext (by simp [h0])
    rw [he, Fin.append_left]
  · rw [if_neg h0]
    by_cases h1 : i.val < 1 + m
    · have h2 : i.val - 1 < m := by omega
      rw [dif_pos h1, dif_pos h2]
      have he : (⟨i.val, h1⟩ : Fin (1 + m)) = Fin.natAdd 1 ⟨i.val - 1, h2⟩ :=
        Fin.ext (by simp; omega)
      rw [he, Fin.append_right]
    · rw [dif_neg h1, dif_neg (by omega)]

/-- The Hadamard gate on a leading Boolean register, tensored with the identity. -/
def hadB (B : Type) : Matrix (Bool × B) (Bool × B) ℂ :=
  Matrix.of fun y x =>
    if y.2 = x.2 then FieldData.isqrt 2 * (if y.1 && x.1 then -1 else 1) else 0

lemma had_front {B : Type} [Fintype B] {m n : ℕ} (cb : B → Qubits m) (hn : 1 + m ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) :
    Implements (circUnitary [Instr.h (⟨0, by omega⟩ : Fin n)])
      (fun x : Bool × B => padTo n (boolAppCode cb x))
      (fun y : Bool × B => padTo n (boolAppCode cb y)) (hadB B) ε := by
  refine implements_of_act_ket _ _ _ _ _ hε fun x => ?_
  obtain ⟨b, v⟩ := x
  rw [act_h_ket]
  have hq0 : padTo n (boolAppCode cb (b, v)) ⟨0, by omega⟩ = b := by
    rw [pad_bool_apply]; simp
  have hup : ∀ b' : Bool, Function.update (padTo n (boolAppCode cb (b, v))) ⟨0, by omega⟩ b' =
      padTo n (boolAppCode cb (b', v)) := by
    intro b'; funext i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; rw [Function.update_self, pad_bool_apply]; simp
    · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [Function.update_of_ne hi, pad_bool_apply, pad_bool_apply, if_neg hne, if_neg hne]
  rw [hq0, hup false, hup true, Fintype.sum_prod_type]
  simp only [hadB, Matrix.of_apply, Fintype.sum_bool, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [FieldData.isqrt, Complex.ofReal_inv]
  cases b <;> simp [smul_add, add_comm]

/-- The sign gate `Z = S²` on the leading wire of a code whose first bit is `flag`. -/
lemma z_front {X : Type} [Fintype X] [DecidableEq X] {m n : ℕ} (c : X → Qubits m)
    (flag : X → Bool)
    (hm : 0 < m) (hmn : m ≤ n) (hflag : ∀ x, c x ⟨0, hm⟩ = flag x) (ε : ℝ) (hε : 0 ≤ ε) :
    Implements (circUnitary [Instr.s (⟨0, by omega⟩ : Fin n), Instr.s ⟨0, by omega⟩])
      (fun x => padTo n (c x)) (fun y => padTo n (c y))
      (Matrix.diagonal fun x => if flag x then (-1 : ℂ) else 1) ε := by
  refine implements_of_act_ket _ _ _ _ _ hε fun x => ?_
  have h2 : ([Instr.s (⟨0, by omega⟩ : Fin n), Instr.s ⟨0, by omega⟩] : List (Instr n)) =
      [Instr.s ⟨0, by omega⟩] ++ [Instr.s ⟨0, by omega⟩] := rfl
  rw [h2, circUnitary_append, act_mul, act_s_ket, act_smul, act_s_ket, smul_smul]
  have hq0 : padTo n (c x) ⟨0, by omega⟩ = flag x := by
    simp only [padTo, dif_pos hm]; exact hflag x
  rw [hq0, Finset.sum_eq_single x]
  · rw [Matrix.diagonal_apply_eq]; cases flag x <;> simp
  · intro y _ hy; rw [Matrix.diagonal_apply_ne _ hy, zero_smul]
  · intro h; exact absurd (Finset.mem_univ x) h

lemma width_fuel (D : FieldData) (k : ℕ) :
    1 + (D.r + 1) * D.labW ≤ (fuelBig (D.encData ++ encNat k)).length ∧
    1 + 2 * D.r * D.labW ≤ (fuelBig (D.encData ++ encNat k)).length := by
  rw [fuelBig_length]
  obtain ⟨X, hX⟩ : ∃ X, (D.encData ++ encNat k).length + 2 = X := ⟨_, rfl⟩
  rw [hX]
  have hlen : D.encData.length ≤ X := by rw [← hX, List.length_append]; omega
  have hr : D.r ≤ X := le_trans (encData_length_ge_r D) hlen
  have hL : D.labW ≤ 2 * X ^ 2 :=
    le_trans (labW_le_two_encData_sq D) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hlen 2))
  have hX2 : 2 ≤ X := by omega
  have h3 : X ^ 3 ≤ X ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ X ^ 16 := Nat.one_le_pow _ _ (by omega)
  have hA : (D.r + 1) * D.labW ≤ 4 * X ^ 3 := by
    calc (D.r + 1) * D.labW ≤ (2 * X) * (2 * X ^ 2) := Nat.mul_le_mul (by omega) hL
      _ = 4 * X ^ 3 := by ring
  have hB : 2 * D.r * D.labW ≤ 4 * X ^ 3 := by
    calc 2 * D.r * D.labW ≤ (2 * X) * (2 * X ^ 2) := Nat.mul_le_mul (by omega) hL
      _ = 4 * X ^ 3 := by ring
  constructor <;> omega

/-- The Hadamard gate on the selector qubit in front of a tagged field register. -/
theorem had_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => boolAppCode (fun t : D.Fq => D.tagCode (.inl t)))
      (fun D => boolAppCode (fun t : D.Fq => D.tagCode (.inl t)))
      (fun D => hadB D.Fq) := by
  refine gates_uniform (P := fun D => 2 < D.q) _ _ _ (fun D => 1 + (D.r + 1) * D.labW)
    (fun xs => 1 + (rRaw xs + 1) * labWRaw xs) ?_ [(0, 0, 0)] (by simp)
    (fun D => [Instr.h ⟨0, by omega⟩]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact poly_natAdd_comp (Automatic.Poly.const 1)
      (poly_natMul_comp (poly_natAdd_comp poly_rRaw (Automatic.Poly.const 1)) poly_labWRaw)
  · intro D _ k; rw [rRaw_encData, labWRaw_encData]
  · intro D _ k; exact (width_fuel D k).1
  · intro D _; exact le_rfl
  · intro D _; exact le_rfl
  · intro D _; simp only [List.map_cons, List.map_nil, toRawInstr]
  · intro D _ k; exact had_front _ le_rfl _ (by positivity)

/-- The sign gate on the split/nonsplit flag of the branch register. -/
theorem z_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
      (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
      (fun D => Matrix.diagonal fun b : BranchSrc D => if b.val.1 then (-1 : ℂ) else 1) := by
  refine gates_uniform (P := fun D => 2 < D.q) _ _ _ (fun D => 1 + 2 * D.r * D.labW)
    (fun xs => 1 + 2 * rRaw xs * labWRaw xs) ?_ [(1, 0, 0), (1, 0, 0)] (by simp)
    (fun D => [Instr.s ⟨0, by omega⟩, Instr.s ⟨0, by omega⟩]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact poly_natAdd_comp (Automatic.Poly.const 1)
      (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) poly_rRaw) poly_labWRaw)
  · intro D _ k; rw [rRaw_encData, labWRaw_encData]
  · intro D _ k; exact (width_fuel D k).2
  · intro D _; exact le_rfl
  · intro D _; exact le_rfl
  · intro D _; simp only [List.map_cons, List.map_nil, toRawInstr]
  · intro D _ k
    have hflag : ∀ b : BranchSrc D,
        boolAppCode (fq2Code D) b.val (⟨0, by omega⟩ : Fin (1 + 2 * D.r * D.labW)) = b.val.1 := by
      intro b
      have he : (⟨0, by omega⟩ : Fin (1 + 2 * D.r * D.labW)) =
          Fin.castAdd (2 * D.r * D.labW) (⟨0, by omega⟩ : Fin 1) := Fin.ext rfl
      rw [he]
      exact Fin.append_left _ _ _
    have key := z_front (X := BranchSrc D) (m := 1 + 2 * D.r * D.labW)
      (n := 1 + 2 * D.r * D.labW)
      (fun b : BranchSrc D => boolAppCode (fq2Code D) b.val) (fun b : BranchSrc D => b.val.1)
      (by omega) le_rfl hflag ((1 / 2 : ℝ) ^ k) (by positivity)
    exact key

end Gates

end BTC

namespace BTC

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

section Math
open Polynomial
set_option backward.isDefEq.respectTransparency false

/-! ### Contractions -/

def Contr {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix Y X ℂ) : Prop :=
  ∀ ψ : EuclideanSpace ℂ X, ‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖

lemma contr_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix Y X ℂ) (h : M.conjTranspose * M = 1) : Contr M := by
  intro ψ
  let T := M.toEuclideanLin
  have ht : T.adjoint (T ψ) = ψ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (M.conjTranspose.mulVec (M.mulVec ψ.ofLp)) = ψ
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hi := LinearMap.adjoint_inner_left T ψ (T ψ)
  rw [ht, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hn : ‖ψ‖ ^ 2 = ‖T ψ‖ ^ 2 := by exact_mod_cast hi
  change ‖T ψ‖ ≤ ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg (T ψ)]

lemma contr_mul {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (M : Matrix Z Y ℂ)
    (N : Matrix Y X ℂ) (hM : Contr M) (hN : Contr N) : Contr (M * N) := by
  intro ψ
  have h := hM (WithLp.toLp 2 (N.mulVec (WithLp.ofLp ψ)))
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec] at h
  exact h.trans (hN ψ)

lemma contr_submatrix_rows {X Y Y' : Type} [Fintype X] [Fintype Y] [Fintype Y']
    (M : Matrix Y X ℂ) (ι : Y' → Y) (hι : Function.Injective ι) (hM : Contr M) :
    Contr (M.submatrix ι (fun x : X => x)) := by
  intro ψ
  refine le_trans ?_ (hM ψ)
  have hsq : ‖WithLp.toLp 2 ((M.submatrix ι (fun x : X => x)).mulVec ψ.ofLp)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ y' : Y', ‖(WithLp.toLp 2 ((M.submatrix ι (fun x : X => x)).mulVec ψ.ofLp)) y'‖ ^ 2
        = ∑ y' : Y', ‖(WithLp.toLp 2 (M.mulVec ψ.ofLp)) (ι y')‖ ^ 2 := rfl
      _ = ∑ y ∈ Finset.univ.map ⟨ι, hι⟩, ‖(WithLp.toLp 2 (M.mulVec ψ.ofLp)) y‖ ^ 2 := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ y : Y, ‖(WithLp.toLp 2 (M.mulVec ψ.ofLp)) y‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)
  nlinarith [norm_nonneg (WithLp.toLp 2 ((M.submatrix ι (fun x : X => x)).mulVec ψ.ofLp)),
    norm_nonneg (WithLp.toLp 2 (M.mulVec ψ.ofLp))]

lemma permMat_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) : (permMat f).conjTranspose * permMat f = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp [hf.eq_iff]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_permMat_apply {X Y Z : Type} [Fintype Y] [DecidableEq Y] (M : Matrix Z Y ℂ)
    (f : X → Y) (z : Z) (x : X) : (M * permMat f) z x = M z (f x) := by
  simp [Matrix.mul_apply, permMat]

lemma isqrt2_half : FieldData.isqrt 2 * FieldData.isqrt 2 = (2 : ℂ)⁻¹ := by
  simp only [FieldData.isqrt, Complex.ofReal_inv]
  have hr : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using (congrArg (fun r : ℝ => (r : ℂ)) hr)

lemma star_isqrt2 : star (FieldData.isqrt 2) = FieldData.isqrt 2 := by
  simp [FieldData.isqrt]

lemma conj_isqrt2 : (starRingEnd ℂ) (FieldData.isqrt 2) = FieldData.isqrt 2 := by
  simp [FieldData.isqrt]

lemma hadB_iso (B : Type) [Fintype B] : (hadB B).conjTranspose * hadB B = 1 := by
  ext ⟨b, v⟩ ⟨b', v'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have key : ∀ c : Bool,
      ∑ w : B, (hadB B).conjTranspose (b, v) (c, w) * hadB B (c, w) (b', v') =
        if v = v' then star (FieldData.isqrt 2 * (if c && b then (-1 : ℂ) else 1)) *
          (FieldData.isqrt 2 * (if c && b' then (-1 : ℂ) else 1)) else 0 := by
    intro c
    simp only [Matrix.conjTranspose_apply, hadB, Matrix.of_apply]
    by_cases hv : v = v'
    · subst hv
      rw [if_pos (rfl : v = v), Finset.sum_eq_single v]
      · simp
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hv]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w = v
      · subst hw; simp [hv]
      · simp [hw]
  rw [Fintype.sum_bool, key, key, Matrix.one_apply]
  have h2 := isqrt2_half
  by_cases hv : v = v'
  · subst hv
    rw [if_pos rfl, if_pos rfl]
    cases b <;> cases b' <;> simp [conj_isqrt2, star_isqrt2] <;> linear_combination 2 * h2
  · rw [if_neg hv, if_neg hv, if_neg (fun h => hv (Prod.mk.inj h).2), add_zero]

/-! ### Roots of `X² − X + t` -/

lemma field_card (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Module.card_eq_pow_finrank (K := ZMod D.p), ZMod.card,
    (AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  rfl

lemma frob_other_root (D : FieldData) (t : D.Fq) (z : D.Fq2)
    (hn : ¬ ∃ x : D.Fq, x ^ 2 - x + t = 0)
    (hz : z ^ 2 - z + algebraMap D.Fq D.Fq2 t = 0) : z ^ D.q ≠ z ∧ z ^ D.q = 1 - z := by
  have : IsDomain D.Fq2 := inferInstance
  have : NoZeroDivisors D.Fq2 := inferInstance
  let A := algebraMap D.Fq D.Fq2
  let F := FiniteField.frobeniusAlgHom D.Fq D.Fq2
  have hF : F z = z ^ D.q := by change z ^ Fintype.card D.Fq = _; rw [field_card]
  have hz' : (z ^ D.q) ^ 2 - z ^ D.q + A t = 0 := by
    have h := congrArg F hz
    simpa only [map_add, map_sub, map_pow, AlgHom.commutes, map_zero, hF, A] using h
  have hne : z ^ D.q ≠ z := by
    intro h
    have hs : (Polynomial.X ^ D.q - Polynomial.X : D.Fq[X]).Splits := by
      rw [← field_card, ← Nat.card_eq_fintype_card]
      exact Polynomial.splits_X_pow_nat_card_sub_X
    have hmem := hs.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero D.Fq D.one_lt_q)
      (i := A) (x := z) (by simp [Polynomial.IsRoot, h])
    obtain ⟨x, hx⟩ := hmem
    apply hn
    refine ⟨x, A.injective ?_⟩
    rw [map_add, map_sub, map_pow, map_zero, hx]
    exact hz
  refine ⟨hne, ?_⟩
  have hp : (z ^ D.q - z) * (z ^ D.q + z - 1) = 0 := by
    linear_combination hz' - hz
  have := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  linear_combination this

lemma ratio_inverse {K : Type*} [Field K] (x : K) (hy : 1 - x ≠ 0) :
    (1 + x / (1 - x))⁻¹ = 1 - x ∧ (x / (1 - x)) / (1 + x / (1 - x)) = x := by
  have hs : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; ring
  rw [hs, inv_inv, div_inv_eq_mul, div_mul_cancel₀ _ hy]
  exact ⟨rfl, rfl⟩

lemma split_ratio_ne_one (D : FieldData) {t x : D.Fq}
    (hs : ¬ (ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹))
    (hx : x ^ 2 - x + t = 0) (hy : 1 - x ≠ 0) : x / (1 - x) ≠ 1 := by
  intro he
  have hd : (2 : D.Fq) * x = 1 := by
    have := (div_eq_iff hy).mp he
    linear_combination this
  have htwo : (2 : D.Fq) ≠ 0 := by intro h; simp [h] at hd
  have hc : ringChar D.Fq ≠ 2 := by
    intro hc
    have : CharP D.Fq 2 := ringChar.of_eq hc
    exact htwo (by exact_mod_cast CharP.cast_eq_zero D.Fq 2)
  apply hs
  refine ⟨hc, ?_⟩
  have heq : x = (2 : D.Fq)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rwa [mul_comm x (2 : D.Fq)])
  rw [heq] at hx
  have hfour : (4 : D.Fq) ≠ 0 := by convert mul_ne_zero htwo htwo using 1; norm_num
  field_simp [htwo, hfour] at hx ⊢
  linear_combination hx

lemma chi_trivial (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.chi 0 x = 1 := by
  simp [FieldData.chi, hx]

lemma theta_trivial (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) :
    D.theta (theta0Lab D 0) z = 1 := by simp [FieldData.theta, theta0Lab, hz]

lemma other_root {K : Type*} [Field K] {t x : K} (hx : x ^ 2 - x + t = 0) :
    ∀ z : K, z ^ 2 - z + t = 0 ↔ z = x ∨ z = 1 - x := by
  intro z
  constructor
  · intro hz
    have h : (z - x) * (z - (1 - x)) = 0 := by linear_combination hz - hx
    simpa [sub_eq_zero] using mul_eq_zero.mp h
  · rintro (rfl | rfl) <;> linear_combination hx

lemma root_nonzero {K : Type*} [Field K] {t x : K} (ht : t ≠ 0)
    (hx : x ^ 2 - x + t = 0) : x ≠ 0 ∧ 1 - x ≠ 0 := by
  constructor
  · rintro rfl
    simp [ht] at hx
  · intro he
    have := (sub_eq_zero.mp he).symm
    simp [this, ht] at hx

lemma four_inv_ne_zero (D : FieldData) (hc : ringChar D.Fq ≠ 2) : (4 : D.Fq)⁻¹ ≠ 0 := by
  have h2 : (2 : D.Fq) ≠ 0 := Ring.two_ne_zero hc
  have h4 : (4 : D.Fq) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; norm_num
  exact inv_ne_zero h4

/-! ### The intermediate register and the factorisation of `B₀` -/

/-- The selector qubit with a field element that is not the double-root parameter `1/4`. -/
abbrev Mid (D : FieldData) : Type :=
  {p : Bool × D.Fq // ¬ (ringChar D.Fq ≠ 2 ∧ p.2 = (4 : D.Fq)⁻¹)}

/-- The merge of the two exceptional inputs: `0 ↦ (1, 0)`, `1/4 ↦ (0, 0)`, `t ↦ (0, t)`. -/
def pi1 (D : FieldData) (t : D.Fq) : Bool × D.Fq :=
  (decide (t = 0), if ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹ then (0 : D.Fq) else t)

lemma pi1_mid (D : FieldData) (t : D.Fq) :
    ¬ (ringChar D.Fq ≠ 2 ∧ (pi1 D t).2 = (4 : D.Fq)⁻¹) := by
  rintro ⟨hc, he⟩
  by_cases hd : ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹
  · simp only [pi1, if_pos hd] at he
    exact four_inv_ne_zero D hc he.symm
  · simp only [pi1, if_neg hd] at he
    exact hd ⟨hc, he⟩

lemma pi1_injective (D : FieldData) : Function.Injective (pi1 D) := by
  intro t u h
  have h1 : decide (t = 0) = decide (u = 0) := congrArg Prod.fst h
  have h2 : (pi1 D t).2 = (pi1 D u).2 := congrArg Prod.snd h
  have hz : t = 0 ↔ u = 0 := by simpa using h1
  by_cases ht : ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹
  · by_cases hu : ringChar D.Fq ≠ 2 ∧ u = (4 : D.Fq)⁻¹
    · rw [ht.2, hu.2]
    · simp only [pi1, if_pos ht, if_neg hu] at h2
      have hu0 : u = 0 := h2.symm
      have ht0 : t = 0 := hz.mpr hu0
      exact absurd (ht.2.symm.trans ht0) (four_inv_ne_zero D ht.1)
  · by_cases hu : ringChar D.Fq ≠ 2 ∧ u = (4 : D.Fq)⁻¹
    · simp only [pi1, if_neg ht, if_pos hu] at h2
      have hu0 : u = 0 := hz.mp h2
      exact absurd (hu.2.symm.trans hu0) (four_inv_ne_zero D hu.1)
    · simpa only [pi1, if_neg ht, if_neg hu] using h2

/-- The sign on the nonsplit rows. -/
def zMat (D : FieldData) : Matrix (BranchSrc D) (BranchSrc D) ℂ :=
  Matrix.diagonal fun b : BranchSrc D => if b.val.1 then (-1 : ℂ) else 1

/-- The Hadamard stage after the merge, with rows restricted to the intermediate register. -/
def hadMerge (D : FieldData) : Matrix (Mid D) D.Fq ℂ :=
  (hadB D.Fq * permMat (pi1 D)).submatrix (fun m : Mid D => m.val) (fun t : D.Fq => t)

lemma hadMerge_apply (D : FieldData) (m : Mid D) (t : D.Fq) :
    hadMerge D m t =
      if m.val.2 = (pi1 D t).2 then
        FieldData.isqrt 2 * (if m.val.1 && (pi1 D t).1 then -1 else 1) else 0 := by
  simp only [hadMerge, Matrix.submatrix_apply, mul_permMat_apply, hadB, Matrix.of_apply]

lemma zperm_apply (D : FieldData) (g : Mid D → BranchSrc D) (b : BranchSrc D) (m : Mid D) :
    (zMat D * permMat g) b m =
      (if b.val.1 then (-1 : ℂ) else 1) * (if b = g m then 1 else 0) := by
  simp only [zMat, Matrix.diagonal_mul, permMat, Matrix.of_apply]

lemma lhs_entry (D : FieldData) (g : Mid D → BranchSrc D) (b : BranchSrc D) (t : D.Fq) :
    ((zMat D * permMat g) * hadMerge D) b t =
      (if b.val.1 then (-1 : ℂ) else 1) * FieldData.isqrt 2 *
        ((if b = g ⟨(false, (pi1 D t).2), pi1_mid D t⟩ then 1 else 0) +
         (if b = g ⟨(true, (pi1 D t).2), pi1_mid D t⟩ then 1 else 0) *
            (if (pi1 D t).1 then -1 else 1)) := by
  rw [Matrix.mul_apply]
  simp only [hadMerge_apply, zperm_apply]
  rw [Finset.sum_eq_add (⟨(false, (pi1 D t).2), pi1_mid D t⟩ : Mid D)
    ⟨(true, (pi1 D t).2), pi1_mid D t⟩]
  · simp only [if_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false]
    ring
  · intro h
    exact Bool.false_ne_true (congrArg (fun m : Mid D => m.val.1) h)
  · rintro ⟨⟨c, u⟩, hu⟩ _ ⟨hne0, hne1⟩
    have hu' : u ≠ (pi1 D t).2 := by
      intro he
      subst he
      cases c
      · exact hne0 rfl
      · exact hne1 rfl
    simp only [if_neg hu', mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

lemma lhs_entry' (D : FieldData) (g : Mid D → BranchSrc D) (b : BranchSrc D) (t : D.Fq)
    (σ : Bool) (u : D.Fq) (hp : pi1 D t = (σ, u))
    (hu : ¬ (ringChar D.Fq ≠ 2 ∧ u = (4 : D.Fq)⁻¹)) :
    ((zMat D * permMat g) * hadMerge D) b t =
      (if b.val.1 then (-1 : ℂ) else 1) * FieldData.isqrt 2 *
        ((if b = g ⟨(false, u), hu⟩ then 1 else 0) +
         (if b = g ⟨(true, u), hu⟩ then 1 else 0) * (if σ then -1 else 1)) := by
  obtain rfl : (pi1 D t).1 = σ := by rw [hp]
  obtain rfl : (pi1 D t).2 = u := by rw [hp]
  exact lhs_entry D g b t

lemma pi1_zero (D : FieldData) : pi1 D 0 = (true, 0) := by
  simp [pi1]

lemma pi1_quarter (D : FieldData) {t : D.Fq} (ht : t ≠ 0)
    (hd : ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹) : pi1 D t = (false, 0) := by
  simp only [pi1, if_pos hd]; simp [ht]

lemma pi1_ordinary (D : FieldData) {t : D.Fq} (ht : t ≠ 0)
    (hd : ¬ (ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹)) : pi1 D t = (false, t) := by
  simp only [pi1, if_neg hd]; simp [ht]

/-- The factorisation of the trivial-character branching map: merge the exceptional inputs,
apply a Hadamard gate to the selector, map `(c, t)` to the `c`-th root ratio, and put a sign on
the nonsplit rows. -/
theorem branch_factor (D : FieldData) (g : Mid D → BranchSrc D)
    (h0 : ∀ m : Mid D, m.val.2 = 0 → (g m).val = (m.val.1, 1))
    (h1 : ∀ m : Mid D, m.val.2 ≠ 0 →
      ((g m).val.1 = false ∧ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0 ∧
          (g m).val.2 = algebraMap D.Fq D.Fq2 (x / (1 - x))) ∨
      ((g m).val.1 = true ∧ (¬ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0) ∧
          ∃ z : D.Fq2, z ^ 2 - z + algebraMap D.Fq D.Fq2 m.val.2 = 0 ∧
            (g m).val.2 = z / z ^ D.q))
    (h2 : ∀ m m' : Mid D, m.val.2 = m'.val.2 → m.val.1 ≠ m'.val.1 → g m ≠ g m') :
    (zMat D * permMat g) * hadMerge D = BgateSub D 0 := by
  have : IsDomain D.Fq2 := inferInstance
  ext b t
  have hbeq : ∀ m : Mid D, b = g m ↔ b.val = (g m).val := fun m => Subtype.ext_iff
  by_cases ht : t = 0
  · have hu : ¬ (ringChar D.Fq ≠ 2 ∧ (0 : D.Fq) = (4 : D.Fq)⁻¹) :=
      fun h => four_inv_ne_zero D h.1 h.2.symm
    have hp : pi1 D t = (true, 0) := by rw [ht]; exact pi1_zero D
    rw [lhs_entry' D g b t true 0 hp hu]
    have e0 : (b = g ⟨(false, 0), hu⟩) ↔ (b.val.1 = false ∧ b.val.2 = 1) := by
      rw [hbeq, h0 _ rfl, Prod.ext_iff]
    have e1 : (b = g ⟨(true, 0), hu⟩) ↔ (b.val.1 = true ∧ b.val.2 = 1) := by
      rw [hbeq, h0 _ rfl, Prod.ext_iff]
    simp only [BgateSub, Matrix.submatrix_apply, Bgate, Matrix.of_apply, id_eq, if_pos ht,
      e0, e1]
    cases hb : b.val.1 <;> by_cases h2' : b.val.2 = 1 <;> simp [h2']
  by_cases hd : ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹
  · have hu : ¬ (ringChar D.Fq ≠ 2 ∧ (0 : D.Fq) = (4 : D.Fq)⁻¹) :=
      fun h => four_inv_ne_zero D h.1 h.2.symm
    rw [lhs_entry' D g b t false 0 (pi1_quarter D ht hd) hu]
    have e0 : (b = g ⟨(false, 0), hu⟩) ↔ (b.val.1 = false ∧ b.val.2 = 1) := by
      rw [hbeq, h0 _ rfl, Prod.ext_iff]
    have e1 : (b = g ⟨(true, 0), hu⟩) ↔ (b.val.1 = true ∧ b.val.2 = 1) := by
      rw [hbeq, h0 _ rfl, Prod.ext_iff]
    have hc := chi_trivial D (inv_ne_zero (Ring.two_ne_zero hd.1))
    simp only [BgateSub, Matrix.submatrix_apply, Bgate, Matrix.of_apply, id_eq, if_neg ht,
      if_pos hd, hc, mul_one, e0, e1]
    cases hb : b.val.1 <;> by_cases h2' : b.val.2 = 1 <;> simp [h2']
  rw [lhs_entry' D g b t false t (pi1_ordinary D ht hd) hd]
  have hne : g ⟨(false, t), hd⟩ ≠ g ⟨(true, t), hd⟩ := h2 _ _ rfl Bool.false_ne_true
  have r0 := h1 ⟨(false, t), hd⟩ ht
  have r1 := h1 ⟨(true, t), hd⟩ ht
  by_cases hs : ∃ x : D.Fq, x ^ 2 - x + t = 0
  · rcases r0 with ⟨f0, x0, hx0, e0⟩ | ⟨_, hns, _⟩
    swap
    · exact absurd hs hns
    rcases r1 with ⟨f1, x1, hx1, e1⟩ | ⟨_, hns, _⟩
    swap
    · exact absurd hs hns
    change x0 ^ 2 - x0 + t = 0 at hx0
    change x1 ^ 2 - x1 + t = 0 at hx1
    have hx01 : x0 ≠ x1 := by
      intro h
      apply hne
      apply Subtype.ext
      apply Prod.ext
      · rw [f0, f1]
      · rw [e0, e1, h]
    have hx1' : x1 = 1 - x0 := ((other_root hx0 x1).mp hx1).resolve_left (Ne.symm hx01)
    have hset : Finset.univ.filter (fun s : D.Fq => s ^ 2 - s + t = 0) = {x0, x1} := by
      ext v; simp [other_root hx0, hx1']
    have hy0 := (root_nonzero ht hx0).2
    have hy1 := (root_nonzero ht hx1).2
    have eb0 : (b = g ⟨(false, t), hd⟩) ↔
        (b.val.1 = false ∧ b.val.2 = algebraMap D.Fq D.Fq2 (x0 / (1 - x0))) := by
      rw [hbeq, Prod.ext_iff, f0, e0]
    have eb1 : (b = g ⟨(true, t), hd⟩) ↔
        (b.val.1 = false ∧ b.val.2 = algebraMap D.Fq D.Fq2 (x1 / (1 - x1))) := by
      rw [hbeq, Prod.ext_iff, f1, e1]
    simp only [BgateSub, Matrix.submatrix_apply, Bgate, Matrix.of_apply, id_eq, if_neg ht,
      if_neg hd, if_pos hs, hset, Finset.sum_pair hx01, chi_trivial D hy0, chi_trivial D hy1,
      eb0, eb1]
    cases hb : b.val.1 <;> simp [mul_add]
  · rcases r0 with ⟨_, x, hx, _⟩ | ⟨f0, _, z0, hz0, e0⟩
    · exact absurd ⟨x, hx⟩ hs
    rcases r1 with ⟨_, x, hx, _⟩ | ⟨f1, _, z1, hz1, e1⟩
    · exact absurd ⟨x, hx⟩ hs
    change z0 ^ 2 - z0 + algebraMap D.Fq D.Fq2 t = 0 at hz0
    change z1 ^ 2 - z1 + algebraMap D.Fq D.Fq2 t = 0 at hz1
    have hz01 : z0 ≠ z1 := by
      intro h
      apply hne
      apply Subtype.ext
      apply Prod.ext
      · rw [f0, f1]
      · rw [e0, e1, h]
    have hz1' : z1 = 1 - z0 := ((other_root hz0 z1).mp hz1).resolve_left (Ne.symm hz01)
    have hset : Finset.univ.filter
        (fun s : D.Fq2 => s ^ 2 - s + algebraMap D.Fq D.Fq2 t = 0) = {z0, z1} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hz1']
      exact other_root hz0 v
    have hAt : algebraMap D.Fq D.Fq2 t ≠ 0 :=
      (_root_.map_ne_zero (algebraMap D.Fq D.Fq2)).mpr ht
    have hzn0 := (root_nonzero hAt hz0).1
    have hzn1 := (root_nonzero hAt hz1).1
    have eb0 : (b = g ⟨(false, t), hd⟩) ↔ (b.val.1 = true ∧ b.val.2 = z0 / z0 ^ D.q) := by
      rw [hbeq, Prod.ext_iff, f0, e0]
    have eb1 : (b = g ⟨(true, t), hd⟩) ↔ (b.val.1 = true ∧ b.val.2 = z1 / z1 ^ D.q) := by
      rw [hbeq, Prod.ext_iff, f1, e1]
    simp only [BgateSub, Matrix.submatrix_apply, Bgate, Matrix.of_apply, id_eq, if_neg ht,
      if_neg hd, if_neg hs, hset, Finset.sum_pair hz01, theta_trivial D hzn0,
      theta_trivial D hzn1, eb0, eb1]
    cases hb : b.val.1 <;> simp [mul_add]
    all_goals (split_ifs <;> ring)

/-- The root-ratio map is injective: the ratio determines the root, hence the parameter. -/
lemma g_injective (D : FieldData) (g : Mid D → BranchSrc D)
    (h0 : ∀ m : Mid D, m.val.2 = 0 → (g m).val = (m.val.1, 1))
    (h1 : ∀ m : Mid D, m.val.2 ≠ 0 →
      ((g m).val.1 = false ∧ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0 ∧
          (g m).val.2 = algebraMap D.Fq D.Fq2 (x / (1 - x))) ∨
      ((g m).val.1 = true ∧ (¬ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0) ∧
          ∃ z : D.Fq2, z ^ 2 - z + algebraMap D.Fq D.Fq2 m.val.2 = 0 ∧
            (g m).val.2 = z / z ^ D.q))
    (h2 : ∀ m m' : Mid D, m.val.2 = m'.val.2 → m.val.1 ≠ m'.val.1 → g m ≠ g m') :
    Function.Injective g := by
  have : IsDomain D.Fq2 := inferInstance
  -- an ordinary parameter never has ratio one
  have hone : ∀ m : Mid D, m.val.2 ≠ 0 → (g m).val.2 ≠ 1 := by
    intro m hm hr1
    rcases h1 m hm with ⟨_, x, hx, hr⟩ | ⟨_, hns, z, hz, hr⟩
    · have hy := (root_nonzero hm hx).2
      have he : algebraMap D.Fq D.Fq2 (x / (1 - x)) = algebraMap D.Fq D.Fq2 1 := by
        rw [← hr, hr1, map_one]
      exact split_ratio_ne_one D m.property hx hy ((algebraMap D.Fq D.Fq2).injective he)
    · have hf := frob_other_root D m.val.2 z hns hz
      have hAt : algebraMap D.Fq D.Fq2 m.val.2 ≠ 0 :=
        (_root_.map_ne_zero (algebraMap D.Fq D.Fq2)).mpr hm
      have hzn := (root_nonzero hAt hz).1
      have he : z / z ^ D.q = 1 := by rw [← hr, hr1]
      have hpow : z ^ D.q ≠ 0 := pow_ne_zero D.q hzn
      have he' : z = z ^ D.q := (div_eq_one_iff_eq hpow).mp he
      exact hf.1 he'.symm
  intro m m' he
  have hv : (g m).val = (g m').val := congrArg Subtype.val he
  have ht : m.val.2 = m'.val.2 := by
    by_cases hm : m.val.2 = 0
    · by_cases hm' : m'.val.2 = 0
      · rw [hm, hm']
      · exfalso
        apply hone m' hm'
        rw [← hv, h0 m hm]
    · by_cases hm' : m'.val.2 = 0
      · exfalso
        apply hone m hm
        rw [hv, h0 m' hm']
      · rcases h1 m hm with ⟨f, x, hx, hr⟩ | ⟨f, hns, z, hz, hr⟩ <;>
          rcases h1 m' hm' with ⟨f', x', hx', hr'⟩ | ⟨f', hns', z', hz', hr'⟩
        · have hy := (root_nonzero hm hx).2
          have hy' := (root_nonzero hm' hx').2
          have hxx : x / (1 - x) = x' / (1 - x') :=
            (algebraMap D.Fq D.Fq2).injective (by rw [← hr, ← hr', hv])
          have e := (ratio_inverse x hy).2
          have e' := (ratio_inverse x' hy').2
          have hxe : x = x' := by rw [← e, ← e', hxx]
          subst hxe
          linear_combination hx - hx'
        · rw [hv, f'] at f; exact absurd f (by decide)
        · rw [hv, f'] at f; exact absurd f (by decide)
        · have hf := frob_other_root D m.val.2 z hns hz
          have hf' := frob_other_root D m'.val.2 z' hns' hz'
          have hAt : algebraMap D.Fq D.Fq2 m.val.2 ≠ 0 :=
            (_root_.map_ne_zero (algebraMap D.Fq D.Fq2)).mpr hm
          have hAt' : algebraMap D.Fq D.Fq2 m'.val.2 ≠ 0 :=
            (_root_.map_ne_zero (algebraMap D.Fq D.Fq2)).mpr hm'
          have hy := (root_nonzero hAt hz).2
          have hy' := (root_nonzero hAt' hz').2
          have hzz : z / (1 - z) = z' / (1 - z') := by
            rw [← hf.2, ← hf'.2, ← hr, ← hr', hv]
          have e := (ratio_inverse z hy).2
          have e' := (ratio_inverse z' hy').2
          have hze : z = z' := by rw [← e, ← e', hzz]
          subst hze
          exact (algebraMap D.Fq D.Fq2).injective (by linear_combination hz - hz')
  by_contra hne
  have h1ne : m.val.1 ≠ m'.val.1 := fun h => hne (Subtype.ext (Prod.ext h ht))
  exact h2 m m' ht h1ne he

end Math

/-! ### Assembly -/

theorem branchTrivialChar_reduction : UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D (t : D.Fq) => D.tagCode (.inl t))
    (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
    (fun D => BgateSub D 0) := by
  obtain ⟨g, h0, h1, h2, hG⟩ := branchRootRatio_uniform
  have hA := branchExceptionalMerge_uniform
  have cA : ∀ D : FieldData, Contr (permMat (pi1 D)) := fun D =>
    contr_of_iso _ (permMat_iso _ (pi1_injective D))
  have s1 := uniformlyImplementsOn_seq hA had_uniform (fun D _ => cA D)
  have s2 := uniformlyImplementsOn_restrict (fun D (t : D.Fq) => t) (fun D (m : Mid D) => m.val)
    s1 (fun D _ => Function.injective_id) (fun D _ => Subtype.val_injective)
    (fun D _ x' y hy => by
      have hy2 : y.2 ≠ (pi1 D x').2 := fun he => hy ⟨y, by rw [he]; exact pi1_mid D x'⟩ rfl
      change (hadB D.Fq * permMat (pi1 D)) y x' = 0
      rw [mul_permMat_apply]
      simp only [hadB, Matrix.of_apply, if_neg hy2])
  have t1 := uniformlyImplementsOn_seq hG z_uniform (fun D hD =>
    contr_of_iso _ (permMat_iso _ (g_injective D (g D) (h0 D hD) (h1 D hD) (h2 D hD))))
  have s3 := uniformlyImplementsOn_seq s2 t1 (fun D _ =>
    contr_submatrix_rows (hadB D.Fq * permMat (pi1 D)) (fun m : Mid D => m.val)
      Subtype.val_injective (contr_mul _ _ (contr_of_iso _ (hadB_iso D.Fq)) (cA D)))
  exact uniformlyImplementsOn_eq s3 (fun D hD =>
    branch_factor D (g D) (h0 D hD) (h1 D hD) (h2 D hD))

end BTC

open GL2QFT GL2QFT.Circuits

theorem solution :
  UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D (t : D.Fq) => D.tagCode (.inl t))
    (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
    (fun D => BgateSub D 0) := BTC.branchTrivialChar_reduction
