-- Prove2me | solution 1 for TightPQRepetition.Main.Theorem51.later_rounds_hybrid
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T18:14:08.496921+00:00
-- url     : https://prove2.me/submissions/7df7d678-d381-4699-b4b5-5435a73abf36

import Mathlib
import Definitions.hex_c8.hex_9f.Def_TightPQRepetition_Main_Reduction
import Theorems.hex_b2.hex_9b.Thm_TightPQRepetition_Main_lemma_3_8
import Theorems.hex_e3.hex_d5.Thm_TightPQRepetition_Main_corollary_3_10
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_68.hex_26.Def_TightPQRepetition_Main_Oracle
import Definitions.hex_69.hex_5c.Def_TightPQRepetition_PreImpl
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Encryption
import Theorems.hex_19.hex_e1.Thm_TightPQRepetition_Main_lemma_4_3
section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.L56
open QAlgorithms Matrix TightPQRepetition.Main.RedCtx
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Unitarity and projectors (adapted from the accepted solution of Lemma 5.7) -/

theorem embedOp_unitary {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (hM : Mᴴ * M = 1)
    (w : Fin k ↪ Fin n) : (embedOp M w)ᴴ * embedOp M w = 1 := by
  ext y z
  have hM' : ∀ a b, ∑ u, star (M u a) * M u b = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hM a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedOp, Matrix.of_apply,
    Matrix.one_apply]
  by_cases B : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · have key : ∀ x : Qubits n, (∀ a : Fin n, a ∉ Set.range w → x a = z a) ↔
        (∀ a : Fin n, a ∉ Set.range w → x a = y a) := by
      intro x
      constructor
      · intro h a ha; rw [h a ha, B a ha]
      · intro h a ha; rw [h a ha, B a ha]
    have e1 : ∀ x : Qubits n, star (if ∀ a : Fin n, a ∉ Set.range w → x a = y a then M (x ∘ ⇑w) (y ∘ ⇑w) else 0) *
        (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then M (x ∘ ⇑w) (z ∘ ⇑w) else 0) =
        if ∀ a : Fin n, a ∉ Set.range w → x a = y a then star (M (x ∘ ⇑w) (y ∘ ⇑w)) * M (x ∘ ⇑w) (z ∘ ⇑w) else 0 := by
      intro x
      by_cases h : ∀ a : Fin n, a ∉ Set.range w → x a = y a
      · rw [if_pos h, if_pos h, if_pos ((key x).2 h)]
      · rw [if_neg h, if_neg h]; simp
    simp only [e1]
    rw [← Finset.sum_filter]
    have hb : ∑ x ∈ Finset.univ.filter (fun x : Qubits n => ∀ a : Fin n, a ∉ Set.range w → x a = y a),
        star (M (x ∘ ⇑w) (y ∘ ⇑w)) * M (x ∘ ⇑w) (z ∘ ⇑w) =
        ∑ u : Qubits k, star (M u (y ∘ ⇑w)) * M u (z ∘ ⇑w) := by
      refine Finset.sum_bij (fun x _ => x ∘ ⇑w) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x hx x' hx' h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
        funext a
        by_cases ha : a ∈ Set.range w
        · obtain ⟨i, rfl⟩ := ha
          exact congrFun h i
        · rw [hx a ha, hx' a ha]
      · intro u _
        refine ⟨fun a => if h : ∃ i, w i = a then u h.choose else y a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          have : ¬ ∃ i, w i = a := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
          simp [this]
        · funext i
          have h : ∃ j, w j = w i := ⟨i, rfl⟩
          simp only [Function.comp, h, dite_true]
          rw [w.injective h.choose_spec]
      · intro x _; rfl
    rw [hb, hM']
    have : (y ∘ ⇑w = z ∘ ⇑w) ↔ y = z := by
      constructor
      · intro h; funext a
        by_cases ha : a ∈ Set.range w
        · obtain ⟨i, rfl⟩ := ha
          exact congrFun h i
        · exact B a ha
      · intro h; rw [h]
    simp only [this]
  · have hz : ∀ x : Qubits n, star (if ∀ a : Fin n, a ∉ Set.range w → x a = y a then M (x ∘ ⇑w) (y ∘ ⇑w) else 0) *
        (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then M (x ∘ ⇑w) (z ∘ ⇑w) else 0) = 0 := by
      intro x
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → x a = y a
      · by_cases h2 : ∀ a : Fin n, a ∉ Set.range w → x a = z a
        · exact absurd (fun a ha => (h1 a ha).symm.trans (h2 a ha)) B
        · rw [if_neg h2]; simp
      · rw [if_neg h1]; simp
    simp only [hz, Finset.sum_const_zero]
    have : y ≠ z := fun h => B (fun a _ => by rw [h])
    simp [this]

theorem mem_unitary_of_star_mul {n : Type*} [Fintype n] [DecidableEq n] (a : Matrix n n ℂ)
    (h : aᴴ * a = 1) : a ∈ unitary (Matrix n n ℂ) :=
  ⟨h, mul_eq_one_comm.1 h⟩

theorem circuit_unitary_mem {n : ℕ} (c : QCircuit n) :
    c.unitary ∈ unitary (Matrix (Qubits n) (Qubits n) ℂ) := by
  unfold Circuit.unitary
  apply Submonoid.list_prod_mem
  intro a ha
  simp only [List.mem_reverse, List.mem_map] at ha
  obtain ⟨g, _, rfl⟩ := ha
  apply mem_unitary_of_star_mul
  apply embedOp_unitary
  have h := g.mem.2
  have h2 : g.gate.mat ∈ Matrix.unitaryGroup (Qubits g.gate.arity) ℂ := h
  exact (Matrix.mem_unitaryGroup_iff'.1 h2)

theorem flipMask_not_mem {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) (ha : a ∉ w) :
    flipMask w x a = false := by
  unfold flipMask
  rw [List.any_eq_false]
  intro p hp
  have := List.of_mem_zip hp
  have h1 : p.1 ≠ a := fun h => ha (h ▸ this.1)
  simp [h1]

theorem op_apply {n : ℕ} (s : RoundStep n) (x : Bits) (a b : Qubits n) :
    s.op x a b = s.circ.unitary a (fun i => xor (b i) (flipMask s.inW x i)) := by
  unfold RoundStep.op loadX
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp
variable (x : RedCtx)

theorem fullQuery_congr (rv : x.RVer) (e : Bits) (ℓ : ℕ) (w w' : x.Wq)
    (h : ∀ a < ℓ, x.zAt w a = x.zAt w' a) : x.fullQuery rv e ℓ w = x.fullQuery rv e ℓ w' := by
  unfold fullQuery internalMsg
  congr 2
  apply List.ofFn_inj.2
  funext i
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [h a (List.mem_range.1 ha)]

theorem mask_key (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (ℓ : Fin x.m) (e : Bits)
    (w' w'' : x.Wq) :
    (fun i => xor (w' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv e ℓ w') i)) =
      (fun i => xor (w'' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv e ℓ w'') i)) ↔
    w' = w'' := by
  constructor
  · intro h
    have hoff : ∀ a, a ∉ (x.B.stepAt ℓ).inW → w' a = w'' a := by
      intro a ha
      have := congrFun h a
      simpa [flipMask_not_mem _ _ a ha] using this
    have hz : ∀ a < (ℓ : ℕ), x.zAt w' a = x.zAt w'' a := by
      intro a ha
      unfold zAt
      apply List.map_congr_left
      intro b hb
      apply hoff
      exact (hN.2.2.2.2 ℓ a ℓ.2 (by omega) (by omega) b hb).2.1
    have hq := fullQuery_congr x rv e ℓ w' w'' hz
    rw [hq] at h
    funext i
    have := congrFun h i
    revert this
    cases w' i <;> cases w'' i <;> cases flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv e ℓ w'') i <;> simp
  · intro h; subst h; rfl

theorem uVer_unitary (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (ℓ : Fin x.m) :
    (x.uVer rv ℓ)ᴴ * x.uVer rv ℓ = 1 := by
  have hU := (Unitary.mem_iff.1 (circuit_unitary_mem (x.B.stepAt ℓ).circ)).1
  have hU' : ∀ a b : Qubits x.B.n, ∑ u, star ((x.B.stepAt ℓ).circ.unitary u a) *
      (x.B.stepAt ℓ).circ.unitary u b = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hU a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  ext ⟨w', y'⟩ ⟨w'', y''⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uVer, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h2 : y' = y''
  · subst h2
    rw [Fintype.sum_prod_type]
    simp only [op_apply]
    simp only [Prod.mk.injEq, and_true]
    have : ∀ a : x.Wq, ∑ y : x.RE, star (if y = y' then (x.B.stepAt ℓ).circ.unitary a
          (fun i => xor (w' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv (toBits (y'.2 ℓ)) ℓ w') i)) else 0) *
        (if y = y' then (x.B.stepAt ℓ).circ.unitary a
          (fun i => xor (w'' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv (toBits (y'.2 ℓ)) ℓ w'') i)) else 0) =
        star ((x.B.stepAt ℓ).circ.unitary a
          (fun i => xor (w' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv (toBits (y'.2 ℓ)) ℓ w') i))) *
        ((x.B.stepAt ℓ).circ.unitary a
          (fun i => xor (w'' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv (toBits (y'.2 ℓ)) ℓ w'') i))) := by
      intro a
      rw [Finset.sum_eq_single y']
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [Finset.sum_congr rfl (fun a _ => this a), hU']
    exact if_congr (mask_key x hN rv ℓ _ w' w'') rfl rfl
  · have hne : ¬ ((w', y') = (w'', y'')) := fun h => h2 (Prod.mk.inj h).2
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    rintro ⟨a, y⟩ _
    by_cases h1 : y = y'
    · have : y ≠ y'' := fun h => h2 (h1 ▸ h)
      simp [this]
    · simp [h1]


theorem uChain_unitary (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (rnd : ℕ) :
    (x.uChain rv rnd)ᴴ * x.uChain rv rnd = 1 := by
  have : x.uChain rv rnd ∈ unitary (Matrix x.Sp x.Sp ℂ) := by
    unfold uChain
    apply Submonoid.list_prod_mem
    intro a ha
    simp only [List.mem_reverse, List.mem_map] at ha
    obtain ⟨ℓ, _, rfl⟩ := ha
    exact mem_unitary_of_star_mul _ (uVer_unitary x hN rv ℓ)
  exact (Unitary.mem_iff.1 this).1

theorem piVer_proj (rv : x.RVer) : (x.piVer rv)ᴴ = x.piVer rv ∧ x.piVer rv * x.piVer rv = x.piVer rv := by
  unfold piVer
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij, Ne.symm hij]
  · rw [Matrix.diagonal_mul_diagonal]
    apply congrArg
    funext s
    split_ifs <;> simp

theorem piAcc_proj (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (rnd : ℕ) :
    (x.piAcc rv rnd)ᴴ = x.piAcc rv rnd ∧ x.piAcc rv rnd * x.piAcc rv rnd = x.piAcc rv rnd := by
  have hu := uChain_unitary x hN rv rnd
  have hu' : x.uChain rv rnd * (x.uChain rv rnd)ᴴ = 1 := mul_eq_one_comm.1 hu
  obtain ⟨h1, h2⟩ := piVer_proj x rv
  unfold piAcc
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1, Matrix.mul_assoc]
  · calc (x.uChain rv rnd)ᴴ * x.piVer rv * x.uChain rv rnd * ((x.uChain rv rnd)ᴴ * x.piVer rv * x.uChain rv rnd)
        = (x.uChain rv rnd)ᴴ * x.piVer rv * (x.uChain rv rnd * (x.uChain rv rnd)ᴴ) * x.piVer rv * x.uChain rv rnd := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hu', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (x.piVer rv), h2]

section rot
variable {S : Type} [Fintype S] [DecidableEq S]

theorem cNot_unitary (P : Matrix S S ℂ) (h1 : Pᴴ = P) (h2 : P * P = P) :
    cNot P ∈ unitary (Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) := by
  have hs : star (cNot P) = cNot P := by
    refine Matrix.ext fun i j => ?_
    have h1' : star P = P := h1
    have h3 : star (1 - P) = 1 - P := by rw [star_sub, star_one, h1']
    fin_cases i <;> fin_cases j <;> simp [cNot, Matrix.conjTranspose_apply, h1', h3]
  have hm : cNot P * cNot P = 1 := by
    have h4 : (1 - P) * (1 - P) + P * P = 1 := by noncomm_ring; rw [h2]; abel
    have h5 : (1 - P) * P + P * (1 - P) = 0 := by noncomm_ring; rw [h2]; abel
    have h7 : P * P + (1 - P) * (1 - P) = 1 := by rw [add_comm]; exact h4
    have h6 : P * (1 - P) + (1 - P) * P = 0 := by rw [add_comm]; exact h5
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [cNot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h4, h5, h6, h7]
  rw [Unitary.mem_iff, hs]
  exact ⟨hm, hm⟩


theorem gate_unitary (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    g.map (algebraMap ℂ (Matrix S S ℂ)) ∈ unitary (Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) := by
  let f := algebraMap ℂ (Matrix S S ℂ)
  have hs : star (g.map f) = (star g).map f := by
    refine Matrix.ext fun i j => ?_
    exact (algebraMap_star_comm (R := ℂ) (A := Matrix S S ℂ) (g j i)).symm
  have h1 : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.1 hg
  have h2 : g * star g = 1 := Matrix.mem_unitaryGroup_iff.1 hg
  have hm : ∀ a b : Matrix (Fin 2) (Fin 2) ℂ, a.map f * b.map f = (a * b).map f := by
    intro a b
    exact ((algebraMap ℂ (Matrix S S ℂ)).mapMatrix.map_mul a b).symm
  rw [Unitary.mem_iff, hs, hm, hm, h1, h2]
  have : (1 : Matrix (Fin 2) (Fin 2) ℂ).map f = 1 := (algebraMap ℂ (Matrix S S ℂ)).mapMatrix.map_one
  exact ⟨this, this⟩

theorem programOp_unitary (PA PB : Matrix S S ℂ) (hA : PAᴴ = PA ∧ PA * PA = PA)
    (hB : PBᴴ = PB ∧ PB * PB = PB) (p : RotationProgram)
    (hg : ∀ g, RotationInstr.gate g ∈ p → g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    programOp PA PB p ∈ unitary (Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) := by
  unfold programOp
  apply Submonoid.list_prod_mem
  intro a ha
  simp only [List.mem_reverse, List.mem_map] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  cases i with
  | callA => exact cNot_unitary _ hA.1 hA.2
  | callB => exact cNot_unitary _ hB.1 hB.2
  | gate g => exact gate_unitary g (hg g hi)

/-- Reading a block matrix `ancilla × ancilla` of operators on `S` as a matrix on `S × ancilla`. -/
def flatten (M : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  Matrix.of fun p q => M p.2 q.2 p.1 q.1

theorem flatten_mul (M N : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) :
    flatten (M * N) = flatten M * flatten N := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [flatten, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem flatten_star (M : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) :
    flatten (star M) = (flatten M)ᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [flatten, Matrix.conjTranspose_apply]

theorem flatten_one : flatten (1 : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hij : i = j
  · subst hij; by_cases hab : a = b
    · subst hab; simp [flatten]
    · simp [flatten, hab]
  · simp [flatten, hij, Matrix.one_apply]

theorem flatten_unitary (M : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ))
    (h : M ∈ unitary (Matrix (Fin 2) (Fin 2) (Matrix S S ℂ))) : (flatten M)ᴴ * flatten M = 1 := by
  rw [← flatten_star, ← flatten_mul, (Unitary.mem_iff.1 h).1, flatten_one]

end rot

theorem pack_length (l : List Bits) : (pack l).length = (l.map fun b => 2 * b.length + 1).sum := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    have : pack (a :: l) = packOne a ++ pack l := by simp [pack]
    rw [this, List.length_append, ih]
    simp [packOne, List.length_flatMap]
    ring

theorem zeros_length (n : ℕ) : (zeros n).length = n := by simp [zeros]

theorem toBits_ofBits (n : ℕ) (b : Bits) (h : b.length = n) : toBits (ofBits n b) = b := by
  unfold toBits ofBits
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [h]

theorem toBits_injective {n : ℕ} : Function.Injective (toBits (n := n)) := List.ofFn_injective
theorem msgAt_length (hE : x.E.IsEfficient) (hV : x.V.IsEfficient) (rnd : Fin x.m) (head prev : Bits)
    (hh : head.length = x.V.qLen x.lam rnd) (hp : (rnd : ℕ) = 0 ∨ prev.length = x.E.skLen x.lam)
    (r : x.Rr) (ℓ : Fin x.m) : (x.msgAt rnd head prev r ℓ).length = x.eLen ℓ := by
  have hgen := hE.2.2.2.2.1
  have henc := hE.2.2.2.2.2.1
  have hq : x.eLen ℓ = (pack [zeros (x.E.pkLen x.lam), zeros (x.E.ctLen x.lam (x.V.qLen x.lam ℓ)),
      zeros (if (ℓ : ℕ) = 0 then 0 else x.E.ctLen x.lam (x.E.skLen x.lam))]).length := rfl
  have hvq := hV.2.2.2.1
  have hpl : (if ℓ = rnd then head else zeros (x.V.qLen x.lam ℓ)).length = x.V.qLen x.lam ℓ := by
    split_ifs with h
    · subst h; exact hh
    · exact zeros_length _
  have hsk : (ℓ : ℕ) ≠ 0 → (if ℓ = rnd then prev else
      if h : (ℓ : ℕ) - 1 < x.m then x.skOf (toBits (r ⟨(ℓ : ℕ) - 1, h⟩)) else []).length
        = x.E.skLen x.lam := by
    intro h0
    split_ifs with h h'
    · subst h
      rcases hp with hp | hp
      · exact absurd hp h0
      · exact hp
    · exact (hgen _ _).2
    · exfalso; exact h' (by have := ℓ.2; omega)
  rw [hq]
  unfold msgAt hatMessage
  rw [pack_length, pack_length]
  by_cases h0 : (ℓ : ℕ) = 0
  · rw [h0] at hpl
    simp [h0, zeros_length, hgen, henc, hpl]
  · have := hsk h0
    simp only [h0, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp [zeros_length, hgen, henc, hpl, this]

theorem card_part (rnd : Fin x.m) :
    ∑ r : x.Rr, (if (∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false) then (1 : ℝ) else 0)
      = (2 : ℝ) ^ (∑ ℓ : Fin x.m, if rnd ≤ ℓ then x.rLen ℓ else 0) := by
  rw [Finset.sum_boole]
  have : Finset.univ.filter (fun r : x.Rr => ∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false) =
      Fintype.piFinset (fun ℓ : Fin x.m => if ℓ < rnd then ({fun _ => false} : Finset (Qubits (x.rLen ℓ)))
        else Finset.univ) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h ℓ
      by_cases hl : ℓ < rnd
      · simp [hl, h ℓ hl]
      · simp [hl]
    · intro h ℓ hl
      have := h ℓ
      simpa [hl] using this
  rw [this, Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro ℓ _
  by_cases hl : ℓ < rnd
  · simp [hl, not_le.2 hl]
  · simp [hl, not_lt.1 hl]

theorem encState_sum (hE : x.E.IsEfficient) (hV : x.V.IsEfficient) (rnd : Fin x.m) (head prev : Bits)
    (hh : head.length = x.V.qLen x.lam rnd) (hp : (rnd : ℕ) = 0 ∨ prev.length = x.E.skLen x.lam) :
    ∑ y : x.RE, x.encState rnd head prev y * conj (x.encState rnd head prev y) = 1 := by
  set S := ∑ ℓ : Fin x.m, if rnd ≤ ℓ then x.rLen ℓ else 0 with hS
  set a : ℝ := (((Real.sqrt 2) ^ S)⁻¹ : ℝ) with ha
  have ha2 : a ^ 2 = ((2 : ℝ) ^ S)⁻¹ := by
    rw [ha, inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  let C : x.RE → Prop := fun p =>
    (∀ ℓ : Fin x.m, ℓ < rnd → p.1 ℓ = (fun _ => false) ∧ p.2 ℓ = (fun _ => false)) ∧
        (∀ ℓ : Fin x.m, rnd ≤ ℓ → toBits (p.2 ℓ) = x.msgAt rnd head prev p.1 ℓ)
  have h1 : ∀ y : x.RE, x.encState rnd head prev y * conj (x.encState rnd head prev y) =
      ((if C y then a ^ 2 else 0 : ℝ) : ℂ) := by
    intro y
    have : x.encState rnd head prev y = if C y then (a : ℂ) else 0 := rfl
    rw [this]
    by_cases hC : C y
    · simp [hC, ← Complex.ofReal_mul, sq]
    · simp [hC]
  simp only [h1]
  rw [← Complex.ofReal_sum]
  let e0 : x.Rr → x.Ee := fun r ℓ =>
    if ℓ < rnd then (fun _ => false) else ofBits (x.eLen ℓ) (x.msgAt rnd head prev r ℓ)
  have hC : ∀ r e, C (r, e) ↔ ((∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false) ∧ e = e0 r) := by
    intro r e
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun ℓ hl => (h1 ℓ hl).1, ?_⟩
      funext ℓ
      by_cases hl : ℓ < rnd
      · simp only [e0, hl, if_true]
        exact (h1 ℓ hl).2
      · simp only [e0, hl, if_false]
        apply toBits_injective
        rw [toBits_ofBits _ _ (msgAt_length x hE hV rnd head prev hh hp r ℓ)]
        exact h2 ℓ (not_lt.1 hl)
    · rintro ⟨h1, rfl⟩
      refine ⟨fun ℓ hl => ⟨h1 ℓ hl, by simp [e0, hl]⟩, fun ℓ hl => ?_⟩
      simp only [e0, not_lt.2 hl, if_false]
      exact toBits_ofBits _ _ (msgAt_length x hE hV rnd head prev hh hp r ℓ)
  have hsum : ∑ y : x.RE, (if C y then (1 : ℝ) else 0) = (2 : ℝ) ^ S := by
    rw [Fintype.sum_prod_type, ← card_part x rnd]
    apply Finset.sum_congr rfl
    intro r _
    simp only [hC]
    by_cases hD : ∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false
    · rw [if_pos hD]
      have : ∀ e : x.Ee, (if ((∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false) ∧ e = e0 r) then (1 : ℝ) else 0)
          = if e = e0 r then 1 else 0 := by
        intro e; split_ifs <;> simp_all
      rw [Finset.sum_congr rfl (fun e _ => this e), Finset.sum_ite_eq']
      simp
    · simp [hD]
  have : ∀ y : x.RE, (if C y then a ^ 2 else 0 : ℝ) = a ^ 2 * (if C y then 1 else 0) := by
    intro y; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum, hsum, ha2]
  have h2 : (2 : ℝ) ^ S ≠ 0 := by positivity
  rw [inv_mul_cancel₀ h2]
  simp

theorem projRE_proj (φ : EuclideanSpace ℂ x.RE) (h : ∑ y : x.RE, φ y * conj (φ y) = 1) :
    (x.projRE φ)ᴴ = x.projRE φ ∧ x.projRE φ * x.projRE φ = x.projRE φ := by
  constructor
  · ext s s'
    by_cases hs : s.1 = s'.1
    · simp [projRE, Matrix.conjTranspose_apply, hs, mul_comm]
    · simp [projRE, Matrix.conjTranspose_apply, hs, Ne.symm hs]
  · ext ⟨w, y⟩ ⟨w', y'⟩
    simp only [Matrix.mul_apply, projRE, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    by_cases hw : w = w'
    · subst hw
      rw [Finset.sum_eq_single w]
      · simp only [if_true]
        have : ∀ z : x.RE, φ y * conj (φ z) * (φ z * conj (φ y')) = φ y * conj (φ y') * (φ z * conj (φ z)) := by
          intro z; ring
        simp only [this, ← Finset.mul_sum, h, mul_one]
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro z _
        simp [Ne.symm hb]
      · simp
    · rw [if_neg hw]
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro z _
      by_cases h1 : w = b
      · subst h1; simp [hw]
      · simp [h1]

theorem epsQ_pos (hl : 1 ≤ x.lam) : 0 < x.epsQ ∧ x.epsQ < 1 := by
  unfold epsQ
  exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

theorem delta_pos (c : ℝ) (h : x.Standing c) (hl : 1 ≤ x.lam) : 0 < x.delta ∧ x.delta < 1 := by
  have hk : (1 : ℝ) ≤ x.k := by exact_mod_cast h.one_le.trans h.le_k
  have hm : (1 : ℝ) ≤ x.m := by exact_mod_cast h.rounds
  have hν := h.nu_pos
  have hνk := h.nu_le
  have hmu : 0 < x.mu := by unfold mu; positivity
  have hN : 1 ≤ x.N := by
    unfold N
    apply Nat.one_le_iff_ne_zero.2
    intro h0
    have := Nat.ceil_eq_zero.1 h0
    have h1 : (0 : ℝ) < 20 * (x.k : ℝ) * x.lam / x.ν := by
      have : (1 : ℝ) ≤ x.lam := by exact_mod_cast hl
      positivity
    linarith
  have hN' : (1 : ℝ) ≤ x.N := by exact_mod_cast hN
  have hmu1 : x.mu ≤ 1 / 10 := by
    unfold mu
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (by linarith : (0:ℝ) < x.k) (by linarith : (0:ℝ) < x.m)]
  constructor
  · unfold delta; positivity
  · unfold delta
    rw [div_lt_one (by positivity)]
    nlinarith

theorem rot_unitary (c : ℝ) (h : x.Standing c) (hl : 1 ≤ x.lam) (PB PA : Matrix x.Sp x.Sp ℂ)
    (hA : PAᴴ = PA ∧ PA * PA = PA) (hB : PBᴴ = PB ∧ PB * PB = PB) :
    (x.rot PB PA)ᴴ * x.rot PB PA = 1 := by
  obtain ⟨e1, e2⟩ := epsQ_pos x hl
  obtain ⟨d1, d2⟩ := delta_pos x c h hl
  have hg := (h.rotation _ _ e1 e2 d1 d2).1
  have : x.rot PB PA = flatten (programOp PA PB (x.prog x.epsQ x.delta)) := rfl
  rw [this]
  convert flatten_unitary _ (programOp_unitary PA PB hA hB _ hg)

theorem conjOp_inv (A ρ : Matrix x.Tp x.Tp ℂ) (h : Aᴴ * A = 1) : conjOp Aᴴ (conjOp A ρ) = ρ := by
  unfold conjOp
  rw [Matrix.conjTranspose_conjTranspose]
  calc Aᴴ * (A * ρ * Aᴴ) * A = (Aᴴ * A) * ρ * (Aᴴ * A) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [h]; simp


/-! ### Rank-one states -/

section rk
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `|u⟩⟨u|`. -/
def rk (u : EuclideanSpace ℂ ι) : Matrix ι ι ℂ := vecMulVec u.ofLp (star u.ofLp)

/-- `A u`. -/
noncomputable def ap (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (A *ᵥ u.ofLp)

lemma weight_rk (u : EuclideanSpace ℂ ι) : RedCtx.weight (rk u) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold RedCtx.weight rk Matrix.trace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma conjOp_rk (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    RedCtx.conjOp A (rk u) = rk (ap A u) := by
  unfold RedCtx.conjOp rk ap
  rw [mul_vecMulVec, vecMulVec_mul, WithLp.ofLp_toLp, star_mulVec]

lemma rk_psd (u : EuclideanSpace ℂ ι) : (rk u).PosSemidef := posSemidef_vecMulVec_self_star _

lemma conj_psd (A : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (h : ρ.PosSemidef) :
    (RedCtx.conjOp A ρ).PosSemidef := h.mul_mul_conjTranspose_same A

lemma weight_nonneg {ρ : Matrix ι ι ℂ} (h : ρ.PosSemidef) : 0 ≤ RedCtx.weight ρ :=
  (Complex.le_def.1 h.trace_nonneg).1

lemma weight_conj (A ρ : Matrix ι ι ℂ) :
    RedCtx.weight (RedCtx.conjOp A ρ) = (Aᴴ * A * ρ).trace.re := by
  unfold RedCtx.weight RedCtx.conjOp
  rw [Matrix.trace_mul_cycle]

lemma weight_unitary (A ρ : Matrix ι ι ℂ) (h : Aᴴ * A = 1) :
    RedCtx.weight (RedCtx.conjOp A ρ) = RedCtx.weight ρ := by
  rw [weight_conj, h, Matrix.one_mul]
  rfl

lemma weight_proj (P ρ : Matrix ι ι ℂ) (h1 : Pᴴ = P) (h2 : P * P = P) :
    RedCtx.weight (RedCtx.conjOp P ρ) + RedCtx.weight (RedCtx.conjOp (1 - P) ρ)
      = RedCtx.weight ρ := by
  have h3 : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, h1]
  have h4 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h2, sub_self, sub_zero]
  rw [weight_conj, weight_conj, h1, h2, h3, h4, ← Complex.add_re, ← trace_add, ← Matrix.add_mul,
    add_sub_cancel, Matrix.one_mul]
  rfl

lemma norm_ap_unitary (A : Matrix ι ι ℂ) (h : Aᴴ * A = 1) (u : EuclideanSpace ℂ ι) :
    ‖ap A u‖ = ‖u‖ := by
  have := weight_unitary A (rk u) h
  rw [conjOp_rk, weight_rk, weight_rk] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma norm_ap_proj (P : Matrix ι ι ℂ) (h1 : Pᴴ = P) (h2 : P * P = P) (u : EuclideanSpace ℂ ι) :
    ‖ap P u‖ ≤ ‖u‖ := by
  have := weight_proj P (rk u) h1 h2
  rw [conjOp_rk, conjOp_rk, weight_rk, weight_rk, weight_rk] at this
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  nlinarith [sq_nonneg ‖ap (1 - P) u‖]

lemma rk_polar (a c : EuclideanSpace ℂ ι) (t : ℝ) (ht : t ≠ 0) :
    rk a = ((1 : ℝ) : ℂ) • rk c + ((1 : ℝ) : ℂ) •
      ((((1 / 4 : ℝ)) : ℂ) • rk ((t : ℂ) • (a + c) + (t : ℂ)⁻¹ • (a - c)) +
        (((-(1 / 4) : ℝ)) : ℂ) • rk ((t : ℂ) • (a + c) - (t : ℂ)⁻¹ • (a - c))) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  ext i j
  simp only [rk, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, star_add, star_sub, star_mul', star_inv₀, RCLike.star_def,
    Complex.conj_ofReal, map_inv₀]
  push_cast
  field_simp
  ring

/-- A linear, positive, weight non-increasing map to classical laws contracts the distance of two
pure states. -/
lemma pure_dist {O : Type} [Fintype O] (T : Matrix ι ι ℂ → O → ℝ)
    (lin : ∀ (s t : ℝ) ρ σ, T ((s : ℂ) • ρ + (t : ℂ) • σ) = s • T ρ + t • T σ)
    (pos : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef →
      (∀ o, 0 ≤ T ρ o) ∧ ∑ o, T ρ o ≤ RedCtx.weight ρ)
    (a c : EuclideanSpace ℂ ι) :
    ∑ o, |T (rk c) o - T (rk a) o| ≤ ‖a + c‖ * ‖a - c‖ := by
  have hnn : 0 ≤ ‖a + c‖ * ‖a - c‖ := by positivity
  by_cases hD : a - c = 0
  · rw [sub_eq_zero] at hD
    simpa [hD] using hnn
  by_cases hS : a + c = 0
  · have : rk c = rk a := by
      have hc : c = -a := eq_neg_of_add_eq_zero_right hS
      subst hc
      ext i j
      simp [rk, vecMulVec_apply]
    simpa [this] using hnn
  have hS' : 0 < ‖a + c‖ := norm_pos_iff.2 hS
  have hD' : 0 < ‖a - c‖ := norm_pos_iff.2 hD
  set t : ℝ := Real.sqrt (‖a - c‖ / ‖a + c‖) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hD' hS')
  have ht2 : t ^ 2 = ‖a - c‖ / ‖a + c‖ := Real.sq_sqrt (by positivity)
  set u := (t : ℂ) • (a + c) + (t : ℂ)⁻¹ • (a - c) with hu
  set v := (t : ℂ) • (a + c) - (t : ℂ)⁻¹ • (a - c) with hv
  have key : T (rk a) = (1 : ℝ) • T (rk c) + (1 : ℝ) •
      ((1 / 4 : ℝ) • T (rk u) + (-(1 / 4) : ℝ) • T (rk v)) := by
    conv_lhs => rw [rk_polar a c t ht0.ne']
    rw [lin, lin]
  have hpu := pos _ (rk_psd u)
  have hpv := pos _ (rk_psd v)
  rw [weight_rk] at hpu hpv
  have step : ∀ o, |T (rk c) o - T (rk a) o| ≤ (1 / 4) * (T (rk u) o + T (rk v) o) := by
    intro o
    have h := congrFun key o
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have h1 := hpu.1 o
    have h2 := hpv.1 o
    rw [abs_le]
    constructor <;> linarith
  have hpar : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 2 * (t ^ 2 * ‖a + c‖ ^ 2 + (t ^ 2)⁻¹ * ‖a - c‖ ^ 2) := by
    have := parallelogram_law_with_norm ℂ ((t : ℂ) • (a + c)) ((t : ℂ)⁻¹ • (a - c))
    rw [← hu, ← hv] at this
    simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at this
    rw [this]
    rw [← inv_pow]
    ring
  calc ∑ o, |T (rk c) o - T (rk a) o|
      ≤ ∑ o, (1 / 4) * (T (rk u) o + T (rk v) o) := Finset.sum_le_sum fun o _ => step o
    _ = (1 / 4) * (∑ o, T (rk u) o + ∑ o, T (rk v) o) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1 / 4) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        have := hpu.2
        have := hpv.2
        linarith
    _ = ‖a + c‖ * ‖a - c‖ := by
        rw [hpar, ht2]
        field_simp
        ring

end rk

/-! ### The tail of the hybrids is a quantum instrument -/

variable (x : RedCtx)

lemma weight_lin {ι : Type} [Fintype ι] (s t : ℝ) (ρ σ : Matrix ι ι ℂ) :
    RedCtx.weight ((s : ℂ) • ρ + (t : ℂ) • σ)
      = s * RedCtx.weight ρ + t * RedCtx.weight σ := by
  simp [RedCtx.weight, trace_add, trace_smul, Complex.mul_re]

lemma conj_lin {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (s t : ℂ) (ρ σ : Matrix ι ι ℂ) :
    RedCtx.conjOp A (s • ρ + t • σ) = s • RedCtx.conjOp A ρ + t • RedCtx.conjOp A σ := by
  simp [RedCtx.conjOp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma discard_lin (s t : ℂ) (ρ σ : Matrix x.Tp x.Tp ℂ) :
    x.discardRE (s • ρ + t • σ) = s • x.discardRE ρ + t • x.discardRE σ := by
  ext a b
  simp [RedCtx.discardRE, Finset.sum_add_distrib, Finset.mul_sum]

lemma append_lin (s t : ℂ) (ρ σ : Matrix x.WO x.WO ℂ) (φ : EuclideanSpace ℂ x.RE) :
    x.appendRE (s • ρ + t • σ) φ = s • x.appendRE ρ φ + t • x.appendRE σ φ := by
  ext a b
  simp [RedCtx.appendRE]
  ring

lemma abort_lin (s t a b : ℝ) :
    x.abortLaw (s * a + t * b) = s • x.abortLaw a + t • x.abortLaw b := by
  funext o
  cases o <;> simp [RedCtx.abortLaw, Pi.single_apply]

lemma single_lin (o0 : x.Out) (s t a b : ℝ) :
    (Pi.single (some o0) (s * a + t * b) : x.Law)
      = s • Pi.single (some o0) a + t • Pi.single (some o0) b := by
  funext o
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

lemma tail_lin (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (f : ℕ) :
    ∀ (rnd : Fin x.m) (acc : x.Partial) (ans : List Bits) (s t : ℝ) (ρ σ : Matrix x.Tp x.Tp ℂ),
      x.tail rq rv f rnd acc ans ((s : ℂ) • ρ + (t : ℂ) • σ)
        = s • x.tail rq rv f rnd acc ans ρ + t • x.tail rq rv f rnd acc ans σ := by
  induction f with
  | zero => intro _ _ _ s t _ _; simp [RedCtx.tail]
  | succ f ih =>
    intro rnd acc ans s t ρ σ
    simp only [RedCtx.tail]
    simp only [conj_lin, weight_lin, abort_lin]
    rw [smul_add, smul_add, add_add_add_comm]
    congr 1
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · simp only [discard_lin, append_lin, conj_lin, ih]
      module
    · exact single_lin x _ _ _ _ _

lemma lift_mul (A B : Matrix x.Sp x.Sp ℂ) : x.lift (A * B) = x.lift A * x.lift B := by
  ext ⟨a, i⟩ ⟨b, j⟩
  change (if i = j then (A * B) a b else 0)
    = ∑ q : x.Sp × Fin 2, (if i = q.2 then A a q.1 else 0) * (if q.2 = j then B q.1 b else 0)
  rw [Fintype.sum_prod_type]
  by_cases h : i = j
  · subst h
    simp [Matrix.mul_apply]
  · simp [h]

lemma lift_one : x.lift 1 = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [RedCtx.lift, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma lift_star (A : Matrix x.Sp x.Sp ℂ) : (x.lift A)ᴴ = x.lift Aᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [RedCtx.lift, Matrix.of_apply, conjTranspose_apply, apply_ite star, star_zero,
    @eq_comm _ j i]

lemma lift_sum {κ : Type} (s : Finset κ) (A : κ → Matrix x.Sp x.Sp ℂ) :
    x.lift (∑ k ∈ s, A k) = ∑ k ∈ s, x.lift (A k) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [RedCtx.lift, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

lemma lift_proj (P : Matrix x.Sp x.Sp ℂ) (h : Pᴴ = P ∧ P * P = P) :
    (x.lift P)ᴴ = x.lift P ∧ x.lift P * x.lift P = x.lift P := by
  rw [lift_star, ← lift_mul, h.1, h.2]
  exact ⟨rfl, rfl⟩

lemma lift_unitary (P : Matrix x.Sp x.Sp ℂ) (h : Pᴴ * P = 1) :
    (x.lift P)ᴴ * x.lift P = 1 := by
  rw [lift_star, ← lift_mul, h, lift_one]

lemma meas_sum (rnd : Fin x.m) :
    ∑ a : Qubits (x.rLen rnd), ∑ b : Qubits (x.eLen rnd), ∑ c : Qubits (x.B.outLen rnd),
      (x.measOp rnd a b c)ᴴ * x.measOp rnd a b c = 1 := by
  set reset : x.Sp → x.Sp := fun s => (s.1, (Function.update s.2.1 rnd (fun _ => false),
          Function.update s.2.2 rnd (fun _ => false))) with hreset
  set C : Qubits (x.rLen rnd) → Qubits (x.eLen rnd) → Qubits (x.B.outLen rnd) → x.Sp → Prop :=
    fun a b c s => s.2.1 rnd = a ∧ s.2.2 rnd = b ∧ x.zAt s.1 rnd = toBits c with hC
  have hM : ∀ a b c s' s, x.measOp rnd a b c s' s = if C a b c s ∧ s' = reset s then 1 else 0 := by
    intro a b c s' s
    simp only [RedCtx.measOp, Matrix.of_apply, hC, hreset, and_assoc]
  have inj : ∀ a b c s t, C a b c s → C a b c t → reset s = reset t → s = t := by
    intro a b c s t hs ht h
    obtain ⟨w, r, e⟩ := s
    obtain ⟨w', r', e'⟩ := t
    simp only [hreset, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have key : ∀ {β : Fin x.m → Type} (f g : (i : Fin x.m) → β i) (z : β rnd),
        Function.update f rnd z = Function.update g rnd z → f rnd = g rnd → f = g := by
      intro β f g z hu hr
      funext i
      by_cases hi : i = rnd
      · subst hi; exact hr
      · have := congrFun hu i
        simpa [Function.update_of_ne hi] using this
    have e1 : r = r' := key r r' _ h2 (hs.1.trans ht.1.symm)
    have e2 : e = e' := key e e' _ h3 (hs.2.1.trans ht.2.1.symm)
    rw [h1, e1, e2]
  have entry : ∀ a b c s t, ((x.measOp rnd a b c)ᴴ * x.measOp rnd a b c) s t
      = if s = t ∧ C a b c s then 1 else 0 := by
    intro a b c s t
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, hM]
    rw [Finset.sum_eq_single (reset s)]
    · by_cases hs : C a b c s
      · by_cases hst : s = t
        · subst hst; simp [hs]
        · have : ¬ (C a b c t ∧ reset s = reset t) := fun h => hst (inj a b c s t hs h.1 h.2)
          simp [hs, hst, this]
      · simp [hs]
    · intro y _ hy
      simp [hy]
    · simp
  ext s t
  simp only [Matrix.sum_apply, entry]
  rw [Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    simp only [true_and, if_true]
    have hlen : (x.zAt s.1 rnd).length = x.B.outLen rnd := by
      simp [RedCtx.zAt, Strategy.outLen]
    have hc : ∀ c : Qubits (x.B.outLen rnd), x.zAt s.1 rnd = toBits c ↔
        c = ofBits (x.B.outLen rnd) (x.zAt s.1 rnd) := by
      intro c
      constructor
      · intro h
        apply toBits_injective
        rw [toBits_ofBits _ _ hlen, h]
      · rintro rfl
        rw [toBits_ofBits _ _ hlen]
    simp only [hC, hc, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.sum_const_zero, Finset.mem_univ, if_true]
  · simp [hst]

lemma weight_meas (rnd : Fin x.m) (σ : Matrix x.Tp x.Tp ℂ) :
    ∑ a : Qubits (x.rLen rnd), ∑ b : Qubits (x.eLen rnd), ∑ c : Qubits (x.B.outLen rnd),
      RedCtx.weight (RedCtx.conjOp (x.lift (x.measOp rnd a b c)) σ) = RedCtx.weight σ := by
  simp only [weight_conj, lift_star, ← lift_mul, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul,
    ← lift_sum]
  rw [meas_sum, lift_one, Matrix.one_mul]
  rfl

lemma discard_psd {ρ : Matrix x.Tp x.Tp ℂ} (h : ρ.PosSemidef) : (x.discardRE ρ).PosSemidef := by
  have : x.discardRE ρ = ∑ y : x.RE, ρ.submatrix (fun a : x.WO => ((a.1, y), a.2))
      (fun a : x.WO => ((a.1, y), a.2)) := by
    ext a b
    simp [RedCtx.discardRE, Matrix.sum_apply]
  rw [this]
  exact posSemidef_sum _ fun y _ => h.submatrix _

lemma append_psd {σ : Matrix x.WO x.WO ℂ} (h : σ.PosSemidef) (φ : EuclideanSpace ℂ x.RE) :
    (x.appendRE σ φ).PosSemidef := by
  set M : Matrix x.Tp x.WO ℂ := Matrix.of fun p a => if a = (p.1.1, p.2) then φ p.1.2 else 0 with hM
  have : x.appendRE σ φ = M * σ * Mᴴ := by
    ext p q
    simp only [RedCtx.appendRE, hM, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply,
      apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, RCLike.star_def]
    ring
  rw [this]
  exact h.mul_mul_conjTranspose_same M

lemma sum_split (F : x.Tp → ℂ) :
    ∑ p : x.Tp, F p = ∑ a : x.WO, ∑ y : x.RE, F ((a.1, y), a.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]

lemma weight_discard (ρ : Matrix x.Tp x.Tp ℂ) :
    RedCtx.weight (x.discardRE ρ) = RedCtx.weight ρ := by
  unfold RedCtx.weight
  congr 1
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  rw [sum_split x (fun p => ρ p p)]
  rfl

lemma weight_append (σ : Matrix x.WO x.WO ℂ) (φ : EuclideanSpace ℂ x.RE)
    (hφ : ∑ y, φ y * conj (φ y) = 1) :
    RedCtx.weight (x.appendRE σ φ) = RedCtx.weight σ := by
  unfold RedCtx.weight
  congr 1
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  rw [sum_split x (fun p => x.appendRE σ φ p p)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∀ y : x.RE, x.appendRE σ φ ((a.1, y), a.2) ((a.1, y), a.2)
      = σ a a * (φ y * conj (φ y)) := by
    intro y
    simp only [RedCtx.appendRE, Matrix.of_apply, Prod.mk.eta]
    ring
  simp only [this, ← Finset.mul_sum, hφ, mul_one]

lemma sum_abort (w : ℝ) : ∑ o, x.abortLaw w o = w := by
  simp [RedCtx.abortLaw]

lemma abort_nonneg (w : ℝ) (hw : 0 ≤ w) (o) : 0 ≤ x.abortLaw w o := by
  simp only [RedCtx.abortLaw, Pi.single_apply]
  split_ifs <;> simp [hw]

lemma tail_pos (c0 : ℝ) (h : x.Standing c0) (hl : 1 ≤ x.lam) (rq : Qubits (x.V.coins x.lam))
    (rv : x.RVer) (f : ℕ) :
    ∀ (rnd : Fin x.m) (acc : x.Partial) (ans : List Bits) (ρ : Matrix x.Tp x.Tp ℂ),
      ρ.PosSemidef → (∀ o, 0 ≤ x.tail rq rv f rnd acc ans ρ o) ∧
        ∑ o, x.tail rq rv f rnd acc ans ρ o ≤ RedCtx.weight ρ := by
  induction f with
  | zero =>
    intro _ _ _ ρ hρ
    simp [RedCtx.tail, weight_nonneg hρ]
  | succ f ih =>
    intro rnd acc ans ρ hρ
    set Q := x.lift (x.piAcc rv rnd) with hQ
    have hQp := lift_proj x _ (piAcc_proj x h.normal rv rnd)
    have hU := lift_unitary x _ (uVer_unitary x h.normal rv rnd)
    set σ := RedCtx.conjOp (x.lift (x.uVer rv rnd)) (RedCtx.conjOp Q ρ) with hσ
    have hσp : σ.PosSemidef := conj_psd _ (conj_psd _ hρ)
    have htot : RedCtx.weight (RedCtx.conjOp (1 - Q) ρ) + RedCtx.weight σ = RedCtx.weight ρ := by
      rw [hσ, weight_unitary _ _ hU, add_comm]
      exact weight_proj _ _ hQp.1 hQp.2
    have h1 : 0 ≤ RedCtx.weight (RedCtx.conjOp (1 - Q) ρ) := weight_nonneg (conj_psd _ hρ)
    simp only [RedCtx.tail, ← hQ, ← hσ]
    have main : ∀ (a : Qubits (x.rLen rnd)) (b : Qubits (x.eLen rnd))
        (c : Qubits (x.B.outLen rnd)),
        let ρc := RedCtx.conjOp (x.lift (x.measOp rnd a b c)) σ
        let acc' : x.Partial := (Function.update acc.1 rnd a, Function.update acc.2.1 rnd b,
          Function.update acc.2.2 rnd c)
        let sk := x.skOf (toBits a)
        let ans' := ans ++ [x.E.dec x.lam sk (coordMsg 0 (toBits c))]
        let L : x.Law := if h : (rnd : ℕ) + 1 < x.m then
            let nxt : Fin x.m := ⟨(rnd : ℕ) + 1, h⟩
            let ρd := RedCtx.conjOp (x.rot (x.projRE (x.encZero nxt sk)) (x.piAcc rv nxt)) ρc
            let Pl := x.lift (x.projRE (x.encZero nxt sk))
            let φ := x.encState nxt (x.V.query x.lam (toBits rq) nxt ans') sk
            x.abortLaw (RedCtx.weight (RedCtx.conjOp (1 - Pl) ρd)) +
              x.tail rq rv f nxt acc' ans'
                (RedCtx.conjOp (x.rot (x.projRE φ) (x.piAcc rv nxt))ᴴ
                  (x.appendRE (x.discardRE (RedCtx.conjOp Pl ρd)) φ))
          else
            Pi.single (some (rq, rv, acc'.1, acc'.2.1, acc'.2.2)) (RedCtx.weight ρc)
        (∀ o, 0 ≤ L o) ∧ ∑ o, L o ≤ RedCtx.weight ρc := by
      intro a b c ρc acc' sk ans' L
      have hρc : ρc.PosSemidef := conj_psd _ hσp
      by_cases hn : (rnd : ℕ) + 1 < x.m
      · simp only [L, dif_pos hn]
        set nxt : Fin x.m := ⟨(rnd : ℕ) + 1, hn⟩ with hnxt
        have hsk : sk.length = x.E.skLen x.lam := (h.scheme.2.2.2.2.1 _ _).2
        have hz : ∑ y, (x.encZero nxt sk) y * conj ((x.encZero nxt sk) y) = 1 :=
          encState_sum x h.scheme h.verifier nxt _ sk (zeros_length _) (Or.inr hsk)
        set φ := x.encState nxt (x.V.query x.lam (toBits rq) nxt ans') sk with hφdef
        have hφ : ∑ y, φ y * conj (φ y) = 1 :=
          encState_sum x h.scheme h.verifier nxt _ sk (h.verifier.2.2.2.1 _ _ _ _) (Or.inr hsk)
        have hPA := piAcc_proj x h.normal rv nxt
        have hPz := projRE_proj x _ hz
        have hR := rot_unitary x c0 h hl _ _ hPA hPz
        have hR' := rot_unitary x c0 h hl _ _ hPA (projRE_proj x _ hφ)
        set ρd := RedCtx.conjOp (x.rot (x.projRE (x.encZero nxt sk)) (x.piAcc rv nxt)) ρc with hρd
        have hρdp : ρd.PosSemidef := conj_psd _ hρc
        set Pl := x.lift (x.projRE (x.encZero nxt sk)) with hPl
        have hPlp := lift_proj x _ hPz
        have hnext : (RedCtx.conjOp (x.rot (x.projRE φ) (x.piAcc rv nxt))ᴴ
            (x.appendRE (x.discardRE (RedCtx.conjOp Pl ρd)) φ)).PosSemidef :=
          conj_psd _ (append_psd x (discard_psd x (conj_psd _ hρdp)) φ)
        have hw : RedCtx.weight (RedCtx.conjOp (x.rot (x.projRE φ) (x.piAcc rv nxt))ᴴ
            (x.appendRE (x.discardRE (RedCtx.conjOp Pl ρd)) φ))
            = RedCtx.weight (RedCtx.conjOp Pl ρd) := by
          rw [weight_unitary, weight_append x _ _ hφ, weight_discard]
          rw [conjTranspose_conjTranspose]
          exact mul_eq_one_comm.1 hR'
        obtain ⟨p1, p2⟩ := ih nxt acc' ans' _ hnext
        have ha := weight_nonneg (conj_psd (1 - Pl) hρdp)
        refine ⟨fun o => add_nonneg (abort_nonneg x _ ha o) (p1 o), ?_⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib, sum_abort]
        rw [hw] at p2
        have e1 : RedCtx.weight (RedCtx.conjOp Pl ρd) + RedCtx.weight (RedCtx.conjOp (1 - Pl) ρd)
            = RedCtx.weight ρd := weight_proj _ _ hPlp.1 hPlp.2
        have e2 : RedCtx.weight ρd = RedCtx.weight ρc := weight_unitary _ _ hR
        linarith
      · simp only [L, dif_neg hn]
        have hw := weight_nonneg hρc
        refine ⟨fun o => ?_, by simp⟩
        simp only [Pi.single_apply]
        split_ifs <;> simp [hw]
    constructor
    · intro o
      rw [Pi.add_apply]
      refine add_nonneg (abort_nonneg x _ h1 o) ?_
      simp only [Finset.sum_apply]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => (main a b c).1 o
    · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_abort]
      rw [← htot]
      refine add_le_add le_rfl ?_
      rw [← weight_meas x rnd σ]
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun c _ => (main a b c).2

/-! ### The rotation error -/

section abstract
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

open scoped InnerProductSpace

lemma jordan_sum (PA : H →L[ℂ] H) {κ : Type} [Fintype κ] (S : κ → Submodule ℂ H)
    (horth : ∀ i j, i ≠ j → S i ⟂ S j) (htot : iSup S = ⊤) (v : κ → H) (hv : ∀ j, v j ∈ S j)
    (hact : ∀ j, ∀ y ∈ S j, PA y = ⟪v j, y⟫_ℂ • v j) (y : H) :
    PA y = ∑ j, ⟪v j, y⟫_ℂ • v j := by
  have hy : y ∈ iSup S := by rw [htot]; trivial
  induction hy using Submodule.iSup_induction' with
  | mem i z hz =>
    rw [Finset.sum_eq_single i]
    · exact hact i z hz
    · intro k _ hk
      have : ⟪v k, z⟫_ℂ = 0 :=
        Submodule.isOrtho_iff_inner_eq.1 (horth k i hk) _ (hv k) _ hz
      rw [this, zero_smul]
    · simp
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, ha, hb, inner_add_right, add_smul, Finset.sum_add_distrib]

lemma rot_error (PA PB : H →L[ℂ] H) (hA : IsHermitianProjector PA) (hB : IsHermitianProjector PB)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (U : H →L[ℂ] H)
    (hU : ∀ J : JordanDecomposition PA PB, IsRotationUnitary J ε δ U)
    (ψ : H) (hψ : ‖ψ‖ = 1) (hmem : PB ψ = ψ) :
    ‖U (PA ψ) - PB (U (PA ψ))‖ ^ 2 ≤ δ ^ 2 + 2 * ε := by
  obtain ⟨J⟩ := lemma_3_8 PA PB hA hB
  have hrot := hU J
  have hv : ∀ j, J.v j ∈ J.S j := fun j => by
    rw [J.span_v j]; exact Submodule.subset_span (by simp)
  have hw : ∀ j, J.w j ∈ J.S j := fun j => by
    rw [J.span_w j]; exact Submodule.subset_span (by simp)
  have sumA := jordan_sum PA J.S J.orthogonal J.total J.v hv J.act_A
  have sumB := jordan_sum PB J.S J.orthogonal J.total J.w hw J.act_B
  have normv : ∀ j, ‖J.v j‖ = 1 ∨ J.v j = 0 := by
    intro j
    rcases J.dim j with h1 | h2
    · rcases (J.one_dim j h1).1 with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · exact Or.inl (J.two_dim j h2).1
  set p : ℝ := ‖PA ψ‖ ^ 2 with hp
  by_cases hp0 : PA ψ = 0
  · rw [hp0]
    simp only [map_zero, sub_self, norm_zero]
    nlinarith [sq_nonneg δ]
  have hn : 0 < ‖PA ψ‖ := norm_pos_iff.2 hp0
  have hp_pos : 0 < p := by positivity
  have hAA : ∀ y, PA (PA y) = PA y := fun y => by
    have := congrArg (fun T : H →L[ℂ] H => T y) hA.2.eq
    simpa using this
  set υ : H := ((‖PA ψ‖ : ℂ))⁻¹ • PA ψ with hυ
  have hυ1 : ‖υ‖ = 1 := by
    rw [hυ, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
      inv_mul_cancel₀ hn.ne']
  have hυA : PA υ = υ := by rw [hυ, map_smul, hAA]
  have hA_sym : ∀ y z : H, ⟪PA y, z⟫_ℂ = ⟪y, PA z⟫_ℂ := fun y z => hA.1.isSymmetric y z
  have hB_sym : ∀ y z : H, ⟪PB y, z⟫_ℂ = ⟪y, PB z⟫_ℂ := fun y z => hB.1.isSymmetric y z
  have hinner : ∀ j, ⟪J.v j, PA ψ⟫_ℂ = (J.sv j : ℂ) * ⟪J.w j, ψ⟫_ℂ := by
    intro j
    have h1 : PA (J.v j) = J.v j := by
      rw [J.act_A j _ (hv j)]
      rcases normv j with h | h
      · rw [inner_self_eq_norm_sq_to_K, h]; simp
      · simp [h]
    have h2 : PB (J.v j) = (J.sv j : ℂ) • J.w j := by
      rw [J.act_B j _ (hv j), J.overlap]
    rw [← hA_sym, h1]
    conv_lhs => rw [← hmem]
    rw [← hB_sym, h2, inner_smul_left, Complex.conj_ofReal]
  have hbessel : ∑ j, ‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 = 1 := by
    have h1 : ⟪ψ, ψ⟫_ℂ = ∑ j, ((‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => arg 3; rw [← hmem, sumB ψ]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, ← inner_conj_symm ψ (J.w j), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [inner_self_eq_norm_sq_to_K, hψ, ← Complex.ofReal_sum] at h1
    have h2 : ((1 : ℝ) : ℂ) = ((∑ j, ‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h1]; simp
    exact (Complex.ofReal_injective h2).symm
  set α : J.idx → ℂ := fun j => ⟪J.v j, υ⟫_ℂ with hα
  have hαsum : υ = ∑ j, α j • J.v j := by
    conv_lhs => rw [← hυA, sumA υ]
  have hlow : ∑ j, (if J.sv j < δ then ‖α j‖ ^ 2 else 0) ≤ δ ^ 2 / p := by
    have : ∀ j, (if J.sv j < δ then ‖α j‖ ^ 2 else 0) ≤ δ ^ 2 / p * ‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 := by
      intro j
      split_ifs with hs
      · have e : ‖α j‖ ^ 2 = J.sv j ^ 2 / p * ‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 := by
          simp only [hα, hυ]
          rw [inner_smul_right, hinner, norm_mul, norm_mul, norm_inv, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn,
            abs_of_nonneg (J.sv_nonneg j), hp]
          field_simp
        rw [e]
        have := J.sv_nonneg j
        gcongr
      · positivity
    refine (Finset.sum_le_sum fun j _ => this j).trans ?_
    rw [← Finset.mul_sum, hbessel, mul_one]
  have key := corollary_3_10 PA PB hA hB J ε δ (δ ^ 2 / p) hε0 hε1 hδ0 hδ1 U hrot υ hυ1 hυA α
    hαsum hlow
  have hPA : PA ψ = (‖PA ψ‖ : ℂ) • υ := by
    rw [hυ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  have hp1 : p ≤ 1 := by
    have : ‖PA ψ‖ ≤ 1 := by
      have h1 : ‖PA ψ‖ ^ 2 ≤ ‖PA ψ‖ * ‖ψ‖ := by
        have : ⟪PA ψ, PA ψ⟫_ℂ = ⟪PA ψ, ψ⟫_ℂ := by rw [hA_sym, hAA, ← hA_sym]
        have h2 := norm_inner_le_norm (𝕜 := ℂ) (PA ψ) ψ
        rw [← this, inner_self_eq_norm_sq_to_K] at h2
        simpa using h2
      rw [hψ, mul_one] at h1
      nlinarith
    rw [hp]
    nlinarith
  have hscale : ‖U (PA ψ) - PB (U (PA ψ))‖ ^ 2 = p * ‖U υ - PB (U υ)‖ ^ 2 := by
    have hh : U (PA ψ) = (‖PA ψ‖ : ℂ) • U υ := by rw [← map_smul, ← hPA]
    rw [hh, PB.map_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hn, mul_pow]
  rw [hscale]
  calc p * ‖U υ - PB (U υ)‖ ^ 2 ≤ p * (δ ^ 2 / p + 2 * ε) :=
        mul_le_mul_of_nonneg_left key hp_pos.le
    _ = δ ^ 2 + p * (2 * ε) := by field_simp
    _ ≤ δ ^ 2 + 2 * ε := by nlinarith

end abstract

/-! ### One attempt -/

/-- `u ⊗ |0⟩_O`. -/
noncomputable def emb (u : EuclideanSpace ℂ x.Sp) : EuclideanSpace ℂ x.Tp :=
  WithLp.toLp 2 fun p => if p.2 = 0 then u p.1 else 0

lemma norm_emb (u : EuclideanSpace ℂ x.Sp) : ‖emb x u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [emb, Fin.sum_univ_two]

lemma emb_sub (u v : EuclideanSpace ℂ x.Sp) : emb x (u - v) = emb x u - emb x v := by
  ext p
  simp only [emb, PiLp.sub_apply]
  split_ifs <;> simp

lemma lift_emb (A : Matrix x.Sp x.Sp ℂ) (u : EuclideanSpace ℂ x.Sp) :
    ap (x.lift A) (emb x u) = emb x (ap A u) := by
  ext ⟨s, o⟩
  simp only [ap, emb, Matrix.mulVec, dotProduct, RedCtx.lift, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  fin_cases o <;> simp

lemma rot_emb (PB PA : Matrix x.Sp x.Sp ℂ)
    (h10 : programOp PA PB (x.prog x.epsQ x.delta) 1 0 = 0) (u : EuclideanSpace ℂ x.Sp) :
    ap (x.rot PB PA) (emb x u)
      = emb x (ap (programOp PA PB (x.prog x.epsQ x.delta) 0 0) u) := by
  ext ⟨s, o⟩
  simp only [ap, emb, Matrix.mulVec, dotProduct, RedCtx.rot, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  fin_cases o <;> simp [h10]

lemma programOp_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (PA PB : A) (p : RotationProgram) (i j : Fin 2) :
    programOp (f PA) (f PB) p i j = f (programOp PA PB p i j) := by
  have hi : ∀ q : RotationInstr, instrOp (f PA) (f PB) q = f.mapMatrix (instrOp PA PB q) := by
    intro q
    cases q with
    | callA =>
      ext a b
      fin_cases a <;> fin_cases b <;> simp [instrOp, cNot]
    | callB =>
      ext a b
      fin_cases a <;> fin_cases b <;> simp [instrOp, cNot]
    | gate g =>
      ext a b
      simp [instrOp]
  have : programOp (f PA) (f PB) p = f.mapMatrix (programOp PA PB p) := by
    unfold programOp
    rw [map_list_prod, List.map_reverse, List.map_map]
    congr 2
    exact List.map_congr_left fun q _ => hi q
  rw [this]
  rfl

lemma error_bound (c : ℝ) (h : x.Standing c) (hl : 1 ≤ x.lam) (PA PB : Matrix x.Sp x.Sp ℂ)
    (hA : PAᴴ = PA ∧ PA * PA = PA) (hB : PBᴴ = PB ∧ PB * PB = PB)
    (ψ : EuclideanSpace ℂ x.Sp) (hψ : ‖ψ‖ = 1) (hmem : ap PB ψ = ψ) :
    ‖ap (x.rot PB PA) (emb x (ap PA ψ))
        - ap (x.lift PB) (ap (x.rot PB PA) (emb x (ap PA ψ)))‖ ^ 2
      ≤ x.delta ^ 2 + 2 * x.epsQ := by
  obtain ⟨e1, e2⟩ := epsQ_pos x hl
  obtain ⟨d1, d2⟩ := delta_pos x c h hl
  have hrot := (h.rotation _ _ e1 e2 d1 d2).2.2.2.2
  let f := Matrix.toEuclideanCLM (n := x.Sp) (𝕜 := ℂ)
  let g : Matrix x.Sp x.Sp ℂ →ₐ[ℂ] (EuclideanSpace ℂ x.Sp →L[ℂ] EuclideanSpace ℂ x.Sp) :=
    f.toAlgEquiv.toAlgHom
  have gf : ∀ A, g A = f A := fun _ => rfl
  have hproj : ∀ P : Matrix x.Sp x.Sp ℂ, Pᴴ = P ∧ P * P = P → IsHermitianProjector (f P) := by
    intro P hP
    refine ⟨?_, ?_⟩
    · show star (f P) = f P
      rw [← map_star, star_eq_conjTranspose, hP.1]
    · show f P * f P = f P
      rw [← map_mul, hP.2]
  have hr := hrot (EuclideanSpace ℂ x.Sp) (f PA) (f PB) (hproj _ hA) (hproj _ hB)
  have h10 : programOp PA PB (x.prog x.epsQ x.delta) 1 0 = 0 := by
    have := hr.1
    rw [← gf, ← gf, programOp_map g] at this
    exact f.injective (this.trans (map_zero f).symm)
  have hU : f (programOp PA PB (x.prog x.epsQ x.delta) 0 0)
      = programOp (f PA) (f PB) (x.prog x.epsQ x.delta) 0 0 := by
    rw [← gf, ← gf, ← gf, programOp_map g]
  rw [rot_emb x PB PA h10, lift_emb, ← emb_sub, norm_emb]
  have hfap : ∀ (A : Matrix x.Sp x.Sp ℂ) (u), ap A u = f A u := fun _ _ => rfl
  simp only [hfap]
  rw [hU]
  exact rot_error (f PA) (f PB) (hproj _ hA) (hproj _ hB) x.epsQ x.delta e1 e2 d1 d2 _
    (fun J => hr.2.2 J) ψ hψ (by rw [← hfap]; exact hmem)


/-! ### Averages and negligible functions -/

lemma avg_bound {κ O : Type} [Fintype κ] [Fintype O] (F G : κ → O → ℝ) (B : ℝ)
    (hne : (Fintype.card κ : ℝ) ≠ 0) (h : ∀ k, ∑ o, |F k o - G k o| ≤ B) :
    ∑ o, |(((Fintype.card κ : ℝ))⁻¹ • ∑ k, F k) o - (((Fintype.card κ : ℝ))⁻¹ • ∑ k, G k) o|
      ≤ B := by
  have hc : (0 : ℝ) ≤ ((Fintype.card κ : ℝ))⁻¹ := by positivity
  calc ∑ o, |(((Fintype.card κ : ℝ))⁻¹ • ∑ k, F k) o - (((Fintype.card κ : ℝ))⁻¹ • ∑ k, G k) o|
      ≤ ∑ o, ((Fintype.card κ : ℝ))⁻¹ * ∑ k, |F k o - G k o| := by
        refine Finset.sum_le_sum fun o _ => ?_
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
    _ = ((Fintype.card κ : ℝ))⁻¹ * ∑ k, ∑ o, |F k o - G k o| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((Fintype.card κ : ℝ))⁻¹ * ∑ _k : κ, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h k) hc
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul]

lemma negl_of_poly (μ : ℕ → ℝ) (P : Polynomial ℕ)
    (h : ∀ n, 0 ≤ μ n ∧ μ n ≤ 3 * ((P.eval n : ℕ) : ℝ) * Real.sqrt (1 / 2) ^ n) : Negligible μ := by
  refine ⟨fun n => (h n).1, fun c => ?_⟩
  set r := Real.sqrt (1 / 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr1 : r < 1 := by
    rw [hr, Real.sqrt_lt' one_pos]; norm_num
  set D := P.natDegree
  set C : ℝ := ((P.eval 1 : ℕ) : ℝ) with hC
  have hpoly : ∀ n, ((P.eval n : ℕ) : ℝ) ≤ C * ((n : ℝ) + 1) ^ D := by
    intro n
    have : P.eval n ≤ P.eval 1 * (n + 1) ^ D := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [one_pow, mul_one]
      have hi' : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      exact Nat.mul_le_mul le_rfl ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) hi'))
    rw [hC]
    exact_mod_cast this
  have lim : Filter.Tendsto (fun n : ℕ => 3 * C / r * ((((n + 1 : ℕ) : ℝ)) ^ (D + c) * r ^ (n + 1)))
      Filter.atTop (nhds (3 * C / r * 0)) :=
    ((tendsto_pow_const_mul_const_pow_of_lt_one (D + c) hr0.le hr1).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul _
  rw [mul_zero] at lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (lim.eventually_lt_const one_pos)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have e : 3 * C / r * ((((n + 1 : ℕ) : ℝ)) ^ (D + c) * r ^ (n + 1))
      = (3 * (C * ((n : ℝ) + 1) ^ D) * r ^ n) * ((n : ℝ) + 1) ^ c := by
    push_cast
    rw [pow_add, pow_succ r]
    field_simp
  rw [e] at h1
  rw [lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1
  refine (h n).2.trans ?_
  gcongr
  exact hpoly n

/-! ### All attempts -/

end TightPQRepetition.Main.Dev.L56

namespace TightPQRepetition.Main
open QAlgorithms

end TightPQRepetition.Main
end

section
set_option autoImplicit false

/-! The quantum part of Lemma 5.4: the two hybrids are close if every single attempt is. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.L56
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Linear positive maps contract the trace norm -/

lemma trace_cfc_re {α : Type} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace.re = ∑ k, f (hA.eigenvalues k) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ => by simp

lemma traceNorm_herm {α : Type} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    WildeQIT.traceNorm A = ∑ k, |hA.eigenvalues k| := by
  have hsa : IsSelfAdjoint A := hA
  have h2 : Aᴴ * A = cfc (fun t : ℝ => t ^ 2) A := by
    rw [cfc_pow_id (R := ℝ) A 2 hsa, pow_two, hA.eq]
  have h3 : cfc (fun t : ℝ => |t|) A * cfc (fun t : ℝ => |t|) A = Aᴴ * A := by
    rw [h2, ← cfc_mul (fun t : ℝ => |t|) (fun t : ℝ => |t|) A]
    exact cfc_congr fun t _ => by rw [abs_mul_abs_self, pow_two]
  unfold WildeQIT.traceNorm
  open scoped MatrixOrder in
  have h4 : CFC.sqrt (Aᴴ * A) = cfc (fun t : ℝ => |t|) A :=
    CFC.sqrt_unique h3 (cfc_nonneg fun t _ => abs_nonneg t)
  rw [h4, trace_cfc_re hA]

lemma herm_decomp {α : Type} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = ∑ k, ((hA.eigenvalues k : ℝ) : ℂ) • rk (hA.eigenvectorBasis k) := by
  ext i j
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [rk, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.star_apply, Function.comp]
  show _ = _
  simp
  ring

/-- A real-linear positive weight non-increasing map to real vectors contracts the trace norm. -/
lemma contract {α O : Type} [Fintype α] [DecidableEq α] [Fintype O] (T : Matrix α α ℂ → O → ℝ)
    (lin : ∀ (s t : ℝ) ρ σ, T ((s : ℂ) • ρ + (t : ℂ) • σ) = s • T ρ + t • T σ)
    (pos : ∀ ρ : Matrix α α ℂ, ρ.PosSemidef → (∀ o, 0 ≤ T ρ o) ∧ ∑ o, T ρ o ≤ RedCtx.weight ρ)
    (A B : Matrix α α ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ o, |T A o - T B o| ≤ WildeQIT.traceNorm (A - B) := by
  have hD : (A - B).IsHermitian := hA.sub hB
  have h0 : T 0 = 0 := by
    have := lin 0 0 0 0
    simpa using this
  have hsum : ∀ (s : Finset α) (a : α → ℝ) (M : α → Matrix α α ℂ),
      T (∑ k ∈ s, ((a k : ℝ) : ℂ) • M k) = ∑ k ∈ s, a k • T (M k) := by
    intro s a M
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
      have := lin (a k) 1 (M k) (∑ k ∈ s, ((a k : ℝ) : ℂ) • M k)
      simpa using this
  have hAB : ∀ o, T A o - T B o = T (A - B) o := by
    intro o
    have := congrFun (lin 1 1 (A - B) B) o
    simp only [Complex.ofReal_one, one_smul, sub_add_cancel, Pi.add_apply] at this
    linarith
  have hT : T (A - B) = ∑ k, hD.eigenvalues k • T (rk (hD.eigenvectorBasis k)) := by
    conv_lhs => rw [herm_decomp hD]
    exact hsum _ _ _
  rw [traceNorm_herm hD]
  simp only [hAB, hT, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ o, |∑ k, hD.eigenvalues k * T (rk (hD.eigenvectorBasis k)) o|
      ≤ ∑ o, ∑ k, |hD.eigenvalues k| * T (rk (hD.eigenvectorBasis k)) o := by
        refine Finset.sum_le_sum fun o _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg ((pos _ (rk_psd _)).1 o)]
    _ = ∑ k, |hD.eigenvalues k| * ∑ o, T (rk (hD.eigenvectorBasis k)) o := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k, |hD.eigenvalues k| := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        refine ((pos _ (rk_psd _)).2).trans (le_of_eq ?_)
        rw [weight_rk, hD.eigenvectorBasis.orthonormal.1 k, one_pow]

lemma weight_submatrix_le {α β : Type} [Fintype α] [Fintype β] (h : α → β)
    (hh : Function.Injective h) {F : Matrix β β ℂ} (hF : F.PosSemidef) :
    RedCtx.weight (F.submatrix h h) ≤ RedCtx.weight F := by
  classical
  unfold RedCtx.weight Matrix.trace
  rw [Complex.re_sum, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  rw [← Finset.sum_image (f := fun b => (F b b).re) (g := h) (s := Finset.univ)
    (fun a _ b _ e => hh e)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
    (Complex.le_def.1 (hF.diag_nonneg (i := b))).1

/-! ### One attempt -/

variable (x : RedCtx)

/-- The stage of `H₀` and of `H₁,₁`. -/
def stg : Bool → RedCtx.Stage
  | false => .h0
  | true => .h11

variable {x}

/-! ### All attempts -/

end TightPQRepetition.Main.Dev.L54
end

section
set_option autoImplicit false

/-! A small circuit-building library for `ComputedBySize`: netlists (`Net`), finite-state
transducers (`transducer_computedBySize`) and composition (`computedBySize_comp`). -/

namespace TightPQRepetition.Main.Dev.Circ

open TightPQRepetition.Main MIPRE.SAT

/-! ## Semantics of gate lists -/

/-- The values of all gates of a gate list. -/
def vals (x : ℕ → Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun v g => v ++ [g.eval x v]) []

theorem vals_nil (x : ℕ → Bool) : vals x [] = [] := rfl

theorem vals_snoc (x : ℕ → Bool) (gs : List Gate) (g : Gate) :
    vals x (gs ++ [g]) = vals x gs ++ [g.eval x (vals x gs)] := by
  simp [vals, List.foldl_append]

theorem length_vals (x : ℕ → Bool) (gs : List Gate) : (vals x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [vals_snoc, ih]

theorem vals_take_eq (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) :
    ∀ k, k ≤ C.gates.length →
      vals x (C.gates.take k) = List.ofFn (fun i : Fin k => C.valueAt x i) := by
  intro k
  induction k with
  | zero => intro _; simp [vals_nil]
  | succ k ih =>
    intro hk
    have hk' : k < C.gates.length := hk
    rw [List.take_succ_eq_append_getElem hk', vals_snoc, ih hk'.le, List.ofFn_succ_last]
    congr 1
    congr 1
    simp only [Fin.val_last]
    rw [MIPRE.SAT.Circuit.valueAt.eq_def C x k]
    show _ = (C.gates.getD k (Gate.const false)).eval x (List.ofFn fun j : Fin k => C.valueAt x j)
    rw [List.getD_eq_getElem _ _ hk']

theorem getD_vals_eq_valueAt (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) (k : ℕ)
    (hk : k < C.gates.length) : (vals x C.gates).getD k false = C.valueAt x k := by
  have h := vals_take_eq C x C.gates.length le_rfl
  rw [List.take_length] at h
  rw [h, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- Relocate a gate by `off` positions and replace its input gates by `σ`. -/
def reloc (off : ℕ) (σ : ℕ → Gate) : Gate → Gate
  | .input i => σ i
  | .const b => .const b
  | .and u v => .and (u + off) (v + off)
  | .or u v => .or (u + off) (v + off)
  | .not u => .not (u + off)

theorem getD_append_add (a b : List Bool) (u : ℕ) :
    (a ++ b).getD (u + a.length) false = b.getD u false := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem vals_link (x y : ℕ → Bool) (p gs : List Gate) (σ : ℕ → Gate)
    (hσ : ∀ i ext, (σ i).eval x (vals x p ++ ext) = y i) :
    vals x (p ++ gs.map (reloc p.length σ)) = vals x p ++ vals y gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals_nil]
  | append_singleton gs g ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, vals_snoc, ih, vals_snoc,
      List.append_assoc]
    congr 3
    have hl : p.length = (vals x p).length := (length_vals x p).symm
    cases g with
    | input i => exact hσ i _
    | const b => rfl
    | and u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | or u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | not u => simp only [reloc, Gate.eval]; rw [hl, getD_append_add]

/-! ## Netlists -/

/-- `F` (from input bits to a list of output bits) is computed by a netlist of at most `s` gates. -/
def Net (F : (ℕ → Bool) → List Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (ps : List ℕ), gs.length ≤ s ∧ (∀ p ∈ ps, p < gs.length) ∧
    ∀ x, F x = ps.map (fun p => (vals x gs).getD p false)

theorem Net.mono {F : (ℕ → Bool) → List Bool} {s t : ℕ} (h : Net F s) (hst : s ≤ t) : Net F t := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := h
  exact ⟨gs, ps, h1.trans hst, h2, h3⟩

theorem Net.congr {F G : (ℕ → Bool) → List Bool} {s : ℕ} (h : Net F s) (e : ∀ x, G x = F x) :
    Net G s := by
  have : G = F := funext e
  rwa [this]

theorem Net.nil : Net (fun _ => []) 0 := ⟨[], [], le_rfl, by simp, by simp⟩

theorem Net.const (b : Bool) : Net (fun _ => [b]) 1 :=
  ⟨[.const b], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.input (i : ℕ) : Net (fun x => [x i]) 1 :=
  ⟨[.input i], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.append {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => F x ++ G x) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  refine ⟨gs ++ hs.map (reloc gs.length .input), ps ++ qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    rcases List.mem_append.1 hp with hp | hp
    · have := h2 p hp; omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := k2 q hq; omega
  · intro x
    have e := vals_link x x gs hs .input (fun i ext => rfl)
    simp only [e, List.map_append, List.map_map, h3 x, k3 x]
    congr 1
    · refine List.map_congr_left fun p hp => ?_
      rw [List.getD_append _ _ _ _ (by rw [length_vals]; exact h2 p hp)]
    · refine List.map_congr_left fun p _ => ?_
      have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
      simp only [Function.comp]
      rw [hl, getD_append_add]

/-- Composition: feed the outputs of `F` to the inputs of `G` (missing inputs read `false`). -/
theorem Net.comp {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => G (fun i => (F x).getD i false)) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  let σ : ℕ → Gate := fun i =>
    if h : i < ps.length then .or ps[i] ps[i] else .const false
  refine ⟨gs ++ hs.map (reloc gs.length σ), qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := k2 q hq; omega
  · intro x
    have e := vals_link x (fun i => (F x).getD i false) gs hs σ (fun i ext => by
      simp only [σ]
      by_cases h : i < ps.length
      · rw [dif_pos h]
        have hlt : ps[i] < (vals x gs).length := by
          rw [length_vals]; exact h2 _ (List.getElem_mem h)
        simp only [Gate.eval, Bool.or_self]
        rw [List.getD_append _ _ _ _ hlt, h3 x]
        simp [List.getD_eq_getElem?_getD, h]
      · rw [dif_neg h, h3 x, List.getD_eq_default _ _ (by simpa using h)]
        rfl)
    simp only [e, List.map_map, k3]
    refine List.map_congr_left fun p _ => ?_
    have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
    simp only [Function.comp]
    rw [hl, getD_append_add]

theorem Net.get {F : (ℕ → Bool) → List Bool} {s : ℕ} (hF : Net F s) (i : ℕ) :
    Net (fun x => [(F x).getD i false]) (s + 1) :=
  Net.comp hF (Net.input i)

theorem Net.not {a : (ℕ → Bool) → Bool} {s : ℕ} (h : Net (fun x => [a x]) s) :
    Net (fun x => [!(a x)]) (s + 2) := by
  have g : Net (fun x => [!(x 0)]) 2 :=
    ⟨[.input 0, .not 0], [1], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp h g

theorem Net.and {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x && b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 && x 1]) 3 :=
    ⟨[.input 0, .input 1, .and 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.or {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x || b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 || x 1]) 3 :=
    ⟨[.input 0, .input 1, .or 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.flatMap {α : Type} (l : List α) (F : α → (ℕ → Bool) → List Bool) (s : ℕ)
    (h : ∀ a ∈ l, Net (F a) s) : Net (fun x => l.flatMap (fun a => F a x)) (l.length * s) := by
  induction l with
  | nil => simpa using Net.nil
  | cons a l ih =>
    have := Net.append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine (this.congr fun x => by simp).mono ?_
    simp [Nat.add_mul, Nat.add_comm]

theorem Net.ofFn {k : ℕ} (f : Fin k → (ℕ → Bool) → Bool) (s : ℕ)
    (h : ∀ i, Net (fun x => [f i x]) s) : Net (fun x => List.ofFn (fun i => f i x)) (k * s) := by
  have := Net.flatMap (List.finRange k) (fun i x => [f i x]) s (fun i _ => h i)
  rw [List.length_finRange] at this
  refine this.congr fun x => ?_
  simp [List.ofFn_eq_map, List.map_eq_flatMap]

theorem Net.circuit (C : MIPRE.SAT.Circuit) : Net (fun x => [C.eval x]) (C.size + 1) := by
  by_cases h : C.gates = []
  · refine ((Net.const false).congr fun x => ?_).mono (by omega)
    simp [MIPRE.SAT.Circuit.eval, h]
  · have hl : C.gates.length - 1 < C.gates.length := by
      have := List.length_pos_iff.2 h; omega
    refine ⟨C.gates, [C.gates.length - 1], by simp [MIPRE.SAT.Circuit.size],
      by simpa using hl, fun x => ?_⟩
    simp only [List.map_cons, List.map_nil, MIPRE.SAT.Circuit.eval, if_neg h,
      getD_vals_eq_valueAt C x _ hl]

/-! ## `Net` and `ComputedBySize` -/

/-- The input assignment of a bit string. -/
def inp (x : Bits) : ℕ → Bool := fun i => x.getD i false

theorem computedBySize_mono {f : Bits → Bits} {n s t : ℕ} (h : ComputedBySize f n s)
    (hst : s ≤ t) : ComputedBySize f n t := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  exact ⟨L, C, h1.trans hst, h2.trans hst, h3⟩

theorem computedBySize_of_net {f : Bits → Bits} {n L t : ℕ} {F : (ℕ → Bool) → List Bool}
    (hF : Net F t)
    (h : ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ L ∧
      ∀ i < L, (packOne (f x)).getD i false = (F (inp x)).getD i false) :
    ComputedBySize f n (L * (t + 2) + L) := by
  have key : ∀ i : Fin L, ∃ C : MIPRE.SAT.Circuit, C.size ≤ t + 2 ∧
      ∀ y, C.eval y = (F y).getD i false := by
    intro i
    obtain ⟨gs, ps, h1, h2, h3⟩ := Net.get hF i
    have hlen := congrArg List.length (h3 (fun _ => false))
    simp only [List.length_singleton, List.length_map] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen.symm
    have hp : p < gs.length := h2 p (by simp)
    refine ⟨⟨n, gs ++ [.or p p]⟩, by simp [MIPRE.SAT.Circuit.size]; omega, fun y => ?_⟩
    have hlt : gs.length < (gs ++ [Gate.or p p]).length := by simp
    have hy := h3 y
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hy
    have hne : gs ++ [Gate.or p p] ≠ [] := by simp
    simp only [MIPRE.SAT.Circuit.eval, if_neg hne]
    have e : (gs ++ [Gate.or p p]).length - 1 = gs.length := by simp
    rw [e, ← getD_vals_eq_valueAt (⟨n, gs ++ [Gate.or p p]⟩ : MIPRE.SAT.Circuit) y gs.length hlt]
    show (vals y (gs ++ [Gate.or p p])).getD gs.length false = _
    rw [vals_snoc, List.getD_append_right _ _ _ _ (by rw [length_vals]), length_vals]
    simp only [Nat.sub_self, List.getD_cons_zero, Gate.eval, Bool.or_self]
    exact hy.symm
  choose C hC hCe using key
  refine ⟨L, C, by omega, ?_, fun x hx => ⟨(h x hx).1, fun i => ?_⟩⟩
  · calc ∑ i, (C i).size ≤ ∑ _i : Fin L, (t + 2) := Finset.sum_le_sum fun i _ => hC i
      _ = L * (t + 2) := by simp
      _ ≤ _ := by omega
  · rw [(h x hx).2 i i.2]
    exact (hCe i (inp x)).symm

theorem net_of_computedBySize {f : Bits → Bits} {n s : ℕ} (h : ComputedBySize f n s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (s * (s + 1)) ∧
      ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ s ∧
        ∀ i, (F (inp x)).getD i false = (packOne (f x)).getD i false := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  have hsize : ∀ i, (C i).size ≤ s := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h2
  refine ⟨fun y => List.ofFn (fun i => (C i).eval y), ?_, fun x hx => ?_⟩
  · refine (Net.ofFn (fun i y => (C i).eval y) (s + 1) fun i => ?_).mono
      (Nat.mul_le_mul_right _ h1)
    exact (Net.circuit (C i)).mono (by have := hsize i; omega)
  · obtain ⟨hl, hb⟩ := h3 x hx
    refine ⟨hl.trans h1, fun i => ?_⟩
    by_cases hi : i < L
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
      exact (hb ⟨i, hi⟩).symm
    · rw [List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by omega)]

/-! ## The `packOne` encoding -/

/-- `packOne` without its terminator. -/
def pairs (w : Bits) : Bits := w.flatMap (fun b => [true, b])

theorem packOne_eq (w : Bits) : packOne w = pairs w ++ [false] := rfl

theorem length_pairs (w : Bits) : (pairs w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pairs] at ih ⊢; omega

theorem length_packOne (w : Bits) : (packOne w).length = 2 * w.length + 1 := by
  simp [packOne_eq, length_pairs]

theorem getD_packOne (w : Bits) (k : ℕ) : (packOne w).getD k false = (pairs w).getD k false := by
  rw [packOne_eq]
  by_cases h : k < (pairs w).length
  · rw [List.getD_append _ _ _ _ h]
  · have h' : (pairs w).length ≤ k := Nat.le_of_not_lt h
    rw [List.getD_append_right _ _ _ _ h', List.getD_eq_default _ _ h']
    cases k - (pairs w).length <;> simp

theorem getD_packOne_even (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i) false = decide (i < w.length) := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

theorem getD_packOne_odd (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i + 1) false = w.getD i false := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

/-! ## Composition -/

/-! ## Finite-state transducers -/

section Machine

variable {N M : ℕ} (δ : Fin N → Bool → Fin N) (E : Fin N → Bool → Fin M → Bool) (q0 : Fin N)

end Machine

section Transducer

variable {σ : Type} (δ : σ → Bool → σ) (out : σ → Bool → Bits)

end Transducer

/-! ## Polynomial bounds -/

theorem polyBound_eval (P : Polynomial ℕ) : PolyBound (fun n => P.eval n) := ⟨P, fun _ => le_rfl⟩

theorem polyBound_const (c : ℕ) : PolyBound (fun _ => c) := ⟨Polynomial.C c, fun _ => by simp⟩

theorem polyBound_id : PolyBound (fun n => n) := ⟨Polynomial.X, fun _ => by simp⟩

theorem polyBound_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun n => by simpa using add_le_add (hP n) (hQ n)⟩

theorem polyBound_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simpa using Nat.mul_le_mul (hP n) (hQ n)⟩

theorem polyBound_pow {f : ℕ → ℕ} (hf : PolyBound f) (k : ℕ) : PolyBound (fun n => f n ^ k) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ k, fun n => by simpa using Nat.pow_le_pow_left (hP n) k⟩

theorem eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end TightPQRepetition.Main.Dev.Circ
end

section
set_option autoImplicit false

/-! Reversible simulation of netlists by circuits over `smallGates`, and precomposition of a
quantum distinguisher with a polynomial-size classical map (`exists_precompose`). -/

namespace TightPQRepetition.Main.Dev.Rev

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ

/-! ## The action of embedded operators on vectors -/

lemma embedOp_mulVec {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp M w *ᵥ v) y = ∑ u : Qubits k, M (y ∘ w) u * v (Function.extend w u y) := by
  classical
  have hfw : ∀ u : Qubits k, Function.extend w u y ∘ w = u := fun u =>
    funext fun b => w.injective.extend_apply u y b
  have hfo : ∀ (u : Qubits k) a, a ∉ Set.range w → Function.extend w u y a = y a :=
    fun u a ha => Function.extend_apply' u y a ha
  have hinj : Function.Injective (fun u : Qubits k => Function.extend w u y) := fun u u' h => by
    rw [← hfw u, ← hfw u']; exact congrArg (fun f => f ∘ w) h
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun u : Qubits k => Function.extend w u y))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = Function.extend w u y a :=
      fun a ha => (hfo u a ha).symm
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos h1, hfw]
  · intro z _ hz
    simp only [embedOp, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h1
    apply hz
    refine Finset.mem_image.2 ⟨z ∘ w, Finset.mem_univ _, ?_⟩
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · rw [hfo _ a ha]; exact h1 a ha

/-- The permutation matrix of a map. -/
def permMat {ι : Type*} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

lemma permMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) : permMat f ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · by_cases h : y = z
    · subst h; simp
    · rw [if_pos rfl, if_neg (fun e => h (hf.injective e)), Matrix.one_apply_ne h]
      simp
  · intro b _ hb
    rw [if_neg hb]; simp
  · simp

lemma permMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) (v : ι → ℂ) (y : ι) : (permMat f *ᵥ v) y = v (f y) := by
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · rw [if_pos (hf y).symm, one_mul]
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_perm {k n : ℕ} (f : Qubits k → Qubits k) (hf : Function.Involutive f)
    (w : Fin k ↪ Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (permMat f) w *ᵥ v) y = v (Function.extend w (f (y ∘ w)) y) := by
  rw [embedOp_mulVec, Finset.sum_eq_single (f (y ∘ w))]
  · simp only [permMat, Matrix.of_apply]
    rw [if_pos (hf (y ∘ w)).symm, one_mul]
  · intro b _ hb
    simp only [permMat, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_diag {k n : ℕ} (d : Qubits k → ℂ) (w : Fin k ↪ Fin n) (v : Qubits n → ℂ)
    (y : Qubits n) : (embedOp (Matrix.diagonal d) w *ᵥ v) y = d (y ∘ w) * v y := by
  rw [embedOp_mulVec, Finset.sum_eq_single (y ∘ w)]
  · rw [Matrix.diagonal_apply_eq]
    congr 2
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ ha
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
  · simp

/-! ## Wires -/

def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

lemma extend_wire1 {n : ℕ} (t : Fin n) (u : Qubits 1) (y : Qubits n) :
    Function.extend (wire1 t) u y = Function.update y t (u 0) := by
  funext a
  by_cases ha : a = t
  · subst ha
    rw [Function.update_self]
    exact (wire1 a).injective.extend_apply u y 0
  · rw [Function.update_of_ne ha]
    exact Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => ha h.symm)

lemma extend_wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) (u : Qubits 2) (y : Qubits n) :
    Function.extend (wire2 c t h) u y = Function.update (Function.update y c (u 0)) t (u 1) := by
  funext a
  by_cases ht : a = t
  · subst ht
    rw [Function.update_self]
    exact (wire2 c a h).injective.extend_apply u y 1
  · rw [Function.update_of_ne ht]
    by_cases hc : a = c
    · subst hc
      rw [Function.update_self]
      exact (wire2 a t h).injective.extend_apply u y 0
    · rw [Function.update_of_ne hc]
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact hc hi.symm
      · exact ht hi.symm

/-! ## Gates -/

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

@[simp] lemma wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

@[simp] lemma wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

def notBits (y : Qubits 1) : Qubits 1 := fun i => !y i

def cxBits (y : Qubits 2) : Qubits 2 := ![y 0, xor (y 1) (y 0)]

lemma notBits_inv : Function.Involutive notBits := fun y => by
  funext i; simp [notBits]

lemma cxBits_inv : Function.Involutive cxBits := fun y => by
  funext i
  fin_cases i <;> simp [cxBits]

def xG : Gate := ⟨1, permMat notBits⟩

def cxG : Gate := ⟨2, permMat cxBits⟩

noncomputable def hG : Gate := Gate.ofMatrix1 QAlgorithms.hadamard

def csDiag (s : ℂ) (y : Qubits 2) : ℂ := if y 0 && y 1 then s else 1

def csG (s : ℂ) : Gate := ⟨2, Matrix.diagonal (csDiag s)⟩

lemma xG_mem : xG ∈ smallGates := ⟨by show 1 ≤ 2; omega, permMat_unitary _ notBits_inv⟩

lemma cxG_mem : cxG ∈ smallGates := ⟨le_rfl, permMat_unitary _ cxBits_inv⟩

lemma csG_mem (s : ℂ) (hs : star s * s = 1) : csG s ∈ smallGates := by
  refine ⟨le_rfl, ?_⟩
  show Matrix.diagonal (csDiag s) ∈ Matrix.unitaryGroup (Qubits 2) ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply, csDiag]
  split_ifs
  · exact hs
  · simp

lemma hG_mem : hG ∈ smallGates := by
  refine ⟨by show 1 ≤ 2; omega, ?_⟩
  show QAlgorithms.hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) ∈
    Matrix.unitaryGroup (Qubits 1) ℂ
  have hh : star QAlgorithms.hadamard = QAlgorithms.hadamard := by
    ext a b
    cases a <;> cases b <;> simp [QAlgorithms.hadamard, Complex.conj_ofReal]
  have e : (fun b : Qubits 1 => b 0) = (Equiv.funUnique (Fin 1) Bool) := rfl
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, e,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hh,
    hadamard_mul_self, Matrix.submatrix_one_equiv]

def xApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨xG, xG_mem, wire1 t⟩

def cxApp {n : ℕ} (c t : Fin n) (h : c ≠ t) : GateApp smallGates n := ⟨cxG, cxG_mem, wire2 c t h⟩

noncomputable def hApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨hG, hG_mem, wire1 t⟩

def csApp {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t) :
    GateApp smallGates n := ⟨csG s, csG_mem s hs, wire2 c t h⟩

/-! ## Circuit actions -/

/-- The circuit `c` acts on state vectors by `v ↦ v ∘ f`. -/
def Acts {n : ℕ} (c : QCircuit n) (f : Qubits n → Qubits n) : Prop :=
  ∀ v : Qubits n → ℂ, c.unitary *ᵥ v = fun y => v (f y)

/-- The circuit `c` maps the basis state `y` to the basis state `y'`. -/
def Maps {n : ℕ} (c : QCircuit n) (y y' : Qubits n) : Prop :=
  c.unitary *ᵥ Pi.single y 1 = Pi.single y' 1

lemma unitary_append {n : ℕ} (c d : QCircuit n) :
    Circuit.unitary (c ++ d) = Circuit.unitary d * Circuit.unitary c := by
  simp [Circuit.unitary]

lemma unitary_cons {n : ℕ} (g : GateApp smallGates n) (c : QCircuit n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

lemma unitary_nil {n : ℕ} : Circuit.unitary ([] : QCircuit n) = 1 := rfl

lemma Maps.nil {n : ℕ} (y : Qubits n) : Maps ([] : QCircuit n) y y := by
  unfold Maps
  rw [unitary_nil, Matrix.one_mulVec]

lemma Maps.append {n : ℕ} {c d : QCircuit n} {y y' y'' : Qubits n} (h : Maps c y y')
    (k : Maps d y' y'') : Maps (c ++ d) y y'' := by
  unfold Maps at *
  rw [unitary_append, ← Matrix.mulVec_mulVec, h, k]

lemma Acts.maps {n : ℕ} {c : QCircuit n} {f : Qubits n → Qubits n} (h : Acts c f)
    (hf : Function.Involutive f) (y : Qubits n) : Maps c y (f y) := by
  unfold Maps
  rw [h]
  funext z
  simp only [Pi.single_apply]
  by_cases e : f z = y
  · rw [if_pos e, if_pos (by rw [← e, hf])]
  · rw [if_neg e, if_neg]
    rintro rfl
    exact e (hf y)

/-- `c` xors the value `h y` into the wire `t`. -/
def XorsInto {n : ℕ} (c : QCircuit n) (t : Fin n) (h : Qubits n → Bool) : Prop :=
  Acts c (fun y => Function.update y t (xor (y t) (h y)))

/-- `h` does not read the wire `t`. -/
def Ignores {n : ℕ} (h : Qubits n → Bool) (t : Fin n) : Prop :=
  ∀ y b, h (Function.update y t b) = h y

lemma XorsInto.maps {n : ℕ} {c : QCircuit n} {t : Fin n} {h : Qubits n → Bool}
    (hc : XorsInto c t h) (hi : Ignores h t) (y : Qubits n) :
    Maps c y (Function.update y t (xor (y t) (h y))) := by
  refine Acts.maps hc (fun z => ?_) y
  simp [hi z]

lemma XorsInto.nil {n : ℕ} (t : Fin n) : XorsInto ([] : QCircuit n) t (fun _ => false) := by
  intro v
  simp [unitary_nil]

lemma XorsInto.append {n : ℕ} {c d : QCircuit n} {t : Fin n} {h k : Qubits n → Bool}
    (hc : XorsInto c t h) (hd : XorsInto d t k) (hi : Ignores h t) :
    XorsInto (c ++ d) t (fun y => xor (h y) (k y)) := by
  intro v
  rw [unitary_append, ← Matrix.mulVec_mulVec, hc, hd]
  funext y
  simp only [Function.update_self, hi y, Function.update_idem]
  congr 2
  cases y t <;> cases h y <;> cases k y <;> rfl

lemma xApp_xors {n : ℕ} (t : Fin n) : XorsInto [xApp t] t (fun _ => true) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat notBits) (wire1 t) *ᵥ v) y = _
  rw [embed_perm _ notBits_inv, extend_wire1]
  simp [notBits]

lemma cxApp_xors {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    XorsInto [cxApp c t h] t (fun y => y c) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat cxBits) (wire2 c t h) *ᵥ v) y = _
  rw [embed_perm _ cxBits_inv, extend_wire2]
  have e0 : cxBits (y ∘ wire2 c t h) 0 = y c := by simp [cxBits]
  have e1 : cxBits (y ∘ wire2 c t h) 1 = xor (y t) (y c) := by simp [cxBits]
  rw [e0, e1, Function.update_eq_self]

lemma csApp_mulVec {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (csApp s hs c t h).gate.mat (csApp s hs c t h).wires *ᵥ v) y =
      (if y c && y t then s else 1) * v y := by
  show (embedOp (Matrix.diagonal (csDiag s)) (wire2 c t h) *ᵥ v) y = _
  rw [embed_diag]
  simp [csDiag]

lemma hApp_mulVec {n : ℕ} (t : Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v) y =
      ∑ b : Bool, QAlgorithms.hadamard (y t) b * v (Function.update y t b) := by
  show (embedOp hG.mat (wire1 t) *ᵥ v) y = _
  refine (embedOp_mulVec (k := 1) _ _ _ _).trans ?_
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun u => ?_)
  rw [extend_wire1]
  rfl

lemma cx_mulVec {n : ℕ} (c t : Fin n) (h : c ≠ t) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (cxApp c t h).gate.mat (cxApp c t h).wires *ᵥ v) y =
      v (Function.update y t (xor (y t) (y c))) := by
  have := congrFun (cxApp_xors c t h v) y
  rwa [unitary_cons, unitary_nil, one_mul] at this

lemma I_unit : star Complex.I * Complex.I = 1 := by simp

lemma negI_unit : star (-Complex.I) * (-Complex.I) = 1 := by simp

/-- Toffoli from Hadamards, controlled phases and CNOTs. -/
noncomputable def toffoli {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    QCircuit n :=
  [hApp t, csApp Complex.I I_unit b t hbt, cxApp a b hab,
    csApp (-Complex.I) negI_unit b t hbt, cxApp a b hab, csApp Complex.I I_unit a t hat, hApp t]

lemma toffoli_xors {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    XorsInto (toffoli a b t hab hat hbt) t (fun y => y a && y b) := by
  intro v
  simp only [toffoli, unitary_cons, unitary_nil, one_mul, ← Matrix.mulVec_mulVec]
  generalize hw : embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v = w
  -- the middle part is the diagonal CCZ
  have mid : ∀ w : Qubits n → ℂ,
      embedOp (csApp Complex.I I_unit a t hat).gate.mat (csApp Complex.I I_unit a t hat).wires *ᵥ
        (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
          (embedOp (csApp (-Complex.I) negI_unit b t hbt).gate.mat
              (csApp (-Complex.I) negI_unit b t hbt).wires *ᵥ
            (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
              (embedOp (csApp Complex.I I_unit b t hbt).gate.mat
                (csApp Complex.I I_unit b t hbt).wires *ᵥ w)))) =
      fun y => (if y a && y b && y t then -1 else 1) * w y := by
    intro w
    funext y
    rw [csApp_mulVec, cx_mulVec, csApp_mulVec, cx_mulVec, csApp_mulVec]
    have hba : b ≠ a := hab.symm
    have htb : t ≠ b := hbt.symm
    have e : Function.update (Function.update y b (xor (y b) (y a))) b
        (xor ((Function.update y b (xor (y b) (y a))) b)
          ((Function.update y b (xor (y b) (y a))) a)) = y := by
      rw [Function.update_self, Function.update_of_ne hab, Function.update_idem]
      have : xor (xor (y b) (y a)) (y a) = y b := by cases y a <;> cases y b <;> rfl
      rw [this, Function.update_eq_self]
    rw [e, Function.update_self, Function.update_of_ne htb, ← mul_assoc, ← mul_assoc]
    congr 1
    cases y a <;> cases y b <;> cases y t <;> simp
  rw [mid w]
  funext y
  rw [hApp_mulVec]
  subst hw
  simp only [hApp_mulVec, Function.update_self, Function.update_idem,
    Function.update_of_ne hat, Function.update_of_ne hbt]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have key : ∀ (p q r : Bool) (f : Bool → ℂ),
      ∑ c : Bool, QAlgorithms.hadamard r c * ((if p && q && c then (-1 : ℂ) else 1) *
        ∑ d : Bool, QAlgorithms.hadamard c d * f d) = f (xor r (p && q)) := by
    intro p q r f
    have h3 : ∀ z : ℂ, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) = 2⁻¹ * z :=
      fun z => by rw [← mul_assoc, h2]
    cases p <;> cases q <;> cases r <;>
      simp [Fintype.sum_bool, QAlgorithms.hadamard, mul_add, mul_left_comm, h3, h2] <;> ring
  exact key (y a) (y b) (y t) (fun d => v (Function.update y t d))

/-! ## Netlist simulation -/

/-- The value of an optional source wire. -/
def srcVal {n : ℕ} (s : Option (Fin n)) (y : Qubits n) : Bool :=
  match s with
  | none => false
  | some a => y a

lemma srcVal_ignores {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    Ignores (srcVal s) t := by
  intro y b
  cases s with
  | none => rfl
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    simp [srcVal, Function.update_of_ne this]

lemma exists_copy {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 1 ∧ XorsInto c t (srcVal s) := by
  cases s with
  | none => exact ⟨[], by simp, XorsInto.nil t⟩
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    exact ⟨[cxApp a t this], by simp, cxApp_xors a t this⟩

lemma exists_and {n : ℕ} (s s' : Option (Fin n)) (t : Fin n) (hs : s ≠ some t)
    (hs' : s' ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 7 ∧ XorsInto c t (fun y => srcVal s y && srcVal s' y) := by
  cases s with
  | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
  | some a =>
    cases s' with
    | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
    | some b =>
      have ha : a ≠ t := fun e => hs (by rw [e])
      have hb : b ≠ t := fun e => hs' (by rw [e])
      by_cases hab : a = b
      · subst hab
        exact ⟨[cxApp a t ha], by simp, by simpa [srcVal] using cxApp_xors a t ha⟩
      · exact ⟨toffoli a b t hab ha hb, by simp [toffoli], toffoli_xors a b t hab ha hb⟩

/-- One gate of a netlist, written into the wire `t`. `ref u` is the wire holding the value of the
earlier gate `u`, and `iw` the input wires. -/
lemma exists_gate {n nx : ℕ} (iw : Fin nx → Fin n) (ref : ℕ → Option (Fin n)) (t : Fin n)
    (hi : ∀ i, iw i ≠ t) (hr : ∀ u, ref u ≠ some t) (g : MIPRE.SAT.Gate) :
    ∃ (c : QCircuit n) (h : Qubits n → Bool), c.length ≤ 9 ∧ XorsInto c t h ∧ Ignores h t ∧
      ∀ (y : Qubits n) (x : ℕ → Bool) (vs : List Bool),
        (∀ i, x i = if hh : i < nx then y (iw ⟨i, hh⟩) else false) →
        (∀ u, vs.getD u false = srcVal (ref u) y) → h y = g.eval x vs := by
  cases g with
  | input i =>
    have hs : (if hh : i < nx then some (iw ⟨i, hh⟩) else none) ≠ some t := by
      split_ifs
      · simpa using hi _
      · simp
    obtain ⟨c, hc, hx⟩ := exists_copy _ t hs
    refine ⟨c, _, by omega, hx, srcVal_ignores _ t hs, fun y x vs hxx _ => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hxx]
    split_ifs <;> rfl
  | const b =>
    cases b
    · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | and u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    refine ⟨c, _, by omega, hx, fun y b => ?_, fun y x vs _ hv => ?_⟩
    · simp only [srcVal_ignores _ t (hr u) y b, srcVal_ignores _ t (hr v) y b]
    · simp only [MIPRE.SAT.Gate.eval, hv]
  | or u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    obtain ⟨c2, hc2, hx2⟩ := exists_copy _ t (hr v)
    have i1 := srcVal_ignores _ t (hr u)
    have i2 := srcVal_ignores _ t (hr v)
    have ia : Ignores (fun y => srcVal (ref u) y && srcVal (ref v) y) t := fun y b => by
      simp only [i1 y b, i2 y b]
    have iac : Ignores (fun y => xor (srcVal (ref u) y && srcVal (ref v) y) (srcVal (ref u) y)) t :=
      fun y b => by simp only [i1 y b, i2 y b]
    refine ⟨(c ++ c1) ++ c2, _, by simp only [List.length_append]; omega,
      (hx.append hx1 ia).append hx2 iac, fun y b => by simp only [i1 y b, i2 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> cases srcVal (ref v) y <;> rfl
  | not u =>
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    have i1 := srcVal_ignores _ t (hr u)
    refine ⟨[xApp t] ++ c1, _, by simp only [List.length_append, List.length_singleton]; omega,
      (xApp_xors t).append hx1 (fun _ _ => rfl), fun y b => by simp only [i1 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> rfl

/-- The input assignment read off the input wires. -/
def inpOf {n nx : ℕ} (iw : Fin nx → Fin n) (y : Qubits n) : ℕ → Bool :=
  fun i => if h : i < nx then y (iw ⟨i, h⟩) else false

/-- **Reversible netlist simulation.** A gate list is simulated by a circuit over `smallGates` of
size `≤ 9 · length`, writing the value of gate `k` into the fresh ancilla `aw k`. -/
theorem exists_sim {n nx : ℕ} (iw : Fin nx → Fin n) (gs : List MIPRE.SAT.Gate)
    (aw : Fin gs.length → Fin n) (haw : Function.Injective aw) (hd : ∀ i k, iw i ≠ aw k) :
    ∃ c : QCircuit n, c.length ≤ 9 * gs.length ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧ (∀ a, (∀ k, aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, y' (aw k) = (vals (inpOf iw y) gs).getD k false := by
  have main : ∀ m, m ≤ gs.length → ∃ c : QCircuit n, c.length ≤ 9 * m ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧
          (∀ a, (∀ k : Fin gs.length, k.val < m → aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, k.val < m →
            y' (aw k) = (vals (inpOf iw y) (gs.take m)).getD k false := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], by simp, fun y _ => ⟨y, Maps.nil y, fun _ _ => rfl, fun k hk => by omega⟩⟩
    | succ m ih =>
      intro hm
      have hml : m < gs.length := hm
      obtain ⟨c, hc, hcm⟩ := ih (by omega)
      let t := aw ⟨m, hml⟩
      let ref : ℕ → Option (Fin n) := fun u =>
        if h : u < m then some (aw ⟨u, by omega⟩) else none
      have hr : ∀ u, ref u ≠ some t := by
        intro u
        simp only [ref]
        split_ifs with h
        · intro e
          have := haw (Option.some.inj e)
          simp only [Fin.mk.injEq] at this
          omega
        · simp
      obtain ⟨d, h, hd9, hx, hig, hev⟩ := exists_gate iw ref t (fun i => hd i _) hr gs[m]
      refine ⟨c ++ d, by simp only [List.length_append]; omega, fun y hy => ?_⟩
      obtain ⟨y1, h1, h2, h3⟩ := hcm y hy
      refine ⟨_, h1.append (hx.maps hig y1), ?_, ?_⟩
      · intro a ha
        have hat : a ≠ t := fun e => ha ⟨m, hml⟩ (by simp) e.symm
        rw [Function.update_of_ne hat]
        exact h2 a (fun k hk => ha k (by omega))
      · have hlen : (vals (inpOf iw y) (gs.take m)).length = m := by
          rw [length_vals, List.length_take]; omega
        have htk : vals (inpOf iw y) (gs.take (m + 1)) =
            vals (inpOf iw y) (gs.take m) ++
              [gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m))] := by
          rw [List.take_succ_eq_append_getElem hml, vals_snoc]
        have hy1t : y1 t = false := by
          rw [h2 t (fun k hk e => by
            have := haw e
            rw [this] at hk
            simp at hk)]
          exact hy _
        have hval : h y1 = gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m)) := by
          refine hev y1 _ _ (fun i => ?_) (fun u => ?_)
          · simp only [inpOf]
            split_ifs with hi
            · exact (h2 _ (fun k _ => (hd _ k).symm)).symm
            · rfl
          · simp only [ref]
            split_ifs with hu
            · exact (h3 ⟨u, by omega⟩ hu).symm
            · rw [List.getD_eq_default _ _ (by omega)]; rfl
        intro k hk
        rw [htk]
        by_cases hkm : k.val < m
        · have hkt : aw k ≠ t := fun e => by
            have := haw e
            rw [this] at hkm
            simp at hkm
          rw [Function.update_of_ne hkt, h3 k hkm, List.getD_append _ _ _ _ (by omega)]
        · have hke : k = ⟨m, hml⟩ := Fin.ext (by simp only; omega)
          subst hke
          rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; exact le_rfl)]
          simp only [hlen, Nat.sub_self, List.getD_cons_zero]
          rw [show aw ⟨m, hml⟩ = t from rfl, Function.update_self, hy1t, hval]
          simp
  obtain ⟨c, hc, h⟩ := main gs.length le_rfl
  refine ⟨c, hc, fun y hy => ?_⟩
  obtain ⟨y', h1, h2, h3⟩ := h y hy
  refine ⟨y', h1, fun a ha => h2 a (fun k _ => ha k), fun k => ?_⟩
  rw [h3 k k.2, List.take_length]

/-! ## Copying classical values into wires -/

lemma flipMask_iff {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) :
    flipMask w x a = true ↔ ∃ i : ℕ, w[i]? = some a ∧ x[i]? = some true := by
  unfold flipMask
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨p, b⟩, hp, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    exact ⟨i, (List.getElem?_zip_eq_some.1 hi)⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨(a, true), List.mem_iff_getElem?.2 ⟨i, ?_⟩, by simp⟩
    exact List.getElem?_zip_eq_some.2 ⟨h1, h2⟩

lemma flipMask_notMem {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) (h : a ∉ w) :
    flipMask w x a = false := by
  rw [Bool.eq_false_iff, Ne, flipMask_iff]
  rintro ⟨i, h1, _⟩
  exact h (List.mem_of_getElem? h1)

lemma flipMask_cons {n : ℕ} (t : Fin n) (w : List (Fin n)) (v : Bool) (x : Bits) (a : Fin n) :
    flipMask (t :: w) (v :: x) a = (decide (t = a) && v || flipMask w x a) := by
  simp [flipMask]

/-- XOR the values of the sources `s` (a constant or a wire) into the distinct wires `w`. -/
theorem exists_xorLoad {n : ℕ} (w : List (Fin n)) (s : List (Bool ⊕ Fin n)) (hw : w.Nodup)
    (hs : ∀ a, Sum.inr a ∈ s → a ∉ w) :
    ∃ c : QCircuit n, c.length ≤ w.length ∧
      ∀ y : Qubits n,
        Maps c y (fun a => xor (y a) (flipMask w (s.map (Sum.elim id y)) a)) := by
  induction w generalizing s with
  | nil =>
    refine ⟨[], by simp, fun y => ?_⟩
    have : (fun a => xor (y a) (flipMask [] (s.map (Sum.elim id y)) a)) = y := by
      funext a; simp [flipMask]
    rw [this]; exact Maps.nil y
  | cons t w ih =>
    cases s with
    | nil =>
      refine ⟨[], by simp, fun y => ?_⟩
      have : (fun a => xor (y a) (flipMask (t :: w) (([] : List (Bool ⊕ Fin n)).map
          (Sum.elim id y)) a)) = y := by
        funext a; simp [flipMask]
      rw [this]; exact Maps.nil y
    | cons v s =>
      have ht : t ∉ w := (List.nodup_cons.1 hw).1
      obtain ⟨c, hc, hcm⟩ := ih s (List.nodup_cons.1 hw).2
        (fun a ha h => hs a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ h))
      have gate : ∃ (d : QCircuit n) (h : Qubits n → Bool), d.length ≤ 1 ∧ XorsInto d t h ∧
          Ignores h t ∧ ∀ y, h y = Sum.elim id y v := by
        cases v with
        | inl b =>
          cases b
          · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ => rfl⟩
          · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ => rfl⟩
        | inr a =>
          have hat : a ≠ t := fun e => hs a (by simp) (by simp [e])
          exact ⟨[cxApp a t hat], fun y => y a, by simp, cxApp_xors a t hat,
            fun y b => by simp [Function.update_of_ne hat], fun _ => rfl⟩
      obtain ⟨d, h, hd, hx, hig, hv⟩ := gate
      refine ⟨d ++ c, by simp only [List.length_append, List.length_cons]; omega, fun y => ?_⟩
      have h1 := hx.maps hig y
      set y1 := Function.update y t (xor (y t) (h y)) with hy1
      have hsrc : s.map (Sum.elim id y1) = s.map (Sum.elim id y) := by
        refine List.map_congr_left fun q hq => ?_
        cases q with
        | inl b => rfl
        | inr a =>
          have : a ≠ t := fun e => hs a (List.mem_cons_of_mem _ hq) (by simp [e])
          simp [hy1, Function.update_of_ne this]
      have h2 := hcm y1
      rw [hsrc] at h2
      have e : (fun a => xor (y a) (flipMask (t :: w) ((v :: s).map (Sum.elim id y)) a)) =
          (fun a => xor (y1 a) (flipMask w (s.map (Sum.elim id y)) a)) := by
        funext a
        rw [List.map_cons, flipMask_cons, ← hv y]
        by_cases hat : a = t
        · subst hat
          rw [flipMask_notMem w _ a ht]
          simp [hy1]
        · simp [hy1, Function.update_of_ne hat, Ne.symm hat]
      rw [e]
      exact h1.append h2

/-! ## Running a circuit on a sub-register -/

/-- The vector on the big register that is `φ` on the wires `e` and the basis state `base`
elsewhere. -/
def lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) : Qubits n → ℂ :=
  fun y => if ∀ a, a ∉ Set.range e → y a = base a then φ (y ∘ e) else 0

lemma lift_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ)
    (z : Qubits k) : lift e base φ (Function.extend e z base) = φ z := by
  unfold lift
  have h : ∀ a, a ∉ Set.range e → Function.extend e z base a = base a :=
    fun a ha => Function.extend_apply' _ _ _ ha
  rw [if_pos h]
  congr 1
  funext b
  exact e.injective.extend_apply _ _ _

lemma eq_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base y : Qubits n)
    (h : ∀ a, a ∉ Set.range e → y a = base a) : Function.extend e (y ∘ e) base = y := by
  funext a
  by_cases ha : a ∈ Set.range e
  · obtain ⟨b, rfl⟩ := ha
    exact e.injective.extend_apply _ _ _
  · rw [Function.extend_apply' _ _ _ ha, h a ha]

lemma lift_eq_sum {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    lift e base φ = ∑ z : Qubits k, φ z • Pi.single (Function.extend e z base) (1 : ℂ) := by
  funext y
  rw [Finset.sum_apply]
  by_cases h : ∀ a, a ∉ Set.range e → y a = base a
  · rw [Finset.sum_eq_single (y ∘ e)]
    · rw [Pi.smul_apply, eq_extend e base y h, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact if_pos h
    · intro z _ hz
      rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      intro e'
      apply hz
      funext b
      rw [e']
      exact (e.injective.extend_apply _ _ _).symm
    · simp
  · rw [lift, if_neg h, Finset.sum_eq_zero]
    intro z _
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    intro e'
    apply h
    intro a ha
    rw [e', Function.extend_apply' _ _ _ ha]

lemma embed_lift {k m n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) (w : Fin m ↪ Fin k)
    (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    embedOp M (w.trans e) *ᵥ lift e base φ = lift e base (embedOp M w *ᵥ φ) := by
  funext y
  rw [embedOp_mulVec]
  have key : ∀ u : Qubits m,
      lift e base φ (Function.extend (w.trans e) u y) =
        if ∀ a, a ∉ Set.range e → y a = base a then φ (Function.extend w u (y ∘ e)) else 0 := by
    intro u
    have off : ∀ a, a ∉ Set.range e → Function.extend (w.trans e) u y a = y a := by
      intro a ha
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ha ⟨w i, hi⟩)
    have on : Function.extend (w.trans e) u y ∘ e = Function.extend w u (y ∘ e) := by
      funext b
      by_cases hb : b ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hb
        rw [w.injective.extend_apply]
        exact (w.trans e).injective.extend_apply u y i
      · rw [Function.extend_apply' _ _ _ hb]
        exact Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hb ⟨i, e.injective hi⟩)
    unfold lift
    rw [on]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h a ha; rw [← off a ha]; exact h a ha
    · intro h a ha; rw [off a ha]; exact h a ha
  simp only [key]
  unfold lift
  split_ifs
  · rw [embedOp_mulVec]; rfl
  · simp

/-- A gate placed on the wires `e` of a bigger register. -/
def shiftGate {k n : ℕ} (e : Fin k ↪ Fin n) (g : GateApp smallGates k) : GateApp smallGates n :=
  ⟨g.gate, g.mem, g.wires.trans e⟩

lemma shift_lift {k n : ℕ} (c : QCircuit k) (e : Fin k ↪ Fin n) (base : Qubits n)
    (φ : Qubits k → ℂ) :
    Circuit.unitary (c.map (shiftGate e)) *ᵥ lift e base φ = lift e base (c.unitary *ᵥ φ) := by
  induction c generalizing φ with
  | nil => simp [unitary_nil]
  | cons g c ih =>
    rw [List.map_cons, unitary_cons, unitary_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have : embedOp (shiftGate e g).gate.mat (shiftGate e g).wires *ᵥ lift e base φ =
        lift e base (embedOp g.gate.mat g.wires *ᵥ φ) := embed_lift _ _ _ _ _
    rw [this, ih]

lemma outcome_lift {k n : ℕ} (out : List (Fin k)) (r : Bits) (e : Fin k ↪ Fin n)
    (base : Qubits n) (φ : Qubits k → ℂ) :
    outcomeProj (out.map e) r *ᵥ lift e base φ = lift e base (outcomeProj out r *ᵥ φ) := by
  funext y
  unfold outcomeProj lift
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, List.map_map]
  split_ifs <;> simp

lemma norm_lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    ‖(WithLp.toLp 2 (lift e base φ) : EuclideanSpace ℂ (Qubits n))‖ =
      ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (Qubits k))‖ := by
  classical
  have key : ∑ y, ‖lift e base φ y‖ ^ 2 = ∑ z, ‖φ z‖ ^ 2 := by
    have hinj : Function.Injective (fun z : Qubits k => Function.extend e z base) := by
      intro a b h
      funext i
      have := congrFun h (e i)
      simpa [e.injective.extend_apply] using this
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun z : Qubits k => Function.extend e z base)),
      Finset.sum_image (fun a _ b _ h => hinj h)]
    · simp only [lift_extend]
    · intro y _ hy
      have : ¬ ∀ a, a ∉ Set.range e → y a = base a := fun h =>
        hy (Finset.mem_image.2 ⟨y ∘ e, Finset.mem_univ _, eq_extend e base y h⟩)
      have h0 : lift e base φ y = 0 := if_neg this
      rw [h0]; simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt key

/-! ## Precomposition of a distinguisher -/

lemma loadX_mulVec {n : ℕ} (w : List (Fin n)) (x : Bits) (v : Qubits n → ℂ) (y : Qubits n) :
    (loadX w x *ᵥ v) y = v (fun a => xor (y a) (flipMask w x a)) := by
  have hf : Function.Involutive (fun z : Qubits n => fun a => xor (z a) (flipMask w x a)) := by
    intro z; funext a; simp
  exact permMat_mulVec _ hf v y

/-- **Precomposition.** A distinguisher `T` after a classical map computed by a netlist of size
`t`, on inputs of length `nx`, is again a distinguisher, of size `≤ 2 nx + 10 t + 2 |T|`. -/
theorem exists_precompose (T : QTest) (hs : IsState T.advice) (hnd : T.inW.Nodup)
    (F : (ℕ → Bool) → List Bool) (t : ℕ) (hF : Net F t) (nx : ℕ) :
    ∃ T' : QTest, IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = T.out.length ∧
      T'.size ≤ 2 * nx + 10 * t + 2 * T.size ∧
      ∀ x : Bits, x.length = nx → T'.accept x = T.accept (F (inp x)) := by
  classical
  obtain ⟨gs, ps, hlen, _, hFx⟩ := hF
  set g := gs.length with hg
  let N := nx + g + T.n
  let iw : Fin nx → Fin N := fun i => ⟨i.val, by have := i.2; simp only [N]; omega⟩
  let aw : Fin gs.length → Fin N := fun k => ⟨nx + k.val, by have := k.2; simp only [N]; omega⟩
  let e : Fin T.n ↪ Fin N := ⟨fun i => ⟨nx + g + i.val, by have := i.2; simp only [N]; omega⟩,
    fun a b h => Fin.ext (by simpa using h)⟩
  have hiw : Function.Injective iw := fun a b h => Fin.ext (by simpa [iw] using h)
  have haw : Function.Injective aw := fun a b h => Fin.ext (by simpa [aw] using h)
  have hd : ∀ i k, iw i ≠ aw k := fun i k h => by
    have := congrArg Fin.val h
    simp only [iw, aw] at this
    have := i.2
    omega
  have iw_e : ∀ i, iw i ∉ Set.range e := by
    rintro i ⟨j, hj⟩
    have := congrArg Fin.val hj
    change nx + g + j.val = i.val at this
    have := i.2
    omega
  have aw_e : ∀ k, aw k ∉ Set.range e := by
    rintro k ⟨j, hj⟩
    have := congrArg Fin.val hj
    change nx + g + j.val = nx + k.val at this
    have := k.2
    omega
  obtain ⟨c1, hc1, hsim⟩ := exists_sim iw gs aw haw hd
  let w : List (Fin N) := T.inW.map e
  let srcs : List (Bool ⊕ Fin N) :=
    ps.map fun p => if h : p < gs.length then Sum.inr (aw ⟨p, h⟩) else Sum.inl false
  have hw : w.Nodup := hnd.map e.injective
  have hsrc : ∀ a, Sum.inr a ∈ srcs → a ∉ w := by
    intro a ha haw'
    obtain ⟨p, _, hp⟩ := List.mem_map.1 ha
    split_ifs at hp with h
    obtain ⟨j, _, hj⟩ := List.mem_map.1 haw'
    exact aw_e ⟨p, h⟩ ⟨j, by rw [hj]; exact (Sum.inr.inj hp).symm⟩
  obtain ⟨c2, hc2, hload⟩ := exists_xorLoad w srcs hw hsrc
  let adv : Qubits N → ℂ := lift e (fun _ => false) (WithLp.ofLp T.advice)
  let T' : QTest :=
    { n := N
      advice := WithLp.toLp 2 adv
      inW := List.ofFn iw
      circ := (c1 ++ c2) ++ T.circ.map (shiftGate e)
      out := T.out.map e }
  refine ⟨T', ?_, List.nodup_ofFn.2 hiw, by simp [T'], ?_, fun x hx => ?_⟩
  · show ‖(WithLp.toLp 2 adv : EuclideanSpace ℂ (Qubits N))‖ = 1
    rw [norm_lift]
    exact hs
  · have hc2' : c2.length ≤ T.inW.length := by simpa [w] using hc2
    show N + (List.ofFn iw).length + ((c1 ++ c2) ++ T.circ.map (shiftGate e)).length ≤ _
    simp only [List.length_ofFn, List.length_append, List.length_map, QTest.size, Circuit.size, N]
    omega
  · let m : Qubits N := flipMask (List.ofFn iw) x
    have m_iw : ∀ i : Fin nx, m (iw i) = x.getD i false := by
      intro i
      have hi : i.val < x.length := by have := i.2; omega
      rw [Bool.eq_iff_iff]
      show flipMask (List.ofFn iw) x (iw i) = true ↔ _
      rw [flipMask_iff, List.getD_eq_getElem _ _ hi]
      constructor
      · rintro ⟨j, h1, h2⟩
        rw [List.getElem?_ofFn] at h1
        split_ifs at h1 with hj
        have : j = i.val := congrArg Fin.val (hiw (Option.some.inj h1))
        subst this
        rw [List.getElem?_eq_getElem hi] at h2
        exact Option.some.inj h2
      · intro h
        refine ⟨i.val, ?_, by rw [List.getElem?_eq_getElem hi, h]⟩
        rw [List.getElem?_ofFn, dif_pos i.2]
    have m_off : ∀ a : Fin N, (∀ i, iw i ≠ a) → m a = false := by
      intro a ha
      refine flipMask_notMem _ _ _ (fun h => ?_)
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
      exact ha i hi
    -- loading the input
    have step1 : loadX (List.ofFn iw) x *ᵥ adv = lift e m (WithLp.ofLp T.advice) := by
      funext y
      rw [loadX_mulVec]
      show lift e (fun _ => false) _ (fun a => xor (y a) (m a)) = _
      unfold lift
      have me : (fun a => xor (y a) (m a)) ∘ e = y ∘ e := by
        funext j
        have : m (e j) = false := m_off _ (fun i h => iw_e i ⟨j, h.symm⟩)
        simp [this]
      rw [me]
      refine if_congr ?_ rfl rfl
      refine forall_congr' fun a => imp_congr_right fun _ => ?_
      cases h1 : y a <;> cases h2 : m a <;> simp [h1, h2]
    -- the netlist
    let S : Bits := F (inp x)
    let base1 : Qubits N := fun a =>
      if h : ∃ k, aw k = a then (vals (inp x) gs).getD h.choose.val false else m a
    have base1_aw : ∀ k, base1 (aw k) = (vals (inp x) gs).getD k.val false := by
      intro k
      have h : ∃ k', aw k' = aw k := ⟨k, rfl⟩
      simp only [base1, dif_pos h]
      rw [haw h.choose_spec]
    let σ : Qubits T.n → Qubits T.n := fun z a => xor (z a) (flipMask T.inW S a)
    have σinv : Function.Involutive σ := fun z => by funext a; simp [σ]
    have step2 : ∀ z : Qubits T.n,
        Maps (c1 ++ c2) (Function.extend e z m) (Function.extend e (σ z) base1) := by
      intro z
      set y := Function.extend e z m with hy
      have y_off : ∀ a, a ∉ Set.range e → y a = m a := fun a ha => by
        rw [hy, Function.extend_apply' _ _ _ ha]
      have yaw : ∀ k, y (aw k) = false := fun k => by
        rw [y_off _ (aw_e k)]
        exact m_off _ (fun i => hd i k)
      have yinp : inpOf iw y = inp x := by
        funext i
        unfold inpOf inp
        split_ifs with hi
        · rw [y_off _ (iw_e _), m_iw]
        · rw [List.getD_eq_default _ _ (by omega)]
      obtain ⟨y1, h1, h2, h3⟩ := hsim y yaw
      have y1_e : ∀ j, y1 (e j) = z j := by
        intro j
        rw [h2 _ (fun k h => aw_e k ⟨j, h.symm⟩), hy, e.injective.extend_apply]
      have hsv : srcs.map (Sum.elim id y1) = S := by
        simp only [S, hFx, srcs, List.map_map]
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp]
        split_ifs with h
        · simp only [Sum.elim_inr]
          rw [h3 ⟨p, h⟩, yinp]
        · rw [List.getD_eq_default _ _ (by rw [length_vals]; omega)]
          rfl
      have h4 := hload y1
      rw [hsv] at h4
      have final : (fun a => xor (y1 a) (flipMask w S a)) = Function.extend e (σ z) base1 := by
        funext a
        by_cases ha : a ∈ Set.range e
        · obtain ⟨j, rfl⟩ := ha
          rw [e.injective.extend_apply, y1_e]
          have : flipMask w S (e j) = flipMask T.inW S j := by
            rw [Bool.eq_iff_iff, flipMask_iff, flipMask_iff]
            refine exists_congr fun i => and_congr_left fun _ => ?_
            simp only [w, List.getElem?_map, Option.map_eq_some_iff]
            constructor
            · rintro ⟨b, hb, h⟩; rw [hb, e.injective h]
            · intro h; exact ⟨j, h, rfl⟩
          rw [this]
        · rw [Function.extend_apply' _ _ _ ha]
          have : flipMask w S a = false := by
            refine flipMask_notMem _ _ _ (fun h => ha ?_)
            obtain ⟨j, _, hj⟩ := List.mem_map.1 h
            exact ⟨j, hj⟩
          rw [this, Bool.xor_false]
          simp only [base1]
          split_ifs with h
          · have hk := h.choose_spec
            conv_lhs => rw [← hk]
            rw [h3, yinp]
          · rw [h2 a (fun k hk => h ⟨k, hk⟩), y_off a ha]
      rw [final] at h4
      exact h1.append h4
    have step3 : Circuit.unitary (c1 ++ c2) *ᵥ lift e m (WithLp.ofLp T.advice) =
        lift e base1 (loadX T.inW S *ᵥ WithLp.ofLp T.advice) := by
      rw [lift_eq_sum, lift_eq_sum, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul]
      have : ∀ z, Circuit.unitary (c1 ++ c2) *ᵥ Pi.single (Function.extend e z m) (1 : ℂ) =
          Pi.single (Function.extend e (σ z) base1) 1 := step2
      simp only [this]
      refine Fintype.sum_equiv (Function.Involutive.toPerm σ σinv) _ _ (fun z => ?_)
      simp only [Function.Involutive.coe_toPerm]
      rw [loadX_mulVec]
      change _ = WithLp.ofLp T.advice (σ (σ z)) • _
      rw [σinv z]
    have total : (outcomeProj T'.out [true] * T'.circ.unitary * loadX T'.inW x) *ᵥ adv =
        lift e base1 ((outcomeProj T.out [true] * T.circ.unitary * loadX T.inW S) *ᵥ
          WithLp.ofLp T.advice) := by
      show (outcomeProj (T.out.map e) [true] *
        Circuit.unitary ((c1 ++ c2) ++ T.circ.map (shiftGate e)) * loadX (List.ofFn iw) x) *ᵥ adv = _
      rw [unitary_append]
      simp only [← Matrix.mulVec_mulVec]
      rw [step1, step3, shift_lift, outcome_lift]
    show ‖act (outcomeProj T'.out [true] * T'.circ.unitary * loadX T'.inW x) T'.advice‖ ^ 2 =
      ‖act (outcomeProj T.out [true] * T.circ.unitary * loadX T.inW S) T.advice‖ ^ 2
    congr 1
    unfold act
    show ‖(WithLp.toLp 2 ((outcomeProj T'.out [true] * T'.circ.unitary * loadX T'.inW x) *ᵥ adv) :
      EuclideanSpace ℂ (Qubits N))‖ = _
    rw [total, norm_lift]

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

theorem net_rewire {F : (ℕ → Bool) → List Bool} {s : ℕ} (hF : Net F s) (l : List (Bool ⊕ ℕ)) :
    Net (fun x => l.map (Sum.elim id (fun i => (F x).getD i false))) (s + 2) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  have hv : ∀ x : ℕ → Bool, vals x (gs ++ [.const false, .const true]) =
      vals x gs ++ [false, true] := by
    intro x
    have e : gs ++ [MIPRE.SAT.Gate.const false, .const true] =
        (gs ++ [.const false]) ++ [.const true] := by simp
    rw [e, vals_snoc, vals_snoc]
    simp [MIPRE.SAT.Gate.eval]
  have hz : ∀ x : ℕ → Bool, (vals x gs ++ [false, true]).getD gs.length false = false := by
    intro x
    rw [List.getD_append_right _ _ _ _ (by rw [length_vals]), length_vals, Nat.sub_self]
    rfl
  have ho : ∀ x : ℕ → Bool, (vals x gs ++ [false, true]).getD (gs.length + 1) false = true := by
    intro x
    rw [List.getD_append_right _ _ _ _ (by rw [length_vals]; omega), length_vals,
      Nat.add_sub_cancel_left]
    rfl
  refine ⟨gs ++ [.const false, .const true],
    l.map (Sum.elim (fun b => if b then gs.length + 1 else gs.length)
      (fun i => ps.getD i gs.length)), by simp; omega, ?_, fun x => ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    simp only [List.length_append, List.length_cons, List.length_nil]
    cases q with
    | inl b => cases b <;> simp
    | inr i =>
      simp only [Sum.elim_inr]
      by_cases hi : i < ps.length
      · rw [List.getD_eq_getElem _ _ hi]
        have := h2 _ (List.getElem_mem hi)
        omega
      · rw [List.getD_eq_default _ _ (by omega)]; omega
  · rw [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp, hv]
    cases q with
    | inl b =>
      cases b
      · exact (hz x).symm
      · exact (ho x).symm
    | inr i =>
      simp only [Sum.elim_inr, h3 x]
      by_cases hi : i < ps.length
      · have hlt : ps[i] < (vals x gs).length := by
          rw [length_vals]; exact h2 _ (List.getElem_mem hi)
        rw [List.getD_eq_getElem ps _ hi, List.getD_append _ _ _ _ hlt,
          List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      · rw [List.getD_eq_default ps _ (by omega), hz,
          List.getD_eq_default _ _ (by simpa using hi)]

/-- The first `n` input bits. -/
theorem net_inputs (n : ℕ) : Net (fun x => List.ofFn (fun i : Fin n => x i)) n :=
  (Net.ofFn (fun (i : Fin n) x => x i) 1 (fun i => Net.input i)).mono (by omega)

/-- Every bit of `f a` is a constant or a fixed bit of `V a`, uniformly in `a`. -/
def Wired {α : Type} (V : α → ℕ → Bool) (f : α → Bits) : Prop :=
  ∃ l : List (Bool ⊕ ℕ), ∀ a, f a = l.map (Sum.elim id (V a))

lemma Wired.const {α : Type} (V : α → ℕ → Bool) (s : Bits) : Wired V (fun _ => s) :=
  ⟨s.map Sum.inl, fun a => by simp⟩

lemma Wired.append {α : Type} {V : α → ℕ → Bool} {f g : α → Bits} (hf : Wired V f)
    (hg : Wired V g) : Wired V (fun a => f a ++ g a) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨l', hl'⟩ := hg
  exact ⟨l ++ l', fun a => by simp [hl a, hl' a]⟩

lemma Wired.vars {α : Type} {V : α → ℕ → Bool} {f : α → Bits} (L : ℕ) (idx : Fin L → ℕ)
    (h : ∀ a, f a = List.ofFn (fun i => V a (idx i))) : Wired V f :=
  ⟨List.ofFn fun i => Sum.inr (idx i), fun a => by
    rw [h a, List.map_ofFn]; rfl⟩

lemma Wired.packOne {α : Type} {V : α → ℕ → Bool} {f : α → Bits} (hf : Wired V f) :
    Wired V (fun a => TightPQRepetition.Main.packOne (f a)) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l.flatMap (fun q => [Sum.inl true, q]) ++ [Sum.inl false], fun a => ?_⟩
  simp [TightPQRepetition.Main.packOne, hl a, List.map_flatMap, List.flatMap_map]

lemma Wired.pack {α ι : Type} {V : α → ℕ → Bool} (l : List ι) (f : ι → α → Bits)
    (hf : ∀ i ∈ l, Wired V (f i)) :
    Wired V (fun a => TightPQRepetition.Main.pack (l.map fun i => f i a)) := by
  induction l with
  | nil => exact Wired.const V []
  | cons i l ih =>
    have h := (hf i (by simp)).packOne.append (ih fun j hj => hf j (by simp [hj]))
    have e : (fun a => TightPQRepetition.Main.pack ((i :: l).map fun i => f i a)) =
        fun a => TightPQRepetition.Main.packOne (f i a) ++
          TightPQRepetition.Main.pack (l.map fun i => f i a) := by
      funext a; simp [TightPQRepetition.Main.pack]
    rw [e]; exact h

end TightPQRepetition.Main.Dev.Rev
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Prob

open QAlgorithms Matrix TightPQRepetition.Main

lemma embedOp_mul_eq {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  classical
  ext y z
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : ∃ b, w b = a then u h.choose else y a
    have hfw : ∀ u, f u ∘ w = u := by
      intro u; funext b
      have h : ∃ b', w b' = w b := ⟨b, rfl⟩
      have : h.choose = b := w.injective h.choose_spec
      simp [f, h, this]
    have hfo : ∀ u a, a ∉ Set.range w → f u a = y a := by
      intro u a ha
      have : ¬ ∃ b, w b = a := fun h => ha h
      simp [f, this]
    have hinj : Function.Injective f := fun u v h => by
      rw [← hfw u, ← hfw v, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hfo u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => by
        rw [hfo u a ha]; exact hyz a ha
      rw [if_pos h1, if_pos h2, hfw]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.2 ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : ∃ b, w b = a
        · simp only [f, dif_pos ha, Function.comp_apply, ha.choose_spec]
        · rw [hfo _ a ha]; exact h1 a ha
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
    all_goals simp

lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  classical
  ext y z
  simp only [embedOp, Matrix.star_apply, Matrix.of_apply]
  have : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔ (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

lemma embedOp_unitary {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [embedOp_star, ← embedOp_mul_eq, hA, embedOp_one]

lemma circuit_unitary {n : ℕ} (c : QCircuit n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  unfold Circuit.unitary
  refine list_prod_mem (fun x hx => ?_)
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨g, _, rfl⟩ := hx
  exact embedOp_unitary g.mem.2 g.wires

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

/-! Circuit tools: inverses, supports, and XOR-ing a netlist into target wires with clean
ancillas. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob

variable {n : ℕ}

/-! ### Inverses -/

def ginv (g : GateApp smallGates n) : GateApp smallGates n :=
  ⟨⟨g.gate.arity, star g.gate.mat⟩, ⟨g.mem.1, Unitary.star_mem g.mem.2⟩, g.wires⟩

def cinv (c : QCircuit n) : QCircuit n := (c.map ginv).reverse

lemma unitary_cinv (c : QCircuit n) : Circuit.unitary (cinv c) = star (Circuit.unitary c) := by
  induction c with
  | nil => simp [cinv, unitary_nil]
  | cons g c ih =>
    have : cinv (g :: c) = cinv c ++ [ginv g] := by simp [cinv]
    rw [this, unitary_append, unitary_cons, unitary_cons, unitary_nil, one_mul, ih, star_mul]
    congr 1
    exact (embedOp_star _ _).symm

lemma length_cinv (c : QCircuit n) : (cinv c).length = c.length := by simp [cinv]

lemma unitary_star_mul (c : QCircuit n) :
    star (Circuit.unitary c) * Circuit.unitary c = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (circuit_unitary c)

lemma Maps.inv {c : QCircuit n} {y y' : Qubits n} (h : Maps c y y') : Maps (cinv c) y' y := by
  unfold Maps at *
  rw [unitary_cinv, ← h, Matrix.mulVec_mulVec, unitary_star_mul, Matrix.one_mulVec]

/-! ### Supports -/

/-- Every gate of `c` acts on wires satisfying `P` only. -/
def On (P : Fin n → Prop) (c : QCircuit n) : Prop := ∀ g ∈ c, ∀ a, P (g.wires a)

lemma On.append {P : Fin n → Prop} {c d : QCircuit n} (hc : On P c) (hd : On P d) :
    On P (c ++ d) := fun g hg => by
  rcases List.mem_append.1 hg with h | h
  · exact hc g h
  · exact hd g h

lemma On.cinv {P : Fin n → Prop} {c : QCircuit n} (hc : On P c) : On P (cinv c) := by
  intro g hg a
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hg)
  exact hc g' hg' a

lemma On.mono {P Q : Fin n → Prop} {c : QCircuit n} (hc : On P c) (h : ∀ a, P a → Q a) : On Q c :=
  fun g hg a => h _ (hc g hg a)

lemma On.shift {P : Fin n → Prop} {k : ℕ} (e : Fin k ↪ Fin n) (c : QCircuit k)
    (h : ∀ a, P (e a)) : On P (c.map (shiftGate e)) := by
  intro g hg a
  obtain ⟨g', _, rfl⟩ := List.mem_map.1 hg
  exact h _

lemma maps_shift {k : ℕ} (e : Fin k ↪ Fin n) {c : QCircuit k} {z z' : Qubits k} (h : Maps c z z')
    {y y' : Qubits n} (h1 : y ∘ e = z) (h2 : y' ∘ e = z')
    (h3 : ∀ a, a ∉ Set.range e → y' a = y a) : Maps (c.map (shiftGate e)) y y' := by
  have key : ∀ (u : Qubits k) (v : Qubits n), v ∘ e = u → (∀ a, a ∉ Set.range e → v a = y a) →
      lift e y (Pi.single u 1) = Pi.single v 1 := by
    intro u v hu hv
    funext w
    unfold lift
    by_cases hw : w = v
    · subst hw
      rw [if_pos hv, hu, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hw]
      split_ifs with h4
      · rw [Pi.single_eq_of_ne]
        intro e1
        apply hw
        funext a
        by_cases ha : a ∈ Set.range e
        · obtain ⟨b, rfl⟩ := ha
          exact (congrFun e1 b).trans (congrFun hu b).symm
        · rw [h4 a ha, hv a ha]
      · rfl
  unfold Maps at *
  rw [← key z y h1 (fun _ _ => rfl), shift_lift, h, key z' y' h2 h3]

/-! ### XOR-ing the values of a netlist into target wires -/

lemma flipMask_ofFn {k m : ℕ} (e : Fin m → Fin k) (he : Function.Injective e) (v : Fin m → Bool)
    (a : Fin m) : flipMask (List.ofFn e) (List.ofFn v) (e a) = v a := by
  rw [Bool.eq_iff_iff, flipMask_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [List.getElem?_ofFn] at h1 h2
    split_ifs at h1 h2 with hi
    have : (⟨i, hi⟩ : Fin m) = a := he (Option.some.inj h1)
    rw [this] at h2
    exact Option.some.inj h2
  · intro h
    exact ⟨a.val, by simp, by simp [h]⟩

/-- On a register of `nx` source, `nt` target and `g` ancilla wires: XOR the values of the netlist
into the targets and return the ancillas to zero. -/
lemma gadget_small (G : (ℕ → Bool) → List Bool) (t : ℕ) (hG : Net G t) (nx nt : ℕ) :
    ∃ g : ℕ, g ≤ t ∧ ∃ c : QCircuit (nx + g + nt), c.length ≤ 18 * t + nt ∧
      ∀ y : Qubits (nx + g + nt), (∀ k : Fin g, y (Fin.castAdd nt (Fin.natAdd nx k)) = false) →
        Maps c y (Function.extend (Fin.natAdd (nx + g))
          (fun j => xor (y (Fin.natAdd (nx + g) j))
            ((G (inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) y)).getD j.val false)) y) := by
  classical
  obtain ⟨gs, ps, hlen, hps, hFx⟩ := hG
  refine ⟨gs.length, hlen, ?_⟩
  set g := gs.length with hg
  let iw : Fin nx → Fin (nx + g) := Fin.castAdd g
  let aw : Fin gs.length → Fin (nx + g) := Fin.natAdd nx
  have haw : Function.Injective aw := Fin.natAdd_injective _ _
  have hd : ∀ i k, iw i ≠ aw k := fun i k h => by
    have := congrArg Fin.val h
    simp only [iw, aw, Fin.val_castAdd, Fin.val_natAdd] at this
    have := i.2
    omega
  obtain ⟨s, hs, hsim⟩ := exists_sim iw gs aw haw hd
  let e1 : Fin (nx + g) ↪ Fin (nx + g + nt) := Fin.castAddEmb nt
  let tg : Fin nt → Fin (nx + g + nt) := Fin.natAdd (nx + g)
  let w : List (Fin (nx + g + nt)) := List.ofFn tg
  let src : ℕ → Bool ⊕ Fin (nx + g + nt) := fun p =>
    if h : p < gs.length then Sum.inr (e1 (aw ⟨p, h⟩)) else Sum.inl false
  let srcs : List (Bool ⊕ Fin (nx + g + nt)) :=
    List.ofFn fun j : Fin nt => if h : j.val < ps.length then src ps[j.val] else Sum.inl false
  have htg : Function.Injective tg := Fin.natAdd_injective _ _
  have he1_tg : ∀ (a : Fin (nx + g)) (j : Fin nt), e1 a ≠ tg j := fun a j h => by
    have := congrArg Fin.val h
    change a.val = nx + g + j.val at this
    have := a.2
    omega
  have hw : w.Nodup := List.nodup_ofFn.2 htg
  have hsrc : ∀ a, Sum.inr a ∈ srcs → a ∉ w := by
    intro a ha haw'
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 ha
    obtain ⟨j', hj'⟩ := List.mem_ofFn.1 haw'
    split_ifs at hj with h
    simp only [src] at hj
    split_ifs at hj with h'
    exact he1_tg _ j' ((Sum.inr.inj hj).trans hj'.symm)
  obtain ⟨l, hl, hload⟩ := exists_xorLoad w srcs hw hsrc
  refine ⟨s.map (shiftGate e1) ++ l ++ cinv (s.map (shiftGate e1)), ?_, fun y hy => ?_⟩
  · have : l.length ≤ nt := by simpa [w] using hl
    simp only [List.length_append, length_cinv, List.length_map]
    omega
  have hz : ∀ k, (y ∘ e1) (aw k) = false := fun k => hy k
  obtain ⟨z1, m1, k1, v1⟩ := hsim (y ∘ e1) hz
  have inp_eq : inpOf iw (y ∘ e1) = inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) y := rfl
  set O := G (inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) y) with hO
  set y' := Function.extend tg (fun j => xor (y (tg j)) (O.getD j.val false)) y with hy'
  have y'_off : ∀ a : Fin (nx + g), y' (e1 a) = y (e1 a) := fun a => by
    rw [hy', Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => he1_tg a j hj.symm)]
  have y'_tg : ∀ j, y' (tg j) = xor (y (tg j)) (O.getD j.val false) := fun j => by
    rw [hy', htg.extend_apply]
  have notin : ∀ a, a ∉ Set.range e1 → ∃ j, a = tg j := by
    intro a ha
    induction a using Fin.addCases with
    | left a => exact absurd ⟨a, rfl⟩ ha
    | right j => exact ⟨j, rfl⟩
  -- compute
  set y1 := Function.extend e1 z1 y with hy1
  have y1_e : ∀ a, y1 (e1 a) = z1 a := fun a => by rw [hy1, e1.injective.extend_apply]
  have y1_tg : ∀ j, y1 (tg j) = y (tg j) := fun j => by
    rw [hy1, Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => he1_tg a j ha)]
  have M1 : Maps (s.map (shiftGate e1)) y y1 :=
    maps_shift e1 m1 rfl (funext y1_e) (fun a ha => Function.extend_apply' _ _ _ ha)
  -- load
  set y2 := Function.extend e1 z1 y' with hy2
  have y2_e : ∀ a, y2 (e1 a) = z1 a := fun a => by rw [hy2, e1.injective.extend_apply]
  have y2_tg : ∀ j, y2 (tg j) = y' (tg j) := fun j => by
    rw [hy2, Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => he1_tg a j ha)]
  have M2 : Maps l y1 y2 := by
    have hval : srcs.map (Sum.elim id y1) = List.ofFn fun j : Fin nt => O.getD j.val false := by
      simp only [srcs, List.map_ofFn]
      refine congrArg List.ofFn (funext fun j => ?_)
      have hOx : O = ps.map fun p =>
          (vals (inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) y) gs).getD p false := hFx _
      simp only [Function.comp]
      split_ifs with h
      · have hp : ps[j.val] < gs.length := hps _ (List.getElem_mem h)
        simp only [src, dif_pos hp, Sum.elim_inr]
        rw [y1_e, v1 ⟨_, hp⟩, inp_eq, hOx, List.getD_eq_getElem (ps.map _) _ (by simpa using h),
          List.getElem_map]
      · simp only [Sum.elim_inl, id]
        rw [hOx, List.getD_eq_default _ _ (by simpa using h)]
    have := hload y1
    rw [hval] at this
    have e : (fun a => xor (y1 a) (flipMask w (List.ofFn fun j : Fin nt => O.getD j.val false) a))
        = y2 := by
      funext a
      by_cases ha : a ∈ Set.range e1
      · obtain ⟨b, rfl⟩ := ha
        have : flipMask w (List.ofFn fun j : Fin nt => O.getD j.val false) (e1 b) = false := by
          refine flipMask_notMem _ _ _ (fun h => ?_)
          obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
          exact he1_tg b j hj.symm
        rw [this, Bool.xor_false, y1_e, y2_e]
      · obtain ⟨j, rfl⟩ := notin a ha
        rw [flipMask_ofFn tg htg, y1_tg, y2_tg, y'_tg]
    rwa [e] at this
  -- uncompute
  have M3 : Maps (cinv (s.map (shiftGate e1))) y2 y' := by
    apply Maps.inv
    have e : y' ∘ e1 = y ∘ e1 := funext y'_off
    exact maps_shift e1 m1 e (funext y2_e) (fun a ha => Function.extend_apply' _ _ _ ha)
  exact (M1.append M2).append M3

/-- **The XOR gadget.** Sources `src`, targets `tgt` and ancillas `scr` are disjoint wires of a
big register. -/
lemma gadget (G : (ℕ → Bool) → List Bool) (t : ℕ) (hG : Net G t) {nx nt S : ℕ} (ht : t ≤ S)
    (src : Fin nx ↪ Fin n) (tgt : Fin nt ↪ Fin n) (scr : Fin S ↪ Fin n)
    (h1 : ∀ i j, src i ≠ tgt j) (h2 : ∀ i k, src i ≠ scr k) (h3 : ∀ j k, tgt j ≠ scr k) :
    ∃ c : QCircuit n, c.length ≤ 18 * t + nt ∧
      On (fun a => a ∈ Set.range src ∨ a ∈ Set.range tgt ∨ a ∈ Set.range scr) c ∧
      ∀ y : Qubits n, (∀ k, y (scr k) = false) →
        Maps c y (Function.extend tgt
          (fun j => xor (y (tgt j)) ((G (inpOf src y)).getD j.val false)) y) := by
  classical
  obtain ⟨g, hg, c, hc, hm⟩ := gadget_small G t hG nx nt
  let f : Fin (nx + g + nt) → Fin n :=
    Fin.append (Fin.append src (fun k : Fin g => scr (Fin.castLE (hg.trans ht) k))) tgt
  have f1 : ∀ i, f (Fin.castAdd nt (Fin.castAdd g i)) = src i := fun i => by
    simp only [f, Fin.append_left]
  have f2 : ∀ k, f (Fin.castAdd nt (Fin.natAdd nx k)) = scr (Fin.castLE (hg.trans ht) k) :=
    fun k => by simp only [f, Fin.append_left, Fin.append_right]
  have f3 : ∀ j, f (Fin.natAdd (nx + g) j) = tgt j := fun j => by
    simp only [f, Fin.append_right]
  have hf : Function.Injective f := by
    have inj1 : Function.Injective
        (Fin.append src (fun k : Fin g => scr (Fin.castLE (hg.trans ht) k))) :=
      Fin.append_injective_iff.2 ⟨src.injective,
        fun a b h => Fin.castLE_injective _ (scr.injective h), fun i k => h2 i _⟩
    refine Fin.append_injective_iff.2 ⟨inj1, tgt.injective, fun a j => ?_⟩
    induction a using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h1 i j
    | right k => rw [Fin.append_right]; exact (h3 j _).symm
  let e : Fin (nx + g + nt) ↪ Fin n := ⟨f, hf⟩
  have range : ∀ a, e a ∈ Set.range src ∨ e a ∈ Set.range tgt ∨ e a ∈ Set.range scr := by
    intro a
    change f a ∈ Set.range src ∨ f a ∈ Set.range tgt ∨ f a ∈ Set.range scr
    induction a using Fin.addCases with
    | left a =>
      induction a using Fin.addCases with
      | left i => exact Or.inl ⟨i, (f1 i).symm⟩
      | right k => exact Or.inr (Or.inr ⟨_, (f2 k).symm⟩)
    | right j => exact Or.inr (Or.inl ⟨j, (f3 j).symm⟩)
  refine ⟨c.map (shiftGate e), by simpa using hc, On.shift e c range, fun y hy => ?_⟩
  set y' := Function.extend tgt
    (fun j => xor (y (tgt j)) ((G (inpOf src y)).getD j.val false)) y with hy'
  have z0 : ∀ k : Fin g, (y ∘ e) (Fin.castAdd nt (Fin.natAdd nx k)) = false := fun k => by
    show y (f _) = false
    rw [f2]; exact hy _
  have inp_eq : inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) (y ∘ e) = inpOf src y := by
    funext i
    unfold inpOf
    split_ifs with h
    · show y (f _) = _
      rw [f1]
    · rfl
  have y'_tg : ∀ j, y' (tgt j) = xor (y (tgt j)) ((G (inpOf src y)).getD j.val false) :=
    fun j => by rw [hy', tgt.injective.extend_apply]
  have y'_off : ∀ a, (∀ j, tgt j ≠ a) → y' a = y a := fun a ha => by
    rw [hy', Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => ha j hj)]
  refine maps_shift e (hm (y ∘ e) z0) rfl ?_ ?_
  · funext a
    rw [inp_eq]
    show y' (f a) = _
    induction a using Fin.addCases with
    | left a =>
      have hne : ∀ j : Fin nt, Fin.natAdd (nx + g) j ≠ Fin.castAdd nt a := fun j h => by
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        have := a.2
        omega
      rw [Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hne j hj)]
      refine y'_off _ (fun j h => ?_)
      have := hf (show f (Fin.natAdd (nx + g) j) = f (Fin.castAdd nt a) by rw [f3]; exact h)
      exact hne j this
    | right j =>
      rw [(Fin.natAdd_injective _ _).extend_apply, f3, y'_tg]
      show xor (y (tgt j)) _ = xor (y (f _)) _
      rw [f3]
  · intro a ha
    exact y'_off a (fun j h => ha ⟨Fin.natAdd (nx + g) j, (f3 j).trans h⟩)

end TightPQRepetition.Main.Dev.L54
end

section
set_option autoImplicit false

/-! Linear-algebra part of Lemma 4.3: the sample register, the returned state, the reflection
oracle and the trace-distance bound. -/

namespace TightPQRepetition.Main.Dev.L43

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Rev
open scoped ComplexConjugate ComplexOrder

/-! ## Sums over registers -/

lemma sum_append {a b : ℕ} {β : Type*} [AddCommMonoid β] (F : Qubits (a + b) → β) :
    ∑ y, F y = ∑ s : Qubits a, ∑ t : Qubits b, F (Fin.append s t) := by
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_assemble {c L i : ℕ} {β : Type*} [AddCommMonoid β]
    (F : Qubits (OREIWires c L i) → β) :
    ∑ y, F y = ∑ o : Qubits 1, ∑ r : Qubits c, ∑ e : Qubits L, ∑ x : Qubits i,
      F (assemble o r e x) := by
  rw [sum_append (a := 1 + c + L) (b := i), sum_append (a := 1 + c) (b := L),
    sum_append (a := 1) (b := c)]
  rfl

@[simp] lemma sliceO_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceO (assemble o r e x) = o := by
  funext a; simp [sliceO, assemble]

@[simp] lemma sliceR_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceR (assemble o r e x) = r := by
  funext a; simp only [sliceR, assemble, Fin.append_left, Fin.append_right]

@[simp] lemma sliceE_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceE (assemble o r e x) = e := by
  funext a; simp only [sliceE, assemble, Fin.append_left, Fin.append_right]

@[simp] lemma sliceI_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceI (assemble o r e x) = x := by
  funext a; simp only [sliceI, assemble, Fin.append_right]

/-! ## The sample state -/

noncomputable abbrev amp (c L : ℕ) (f : Bits → Bits) := sampleAmp c L f

/-- The sampler writes `L` bits on `c` coins. -/
def Good (c L : ℕ) (f : Bits → Bits) : Prop := ∀ r : Bits, r.length = c → (f r).length = L

lemma sum_amp {c L : ℕ} {f : Bits → Bits} (hf : Good c L f) :
    ∑ r : Qubits c, ∑ e : Qubits L, Complex.normSq (amp c L f r e) = 1 := by
  have key : ∀ r : Qubits c, ∑ e : Qubits L, Complex.normSq (amp c L f r e) = ((2 : ℝ) ^ c)⁻¹ := by
    intro r
    have hl : (f (toBits r)).length = L := hf _ (by simp [toBits])
    let e0 : Qubits L := fun j => (f (toBits r))[j.val]'(by rw [hl]; exact j.2)
    have he0 : toBits e0 = f (toBits r) := by
      refine List.ext_getElem (List.length_ofFn.trans hl.symm) (fun k h1 h2 => ?_)
      simp [toBits, e0]
    rw [Finset.sum_eq_single e0]
    · unfold amp sampleAmp
      rw [if_pos he0, Complex.normSq_ofReal, ← mul_inv, ← mul_pow,
        Real.mul_self_sqrt (by norm_num)]
    · intro e _ he
      unfold amp sampleAmp
      rw [if_neg, map_zero]
      intro h
      exact he (List.ofFn_injective (h.trans he0.symm))
    · simp
  rw [Finset.sum_congr rfl (fun r _ => key r)]
  simp

lemma sum_amp_C {c L : ℕ} {f : Bits → Bits} (hf : Good c L f) :
    ∑ r : Qubits c, ∑ e : Qubits L, conj (amp c L f r e) * amp c L f r e = 1 := by
  have := congrArg (fun t : ℝ => (t : ℂ)) (sum_amp hf)
  simpa [Complex.normSq_eq_conj_mul_self] using this

/-- `⟨D|ψ(o, ·, ·, x)⟩`. -/
noncomputable def uvec (c L i : ℕ) (f : Bits → Bits) (v : Qubits (OREIWires c L i) → ℂ)
    (p : Qubits 1 × Qubits i) : ℂ :=
  ∑ r : Qubits c, ∑ e : Qubits L, conj (amp c L f r e) * v (assemble p.1 r e p.2)

lemma proj_apply (c L i : ℕ) (f : Bits → Bits) (v : Qubits (OREIWires c L i) → ℂ)
    (o : Qubits 1) (r : Qubits c) (e : Qubits L) (x : Qubits i) :
    (sampleProj c L i f *ᵥ v) (assemble o r e x) = amp c L f r e * uvec c L i f v (o, x) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_assemble]
  have h : ∀ (o' : Qubits 1) (r' : Qubits c) (e' : Qubits L) (x' : Qubits i),
      sampleProj c L i f (assemble o r e x) (assemble o' r' e' x') * v (assemble o' r' e' x') =
      if o = o' then (if x = x' then
        amp c L f r e * (conj (amp c L f r' e') * v (assemble o' r' e' x')) else 0) else 0 := by
    intro o' r' e' x'
    simp only [sampleProj, Matrix.of_apply, sliceO_assemble, sliceI_assemble, sliceR_assemble,
      sliceE_assemble, ite_and]
    split_ifs <;> simp [amp, mul_assoc]
  simp only [h]
  rw [Finset.sum_eq_single o]
  · simp only [if_true, Finset.sum_ite_eq, Finset.mem_univ, uvec, Finset.mul_sum]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-! ## The returned state -/

lemma returnedState_apply {c L i : ℕ} {f : Bits → Bits} (hf : Good c L f)
    (ψ : EuclideanSpace ℂ (Qubits (OREIWires c L i))) (p q : Qubits 1 × Qubits i) :
    returnedState c L i f ψ p q =
      uvec c L i f (WithLp.ofLp ψ) p * conj (uvec c L i f (WithLp.ofLp ψ) q) := by
  simp only [returnedState, Matrix.of_apply, act, proj_apply, Prod.mk.eta]
  have h : ∀ (r : Qubits c) (e : Qubits L),
      amp c L f r e * uvec c L i f (WithLp.ofLp ψ) p *
        conj (amp c L f r e * uvec c L i f (WithLp.ofLp ψ) q) =
      (conj (amp c L f r e) * amp c L f r e) *
        (uvec c L i f (WithLp.ofLp ψ) p * conj (uvec c L i f (WithLp.ofLp ψ) q)) := by
    intro r e
    rw [map_mul]; ring
  simp only [h, ← Finset.sum_mul]
  rw [sum_amp_C hf, one_mul]

/-! ## The reflection oracle -/

/-- The wires `ORE`. -/
def ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) : Qubits (1 + c + L) :=
  Fin.append (Fin.append o r) e

lemma sum_ore {c L : ℕ} {β : Type*} [AddCommMonoid β] (F : Qubits (1 + c + L) → β) :
    ∑ s, F s = ∑ o : Qubits 1, ∑ r : Qubits c, ∑ e : Qubits L, F (ore o r e) := by
  rw [sum_append (a := 1 + c) (b := L), sum_append (a := 1) (b := c)]
  rfl

lemma assemble_eq {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (x : Qubits i) :
    assemble o r e x = Fin.append (ore o r e) x := rfl

lemma ore_surj {c L : ℕ} (s : Qubits (1 + c + L)) : ∃ o r e, s = ore (c := c) (L := L) o r e := by
  obtain ⟨⟨a, e⟩, h⟩ := (Fin.appendEquiv (α := Bool) (1 + c) L).surjective s
  obtain ⟨⟨o, r⟩, h'⟩ := (Fin.appendEquiv (α := Bool) 1 c).surjective a
  refine ⟨o, r, e, ?_⟩
  rw [← h, ← h']; rfl

@[simp] lemma oreFlag_ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    oreFlag (ore o r e) = o 0 := by
  simp only [oreFlag, ore, Fin.append_left]

@[simp] lemma oreCoins_ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    oreCoins (ore o r e) = r := by
  funext a; simp only [oreCoins, ore, Fin.append_left, Fin.append_right]

@[simp] lemma oreSample_ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    oreSample (ore o r e) = e := by
  funext a; simp only [oreSample, ore, Fin.append_right]

def neg1 (o : Qubits 1) : Qubits 1 := fun a => !o a

noncomputable def inD (c L : ℕ) (f : Bits → Bits) (v : Qubits (1 + c + L) → ℂ) (o : Qubits 1) : ℂ :=
  ∑ r : Qubits c, ∑ e : Qubits L, conj (amp c L f r e) * v (ore o r e)

lemma sum_q1 {β : Type*} [AddCommMonoid β] (F : Qubits 1 → β) (o : Qubits 1) :
    ∑ o', F o' = F o + F (neg1 o) := by
  have h : (Finset.univ : Finset (Qubits 1)) = {o, neg1 o} := by
    symm
    rw [Finset.eq_univ_iff_forall]
    intro p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases hp : p 0 <;> cases ho : o 0
    · left; funext a; rw [Subsingleton.elim a 0, hp, ho]
    · right; funext a; rw [Subsingleton.elim a 0, hp]; simp [neg1, ho]
    · right; funext a; rw [Subsingleton.elim a 0, hp]; simp [neg1, ho]
    · left; funext a; rw [Subsingleton.elim a 0, hp, ho]
  rw [h, Finset.sum_pair]
  intro e
  have := congrFun e 0
  cases ho : o 0 <;> simp [neg1, ho] at this

lemma refl_mulVec (c L : ℕ) (f : Bits → Bits) (v : Qubits (1 + c + L) → ℂ)
    (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    (reflectionOracle c L f *ᵥ v) (ore o r e) =
      v (ore o r e) - amp c L f r e * (inD c L f v o - inD c L f v (neg1 o)) := by
  have h : ∀ (o' : Qubits 1) (r' : Qubits c) (e' : Qubits L),
      reflectionOracle c L f (ore o r e) (ore o' r' e') * v (ore o' r' e') =
      (1 : Matrix _ _ ℂ) (ore o r e) (ore o' r' e') * v (ore o' r' e') +
        (if o 0 = o' 0 then -1 else 1) *
          (amp c L f r e * (conj (amp c L f r' e') * v (ore o' r' e'))) := by
    intro o' r' e'
    simp only [reflectionOracle, Matrix.of_apply, oreFlag_ore, oreCoins_ore, oreSample_ore]
    split_ifs with h
    · simp only [amp]; ring
    · have : ore o r e ≠ ore o' r' e' := fun he => h (by
        have := congrArg oreFlag he
        simpa using this)
      rw [Matrix.one_apply_ne this]
      simp only [amp]; ring
  have one : ∑ o' : Qubits 1, ∑ r' : Qubits c, ∑ e' : Qubits L,
      (1 : Matrix _ _ ℂ) (ore o r e) (ore o' r' e') * v (ore o' r' e') = v (ore o r e) := by
    rw [← sum_ore (fun s => (1 : Matrix _ _ ℂ) (ore o r e) s * v s)]
    have := congrFun (Matrix.one_mulVec v) (ore o r e)
    simpa [Matrix.mulVec, dotProduct] using this
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_ore]
  simp only [h, Finset.sum_add_distrib, one, ← Finset.mul_sum]
  rw [sum_q1 _ o, if_pos rfl, if_neg (by cases ho : o 0 <;> simp [neg1, ho])]
  simp only [inD, Finset.mul_sum, neg_one_mul, one_mul, mul_assoc]
  rw [mul_sub]
  simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  ring

/-- The oracle applied to the `ORE` wires of `ORE X`. -/
lemma fib_castAdd {k m : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (v : Qubits (k + m) → ℂ)
    (s : Qubits k) (x : Qubits m) :
    (embedOp M (Fin.castAddEmb m) *ᵥ v) (Fin.append s x) =
      (M *ᵥ fun s' => v (Fin.append s' x)) s := by
  rw [embedOp_mulVec]
  have h1 : (Fin.append s x) ∘ (Fin.castAddEmb m) = s := by
    funext a; simp [Fin.castAddEmb]
  have h2 : ∀ u : Qubits k, Function.extend (Fin.castAddEmb m) u (Fin.append s x) =
      Fin.append u x := by
    intro u
    funext a
    induction a using Fin.addCases with
    | left a =>
      have : Fin.castAdd m a = Fin.castAddEmb m a := rfl
      rw [Fin.append_left, this, (Fin.castAddEmb m).injective.extend_apply]
    | right b =>
      rw [Fin.append_right, Function.extend_apply', Fin.append_right]
      rintro ⟨a, ha⟩
      have := congrArg Fin.val ha
      simp [Fin.castAddEmb] at this
      omega
  simp only [h1, h2]
  rfl

lemma query_apply (c L i : ℕ) (f : Bits → Bits) (v : Qubits (OREIWires c L i) → ℂ)
    (o : Qubits 1) (r : Qubits c) (e : Qubits L) (x : Qubits i) :
    (embedOp (reflectionOracle c L f) (oreWires c L i) *ᵥ v) (assemble o r e x) =
      v (assemble o r e x) -
        amp c L f r e * (uvec c L i f v (o, x) - uvec c L i f v (neg1 o, x)) := by
  have h : oreWires c L i = Fin.castAddEmb (n := 1 + c + L) i := by
    ext a; rfl
  rw [h, assemble_eq, fib_castAdd, refl_mulVec]
  rfl

/-! ## The trace distance bound -/

lemma traceNorm_eq {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    WildeQIT.traceNorm A =
      ∑ k, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k) := by
  have hP : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  unfold WildeQIT.traceNorm
  open scoped MatrixOrder in
  have h0 : (0 : Matrix α α ℂ) ≤ Aᴴ * A := Matrix.nonneg_iff_posSemidef.2 hP
  open scoped MatrixOrder in
  rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc, hH.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ => by simp

lemma traceNorm_nonneg {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    0 ≤ WildeQIT.traceNorm A := by
  rw [traceNorm_eq]
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

end TightPQRepetition.Main.Dev.L43
end

section
set_option autoImplicit false

/-! Circuit part of Lemma 4.3: register splitting, gadgets and the layout of the two distinguishers. -/

namespace TightPQRepetition.Main.Dev.L43

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Rev
open TightPQRepetition.Main.Dev.Prob
open scoped ComplexConjugate ComplexOrder

/-! ## Splitting a big register into an old part and a new part -/

section Join
variable {n m N : ℕ} (h : n + m = N)

def join (z : Qubits n) (x : Qubits m) : Qubits N := fun a => Fin.append z x (Fin.cast h.symm a)

def el : Fin n ↪ Fin N :=
  ⟨fun a => Fin.cast h (Fin.castAdd m a), fun a b e => by
    have := congrArg Fin.val e
    simp at this
    exact Fin.ext this⟩

def er : Fin m ↪ Fin N :=
  ⟨fun a => Fin.cast h (Fin.natAdd n a), fun a b e => by
    have := congrArg Fin.val e
    simp at this
    exact Fin.ext this⟩

@[simp] lemma join_el (z : Qubits n) (x : Qubits m) (a : Fin n) : join h z x (el h a) = z a := by
  subst h; exact Fin.append_left z x a

@[simp] lemma join_er (z : Qubits n) (x : Qubits m) (k : Fin m) : join h z x (er h k) = x k := by
  subst h; exact Fin.append_right z x k

end Join

/-! ## Oracle circuits -/

section Lift
variable {r : ℕ} {a : Fin r → ℕ} {n m N : ℕ} (h : n + m = N)

end Lift

/-- The one-step form of `IsRespectful`. -/
def RStep {c L i : ℕ}
    (st : OracleStep smallGates (fun _ : Fin 1 => 1 + c + L) (OREIWires c L i)) : Prop :=
  match st with
  | .gate g => ∀ a, ∀ b : Fin c, g.wires a ≠ Fin.castAdd i (Fin.castAdd L (Fin.natAdd 1 b))
  | .query _ adj ctrl w _ => adj = false ∧ ctrl = none ∧ HEq w (oreWires c L i)

lemma isRespectful_iff {c L i : ℕ} (C : OREICircuit c L i) :
    IsRespectful C ↔ ∀ st ∈ C, RStep st := Iff.rfl

/-! ## Reversible gadgets -/

section Gadgets
variable {N : ℕ}

/-! ### Gates that stay off the coin wires -/

end Gadgets

/-! ## The layout of the new circuits -/

section Layout
variable (c L i : ℕ)

lemma hsize : OREIWires c L i + (i + 6) = OREIWires c L (i + (i + 6)) := Nat.add_assoc _ _ _

abbrev Big := OREIWires c L (i + (i + 6))

def oA : Fin (OREIWires c L i) := Fin.castAdd i (Fin.castAdd L (Fin.castAdd c 0))
def iA (j : Fin i) : Fin (OREIWires c L i) := Fin.natAdd (1 + c + L) j

def wO : Fin (Big c L i) := el (hsize c L i) (oA c L i)
def wI (j : Fin i) : Fin (Big c L i) := el (hsize c L i) (iA c L i j)

def kB : Fin (i + 6) := ⟨0, by omega⟩
def kO : Fin (i + 6) := ⟨1, by omega⟩
def kI (j : Fin i) : Fin (i + 6) := ⟨2 + j.val, by omega⟩
def kB' : Fin (i + 6) := ⟨2 + i, by omega⟩
def kK : Fin (i + 6) := ⟨3 + i, by omega⟩
def kT : Fin (i + 6) := ⟨4 + i, by omega⟩
def kW : Fin (i + 6) := ⟨5 + i, by omega⟩

abbrev X (k : Fin (i + 6)) : Fin (Big c L i) := er (hsize c L i) k

@[simp] lemma oA_val : (oA c L i).val = 0 := rfl
@[simp] lemma iA_val (j : Fin i) : (iA c L i j).val = 1 + c + L + j.val := rfl
@[simp] lemma wO_val : (wO c L i).val = 0 := rfl
@[simp] lemma wI_val (j : Fin i) : (wI c L i j).val = 1 + c + L + j.val := rfl
@[simp] lemma X_val (k : Fin (i + 6)) : (X c L i k).val = 1 + c + L + i + k.val := rfl

/-! ### The circuits -/

/-! ### The auxiliary register -/

def xP (x : Qubits (i + 6)) : Qubits 1 × Qubits i := (fun _ => x (kO i), fun j => x (kI i j))

def xmk (b : Bool) (p : Qubits 1 × Qubits i) (b' k t w : Bool) : Qubits (i + 6) := fun a =>
  if a.val = 0 then b else if a.val = 1 then p.1 0
  else if h : a.val < 2 + i then
    if h2 : 2 ≤ a.val then p.2 ⟨a.val - 2, by omega⟩ else false
  else if a.val = 2 + i then b' else if a.val = 3 + i then k
  else if a.val = 4 + i then t else w

@[simp] lemma xmk_B (b p b' k t w) : xmk i b p b' k t w (kB i) = b := by simp [xmk, kB]
@[simp] lemma xmk_O (b p b' k t w) : xmk i b p b' k t w (kO i) = p.1 0 := by simp [xmk, kO]
@[simp] lemma xmk_I (b p b' k t w) (j : Fin i) : xmk i b p b' k t w (kI i j) = p.2 j := by
  have h1 : ¬ (2 + j.val = 1) := by omega
  simp [xmk, kI, h1]
@[simp] lemma xmk_B' (b p b' k t w) : xmk i b p b' k t w (kB' i) = b' := by
  have h1 : ¬ (2 + i = 1) := by omega
  simp [xmk, kB', h1]
@[simp] lemma xmk_K (b p b' k t w) : xmk i b p b' k t w (kK i) = k := by
  have h1 : ¬ (3 + i = 1) := by omega
  have h2 : ¬ (3 + i < 2 + i) := by omega
  have h3 : ¬ (3 + i = 2 + i) := by omega
  simp [xmk, kK, h1, h2, h3]
@[simp] lemma xmk_T (b p b' k t w) : xmk i b p b' k t w (kT i) = t := by
  have h1 : ¬ (4 + i = 1) := by omega
  have h2 : ¬ (4 + i < 2 + i) := by omega
  have h3 : ¬ (4 + i = 2 + i) := by omega
  have h4 : ¬ (4 + i = 3 + i) := by omega
  simp [xmk, kT, h1, h2, h3, h4]
@[simp] lemma xmk_W (b p b' k t w) : xmk i b p b' k t w (kW i) = w := by
  have h1 : ¬ (5 + i = 1) := by omega
  have h2 : ¬ (5 + i < 2 + i) := by omega
  have h3 : ¬ (5 + i = 2 + i) := by omega
  have h4 : ¬ (5 + i = 3 + i) := by omega
  have h5 : ¬ (5 + i = 4 + i) := by omega
  simp [xmk, kW, h1, h2, h3, h4, h5]

@[simp] lemma xP_xmk (b p b' k t w) : xP i (xmk i b p b' k t w) = p := by
  refine Prod.ext ?_ ?_
  · funext a; rw [Subsingleton.elim a 0]; simp [xP]
  · funext j; simp [xP]

/-! ### The swap of the two copies -/

end Layout

end TightPQRepetition.Main.Dev.L43
end

section
set_option autoImplicit false

/-! The oracle circuit of one attempt of Algorithm 1 and its action. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.L56
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Concatenation of fixed-length registers -/

section Cat

variable {m : ℕ} (nl : Fin m → ℕ)

def catL (r : (l : Fin m) → Qubits (nl l)) : Bits := (List.ofFn fun l => toBits (r l)).flatten

lemma length_catL (r : (l : Fin m) → Qubits (nl l)) : (catL nl r).length = ∑ l, nl l := by
  rw [catL, List.length_flatten, List.map_ofFn]
  rw [← List.sum_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun l => ?_)
  simp [toBits]

def offs (l : Fin m) : ℕ := (((List.ofFn nl).take l.val)).sum

lemma catL_slice (r : (l : Fin m) → Qubits (nl l)) (l : Fin m) :
    ((catL nl r).drop (offs nl l)).take (nl l) = toBits (r l) := by
  have h1 : ((List.ofFn fun l => toBits (r l)).map List.length) = List.ofFn nl := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun l => by simp [toBits])
  unfold catL offs
  rw [← h1, List.drop_sum_flatten, List.drop_eq_getElem_cons (by simp), List.flatten_cons,
    List.take_left' (by simp [toBits])]
  simp

def catF (r : (l : Fin m) → Qubits (nl l)) : Qubits (∑ l, nl l) := ofBits _ (catL nl r)

lemma toBits_catF (r : (l : Fin m) → Qubits (nl l)) : toBits (catF nl r) = catL nl r :=
  toBits_ofBits _ _ (length_catL nl r)

lemma catF_bij : Function.Bijective (catF nl) := by
  have inj : Function.Injective (catF nl) := by
    intro r r' h
    have : catL nl r = catL nl r' := by rw [← toBits_catF, ← toBits_catF, h]
    funext l
    apply toBits_injective
    rw [← catL_slice, ← catL_slice, this]
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, ?_⟩
  simp [Qubits, Finset.prod_pow_eq_pow_sum]

noncomputable def catE : ((l : Fin m) → Qubits (nl l)) ≃ Qubits (∑ l, nl l) :=
  Equiv.ofBijective _ (catF_bij nl)

lemma toBits_catE (r : (l : Fin m) → Qubits (nl l)) : toBits (catE nl r) = catL nl r :=
  toBits_catF nl r

lemma offs_add_le (l : Fin m) : offs nl l + nl l ≤ ∑ l, nl l := by
  have h1 : ((List.ofFn nl).take (l.val + 1)).sum = offs nl l + nl l := by
    rw [List.sum_take_succ _ _ (by simp)]
    simp [offs]
  rw [← h1, ← List.sum_ofFn]
  conv_rhs => rw [← List.take_append_drop (l.val + 1) (List.ofFn nl)]
  rw [List.sum_append]
  exact Nat.le_add_right _ _

lemma catE_apply (r : (l : Fin m) → Qubits (nl l)) (l : Fin m) (k : Fin (nl l)) :
    catE nl r ⟨offs nl l + k.val, lt_of_lt_of_le (Nat.add_lt_add_left k.2 _) (offs_add_le nl l)⟩
      = r l k := by
  have h := catL_slice nl r l
  have hk : k.val < (((catL nl r).drop (offs nl l)).take (nl l)).length := by
    rw [h]; simp [toBits]
  have h2 : (((catL nl r).drop (offs nl l)).take (nl l)).getD k.val false = r l k := by
    rw [h]
    rw [toBits, List.getD_eq_getElem (List.ofFn (r l)) _ (by simp), List.getElem_ofFn]
  rw [← h2]
  show (catL nl r).getD (offs nl l + k.val) false = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt k.2,
    List.getElem?_drop]

lemma eq_of_flatten_eq : ∀ (L L' : List Bits), L.map List.length = L'.map List.length →
    L.flatten = L'.flatten → L = L'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: L, b :: L', h, e => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatten_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e h.1
    rw [e1, eq_of_flatten_eq L L' h.2 e2]

end Cat

/-! ### The registers -/

variable (x : RedCtx) (S : ℕ)

abbrev rf : Fin x.m → ℕ := fun l => x.rLen l
abbrev ef : Fin x.m → ℕ := fun l => x.eLen l
abbrev cc : ℕ := ∑ l, rf x l
abbrev ee : ℕ := ∑ l, ef x l
abbrev ii : ℕ := x.B.n + 1 + S
abbrev NN : ℕ := OREIWires (cc x) (ee x) (ii x S)

def wO : Fin (NN x S) := ⟨0, by simp only [NN, OREIWires]; omega⟩
def wE (k : Fin (ee x)) : Fin (NN x S) :=
  ⟨1 + cc x + k.val, by have := k.2; simp only [NN, OREIWires]; omega⟩
def wW (a : Fin x.B.n) : Fin (NN x S) :=
  ⟨1 + cc x + ee x + a.val, by have := a.2; simp only [NN, OREIWires, ii]; omega⟩
def wA : Fin (NN x S) := ⟨1 + cc x + ee x + x.B.n, by simp only [NN, OREIWires, ii]; omega⟩
def wS (k : Fin S) : Fin (NN x S) :=
  ⟨1 + cc x + ee x + (x.B.n + 1) + k.val, by have := k.2; simp only [NN, OREIWires, ii]; omega⟩

def q1 (o : Fin 2) : Qubits 1 := fun _ => decide (o = 1)

def mkI (w : x.Wq) (a : Bool) : Qubits (ii x S) :=
  Fin.append (Fin.append w (fun _ : Fin 1 => a)) (fun _ : Fin S => false)

/-- The basis state of `W R E O` and the bit `A`, with clean ancillas. -/
noncomputable def jj (p : x.Tp × Bool) : Qubits (NN x S) :=
  assemble (q1 p.1.2) (catE (rf x) p.1.1.2.1) (catE (ef x) p.1.1.2.2) (mkI x S p.1.1.1 p.2)

noncomputable def Vv (f : x.Tp × Bool → ℂ) : Qubits (NN x S) → ℂ :=
  ∑ p, f p • Pi.single (jj x S p) 1

lemma assemble_O (o : Qubits 1) (r : Qubits (cc x)) (e : Qubits (ee x)) (y : Qubits (ii x S)) :
    assemble o r e y (wO x S) = o 0 := by
  have : wO x S = Fin.castAdd (ii x S) (Fin.castAdd (ee x) (Fin.castAdd (cc x) (0 : Fin 1))) :=
    Fin.ext rfl
  rw [this]
  simp only [assemble, Fin.append_left]

lemma assemble_E (o : Qubits 1) (r : Qubits (cc x)) (e : Qubits (ee x)) (y : Qubits (ii x S))
    (k : Fin (ee x)) : assemble o r e y (wE x S k) = e k := by
  have : wE x S k = Fin.castAdd (ii x S) (Fin.natAdd (1 + cc x) k) := Fin.ext rfl
  rw [this]
  simp only [assemble, Fin.append_left, Fin.append_right]

lemma assemble_I (o : Qubits 1) (r : Qubits (cc x)) (e : Qubits (ee x)) (y : Qubits (ii x S))
    (k : Fin (ii x S)) : assemble o r e y (Fin.natAdd (1 + cc x + ee x) k) = y k := by
  simp only [assemble, Fin.append_right]

def iW (a : Fin x.B.n) : Fin (ii x S) := Fin.castAdd S (Fin.castAdd 1 a)
def iA : Fin (ii x S) := Fin.castAdd S (Fin.natAdd x.B.n (0 : Fin 1))
def iS (k : Fin S) : Fin (ii x S) := Fin.natAdd (x.B.n + 1) k

lemma wW_eq (a : Fin x.B.n) : wW x S a = Fin.natAdd (1 + cc x + ee x) (iW x S a) := Fin.ext rfl
lemma wA_eq : wA x S = Fin.natAdd (1 + cc x + ee x) (iA x S) := Fin.ext rfl
lemma wS_eq (k : Fin S) : wS x S k = Fin.natAdd (1 + cc x + ee x) (iS x S k) := Fin.ext (by
  simp only [wS, iS, Fin.val_natAdd]; omega)

@[simp] lemma mkI_W (w : x.Wq) (a : Bool) (b : Fin x.B.n) : mkI x S w a (iW x S b) = w b := by
  simp only [mkI, iW, Fin.append_left]
@[simp] lemma mkI_A (w : x.Wq) (a : Bool) : mkI x S w a (iA x S) = a := by
  simp only [mkI, iA, Fin.append_left, Fin.append_right]
@[simp] lemma mkI_S (w : x.Wq) (a : Bool) (k : Fin S) : mkI x S w a (iS x S k) = false := by
  simp only [mkI, iS, Fin.append_right]

lemma jj_O (p : x.Tp × Bool) : jj x S p (wO x S) = decide (p.1.2 = 1) := by
  rw [jj, assemble_O]; rfl
lemma jj_E (p : x.Tp × Bool) (k : Fin (ee x)) : jj x S p (wE x S k) = catE (ef x) p.1.1.2.2 k := by
  rw [jj, assemble_E]
lemma jj_W (p : x.Tp × Bool) (a : Fin x.B.n) : jj x S p (wW x S a) = p.1.1.1 a := by
  rw [jj, wW_eq, assemble_I, mkI_W]
lemma jj_A (p : x.Tp × Bool) : jj x S p (wA x S) = p.2 := by
  rw [jj, wA_eq, assemble_I, mkI_A]
lemma jj_S (p : x.Tp × Bool) (k : Fin S) : jj x S p (wS x S k) = false := by
  rw [jj, wS_eq, assemble_I, mkI_S]

def clean (y : Qubits (ii x S)) : Prop := ∀ k, y (iS x S k) = false

lemma mkI_eta (y : Qubits (ii x S)) (h : clean x S y) :
    mkI x S (fun a => y (iW x S a)) (y (iA x S)) = y := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    induction k using Fin.addCases with
    | left a => exact mkI_W x S _ _ a
    | right b =>
      rw [Subsingleton.elim b 0]
      exact mkI_A x S _ _
  | right k => exact (mkI_S x S _ _ k).trans (h k).symm

lemma assemble_inj {c L i : ℕ} {o o' : Qubits 1} {r r' : Qubits c} {e e' : Qubits L}
    {y y' : Qubits i} (h : assemble o r e y = assemble o' r' e' y') :
    o = o' ∧ r = r' ∧ e = e' ∧ y = y' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg (sliceO (c := c) (L := L) (i := i)) h
    simpa using this
  · have := congrArg (sliceR (c := c) (L := L) (i := i)) h
    simpa using this
  · have := congrArg (sliceE (c := c) (L := L) (i := i)) h
    simpa using this
  · have := congrArg (sliceI (c := c) (L := L) (i := i)) h
    simpa using this

lemma q1_inj : Function.Injective q1 := by
  intro a b h
  have := congrFun h 0
  revert this
  fin_cases a <;> fin_cases b <;> simp [q1]

lemma q1_surj (o : Qubits 1) : ∃ b : Fin 2, q1 b = o := by
  refine ⟨if o 0 then 1 else 0, funext fun k => ?_⟩
  rw [Subsingleton.elim k 0]
  cases o 0 <;> simp [q1]

lemma jj_inj : Function.Injective (jj x S) := by
  rintro ⟨⟨⟨w, r, e⟩, o⟩, a⟩ ⟨⟨⟨w', r', e'⟩, o'⟩, a'⟩ h
  obtain ⟨h1, h2, h3, h4⟩ := assemble_inj h
  have e1 := q1_inj h1
  have e2 := (catE (rf x)).injective h2
  have e3 := (catE (ef x)).injective h3
  have e4 : w = w' := funext fun b => by
    have := congrFun h4 (iW x S b)
    simpa using this
  have e5 : a = a' := by
    have := congrFun h4 (iA x S)
    simpa using this
  simp only at e1 e2 e3
  rw [e1, e2, e3, e4, e5]

/-- The value of `Vv` on an arbitrary basis state, written by its parts. -/
lemma Vv_assemble (f : x.Tp × Bool → ℂ) (o : Fin 2) (r : x.Rr) (e : x.Ee) (y : Qubits (ii x S)) :
    Vv x S f (assemble (q1 o) (catE (rf x) r) (catE (ef x) e) y)
      = if clean x S y then f (((fun a => y (iW x S a), (r, e)), o), y (iA x S)) else 0 := by
  unfold Vv
  rw [Finset.sum_apply]
  split_ifs with h
  · set p : x.Tp × Bool := (((fun a => y (iW x S a), (r, e)), o), y (iA x S)) with hp
    have : jj x S p = assemble (q1 o) (catE (rf x) r) (catE (ef x) e) y := by
      rw [jj, hp]
      simp only [mkI_eta x S y h]
    rw [Finset.sum_eq_single p]
    · rw [Pi.smul_apply, this, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro q _ hq
      rw [Pi.smul_apply, ← this, Pi.single_eq_of_ne, smul_zero]
      exact fun h => hq (jj_inj x S h).symm
    · simp
  · refine Finset.sum_eq_zero fun q _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    intro h'
    apply h
    intro k
    have h4 := (assemble_inj h').2.2.2
    rw [h4, mkI_S]

lemma basis_cases (y : Qubits (NN x S)) : ∃ (o : Fin 2) (r : x.Rr) (e : x.Ee)
    (z : Qubits (ii x S)), y = assemble (q1 o) (catE (rf x) r) (catE (ef x) e) z := by
  obtain ⟨⟨s, z⟩, h⟩ := (Fin.appendEquiv (α := Bool) (1 + cc x + ee x) (ii x S)).surjective y
  obtain ⟨o, r, e, rfl⟩ := Dev.L43.ore_surj s
  obtain ⟨o', rfl⟩ := q1_surj o
  obtain ⟨r', rfl⟩ := (catE (rf x)).surjective r
  obtain ⟨e', rfl⟩ := (catE (ef x)).surjective e
  exact ⟨o', r', e', z, h.symm⟩

lemma Vv_jj (f : x.Tp × Bool → ℂ) (p : x.Tp × Bool) : Vv x S f (jj x S p) = f p := by
  obtain ⟨⟨⟨w, r, e⟩, o⟩, a⟩ := p
  rw [jj, Vv_assemble]
  dsimp only
  rw [if_pos (show clean x S (mkI x S w a) from fun k => mkI_S x S w a k)]
  simp

/-! ### Realizing operators by circuits -/

abbrev OC := OREICircuit (cc x) (ee x) (ii x S)
abbrev Orc := Matrix (Qubits (1 + cc x + ee x)) (Qubits (1 + cc x + ee x)) ℂ

def Real (U : Orc x) (C : OC x S) (T : (x.Tp × Bool → ℂ) → (x.Tp × Bool → ℂ)) : Prop :=
  ∀ f, C.op U *ᵥ Vv x S f = Vv x S (T f)

lemma op_append (U : Orc x) (C C' : OC x S) :
    OREICircuit.op (C ++ C') U = OREICircuit.op C' U * OREICircuit.op C U := by
  simp [OREICircuit.op, OracleCircuit.unitary]

lemma Real.append {U : Orc x} {C C' : OC x S} {T T'} (h : Real x S U C T) (h' : Real x S U C' T') :
    Real x S U (C ++ C') (fun f => T' (T f)) := fun f => by
  rw [op_append, ← Matrix.mulVec_mulVec, h, h']

lemma Real.nil {U : Orc x} : Real x S U [] (fun f => f) := fun f => by
  simp [OREICircuit.op, OracleCircuit.unitary]

lemma Real.congr {U : Orc x} {C : OC x S} {T T'} (h : Real x S U C T) (e : ∀ f, T f = T' f) :
    Real x S U C T' := fun f => by rw [h, e]

def gates (q : QCircuit (NN x S)) : OC x S := q.map .gate

lemma op_gates (U : Orc x) (q : QCircuit (NN x S)) :
    OREICircuit.op (gates x S q) U = Circuit.unitary q := by
  unfold OREICircuit.op OracleCircuit.unitary gates Circuit.unitary
  rw [List.map_map]
  rfl

lemma Real_gates {U : Orc x} {q : QCircuit (NN x S)} {T}
    (h : ∀ f, Circuit.unitary q *ᵥ Vv x S f = Vv x S (T f)) : Real x S U (gates x S q) T :=
  fun f => by rw [op_gates]; exact h f

/-- A circuit permuting the basis states `jj`. -/
lemma perm_unitary (q : QCircuit (NN x S)) (σ : x.Tp × Bool → x.Tp × Bool)
    (hσ : Function.Involutive σ) (h : ∀ p, Maps q (jj x S p) (jj x S (σ p)))
    (f : x.Tp × Bool → ℂ) :
    Circuit.unitary q *ᵥ Vv x S f = Vv x S (fun p => f (σ p)) := by
  unfold Vv
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]
  rw [Finset.sum_congr rfl fun p _ => by rw [h p]]
  refine Fintype.sum_equiv (Function.Involutive.toPerm σ hσ) _ _ (fun p => ?_)
  simp only [Function.Involutive.coe_toPerm]
  rw [hσ p]

/-! The three kinds of action. -/

noncomputable def actSp (M : Matrix x.Sp x.Sp ℂ) (f : x.Tp × Bool → ℂ) : x.Tp × Bool → ℂ :=
  fun p => ∑ s', M p.1.1 s' * f ((s', p.1.2), p.2)

noncomputable def actT (M : Matrix x.Tp x.Tp ℂ) (f : x.Tp × Bool → ℂ) : x.Tp × Bool → ℂ :=
  fun p => ∑ t', M p.1 t' * f (t', p.2)

lemma actSp_actSp (A B : Matrix x.Sp x.Sp ℂ) (f : x.Tp × Bool → ℂ) :
    actSp x A (actSp x B f) = actSp x (A * B) f := by
  funext p
  exact congrFun (Matrix.mulVec_mulVec (fun s => f ((s, p.1.2), p.2)) A B) p.1.1

lemma actSp_one (f : x.Tp × Bool → ℂ) : actSp x 1 f = f := by
  funext p
  exact congrFun (Matrix.one_mulVec (fun s => f ((s, p.1.2), p.2))) p.1.1

lemma actT_actT (A B : Matrix x.Tp x.Tp ℂ) (f : x.Tp × Bool → ℂ) :
    actT x A (actT x B f) = actT x (A * B) f := by
  funext p
  exact congrFun (Matrix.mulVec_mulVec (fun t => f (t, p.2)) A B) p.1

lemma actT_one (f : x.Tp × Bool → ℂ) : actT x 1 f = f := by
  funext p
  exact congrFun (Matrix.one_mulVec (fun t => f (t, p.2))) p.1

lemma Real_inv {q : QCircuit (NN x S)} {M : Matrix x.Sp x.Sp ℂ} (hM : Mᴴ * M = 1)
    (h : ∀ f, Circuit.unitary q *ᵥ Vv x S f = Vv x S (actSp x M f)) :
    ∀ f, Circuit.unitary (cinv q) *ᵥ Vv x S f = Vv x S (actSp x Mᴴ f) := by
  intro f
  have h1 := h (actSp x Mᴴ f)
  rw [actSp_actSp, mul_eq_one_comm.1 hM, actSp_one] at h1
  rw [unitary_cinv, ← h1, Matrix.mulVec_mulVec, unitary_star_mul, Matrix.one_mulVec]

/-! ### The prover's unitaries -/

variable (rv : x.RVer)

/-- Netlists for the joint queries and the acceptance test, and the facts about `B` used. -/
structure Nets where
  tq : ℕ
  Gq : Fin x.m → (ℕ → Bool) → List Bool
  netq : ∀ l, Net (Gq l) tq
  valq : ∀ (l : Fin x.m) (e : Qubits (x.eLen l)) (w : x.Wq),
    Gq l (inp (toBits e ++ toBits w)) =
      List.ofFn fun p : Fin (x.B.stepAt l).inW.length => (x.fullQuery rv (toBits e) l w).getD p false
  bq : ∀ l : Fin x.m, tq + x.eLen l + x.B.n ≤ S
  ta : ℕ
  Ga : (ℕ → Bool) → List Bool
  neta : Net Ga ta
  vala : ∀ w : x.Wq, Ga (inp (toBits w)) = [decide ((x.otherAccepts rv w : ℤ) = (x.t' : ℤ) - 1)]
  ba : ta ≤ S

variable (N : Nets x S rv) {c0 : ℝ} (hS : x.Standing c0)

/-- Wires not in the coins register. -/
def Off (a : Fin (NN x S)) : Prop := a.val = 0 ∨ 1 + cc x ≤ a.val

lemma off_O : Off x S (wO x S) := Or.inl rfl
lemma off_E (k : Fin (ee x)) : Off x S (wE x S k) := Or.inr (by simp only [wE]; omega)
lemma off_W (a : Fin x.B.n) : Off x S (wW x S a) := Or.inr (by simp only [wW]; omega)
lemma off_A : Off x S (wA x S) := Or.inr (by simp only [wA]; omega)
lemma off_S (k : Fin S) : Off x S (wS x S k) := Or.inr (by simp only [wS]; omega)

def eW : Fin x.B.n ↪ Fin (NN x S) :=
  ⟨wW x S, fun a b h => Fin.ext (by simpa [wW] using congrArg Fin.val h)⟩

def eS : Fin S ↪ Fin (NN x S) :=
  ⟨wS x S, fun a b h => Fin.ext (by simpa [wS] using congrArg Fin.val h)⟩

def wEl (l : Fin x.m) (k : Fin (x.eLen l)) : Fin (ee x) :=
  ⟨offs (ef x) l + k.val, lt_of_lt_of_le (Nat.add_lt_add_left k.2 _) (offs_add_le (ef x) l)⟩

/-- A circuit on `W` acts on the `W` coordinate. -/
lemma shiftW (q : QCircuit x.B.n) (f : x.Tp × Bool → ℂ) :
    Circuit.unitary (q.map (shiftGate (eW x S))) *ᵥ Vv x S f
      = Vv x S (fun p => ∑ w', Circuit.unitary q p.1.1.1 w' * f (((w', p.1.1.2), p.1.2), p.2)) := by
  have key : ∀ g : x.Tp × Bool → ℂ, Vv x S g = ∑ k : x.RE × Fin 2 × Bool,
      lift (eW x S) (jj x S (((fun _ => false, k.1), k.2.1), k.2.2))
        (fun w => g (((w, k.1), k.2.1), k.2.2)) := by
    intro g
    have h1 : ∀ k : x.RE × Fin 2 × Bool,
        lift (eW x S) (jj x S (((fun _ => false, k.1), k.2.1), k.2.2))
          (fun w => g (((w, k.1), k.2.1), k.2.2))
        = ∑ w : x.Wq, g (((w, k.1), k.2.1), k.2.2) •
            Pi.single (jj x S (((w, k.1), k.2.1), k.2.2)) 1 := by
      intro k
      rw [lift_eq_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 2
      funext a
      by_cases ha : a ∈ Set.range (eW x S)
      · obtain ⟨b, rfl⟩ := ha
        rw [(eW x S).injective.extend_apply]
        exact (jj_W x S (((w, k.1), k.2.1), k.2.2) b).symm
      · rw [Function.extend_apply' _ _ _ ha]
        obtain ⟨o', r', e', z, hz⟩ : ∃ (o' : Qubits 1) (r' : Qubits (cc x))
            (e' : Qubits (ee x)) (z : Fin (1 + cc x + ee x) → Bool), True ∧ z = z :=
          ⟨q1 0, fun _ => false, fun _ => false, fun _ => false, trivial, rfl⟩
        unfold jj
        simp only [assemble]
        induction a using Fin.addCases with
        | left a => simp only [Fin.append_left]
        | right a =>
          simp only [Fin.append_right]
          unfold mkI
          induction a using Fin.addCases with
          | left a =>
            induction a using Fin.addCases with
            | left b => exact absurd ⟨b, Fin.ext rfl⟩ ha
            | right b => simp only [Fin.append_left, Fin.append_right]
          | right a => simp only [Fin.append_right]
    simp only [h1]
    rw [Finset.sum_comm]
    unfold Vv
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fintype.sum_prod_type]
  rw [key f, key (fun p => ∑ w', Circuit.unitary q p.1.1.1 w' * f (((w', p.1.1.2), p.1.2), p.2)),
    Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun k _ => shift_lift _ _ _ _

/-! The query written by a round does not depend on the wires it is written into. -/

def flipW (l : Fin x.m) (p : x.Tp × Bool) : x.Tp × Bool :=
  (((fun a => xor (p.1.1.1 a) (flipMask (x.B.stepAt l).inW
      (x.fullQuery rv (toBits (p.1.1.2.2 l)) l p.1.1.1) a), p.1.1.2), p.1.2), p.2)

include hS in
lemma flip_query (l : Fin x.m) (e : Bits) (w w' : x.Wq)
    (h : ∀ a, a ∉ (x.B.stepAt l).inW → w' a = w a) :
    x.fullQuery rv e l w' = x.fullQuery rv e l w := by
  obtain ⟨_, _, _, _, hd⟩ := hS.normal
  refine fullQuery_congr x rv e l w' w fun a ha => ?_
  unfold RedCtx.zAt
  refine List.map_congr_left fun b hb => h b ?_
  have ha' : a < x.m := lt_trans ha l.2
  exact (hd l a l.2 ha' (ne_of_gt ha) b hb).2.1

include hS in
lemma flipW_inv (l : Fin x.m) : Function.Involutive (flipW x rv l) := by
  rintro ⟨⟨⟨w, re⟩, o⟩, a⟩
  have h : x.fullQuery rv (toBits (re.2 l)) l
      (fun a => xor (w a) (flipMask (x.B.stepAt l).inW
        (x.fullQuery rv (toBits (re.2 l)) l w) a))
      = x.fullQuery rv (toBits (re.2 l)) l w := by
    refine flip_query x rv hS l _ _ _ fun b hb => ?_
    rw [flipMask_notMem _ _ _ hb, Bool.xor_false]
  simp only [flipW, h]
  have : (fun b => xor (xor (w b) (flipMask (x.B.stepAt l).inW
      (x.fullQuery rv (toBits (re.2 l)) l w) b)) (flipMask (x.B.stepAt l).inW
      (x.fullQuery rv (toBits (re.2 l)) l w) b)) = w := by
    funext b
    simp
  rw [this]

lemma stepAt_mem (l : Fin x.m) (hS : x.Standing c0) : x.B.stepAt l ∈ x.B.steps := by
  have hl : l.val < x.B.steps.length := by rw [hS.normal.2.1]; exact l.2
  unfold Strategy.stepAt
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

include N hS in
/-- The circuit writing the joint query of round `l` into `B`'s input wires. -/
lemma load_circ (l : Fin x.m) : ∃ q : QCircuit (NN x S),
    q.length ≤ 18 * (N.tq + x.eLen l + x.B.n) + (x.B.stepAt l).inW.length ∧
      On (Off x S) q ∧ ∀ p, Maps q (jj x S p) (jj x S (flipW x rv l p)) := by
  set st := x.B.stepAt l with hst
  have hnd : st.inW.Nodup := (hS.valid.2 st (stepAt_mem x l hS)).1
  set Lw : List (Fin x.B.n) := (List.finRange x.B.n).filter (fun a => a ∉ st.inW) with hLw
  have hLnd : Lw.Nodup := (List.nodup_finRange _).filter _
  have hLmem : ∀ a, a ∈ Lw ↔ a ∉ st.inW := fun a => by simp [hLw]
  -- sources
  let src : Fin (x.eLen l + Lw.length) → Fin (NN x S) :=
    Fin.append (fun k => wE x S (wEl x l k)) (fun k => wW x S (Lw.get k))
  have hsrc : Function.Injective src := by
    refine Fin.append_injective_iff.2 ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩
    · have := congrArg Fin.val h
      simp only [wE, wEl] at this
      exact Fin.ext (by omega)
    · have := congrArg Fin.val h
      simp only [wW] at this
      exact hLnd.injective_get (Fin.ext (by omega))
    · have := congrArg Fin.val h
      simp only [wE, wW] at this
      have := (wEl x l a).2
      omega
  let tgt : Fin st.inW.length → Fin (NN x S) := fun j => wW x S (st.inW.get j)
  have htgt : Function.Injective tgt := fun a b h =>
    hnd.injective_get ((eW x S).injective h)
  -- the netlist on the sources
  let pos : Fin (x.eLen l + x.B.n) → ℕ ⊕ Unit := fun i =>
    if h : i.val < x.eLen l then Sum.inl i.val
    else
      let a : Fin x.B.n := ⟨i.val - x.eLen l, by omega⟩
      if a ∈ Lw then Sum.inl (x.eLen l + Lw.idxOf a) else Sum.inr ()
  let R : (ℕ → Bool) → List Bool := fun z => List.ofFn fun i => Sum.elim z (fun _ => false) (pos i)
  have hR : Net R ((x.eLen l + x.B.n) * 1) := by
    refine Net.ofFn (fun i z => Sum.elim z (fun _ => false) (pos i)) 1 (fun i => ?_)
    cases h : pos i with
    | inl k => exact Net.input k
    | inr u => exact Net.const false
  set G : (ℕ → Bool) → List Bool := fun z => N.Gq l (fun i => (R z).getD i false) with hG
  have hGn : Net G (N.tq + x.eLen l + x.B.n) :=
    (Net.comp hR (N.netq l)).mono (by omega)
  obtain ⟨q, hq, hOn, hm⟩ := gadget (n := NN x S) G _ hGn (S := S) (N.bq l) ⟨src, hsrc⟩
    ⟨tgt, htgt⟩ (eS x S)
    (fun i j h => by
      change src i = tgt j at h
      induction i using Fin.addCases with
      | left a =>
        simp only [src, Fin.append_left, tgt] at h
        have := congrArg Fin.val h
        simp only [wE, wW] at this
        have := (wEl x l a).2
        omega
      | right a =>
        simp only [src, Fin.append_right, tgt] at h
        have h' := (eW x S).injective h
        exact (hLmem _).1 (h' ▸ List.get_mem Lw a) (List.get_mem st.inW j))
    (fun i k h => by
      change src i = wS x S k at h
      induction i using Fin.addCases with
      | left a =>
        simp only [src, Fin.append_left] at h
        have := congrArg Fin.val h
        simp only [wE, wS] at this
        have := (wEl x l a).2
        omega
      | right a =>
        simp only [src, Fin.append_right] at h
        have := congrArg Fin.val h
        simp only [wW, wS] at this
        have := (Lw.get a).2
        omega)
    (fun j k h => by
      have := congrArg Fin.val h
      change 1 + cc x + ee x + (st.inW.get j).val = 1 + cc x + ee x + (x.B.n + 1) + k.val at this
      have := (st.inW.get j).2
      omega)
  refine ⟨q, hq, hOn.mono ?_, fun p => ?_⟩
  · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩)
    · change Off x S (src i)
      induction i using Fin.addCases with
      | left a => simp only [src, Fin.append_left]; exact off_E _ _ _
      | right a => simp only [src, Fin.append_right]; exact off_W _ _ _
    · exact off_W _ _ _
    · exact off_S _ _ _
  have key := hm (jj x S p) (fun k => jj_S x S p k)
  obtain ⟨⟨⟨w, r, e⟩, o⟩, a⟩ := p
  set p : x.Tp × Bool := (((w, r, e), o), a) with hp
  -- the value of the netlist
  set wz : x.Wq := fun b => if b ∈ st.inW then false else w b with hwz
  have hval : G (inpOf src (jj x S p))
      = List.ofFn fun j : Fin st.inW.length => (x.fullQuery rv (toBits (e l)) l w).getD j false := by
    have e1 : (fun i => (R (inpOf src (jj x S p))).getD i false)
        = inp (toBits (e l) ++ toBits wz) := by
      funext i
      have hlen : (toBits (e l) ++ toBits wz).length = x.eLen l + x.B.n := by simp [toBits]
      unfold inp
      by_cases hi : i < x.eLen l + x.B.n
      swap
      · rw [List.getD_eq_default _ _ (by simp [R]; omega), List.getD_eq_default _ _ (by omega)]
      rw [List.getD_eq_getElem (R _) _ (by simpa [R] using hi)]
      simp only [R, List.getElem_ofFn]
      by_cases hi' : i < x.eLen l
      · have : pos ⟨i, hi⟩ = Sum.inl i := dif_pos hi'
        rw [this, Sum.elim_inl, List.getD_append _ _ _ _ (by simpa [toBits] using hi'),
          List.getD_eq_getElem (toBits (e l)) _ (by simpa [toBits] using hi')]
        simp only [toBits, List.getElem_ofFn]
        have hlt : i < x.eLen l + Lw.length := by omega
        unfold inpOf
        rw [dif_pos hlt]
        have : (⟨i, hlt⟩ : Fin (x.eLen l + Lw.length)) = Fin.castAdd Lw.length ⟨i, hi'⟩ := rfl
        change jj x S p (src ⟨i, hlt⟩) = _
        rw [this]
        simp only [src, Fin.append_left, jj_E]
        exact catE_apply (ef x) e l ⟨i, hi'⟩
      · set b : Fin x.B.n := ⟨i - x.eLen l, by omega⟩ with hb
        have hbval : (toBits (e l) ++ toBits wz).getD i false = wz b := by
          rw [List.getD_append_right _ _ _ _ (by simp [toBits]; omega)]
          rw [List.getD_eq_getElem (toBits wz) _ (by simp [toBits]; omega)]
          simp [toBits, hb]
        rw [hbval]
        have hpos : pos ⟨i, hi⟩
            = if b ∈ Lw then Sum.inl (x.eLen l + Lw.idxOf b) else Sum.inr () := dif_neg hi'
        rw [hpos]
        by_cases hbL : b ∈ Lw
        · rw [if_pos hbL, Sum.elim_inl]
          have hidx : Lw.idxOf b < Lw.length := List.idxOf_lt_length_iff.2 hbL
          have hlt : x.eLen l + Lw.idxOf b < x.eLen l + Lw.length := by omega
          unfold inpOf
          rw [dif_pos hlt]
          have : (⟨x.eLen l + Lw.idxOf b, hlt⟩ : Fin (x.eLen l + Lw.length))
              = Fin.natAdd (x.eLen l) ⟨Lw.idxOf b, hidx⟩ := rfl
          change jj x S p (src ⟨x.eLen l + Lw.idxOf b, hlt⟩) = _
          rw [this]
          simp only [src, Fin.append_right, jj_W]
          have : Lw.get ⟨Lw.idxOf b, hidx⟩ = b := List.idxOf_get hidx
          rw [this]
          simp only [hwz, if_neg ((hLmem b).1 hbL), hp]
        · rw [if_neg hbL, Sum.elim_inr]
          have : b ∈ st.inW := by
            by_contra h
            exact hbL ((hLmem b).2 h)
          simp only [hwz, if_pos this]
    simp only [hG, e1]
    rw [N.valq l (e l) wz]
    have : x.fullQuery rv (toBits (e l)) l wz = x.fullQuery rv (toBits (e l)) l w := by
      refine flip_query x rv hS l _ _ _ fun b hb => ?_
      rw [← hst] at hb
      simp only [hwz, if_neg hb]
    rw [this]
  replace key : Maps q (jj x S p) (Function.extend tgt (fun j => xor (jj x S p (tgt j))
      ((G (inpOf src (jj x S p))).getD j.val false)) (jj x S p)) := key
  rw [hval] at key
  set Q := x.fullQuery rv (toBits (e l)) l w with hQ
  -- the new basis state
  have hnew : Function.extend tgt (fun j => xor (jj x S p (tgt j))
        ((List.ofFn fun j : Fin st.inW.length => Q.getD j false).getD j.val false)) (jj x S p)
      = jj x S (flipW x rv l p) := by
    have hflip : flipW x rv l p
        = (((fun b => xor (w b) (flipMask st.inW Q b), r, e), o), a) := rfl
    have hmask : ∀ j : Fin st.inW.length, flipMask st.inW Q (st.inW.get j) = Q.getD j.val false := by
      intro j
      rw [Bool.eq_iff_iff, flipMask_iff]
      constructor
      · rintro ⟨k, h1, h2⟩
        have hk : k < st.inW.length := (List.getElem?_eq_some_iff.1 h1).1
        have : (⟨k, hk⟩ : Fin st.inW.length) = j := hnd.injective_get (by
          rw [List.getElem?_eq_getElem hk] at h1
          exact Option.some.inj h1)
        have hk' : k = j.val := congrArg Fin.val this
        rw [← hk', List.getD_eq_getElem?_getD, h2]
        rfl
      · intro h
        refine ⟨j.val, by simp, ?_⟩
        rw [List.getD_eq_getElem?_getD] at h
        cases hq : Q[j.val]? with
        | none => rw [hq] at h; exact absurd h (by simp)
        | some v => rw [hq] at h; rw [show v = true from h]
    rw [hflip]
    funext z
    by_cases hz : z ∈ Set.range tgt
    · obtain ⟨j, rfl⟩ := hz
      rw [htgt.extend_apply]
      change xor (jj x S p (wW x S (st.inW.get j))) _
        = jj x S _ (wW x S (st.inW.get j))
      rw [jj_W, jj_W]
      simp only [hp]
      rw [hmask, List.getD_eq_getElem (List.ofFn _) _ (by simp), List.getElem_ofFn]
    · rw [Function.extend_apply' _ _ _ hz]
      have hnot : ∀ b : Fin x.B.n, z = wW x S b → flipMask st.inW Q b = false := by
        intro b hb
        refine flipMask_notMem _ _ _ fun hmem => hz ?_
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
        exact ⟨j, by rw [hb]; simp only [tgt, hj]⟩
      unfold jj
      simp only [hp, assemble]
      induction z using Fin.addCases with
      | left z => simp only [Fin.append_left]
      | right z =>
        simp only [Fin.append_right]
        unfold mkI
        induction z using Fin.addCases with
        | left z =>
          induction z using Fin.addCases with
          | left b =>
            simp only [Fin.append_left]
            rw [hnot b (Fin.ext rfl), Bool.xor_false]
          | right b => simp only [Fin.append_left, Fin.append_right]
        | right z => simp only [Fin.append_right]
  change Maps q (jj x S p) (Function.extend tgt (fun j => xor (jj x S p (tgt j))
    ((List.ofFn fun j : Fin st.inW.length => Q.getD j false).getD j.val false)) (jj x S p)) at key
  rwa [hnew] at key

include N hS in
/-- The circuit of `U_{Ver,l}`. -/
lemma uVer_circ (l : Fin x.m) : ∃ q : QCircuit (NN x S),
    q.length ≤ 18 * (N.tq + x.eLen l + x.B.n) + (x.B.stepAt l).inW.length
        + (x.B.stepAt l).circ.length ∧
      On (Off x S) q ∧
      ∀ f, Circuit.unitary q *ᵥ Vv x S f = Vv x S (actSp x (x.uVer rv l) f) := by
  obtain ⟨q, hq, hOn, hm⟩ := load_circ x S rv N hS l
  set st := x.B.stepAt l with hst
  refine ⟨q ++ st.circ.map (shiftGate (eW x S)), by simp; omega,
    hOn.append (On.shift _ _ (fun a => off_W x S a)), fun f => ?_⟩
  rw [unitary_append, ← Matrix.mulVec_mulVec,
    perm_unitary x S q (flipW x rv l) (flipW_inv x rv hS l) hm, shiftW]
  congr 1
  funext p
  obtain ⟨⟨⟨w, re⟩, o⟩, a⟩ := p
  unfold actSp
  rw [Fintype.sum_prod_type]
  have hu : ∀ w' : x.Wq, ∑ y : x.RE, x.uVer rv l (w, re) (w', y) * f (((w', y), o), a)
      = st.op (x.fullQuery rv (toBits (re.2 l)) l w') w w' * f (((w', re), o), a) := by
    intro w'
    rw [Finset.sum_eq_single re]
    · simp only [RedCtx.uVer, Matrix.of_apply, if_true]
      rfl
    · intro y _ hy
      simp only [RedCtx.uVer, Matrix.of_apply, if_neg (Ne.symm hy), zero_mul]
    · simp
  simp only [hu]
  have hop : ∀ (Q : Bits) (w' : x.Wq), st.op Q w w'
      = Circuit.unitary st.circ w (fun b => xor (w' b) (flipMask st.inW Q b)) := by
    intro Q w'
    unfold RoundStep.op
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (fun b => xor (w' b) (flipMask st.inW Q b))]
    · simp [loadX]
    · intro y _ hy
      simp [loadX, hy]
    · simp
  simp only [hop]
  set v : x.Wq → x.Wq := fun w' => fun b => xor (w' b)
    (flipMask st.inW (x.fullQuery rv (toBits (re.2 l)) l w') b) with hv
  have inv : Function.Involutive v := by
    intro w'
    have := flipW_inv x rv hS l (((w', re), o), a)
    exact congrArg (fun p : x.Tp × Bool => p.1.1.1) this
  have hf : ∀ w', flipW x rv l (((w', re), o), a) = (((v w', re), o), a) := fun _ => rfl
  simp only [hf]
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ inv) _ _ (fun w' => ?_)
  simp only [Function.Involutive.coe_toPerm]
  change Circuit.unitary st.circ w w' * f (((v w', re), o), a)
    = Circuit.unitary st.circ w (v (v w')) * f (((v w', re), o), a)
  rw [inv w']

/-! ### The acceptance test -/

def test (w : x.Wq) : Bool := decide ((x.otherAccepts rv w : ℤ) = (x.t' : ℤ) - 1)

include N in
/-- XOR the outcome of the test into a single wire outside `W` and the ancillas. -/
lemma acc_circ (t : Fin (NN x S)) (ht : Off x S t) (htW : ∀ a, wW x S a ≠ t)
    (htS : ∀ k, wS x S k ≠ t) : ∃ q : QCircuit (NN x S), q.length ≤ 18 * N.ta + 1 ∧
      On (Off x S) q ∧ ∀ y : Qubits (NN x S), (∀ k, y (wS x S k) = false) → ∀ w : x.Wq,
        (∀ a, y (wW x S a) = w a) →
        Maps q y (Function.update y t (xor (y t) (test x rv w))) := by
  have ht1 : Function.Injective (fun _ : Fin 1 => t) := fun a b _ => Subsingleton.elim a b
  obtain ⟨q, hq, hOn, hm⟩ := gadget (n := NN x S) N.Ga _ N.neta (S := S) N.ba (eW x S)
    ⟨fun _ => t, ht1⟩ (eS x S) (fun i _ h => htW i h)
    (fun i k h => by
      have := congrArg Fin.val h
      change 1 + cc x + ee x + i.val = 1 + cc x + ee x + (x.B.n + 1) + k.val at this
      have := i.2
      omega)
    (fun _ k h => htS k h.symm)
  refine ⟨q, hq, hOn.mono ?_, fun y hy w hw => ?_⟩
  · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact off_W _ _ _
    · exact ht
    · exact off_S _ _ _
  have key := hm y hy
  have hv : N.Ga (inpOf (eW x S) y) = [test x rv w] := by
    have : inpOf (eW x S) y = inp (toBits w) := by
      funext i
      unfold inpOf inp
      split_ifs with h
      · rw [List.getD_eq_getElem (toBits w) _ (by simpa [toBits] using h)]
        simp only [toBits, List.getElem_ofFn]
        exact hw ⟨i, h⟩
      · rw [List.getD_eq_default _ _ (by simp [toBits]; omega)]
    rw [this, N.vala]
    rfl
  rw [hv] at key
  have : Function.extend (⟨fun _ => t, ht1⟩ : Fin 1 ↪ Fin (NN x S))
      (fun j => xor (y ((⟨fun _ => t, ht1⟩ : Fin 1 ↪ Fin (NN x S)) j))
        ([test x rv w].getD j.val false)) y = Function.update y t (xor (y t) (test x rv w)) := by
    funext z
    by_cases hz : z = t
    · subst hz
      rw [Function.update_self]
      change Function.extend (fun _ : Fin 1 => z) _ y ((fun _ : Fin 1 => z) 0) = _
      exact ht1.extend_apply _ _ (0 : Fin 1)
    · rw [Function.update_of_ne hz, Function.extend_apply']
      rintro ⟨j, hj⟩
      exact hz hj.symm
  change Maps q y (Function.extend (⟨fun _ => t, ht1⟩ : Fin 1 ↪ Fin (NN x S))
      (fun j => xor (y ((⟨fun _ => t, ht1⟩ : Fin 1 ↪ Fin (NN x S)) j))
        ([test x rv w].getD j.val false)) y) at key
  rwa [this] at key

def flA (p : x.Tp × Bool) : x.Tp × Bool := (p.1, xor p.2 (test x rv p.1.1.1))

def flO (p : x.Tp × Bool) : x.Tp × Bool :=
  (((p.1.1, if test x rv p.1.1.1 then p.1.2.rev else p.1.2)), p.2)

lemma flA_inv : Function.Involutive (flA x rv) := by
  rintro ⟨t, a⟩
  simp [flA]

lemma flO_inv : Function.Involutive (flO x rv) := by
  rintro ⟨⟨s, o⟩, a⟩
  simp only [flO]
  split_ifs <;> simp

lemma update_jj_A (p : x.Tp × Bool) (v : Bool) :
    Function.update (jj x S p) (wA x S) v = jj x S (p.1, v) := by
  funext z
  by_cases hz : z = wA x S
  · subst hz
    rw [Function.update_self, jj_A]
  · rw [Function.update_of_ne hz]
    unfold jj
    simp only [assemble]
    induction z using Fin.addCases with
    | left z => simp only [Fin.append_left]
    | right z =>
      simp only [Fin.append_right]
      unfold mkI
      induction z using Fin.addCases with
      | left z =>
        induction z using Fin.addCases with
        | left b => simp only [Fin.append_left]
        | right b =>
          exact absurd (by rw [Subsingleton.elim b 0]; exact Fin.ext rfl) hz
      | right z => simp only [Fin.append_right]

lemma update_jj_O (p : x.Tp × Bool) (o : Fin 2) :
    Function.update (jj x S p) (wO x S) (decide (o = 1)) = jj x S ((p.1.1, o), p.2) := by
  funext z
  by_cases hz : z = wO x S
  · subst hz
    rw [Function.update_self, jj_O]
  · rw [Function.update_of_ne hz]
    unfold jj
    simp only [assemble]
    induction z using Fin.addCases with
    | right z => simp only [Fin.append_right]
    | left z =>
      simp only [Fin.append_left]
      induction z using Fin.addCases with
      | right z => simp only [Fin.append_right]
      | left z =>
        simp only [Fin.append_left]
        induction z using Fin.addCases with
        | right z => simp only [Fin.append_right]
        | left z =>
          exact absurd (by rw [Subsingleton.elim z 0]; exact Fin.ext rfl) hz

include N in
lemma accA_circ : ∃ q : QCircuit (NN x S), q.length ≤ 18 * N.ta + 1 ∧ On (Off x S) q ∧
    ∀ f, Circuit.unitary q *ᵥ Vv x S f = Vv x S (fun p => f (flA x rv p)) := by
  obtain ⟨q, hq, hOn, hm⟩ := acc_circ x S rv N (wA x S) (off_A x S)
    (fun a h => by
      have := congrArg Fin.val h
      simp only [wW, wA] at this
      have := a.2
      omega)
    (fun k h => by
      have := congrArg Fin.val h
      simp only [wS, wA] at this
      omega)
  refine ⟨q, hq, hOn, perm_unitary x S q _ (flA_inv x rv) fun p => ?_⟩
  have := hm (jj x S p) (jj_S x S p) p.1.1.1 (jj_W x S p)
  rwa [jj_A, update_jj_A] at this

include N in
lemma accO_circ : ∃ q : QCircuit (NN x S), q.length ≤ 18 * N.ta + 1 ∧ On (Off x S) q ∧
    ∀ f, Circuit.unitary q *ᵥ Vv x S f = Vv x S (fun p => f (flO x rv p)) := by
  obtain ⟨q, hq, hOn, hm⟩ := acc_circ x S rv N (wO x S) (off_O x S)
    (fun a h => by
      have := congrArg Fin.val h
      simp only [wW, wO] at this
      omega)
    (fun k h => by
      have := congrArg Fin.val h
      simp only [wS, wO] at this
      omega)
  refine ⟨q, hq, hOn, perm_unitary x S q _ (flO_inv x rv) fun p => ?_⟩
  have := hm (jj x S p) (jj_S x S p) p.1.1.1 (jj_W x S p)
  have e : xor (jj x S p (wO x S)) (test x rv p.1.1.1)
      = decide ((if test x rv p.1.1.1 then p.1.2.rev else p.1.2) = 1) := by
    rw [jj_O]
    generalize p.1.2 = o
    cases test x rv p.1.1.1 <;> fin_cases o <;> decide
  rw [e, update_jj_O] at this
  exact this

/-- `U† (X ⊗ P + I ⊗ (1 - P)) U = X ⊗ Π + I ⊗ (1 - Π)`. -/
lemma sandwich (U : Matrix x.Sp x.Sp ℂ) (hU : Uᴴ * U = 1) (g g' : x.Sp → ℂ) (s : x.Sp) :
    ∑ s', Uᴴ s s' * (if test x rv s'.1 then (U *ᵥ g') s' else (U *ᵥ g) s')
      = ((Uᴴ * x.piVer rv * U) *ᵥ g') s + ((1 - Uᴴ * x.piVer rv * U) *ᵥ g) s := by
  have h1 : (fun s' => if test x rv s'.1 then (U *ᵥ g') s' else (U *ᵥ g) s')
      = x.piVer rv *ᵥ (U *ᵥ g') + (1 - x.piVer rv) *ᵥ (U *ᵥ g) := by
    funext s'
    have hp : ∀ v : x.Sp → ℂ, (x.piVer rv *ᵥ v) s' = if test x rv s'.1 then v s' else 0 := by
      intro v
      unfold RedCtx.piVer test
      rw [Matrix.mulVec_diagonal]
      simp only [decide_eq_true_eq]
      split_ifs <;> simp
    simp only [Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hp]
    split_ifs <;> simp
  have h2 : (1 - Uᴴ * x.piVer rv * U) = Uᴴ * (1 - x.piVer rv) * U := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU]
  have h3 := congrArg (fun v => (Uᴴ *ᵥ v) s) h1
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply] at h3
  rw [h2]
  simp only [Matrix.mul_assoc]
  exact h3

lemma flat_cNot (P : Matrix x.Sp x.Sp ℂ) (g : x.Tp → ℂ) (s : x.Sp) (o : Fin 2) :
    ∑ t', flatten (cNot P) (s, o) t' * g t'
      = (∑ s', (1 - P) s s' * g (s', o)) + ∑ s', P s s' * g (s', o.rev) := by
  have : ∀ s' o', flatten (cNot P) (s, o) (s', o')
      = if o' = o then (1 - P) s s' else P s s' := by
    intro s' o'
    fin_cases o <;> fin_cases o' <;> rfl
  rw [Fintype.sum_prod_type]
  simp only [this]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Fin.sum_univ_two]
  fin_cases o
  · rfl
  · exact add_comm _ _

/-! ### The oracle and the gates on `O` -/

/-- The call to the reflection oracle. -/
def qStep : OracleStep smallGates (fun _ : Fin 1 => 1 + cc x + ee x) (NN x S) :=
  .query 0 false none (oreWires (cc x) (ee x) (ii x S)) (fun _ h => by simp at h)

lemma query_real (D : Bits → Bits) (φ : EuclideanSpace ℂ x.RE)
    (hamp : ∀ (r : x.Rr) (e : x.Ee),
      sampleAmp (cc x) (ee x) D (catE (rf x) r) (catE (ef x) e) = φ (r, e)) :
    Real x S (reflectionOracle (cc x) (ee x) D) [qStep x S]
      (actT x (flatten (cNot (x.projRE φ)))) := by
  intro f
  have hop : OREICircuit.op [qStep x S] (reflectionOracle (cc x) (ee x) D)
      = embedOp (reflectionOracle (cc x) (ee x) D) (oreWires (cc x) (ee x) (ii x S)) := by
    simp [OREICircuit.op, OracleCircuit.unitary, qStep, OracleStep.mat]
  rw [hop]
  funext y
  obtain ⟨o, r, e, z, rfl⟩ := basis_cases x S y
  rw [Dev.L43.query_apply, Vv_assemble, Vv_assemble]
  have hneg : Dev.L43.neg1 (q1 o) = q1 o.rev := by
    funext k
    fin_cases o <;> simp [Dev.L43.neg1, q1, Fin.rev]
  have huv : ∀ o' : Fin 2, Dev.L43.uvec (cc x) (ee x) (ii x S) D (Vv x S f) (q1 o', z)
      = if clean x S z then ∑ y : x.RE, conj (φ y) *
          f (((fun a => z (iW x S a), y), o'), z (iA x S)) else 0 := by
    intro o'
    unfold Dev.L43.uvec
    rw [← (catE (rf x)).sum_comp]
    simp only [← (catE (ef x)).sum_comp (fun e' => conj (Dev.L43.amp (cc x) (ee x) D _ e') *
      Vv x S f (assemble (q1 o') _ e' z))]
    simp only [Dev.L43.amp, hamp, Vv_assemble]
    split_ifs with h
    · rw [Fintype.sum_prod_type]
    · simp
  rw [hneg, huv, huv]
  simp only [Dev.L43.amp, hamp]
  split_ifs with h
  swap
  · simp
  set w : x.Wq := fun a => z (iW x S a) with hw
  have hP : ∀ g : x.Sp → ℂ, ∑ s', x.projRE φ (w, (r, e)) s' * g s'
      = φ (r, e) * ∑ y : x.RE, conj (φ y) * g (w, y) := by
    intro g
    rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [RedCtx.projRE, Matrix.of_apply, if_true]
      ring
    · intro b _ hb
      simp [RedCtx.projRE, Ne.symm hb]
    · simp
  have h1 : ∀ g : x.Sp → ℂ, ∑ s', (1 - x.projRE φ) (w, (r, e)) s' * g s'
      = g (w, (r, e)) - ∑ s', x.projRE φ (w, (r, e)) s' * g s' := by
    intro g
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    exact congrFun (Matrix.one_mulVec g) (w, (r, e))
  unfold actT
  rw [flat_cNot x _ (fun t' => f (t', z (iA x S))), h1, hP, hP]
  ring

def oneM (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  g.submatrix (Equiv.funUnique (Fin 1) Bool |>.trans finTwoEquiv.symm)
    (Equiv.funUnique (Fin 1) Bool |>.trans finTwoEquiv.symm)

lemma oneM_unitary (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    oneM g ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hg ⊢
  unfold oneM
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hg, Matrix.submatrix_one_equiv]

def oneApp (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    GateApp smallGates (NN x S) :=
  ⟨⟨1, oneM g⟩, ⟨by show 1 ≤ 2; omega, oneM_unitary g hg⟩, wire1 (wO x S)⟩

lemma gate_real (U : Orc x) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Real x S U (gates x S [oneApp x S g hg])
      (actT x (flatten (g.map (algebraMap ℂ (Matrix x.Sp x.Sp ℂ))))) := by
  refine Real_gates x S fun f => ?_
  rw [unitary_cons, unitary_nil, one_mul]
  funext y
  change (embedOp (oneM g) (wire1 (wO x S)) *ᵥ Vv x S f) y = _
  rw [embedOp_mulVec]
  obtain ⟨o, r, e, z, rfl⟩ := basis_cases x S y
  have hext : ∀ u : Qubits 1, Function.extend (wire1 (wO x S)) u
      (assemble (q1 o) (catE (rf x) r) (catE (ef x) e) z)
      = assemble u (catE (rf x) r) (catE (ef x) e) z := by
    intro u
    rw [extend_wire1]
    funext k
    by_cases hk : k = wO x S
    · subst hk
      rw [Function.update_self, assemble_O]
    · rw [Function.update_of_ne hk]
      simp only [assemble]
      induction k using Fin.addCases with
      | right k => simp only [Fin.append_right]
      | left k =>
        simp only [Fin.append_left]
        induction k using Fin.addCases with
        | right k => simp only [Fin.append_right]
        | left k =>
          simp only [Fin.append_left]
          induction k using Fin.addCases with
          | right k => simp only [Fin.append_right]
          | left k =>
            exact absurd (by rw [Subsingleton.elim k 0]; exact Fin.ext rfl) hk
  simp only [hext]
  have hrow : (assemble (q1 o) (catE (rf x) r) (catE (ef x) e) z) ∘ (wire1 (wO x S)) = q1 o := by
    funext k
    rw [Subsingleton.elim k 0]
    show assemble (q1 o) (catE (rf x) r) (catE (ef x) e) z (wO x S) = _
    rw [assemble_O]
  rw [hrow]
  let E1 : Fin 2 ≃ Qubits 1 := finTwoEquiv.trans (Equiv.funUnique (Fin 1) Bool).symm
  have hE1 : ∀ b, E1 b = q1 b := by
    intro b
    funext k
    fin_cases b <;> rfl
  have hM : ∀ a b : Fin 2, oneM g (q1 a) (q1 b) = g a b := by
    intro a b
    have h : ∀ a : Fin 2, (Equiv.funUnique (Fin 1) Bool |>.trans finTwoEquiv.symm) (q1 a) = a := by
      intro a
      fin_cases a <;> rfl
    unfold oneM
    rw [Matrix.submatrix_apply, h, h]
  rw [← E1.sum_comp]
  simp only [hE1, hM, Vv_assemble]
  split_ifs with h
  swap
  · simp
  unfold actT
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun o' _ => ?_
  set s : x.Sp := (fun a => z (iW x S a), (r, e)) with hs
  have : ∀ s' : x.Sp, flatten (g.map (algebraMap ℂ (Matrix x.Sp x.Sp ℂ))) (s, o) (s', o')
      = if s = s' then g o o' else 0 := by
    intro s'
    simp only [flatten, Matrix.of_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ### The rotation circuit -/

/-- The oracle circuit of one instruction. -/
noncomputable def instrC (qA : QCircuit (NN x S)) : RotationInstr → OC x S
  | .callA => gates x S qA
  | .callB => [qStep x S]
  | .gate g => if h : g ∈ Matrix.unitaryGroup (Fin 2) ℂ then gates x S [oneApp x S g h] else []

noncomputable def progC (qA : QCircuit (NN x S)) (p : RotationProgram) : OC x S :=
  p.flatMap (instrC x S qA)

lemma prog_real (U : Orc x) (qA : QCircuit (NN x S)) (PA PB : Matrix x.Sp x.Sp ℂ)
    (hA : Real x S U (gates x S qA) (actT x (flatten (cNot PA))))
    (hB : Real x S U [qStep x S] (actT x (flatten (cNot PB))))
    (p : RotationProgram) (hp : ∀ g, RotationInstr.gate g ∈ p → g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Real x S U (progC x S qA p) (actT x (flatten (programOp PA PB p))) := by
  induction p with
  | nil =>
    refine (Real.nil x S).congr x S fun f => ?_
    have : programOp PA PB ([] : RotationProgram) = 1 := by simp [programOp]
    rw [this, flatten_one]
    convert (actT_one x f).symm
  | cons i p ih =>
    have hi : Real x S U (instrC x S qA i) (actT x (flatten (instrOp PA PB i))) := by
      cases i with
      | callA => exact hA
      | callB => exact hB
      | gate g =>
        have hg := hp g (by simp)
        simp only [instrC, dif_pos hg]
        exact gate_real x S U g hg
    have := Real.append x S hi (ih fun g hg => hp g (by simp [hg]))
    refine this.congr x S fun f => ?_
    rw [actT_actT, ← flatten_mul]
    have : programOp PA PB (i :: p) = programOp PA PB p * instrOp PA PB i := by
      simp [programOp]
    rw [this]

include hS in
lemma qStep_resp : Dev.L43.RStep (c := cc x) (L := ee x) (i := ii x S) (qStep x S) :=
  ⟨rfl, rfl, HEq.rfl⟩

lemma gates_resp (q : QCircuit (NN x S)) (hq : On (Off x S) q) :
    ∀ st ∈ gates x S q, Dev.L43.RStep (c := cc x) (L := ee x) (i := ii x S) st := by
  intro st hst
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hst
  intro a b h
  have h1 := hq g hg a
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  have := b.2
  rcases h1 with h1 | h1 <;> omega

end TightPQRepetition.Main.Dev.L54
end

section
set_option autoImplicit false

/-! A calculus of polynomial-size circuit families on bounded strings. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ TightPQRepetition.Main.Dev.Rev
  MIPRE.SAT

/-- A set of input assignments reading only the first `n` input bits. -/
structure Dom where
  α : Type
  w : α → ℕ → Bool
  n : ℕ
  hw : ∀ a m, n ≤ m → w a m = false

/-- A Boolean function computed by a netlist of size `s`. -/
def Bl (D : Dom) (b : D.α → Bool) (s : ℕ) : Prop :=
  ∃ F : (ℕ → Bool) → List Bool, Net F s ∧ ∀ a, F (D.w a) = [b a]

lemma Bl.mono {D : Dom} {b : D.α → Bool} {s t : ℕ} (h : Bl D b s) (hst : s ≤ t) : Bl D b t := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1.mono hst, h2⟩

lemma Bl.congr {D : Dom} {b c : D.α → Bool} {s : ℕ} (h : Bl D b s) (e : ∀ a, c a = b a) :
    Bl D c s := by
  have : c = b := funext e
  rw [this]; exact h

lemma Bl.const (D : Dom) (v : Bool) : Bl D (fun _ => v) 1 :=
  ⟨fun _ => [v], Net.const v, fun _ => rfl⟩

lemma Bl.input (D : Dom) (i : ℕ) : Bl D (fun a => D.w a i) 1 :=
  ⟨fun x => [x i], Net.input i, fun _ => rfl⟩

lemma Bl.not {D : Dom} {b : D.α → Bool} {s : ℕ} (h : Bl D b s) : Bl D (fun a => !(b a)) (s + 3) := by
  obtain ⟨F, h1, h2⟩ := h
  have h3 : Net (fun x => [(F x).getD 0 false]) (s + 1) := Net.get h1 0
  exact ⟨_, Net.not (a := fun x => (F x).getD 0 false) h3, fun a => by simp [h2 a]⟩

lemma Bl.and {D : Dom} {b c : D.α → Bool} {s t : ℕ} (h : Bl D b s) (k : Bl D c t) :
    Bl D (fun a => b a && c a) (s + t + 5) := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨G, k1, k2⟩ := k
  exact ⟨_, (Net.and (Net.get h1 0) (Net.get k1 0)).mono (by omega), fun a => by
    simp [h2 a, k2 a]⟩

lemma Bl.or {D : Dom} {b c : D.α → Bool} {s t : ℕ} (h : Bl D b s) (k : Bl D c t) :
    Bl D (fun a => b a || c a) (s + t + 5) := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨G, k1, k2⟩ := k
  exact ⟨_, (Net.or (Net.get h1 0) (Net.get k1 0)).mono (by omega), fun a => by
    simp [h2 a, k2 a]⟩

lemma Bl.any {D : Dom} {γ : Type} (l : List γ) (b : γ → D.α → Bool) (s : ℕ)
    (h : ∀ c ∈ l, Bl D (b c) s) : Bl D (fun a => l.any (fun c => b c a)) (l.length * (s + 6) + 1) := by
  induction l with
  | nil => exact Bl.mono (Bl.const D false) (by omega)
  | cons c l ih =>
    have := Bl.or (h c (by simp)) (ih fun d hd => h d (by simp [hd]))
    refine (this.congr fun a => by simp).mono ?_
    simp only [List.length_cons, Nat.add_mul]; omega

/-- The joint netlist of finitely many Boolean functions. -/
lemma net_joint {D : Dom} (M : ℕ) (b : ℕ → D.α → Bool) (s : ℕ) (h : ∀ p < M, Bl D (b p) s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (M * s) ∧
      ∀ a, F (D.w a) = List.ofFn (fun p : Fin M => b p a) := by
  choose F hF1 hF2 using fun p : Fin M => h p p.2
  have : ∀ p : Fin M, Net (fun x => [(F p x).getD 0 false]) (s + 1) := fun p => Net.get (hF1 p) 0
  have := Net.flatMap (List.finRange M) (fun p x => F p x) s (fun p _ => hF1 p)
  rw [List.length_finRange] at this
  refine ⟨_, this, fun a => ?_⟩
  simp [hF2, List.ofFn_eq_map, List.map_eq_flatMap]

/-! ## Polynomial bounds in a size parameter -/

def PB {I : Type} (z : I → ℕ) (g : I → ℕ) : Prop := ∃ c d : ℕ, ∀ i, g i ≤ c * (z i + 1) ^ d

lemma PB.le {I : Type} {z g h : I → ℕ} (hh : PB z h) (e : ∀ i, g i ≤ h i) : PB z g := by
  obtain ⟨c, d, k⟩ := hh
  exact ⟨c, d, fun i => (e i).trans (k i)⟩

lemma PB.const {I : Type} (z : I → ℕ) (n : ℕ) : PB z (fun _ => n) := ⟨n, 0, fun i => by simp⟩

lemma PB.self {I : Type} (z : I → ℕ) : PB z z := ⟨1, 1, fun i => by simp⟩

lemma PB.add {I : Type} {z g h : I → ℕ} (a : PB z g) (b : PB z h) : PB z (fun i => g i + h i) := by
  obtain ⟨c, d, k⟩ := a
  obtain ⟨c', d', k'⟩ := b
  refine ⟨c + c', d + d', fun i => ?_⟩
  have h1 : (z i + 1) ^ d ≤ (z i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (z i + 1) ^ d' ≤ (z i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.add_mul]
  exact add_le_add ((k i).trans (Nat.mul_le_mul_left _ h1)) ((k' i).trans (Nat.mul_le_mul_left _ h2))

lemma PB.mul {I : Type} {z g h : I → ℕ} (a : PB z g) (b : PB z h) : PB z (fun i => g i * h i) := by
  obtain ⟨c, d, k⟩ := a
  obtain ⟨c', d', k'⟩ := b
  refine ⟨c * c', d + d', fun i => ?_⟩
  calc g i * h i ≤ (c * (z i + 1) ^ d) * (c' * (z i + 1) ^ d') := Nat.mul_le_mul (k i) (k' i)
    _ = c * c' * (z i + 1) ^ (d + d') := by rw [pow_add]; ring

lemma PB.pow {I : Type} {z g : I → ℕ} (a : PB z g) (n : ℕ) : PB z (fun i => g i ^ n) := by
  induction n with
  | zero => simpa using PB.const z 1
  | succ n ih => simpa [pow_succ] using PB.mul ih a

lemma PB.comp {I J : Type} {z g : I → ℕ} (a : PB z g) (f : J → I) :
    PB (fun j => z (f j)) (fun j => g (f j)) := by
  obtain ⟨c, d, k⟩ := a
  exact ⟨c, d, fun j => k (f j)⟩

/-- A polynomially bounded function applied to a polynomially bounded argument. -/
lemma PB.polyBound {I : Type} {z g : I → ℕ} {s : ℕ → ℕ} (hs : PolyBound s) (a : PB z g)
    {h : I → ℕ} (e : ∀ i, h i ≤ s (g i)) : PB z h := by
  obtain ⟨P, hP⟩ := hs
  have key : PB z (fun i => P.eval (g i)) := by
    clear hP e
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa using PB.add hp hq
    | monomial n c => simpa [Polynomial.eval_monomial] using PB.mul (PB.const z c) (PB.pow a n)
  exact PB.le key fun i => (e i).trans (hP _)

/-! ## Polynomial families of Boolean functions and strings -/

variable {I J : Type} {D : I → Dom} {z : I → ℕ}

def PBl (D : I → Dom) (z : I → ℕ) (b : ∀ i, (D i).α → Bool) : Prop :=
  ∃ s : I → ℕ, PB z s ∧ ∀ i, Bl (D i) (b i) (s i)

def PS (D : I → Dom) (z : I → ℕ) (f : ∀ i, (D i).α → Bits) : Prop :=
  ∃ M s : I → ℕ, PB z M ∧ PB z s ∧ ∀ i, (∀ a, (f i a).length ≤ M i) ∧
    ∀ p, Bl (D i) (fun a => decide (p < (f i a).length)) (s i) ∧
      Bl (D i) (fun a => (f i a).getD p false) (s i)

lemma PBl.congr {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (e : ∀ i a, c i a = b i a) :
    PBl D z c := by
  have : c = b := funext fun i => funext (e i)
  rw [this]; exact h

lemma PS.congr {f g : ∀ i, (D i).α → Bits} (h : PS D z f) (e : ∀ i a, g i a = f i a) :
    PS D z g := by
  have : g = f := funext fun i => funext (e i)
  rw [this]; exact h

lemma PS.reindex {f : ∀ i, (D i).α → Bits} (h : PS D z f) (g : J → I) :
    PS (fun j => D (g j)) (fun j => z (g j)) (fun j => f (g j)) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  exact ⟨fun j => M (g j), fun j => s (g j), PB.comp hM g, PB.comp hs g, fun j => k (g j)⟩

lemma PBl.const (v : I → Bool) : PBl D z (fun i _ => v i) :=
  ⟨fun _ => 1, PB.const z 1, fun i => Bl.const (D i) (v i)⟩

lemma PBl.not {b : ∀ i, (D i).α → Bool} (h : PBl D z b) : PBl D z (fun i a => !(b i a)) := by
  obtain ⟨s, hs, k⟩ := h
  exact ⟨_, PB.add hs (PB.const z 3), fun i => Bl.not (k i)⟩

lemma PBl.and {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (h' : PBl D z c) :
    PBl D z (fun i a => b i a && c i a) := by
  obtain ⟨s, hs, k⟩ := h
  obtain ⟨t, ht, l⟩ := h'
  exact ⟨_, PB.add (PB.add hs ht) (PB.const z 5), fun i => Bl.and (k i) (l i)⟩

lemma PBl.or {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (h' : PBl D z c) :
    PBl D z (fun i a => b i a || c i a) := by
  obtain ⟨s, hs, k⟩ := h
  obtain ⟨t, ht, l⟩ := h'
  exact ⟨_, PB.add (PB.add hs ht) (PB.const z 5), fun i => Bl.or (k i) (l i)⟩

lemma PBl.ite {b c d : ∀ i, (D i).α → Bool} (h : PBl D z b) (h1 : PBl D z c) (h2 : PBl D z d) :
    PBl D z (fun i a => if b i a then c i a else d i a) :=
  PBl.congr (PBl.or (PBl.and h h1) (PBl.and (PBl.not h) h2)) fun i a => by
    cases b i a <;> simp

lemma PBl.any {T : I → ℕ} (hT : PB z T) {b : ∀ i, ℕ → (D i).α → Bool}
    (h : PBl (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => b j.1 j.2.val a)) :
    PBl D z (fun i a => (List.range (T i)).any (fun l => b i l a)) := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h
  have : PB z (fun i => c * (z i + 1) ^ d) :=
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d)
  refine ⟨fun i => T i * (c * (z i + 1) ^ d + 6) + 1,
    PB.add (PB.mul hT (PB.add this (PB.const z 6))) (PB.const z 1), fun i => ?_⟩
  have := Bl.any (D := D i) (List.range (T i)) (b i) (c * (z i + 1) ^ d) (fun l hl => by
    have hl' := List.mem_range.1 hl
    exact (k ⟨i, ⟨l, hl'⟩⟩).mono (hs ⟨i, ⟨l, hl'⟩⟩))
  simpa using this

lemma PBl.all {T : I → ℕ} (hT : PB z T) {b : ∀ i, ℕ → (D i).α → Bool}
    (h : PBl (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => b j.1 j.2.val a)) :
    PBl D z (fun i a => (List.range (T i)).all (fun l => b i l a)) :=
  PBl.congr (PBl.not (PBl.any (b := fun i l a => !(b i l a)) hT (PBl.not h))) fun i a => by
    rw [List.any_eq_not_all_not]; simp

lemma PS.has {f : ∀ i, (D i).α → Bits} (h : PS D z f) (p : I → ℕ) :
    PBl D z (fun i a => decide (p i < (f i a).length)) := by
  obtain ⟨M, s, _, hs, k⟩ := h
  exact ⟨s, hs, fun i => ((k i).2 (p i)).1⟩

lemma PS.bit {f : ∀ i, (D i).α → Bits} (h : PS D z f) (p : I → ℕ) :
    PBl D z (fun i a => (f i a).getD (p i) false) := by
  obtain ⟨M, s, _, hs, k⟩ := h
  exact ⟨s, hs, fun i => ((k i).2 (p i)).2⟩

lemma PS.width {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    ∃ M : I → ℕ, PB z M ∧ ∀ i a, (f i a).length ≤ M i := by
  obtain ⟨M, _, hM, _, k⟩ := h
  exact ⟨M, hM, fun i => (k i).1⟩

/-- Build a string from its presence and data bits. -/
lemma PS.mk {f : ∀ i, (D i).α → Bits} {M : I → ℕ} (hM : PB z M) (hlen : ∀ i a, (f i a).length ≤ M i)
    (h1 : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => decide (j.2 < (f j.1 a).length)))
    (h2 : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => (f j.1 a).getD j.2 false)) : PS D z f := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h1
  obtain ⟨t, ⟨c', d', ht⟩, l⟩ := h2
  have e : ∀ (c d : ℕ), PB z (fun i => c * (z i + M i + 1) ^ d) := fun c d =>
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.add (PB.self z) hM) (PB.const z 1)) d)
  refine ⟨M, fun i => c * (z i + M i + 1) ^ d + c' * (z i + M i + 1) ^ d' + 1, hM,
    PB.add (PB.add (e c d) (e c' d')) (PB.const z 1), fun i => ⟨hlen i, fun p => ?_⟩⟩
  by_cases hp : p < M i
  · have a1 : s (i, p) ≤ c * (z i + p + 1) ^ d := hs (i, p)
    have a2 : t (i, p) ≤ c' * (z i + p + 1) ^ d' := ht (i, p)
    have b1 : c * (z i + p + 1) ^ d ≤ c * (z i + M i + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have b2 : c' * (z i + p + 1) ^ d' ≤ c' * (z i + M i + 1) ^ d' :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    constructor
    · exact (k (i, p)).mono (Nat.le_succ_of_le (le_add_right (a1.trans b1)))
    · exact (l (i, p)).mono (Nat.le_succ_of_le (le_add_left (a2.trans b2)))
  · have hl : ∀ a, (f i a).length ≤ p := fun a => (hlen i a).trans (by omega)
    constructor
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      have := hl a; simp; omega
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      rw [List.getD_eq_default _ _ (hl a)]

lemma getD_take (v : Bits) (c p : ℕ) :
    (v.take c).getD p false = (decide (p < c) && v.getD p false) := by
  by_cases h : p < c
  · simp [List.getD_eq_getElem?_getD, h]
  · simp only [h, decide_false, Bool.false_and]
    rw [List.getD_eq_default _ _ (by simp; omega)]

lemma getD_drop (v : Bits) (c p : ℕ) : (v.drop c).getD p false = v.getD (c + p) false := by
  simp [List.getD_eq_getElem?_getD]

lemma pb_pos_fst {g : I → ℕ} (h : PB z g) : PB (fun j : I × ℕ => z j.1 + j.2) (fun j => g j.1) := by
  obtain ⟨c, d, k⟩ := h
  exact ⟨c, d, fun j => (k j.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ _)) _))⟩

lemma PBl.pos {b : ∀ i, (D i).α → Bool} (h : PBl D z b) :
    PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2) (fun j => b j.1) := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h
  exact ⟨fun j => s j.1, ⟨c, d, fun j => (hs j.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ _)) _))⟩,
    fun j => k j.1⟩

lemma PS.pos {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    PS (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2) (fun j => f j.1) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  exact ⟨fun j => M j.1, fun j => s j.1, pb_pos_fst hM, pb_pos_fst hs, fun j => k j.1⟩

lemma PS.const (v : I → Bits) {M : I → ℕ} (hM : PB z M) (h : ∀ i, (v i).length ≤ M i) :
    PS D z (fun i _ => v i) := by
  refine PS.mk hM (fun i _ => h i) ?_ ?_
  · exact PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 < (v j.1).length))
  · exact PBl.const (D := fun j : I × ℕ => D j.1) (fun j => (v j.1).getD j.2 false)

lemma PS.nil : PS D z (fun _ _ => []) := PS.const (fun _ => []) (PB.const z 0) (fun _ => le_rfl)

lemma PS.single {b : ∀ i, (D i).α → Bool} (h : PBl D z b) : PS D z (fun i a => [b i a]) := by
  refine PS.mk (PB.const z 1) (fun _ _ => le_rfl) ?_ ?_
  · exact PBl.congr (PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 < 1)))
      fun _ _ => rfl
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 = 0)))
      h.pos) fun j a => ?_
    rcases j with ⟨i, _ | p⟩ <;> simp

lemma PS.ite {b : ∀ i, (D i).α → Bool} {f g : ∀ i, (D i).α → Bits} (h : PBl D z b)
    (hf : PS D z f) (hg : PS D z g) : PS D z (fun i a => if b i a then f i a else g i a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  obtain ⟨M', hM', k'⟩ := hg.width
  refine PS.mk (PB.add hM hM') (fun i a => ?_) ?_ ?_
  · split
    · exact (k i a).trans (by omega)
    · exact (k' i a).trans (by omega)
  · refine PBl.congr (PBl.ite h.pos (hf.pos.has (fun j => j.2)) (hg.pos.has (fun j => j.2)))
      fun j a => ?_
    cases b j.1 a <;> simp
  · refine PBl.congr (PBl.ite h.pos (hf.pos.bit (fun j => j.2)) (hg.pos.bit (fun j => j.2)))
      fun j a => ?_
    cases b j.1 a <;> simp

lemma PS.take {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) :
    PS D z (fun i a => (f i a).take (c i)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk hM (fun i a => (List.length_take_le' _ _).trans (k i a)) ?_ ?_
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 < c j.1))) (hf.pos.has (fun j => j.2))) fun j a => ?_
    simp
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 < c j.1))) (hf.pos.bit (fun j => j.2))) fun j a => ?_
    exact getD_take _ _ _

lemma PS.drop {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) :
    PS D z (fun i a => (f i a).drop (c i)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk hM (fun i a => ?_) ?_ ?_
  · have := k i a; simp; omega
  · refine PBl.congr (hf.pos.has (fun j => c j.1 + j.2)) fun j a => ?_
    rw [List.length_drop, decide_eq_decide]; omega
  · refine PBl.congr (hf.pos.bit (fun j => c j.1 + j.2)) fun j a => ?_
    exact getD_drop _ _ _

lemma getD_append_split (u v : Bits) (p : ℕ) :
    (u ++ v).getD p false =
      if p < u.length then u.getD p false else v.getD (p - u.length) false := by
  split
  · rename_i h; rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]

/-- `|f a| = l`. -/
lemma PS.isLen {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (l : I → ℕ) :
    PBl D z (fun i a => decide ((f i a).length = l i)) := by
  refine PBl.congr (PBl.and (PBl.or (PBl.const (D := D) (fun i => decide (l i = 0)))
    (hf.has (fun i => l i - 1))) (PBl.not (hf.has l))) fun i a => ?_
  rw [Bool.eq_iff_iff]; simp; omega

lemma any_eq_at {n m : ℕ} (hm : m < n) (g : ℕ → Bool) :
    (List.range n).any (fun l => decide (m = l) && g l) = g m := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨l, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]; exact h.2
  · intro h
    exact ⟨m, List.mem_range.2 hm, by simp [h]⟩

lemma PS.append {f g : ∀ i, (D i).α → Bits} (hf : PS D z f) (hg : PS D z g) :
    PS D z (fun i a => f i a ++ g i a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  obtain ⟨M', hM', k'⟩ := hg.width
  have hT : PB (fun j : I × ℕ => z j.1 + j.2) (fun j => M j.1 + 1) :=
    PB.add (pb_pos_fst hM) (PB.const _ 1)
  -- index (position, split)
  let ix : (Σ j : I × ℕ, Fin (M j.1 + 1)) → I := fun x => x.1.1
  have split : ∀ (b : ∀ i, ℕ → ℕ → (D i).α → Bool),
      PBl (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1) (fun x => z x.1.1 + x.1.2)
        (fun x a => b x.1.1 x.1.2 x.2.val a) →
      PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
        (fun j a => b j.1 j.2 (f j.1 a).length a) := by
    intro b hb
    have e : PBl (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1) (fun x => z x.1.1 + x.1.2)
        (fun x a => decide ((f x.1.1 a).length = x.2.val)) :=
      PS.isLen (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (z := fun x => z x.1.1 + x.1.2) (f := fun x => f x.1.1)
        (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => x.1)) (fun x => x.2.val)
    refine PBl.congr (PBl.any (D := fun j : I × ℕ => D j.1) (z := fun j => z j.1 + j.2)
      (b := fun j l a => decide ((f j.1 a).length = l) && b j.1 j.2 l a) hT
      (PBl.and e hb)) fun j a => ?_
    exact (any_eq_at (Nat.lt_succ_of_le (k j.1 a)) (fun l => b j.1 j.2 l a)).symm
  have pfst : ∀ x : Σ j : I × ℕ, Fin (M j.1 + 1), x.1.2 ≤ z x.1.1 + x.1.2 := fun x => by omega
  let E : (Σ j : I × ℕ, Fin (M j.1 + 1)) → I × ℕ := fun x => x.1
  refine PS.mk (PB.add hM hM') (fun i a => by
    rw [List.length_append]; exact add_le_add (k i a) (k' i a)) ?_ ?_
  · refine PBl.congr (split (fun i p l a => decide (p < l) || decide (p - l < (g i a).length)) ?_)
      fun j a => ?_
    · refine PBl.or (PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))) ?_
      exact PS.has (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (z := fun x => z x.1.1 + x.1.2) (f := fun x => g x.1.1)
        (PS.reindex (PS.pos hg) E) (fun x => x.1.2 - x.2.val)
    · rw [Bool.eq_iff_iff]; simp; omega
  · refine PBl.congr (split (fun i p l a => if decide (p < l) then (f i a).getD p false
      else (g i a).getD (p - l) false) ?_) fun j a => ?_
    · refine PBl.ite (PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))) ?_ ?_
      · exact PS.bit (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
          (z := fun x => z x.1.1 + x.1.2) (f := fun x => f x.1.1)
          (PS.reindex (PS.pos hf) E) (fun x => x.1.2)
      · exact PS.bit (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
          (z := fun x => z x.1.1 + x.1.2) (f := fun x => g x.1.1)
          (PS.reindex (PS.pos hg) E) (fun x => x.1.2 - x.2.val)
    · rw [getD_append_split]; simp

/-! ## The input string -/

def Dom.str (n : ℕ) : Dom :=
  ⟨{x : Bits // x.length = n}, fun a m => a.1.getD m false, n, fun a m h =>
    List.getD_eq_default _ _ (by rw [a.2]; exact h)⟩

lemma PS.input {n : I → ℕ} (hn : PB z n) :
    PS (fun i => Dom.str (n i)) z (fun _ a => a.1) := by
  refine PS.mk hn (fun i a => le_of_eq a.2) ?_ ?_
  · refine PBl.congr (PBl.const (D := fun j : I × ℕ => Dom.str (n j.1))
      (fun j => decide (j.2 < n j.1))) fun j a => ?_
    show decide (j.2 < a.1.length) = decide (j.2 < n j.1)
    rw [a.2]
  · exact ⟨fun _ => 1, PB.const _ 1, fun j => Bl.input (Dom.str (n j.1)) j.2⟩

/-! ## `packOne` and the parser -/

lemma getD_packOne' (w : Bits) (p : ℕ) :
    (packOne w).getD p false =
      if p % 2 = 0 then decide (p / 2 < w.length) else w.getD (p / 2) false := by
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · rw [getD_packOne_even]
    simp
  · rw [getD_packOne_odd]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2]

lemma PS.packOne {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => TightPQRepetition.Main.packOne (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk (PB.add (PB.add hM hM) (PB.const z 1)) (fun i a => ?_) ?_ ?_
  · rw [length_packOne]; have := k i a; omega
  · refine PBl.congr (PBl.or (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 = 0))) (hf.pos.has (fun j => (j.2 - 1) / 2))) fun j a => ?_
    rw [length_packOne, Bool.eq_iff_iff]; simp; omega
  · refine PBl.congr (PBl.ite (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 % 2 = 0))) (hf.pos.has (fun j => j.2 / 2))
      (hf.pos.bit (fun j => j.2 / 2))) fun j a => ?_
    rw [getD_packOne']; simp

/-- Is there a complete item? -/
def hasS : Bits → Bool
  | false :: _ => true
  | true :: _ :: r => hasS r
  | _ => false

def headS : Bits → Bits
  | true :: b :: r => if hasS r then b :: headS r else []
  | _ => []

def tailS : Bits → Bits
  | false :: r => r
  | true :: _ :: r => tailS r
  | _ => []

lemma unpackAux_eq : ∀ (x cur : Bits),
    unpackAux x cur = if hasS x then (cur.reverse ++ headS x) :: unpackAux (tailS x) [] else []
  | [], cur => by simp [unpackAux, hasS]
  | false :: r, cur => by simp [unpackAux, hasS, headS, tailS]
  | [true], cur => by simp [unpackAux, hasS]
  | true :: b :: r, cur => by
    rw [unpackAux, unpackAux_eq r (b :: cur)]
    simp only [hasS, headS, tailS]
    split
    · simp
    · rfl

lemma unpack_eq (x : Bits) : unpack x = if hasS x then headS x :: unpack (tailS x) else [] := by
  simpa [unpack] using unpackAux_eq x []

lemma headS_of_not : ∀ x : Bits, hasS x = false → headS x = [] ∧ tailS x = []
  | [], _ => by simp [headS, tailS]
  | false :: r, h => by simp [hasS] at h
  | [true], _ => by simp [headS, tailS]
  | true :: b :: r, h => by
    simp only [hasS] at h
    simp [headS, tailS, h, (headS_of_not r h).2]

lemma headD_unpack (x : Bits) : (unpack x).headD [] = headS x := by
  rw [unpack_eq]
  split
  · rfl
  · rename_i h; simp [(headS_of_not x (by simpa using h)).1]

lemma unpack_tailS (x : Bits) : unpack (tailS x) = (unpack x).tail := by
  conv_rhs => rw [unpack_eq]
  split
  · rfl
  · rename_i h; simp [(headS_of_not x (by simpa using h)).2, unpack, unpackAux]

lemma unpack_iterate (k : ℕ) (x : Bits) : unpack (tailS^[k] x) = (unpack x).drop k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, unpack_tailS, List.drop_tail]

lemma item_eq (k : ℕ) (x : Bits) : headS (tailS^[k] x) = (unpack x).getD k [] := by
  rw [← headD_unpack, unpack_iterate]
  simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

lemma hasS_eq (x : Bits) : hasS x = decide (0 < (unpack x).length) := by
  rw [unpack_eq]; cases hasS x <;> simp

lemma has_item_eq (k : ℕ) (x : Bits) : hasS (tailS^[k] x) = decide (k < (unpack x).length) := by
  rw [hasS_eq, unpack_iterate, List.length_drop, decide_eq_decide]; omega

/-- The first marker that is `false` is at position `2 i`. -/
def foundAt (x : Bits) (i : ℕ) : Bool :=
  decide (2 * i < x.length) && !(x.getD (2 * i) false) &&
    (List.range i).all (fun l => x.getD (2 * l) false)

lemma foundAt_zero (x : Bits) : foundAt (false :: x) 0 = true := by simp [foundAt]

lemma foundAt_cons (b : Bool) (r : Bits) (i : ℕ) :
    foundAt (true :: b :: r) (i + 1) = foundAt r i := by
  have e : ∀ l, (true :: b :: r).getD (2 * (l + 1)) false = r.getD (2 * l) false := by
    intro l
    have : 2 * (l + 1) = 2 * l + 1 + 1 := by omega
    rw [this]; simp
  unfold foundAt
  rw [e, List.range_succ_eq_map, List.all_cons, List.all_map]
  have h1 : decide (2 * (i + 1) < (true :: b :: r).length) = decide (2 * i < r.length) := by
    rw [decide_eq_decide]; simp; omega
  have h2 : ((fun l => (true :: b :: r).getD (2 * l) false) ∘ Nat.succ) =
      fun l => r.getD (2 * l) false := by
    funext l; exact e l
  rw [h1, h2]; simp

lemma foundAt_iff : ∀ (x : Bits) (i : ℕ),
    foundAt x i = true ↔ hasS x = true ∧ i = (headS x).length
  | [], i => by simp [foundAt, hasS]
  | false :: r, i => by
    cases i with
    | zero => simp [foundAt_zero, hasS, headS]
    | succ i =>
      have : foundAt (false :: r) (i + 1) = false := by
        unfold foundAt
        have : (List.range (i + 1)).all (fun l => (false :: r).getD (2 * l) false) = false := by
          rw [List.all_eq_false]
          exact ⟨0, by simp, by simp⟩
        rw [this, Bool.and_false]
      simp [this, headS]
  | [true], i => by
    cases i with
    | zero => simp [foundAt, hasS]
    | succ i => simp [foundAt, hasS]
  | true :: b :: r, i => by
    cases i with
    | zero =>
      have : foundAt (true :: b :: r) 0 = false := by simp [foundAt]
      simp only [this, hasS, headS, Bool.false_eq_true, false_iff, not_and]
      intro h
      simp [h]
    | succ i =>
      rw [foundAt_cons, foundAt_iff r i]
      simp only [hasS, headS]
      constructor
      · rintro ⟨h1, h2⟩; simp [h1, h2]
      · rintro ⟨h1, h2⟩; simp [h1] at h2; exact ⟨h1, h2⟩

lemma headS_tailS_spec : ∀ x : Bits, hasS x = true →
    x = TightPQRepetition.Main.packOne (headS x) ++ tailS x
  | [], h => by simp [hasS] at h
  | false :: r, _ => by simp [headS, tailS, TightPQRepetition.Main.packOne]
  | [true], h => by simp [hasS] at h
  | true :: b :: r, h => by
    simp only [hasS] at h
    simp only [headS, tailS, h, if_true]
    conv_lhs => rw [headS_tailS_spec r h]
    simp [TightPQRepetition.Main.packOne]

lemma headS_length_lt (x : Bits) (h : hasS x = true) : 2 * (headS x).length < x.length := by
  have := congrArg List.length (headS_tailS_spec x h)
  rw [List.length_append, length_packOne] at this
  omega

lemma length_headS_le (x : Bits) : (headS x).length ≤ x.length := by
  cases h : hasS x
  · simp [(headS_of_not x h).1]
  · have := headS_length_lt x h; omega

lemma length_tailS_le (x : Bits) : (tailS x).length ≤ x.length := by
  cases h : hasS x
  · simp [(headS_of_not x h).2]
  · have := congrArg List.length (headS_tailS_spec x h)
    rw [List.length_append] at this
    omega

lemma any_found (x : Bits) {M : ℕ} (hM : x.length ≤ M) (g : ℕ → Bool) :
    (List.range M).any (fun i => foundAt x i && g i) = (hasS x && g (headS x).length) := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [Bool.and_eq_true, foundAt_iff, List.mem_range]
  constructor
  · rintro ⟨i, _, ⟨h1, rfl⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    have := headS_length_lt x h1
    exact ⟨_, by omega, ⟨h1, rfl⟩, h2⟩

lemma PBl.foundAt {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) (hc : PB z c) :
    PBl D z (fun i a => foundAt (f i a) (c i)) := by
  refine PBl.and (PBl.and (hf.has (fun i => 2 * c i)) (PBl.not (hf.bit (fun i => 2 * c i)))) ?_
  refine PBl.all (b := fun i l a => (f i a).getD (2 * l) false) hc ?_
  exact PS.bit (PS.reindex hf (fun x : Σ i, Fin (c i) => x.1)) (fun x => 2 * x.2.val)

/-- A search over the possible positions of the first terminator. -/
lemma PBl.anyFound {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    (g : ∀ i, ℕ → (D i).α → Bool)
    (hg : ∀ M : I → ℕ, PB z M →
      PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1) (fun x a => g x.1 x.2.val a)) :
    PBl D z (fun i a => hasS (f i a) && g i (headS (f i a)).length a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have hfound : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => Dev.L37.foundAt (f x.1 a) x.2.val) := by
    obtain ⟨c, d, hb⟩ := hM
    have hf' : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1) (fun x => f x.1) :=
      PS.reindex hf (fun x : Σ i, Fin (M i) => x.1)
    refine PBl.foundAt (f := fun x : Σ i, Fin (M i) => f x.1) hf' (fun x => x.2.val)
      ⟨c, d, fun x => ?_⟩
    exact le_trans (le_of_lt x.2.2) (hb x.1)
  refine PBl.congr (PBl.any (b := fun i l a => Dev.L37.foundAt (f i a) l && g i l a) hM
    (PBl.and hfound (hg M hM))) fun i a => ?_
  exact (any_found (f i a) (k i a) (fun l => g i l a)).symm

lemma PBl.hasS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PBl D z (fun i a => Dev.L37.hasS (f i a)) := by
  refine PBl.congr (PBl.anyFound hf (fun _ _ _ => true) fun M _ => ?_) fun i a => by simp
  exact PBl.const (D := fun x : Σ i, Fin (M i) => D x.1) (fun _ => true)

lemma PS.headS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => Dev.L37.headS (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have hpres : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => decide (j.2 < (Dev.L37.headS (f j.1 a)).length)) := by
    refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l _ => decide (j.2 < l)) fun M _ => ?_) fun j a => ?_
    · exact PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))
    · cases h : Dev.L37.hasS (f j.1 a)
      · simp [(headS_of_not _ h).1]
      · simp
  refine PS.mk hM (fun i a => (length_headS_le _).trans (k i a)) hpres ?_
  refine PBl.congr (PBl.and hpres (hf.pos.bit (fun j => 2 * j.2 + 1))) fun j a => ?_
  have key : ∀ (x : Bits) (p : ℕ), (Dev.L37.headS x).getD p false =
      (decide (p < (Dev.L37.headS x).length) && x.getD (2 * p + 1) false) := by
    intro x p
    by_cases hp : p < (Dev.L37.headS x).length
    · have hh : Dev.L37.hasS x = true := by
        cases h : Dev.L37.hasS x
        · simp [(headS_of_not _ h).1] at hp
        · rfl
      simp only [hp, decide_true, Bool.true_and]
      conv_rhs => rw [headS_tailS_spec x hh]
      rw [List.getD_append _ _ _ _ (by rw [length_packOne]; omega), getD_packOne_odd]
    · simp only [hp, decide_false, Bool.false_and]
      rw [List.getD_eq_default _ _ (by omega)]
  exact key _ _

lemma PS.tailS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => Dev.L37.tailS (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have len : ∀ (x : Bits) (p : ℕ), decide (p < (Dev.L37.tailS x).length) =
      (Dev.L37.hasS x && decide (p + (2 * (Dev.L37.headS x).length + 1) < x.length)) := by
    intro x p
    cases h : Dev.L37.hasS x
    · simp [(headS_of_not _ h).2]
    · have := congrArg List.length (headS_tailS_spec x h)
      rw [List.length_append, length_packOne] at this
      rw [Bool.true_and, decide_eq_decide]; omega
  have bit : ∀ (x : Bits) (p : ℕ), (Dev.L37.tailS x).getD p false =
      (Dev.L37.hasS x && x.getD (p + (2 * (Dev.L37.headS x).length + 1)) false) := by
    intro x p
    cases h : Dev.L37.hasS x
    · simp [(headS_of_not _ h).2]
    · rw [Bool.true_and]
      conv_rhs => arg 1; rw [headS_tailS_spec x h]
      rw [List.getD_append_right _ _ _ _ (by rw [length_packOne]; omega), length_packOne]
      congr 1
      omega
  refine PS.mk hM (fun i a => (length_tailS_le _).trans (k i a)) ?_ ?_
  · refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l a => decide (j.2 + (2 * l + 1) < (f j.1 a).length)) fun M _ => ?_)
      fun j a => len _ _
    exact PS.has (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j) => x.1))
      (fun x => x.1.2 + (2 * x.2.val + 1))
  · refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l a => (f j.1 a).getD (j.2 + (2 * l + 1)) false) fun M _ => ?_)
      fun j a => bit _ _
    exact PS.bit (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j) => x.1))
      (fun x => x.1.2 + (2 * x.2.val + 1))

/-! ## Calling a given circuit family -/

lemma PBl.callBit {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (g : I → Bits → Bits) (Mb s : I → ℕ)
    (hs : PB z s) (hb : ∀ i a, (f i a).length ≤ Mb i)
    (hg : ∀ i m, m ≤ Mb i → ComputedBySize (g i) m (s i)) (q : I → ℕ) :
    PBl D z (fun i a => (TightPQRepetition.Main.packOne (g i (f i a))).getD (q i) false) := by
  obtain ⟨M0, t, hM0, ht, k⟩ := id hf
  -- the effective width
  set M : I → ℕ := fun i => min (M0 i) (Mb i) with hMdef
  have hM : PB z M := PB.le hM0 fun i => Nat.min_le_left _ _
  have hlen : ∀ i a, (f i a).length ≤ M i := fun i a => le_min ((k i).1 a) (hb i a)
  have hone : ∀ (x : Σ i, Fin (M i + 1)), ∃ F : (ℕ → Bool) → List Bool,
      Net F (s x.1 * (s x.1 + 1)) ∧ ∀ y : Bits, y.length = x.2.val →
        (TightPQRepetition.Main.packOne (g x.1 y)).length ≤ s x.1 ∧
        ∀ j, (F (inp y)).getD j false = (TightPQRepetition.Main.packOne (g x.1 y)).getD j false :=
    fun x => net_of_computedBySize (hg x.1 _
      ((Nat.le_of_lt_succ x.2.2).trans (Nat.min_le_right _ _)))
  choose F hF hFv using hone
  have joint : ∀ i, ∃ G : (ℕ → Bool) → List Bool, Net G (M i * t i) ∧
      ∀ a, G ((D i).w a) = List.ofFn (fun p : Fin (M i) => (f i a).getD p false) := fun i =>
    net_joint (M i) (fun p a => (f i a).getD p false) (t i) (fun p _ => (((k i).2 p)).2)
  choose G hG hGv using joint
  have hrun : PBl (fun x : Σ i, Fin (M i + 1) => D x.1) (fun x => z x.1)
      (fun x a => (TightPQRepetition.Main.packOne (g x.1 (f x.1 a))).getD (q x.1) false &&
        decide ((f x.1 a).length = x.2.val)) := by
    have h1 : PBl (fun x : Σ i, Fin (M i + 1) => D x.1) (fun x => z x.1)
        (fun x a => (F x (fun j => (G x.1 ((D x.1).w a)).getD j false)).getD (q x.1) false) := by
      refine ⟨fun x => M x.1 * t x.1 + s x.1 * (s x.1 + 1) + 1,
        PB.comp (PB.add (PB.add (PB.mul hM ht) (PB.mul hs (PB.add hs (PB.const z 1))))
          (PB.const z 1)) (fun x : Σ i, Fin (M i + 1) => x.1), fun x => ?_⟩
      exact ⟨_, Net.get (Net.comp (hG x.1) (hF x)) (q x.1), fun a => rfl⟩
    have h2 : PBl (fun x : Σ i, Fin (M i + 1) => D x.1) (fun x => z x.1)
        (fun x a => decide ((f x.1 a).length = x.2.val)) :=
      PS.isLen (f := fun x : Σ i, Fin (M i + 1) => f x.1)
        (PS.reindex hf (fun x : Σ i, Fin (M i + 1) => x.1)) (fun x => x.2.val)
    refine PBl.congr (PBl.and h1 h2) fun x a => ?_
    by_cases h : (f x.1 a).length = x.2.val
    · simp only [h, decide_true, Bool.and_true]
      have e : (fun j => (G x.1 ((D x.1).w a)).getD j false) = inp (f x.1 a) := by
        funext j
        rw [hGv]
        unfold inp
        by_cases hj : j < M x.1
        · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
        · rw [List.getD_eq_default _ _ (by simpa using hj),
            List.getD_eq_default _ _ ((hlen x.1 a).trans (by omega))]
      rw [e]
      exact ((hFv x _ h).2 _).symm
    · simp [h]
  refine PBl.congr (PBl.any (T := fun i => M i + 1) (b := fun i l a =>
    (TightPQRepetition.Main.packOne (g i (f i a))).getD (q i) false &&
      decide ((f i a).length = l)) (PB.add hM (PB.const z 1)) hrun) fun i a => ?_
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · intro h
    refine ⟨(f i a).length, List.mem_range.2 (Nat.lt_succ_of_le (hlen i a)), ?_⟩
    rw [h, decide_eq_true rfl]; rfl
  · rintro ⟨l, _, h⟩
    rw [Bool.and_eq_true] at h
    exact h.1

lemma PS.call {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (g : I → Bits → Bits) (Mb s : I → ℕ)
    (hs : PB z s) (hb : ∀ i a, (f i a).length ≤ Mb i)
    (hg : ∀ i m, m ≤ Mb i → ComputedBySize (g i) m (s i)) :
    PS D z (fun i a => g i (f i a)) := by
  have hlenS : ∀ i a, (g i (f i a)).length ≤ s i := by
    intro i a
    obtain ⟨_, _, hsz⟩ := net_of_computedBySize (hg i _ (hb i a))
    have := (hsz _ rfl).1
    rw [length_packOne] at this; omega
  have key : ∀ (c : ℕ → ℕ),
      PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
        (fun j a => (TightPQRepetition.Main.packOne (g j.1 (f j.1 a))).getD (c j.2) false) :=
    fun c => PBl.callBit (f := fun j : I × ℕ => f j.1) (PS.pos hf) (fun j => g j.1)
      (fun j => Mb j.1) (fun j => s j.1) (pb_pos_fst hs) (fun j a => hb j.1 a)
      (fun j m hm => hg j.1 m hm) (fun j => c j.2)
  refine PS.mk hs hlenS ?_ ?_
  · refine PBl.congr (key (fun p => 2 * p)) fun j a => ?_
    exact (getD_packOne_even _ _).symm
  · refine PBl.congr (key (fun p => 2 * p + 1)) fun j a => ?_
    exact (getD_packOne_odd _ _).symm

/-! ## Iteration -/

def code (W : ℕ) (v : Bits) : List Bool :=
  List.ofFn (fun p : Fin W => decide (p.val < v.length)) ++
    List.ofFn (fun p : Fin W => v.getD p.val false)

lemma length_code (W : ℕ) (v : Bits) : (code W v).length = 2 * W := by
  simp [code, two_mul]

lemma code_getD_pres (W : ℕ) (v : Bits) (p : ℕ) (h : p < W) :
    (code W v).getD p false = decide (p < v.length) := by
  unfold code
  rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
    List.getElem_ofFn]

lemma code_getD_data (W : ℕ) (v : Bits) (p : ℕ) (h : p < W) :
    (code W v).getD (W + p) false = v.getD p false := by
  unfold code
  rw [List.getD_append_right _ _ _ _ (by simp),
    List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  simp

def Dom.ext (D : Dom) (W : ℕ) : Dom :=
  ⟨D.α × {v : Bits // v.length ≤ W},
    fun p m => if m < D.n then D.w p.1 m else (code W p.2.val).getD (m - D.n) false,
    D.n + 2 * W, fun p m h => by
      show (if m < D.n then D.w p.1 m else (code W p.2.val).getD (m - D.n) false) = false
      rw [if_neg (by omega), List.getD_eq_default _ _ (by rw [length_code]; omega)]⟩

lemma net_first (D : Dom) (a : D.α) (x : ℕ → Bool) (hx : ∀ m < D.n, x m = D.w a m) :
    (fun m => (List.ofFn (fun i : Fin D.n => x i)).getD m false) = D.w a := by
  funext m
  by_cases h : m < D.n
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
    exact hx m h
  · rw [List.getD_eq_default _ _ (by simpa using h), D.hw a m (by omega)]

lemma Bl.ext {D : Dom} {b : D.α → Bool} {s : ℕ} (h : Bl D b s) (W : ℕ) :
    Bl (D.ext W) (fun p => b p.1) (D.n + s) := by
  obtain ⟨F, h1, h2⟩ := h
  refine ⟨_, Net.comp (net_inputs D.n) h1, fun p => ?_⟩
  have := net_first D p.1 ((D.ext W).w p) (fun m hm => by
    show (if m < D.n then D.w p.1 m else _) = _
    rw [if_pos hm])
  show F _ = _
  rw [this, h2]

lemma PS.ext {f : ∀ i, (D i).α → Bits} (h : PS D z f) (hn : PB z (fun i => (D i).n))
    (g : J → I) (W : I → ℕ) :
    PS (fun j => (D (g j)).ext (W (g j))) (fun j => z (g j)) (fun j p => f (g j) p.1) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  refine ⟨fun j => M (g j), fun j => (D (g j)).n + s (g j), PB.comp hM g,
    PB.comp (PB.add hn hs) g, fun j => ⟨fun p => (k (g j)).1 p.1, fun q => ?_⟩⟩
  exact ⟨Bl.ext ((k (g j)).2 q).1 _, Bl.ext ((k (g j)).2 q).2 _⟩

lemma PS.state (W : J → ℕ) {z' : J → ℕ} (hW : PB z' W) (D' : J → Dom) :
    PS (fun j => (D' j).ext (W j)) z' (fun _ p => p.2.val) := by
  refine PS.mk hW (fun j p => p.2.2) ?_ ?_
  · refine ⟨fun _ => 1, PB.const _ 1, fun x => ?_⟩
    by_cases h : x.2 < W x.1
    · refine (Bl.input ((D' x.1).ext (W x.1)) ((D' x.1).n + x.2)).congr fun p => ?_
      show _ = (if _ < (D' x.1).n then _ else (code (W x.1) p.2.val).getD _ false)
      rw [if_neg (by omega), Nat.add_sub_cancel_left, code_getD_pres _ _ _ h]
    · refine (Bl.const _ false).congr fun p => ?_
      have : p.2.val.length ≤ W x.1 := p.2.2
      simp; omega
  · refine ⟨fun _ => 1, PB.const _ 1, fun x => ?_⟩
    by_cases h : x.2 < W x.1
    · refine (Bl.input ((D' x.1).ext (W x.1)) ((D' x.1).n + (W x.1 + x.2))).congr fun p => ?_
      show _ = (if _ < (D' x.1).n then _ else (code (W x.1) p.2.val).getD _ false)
      rw [if_neg (by omega), Nat.add_sub_cancel_left, code_getD_data _ _ _ h]
    · refine (Bl.const _ false).congr fun p => ?_
      have : p.2.val.length ≤ W x.1 := p.2.2
      show p.2.val.getD x.2 false = false
      rw [List.getD_eq_default _ _ (by omega)]

lemma net_code {D : Dom} (W : ℕ) (f : D.α → Bits) (s : ℕ)
    (h : ∀ p, Bl D (fun a => decide (p < (f a).length)) s ∧
      Bl D (fun a => (f a).getD p false) s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (2 * W * s) ∧ ∀ a, F (D.w a) = code W (f a) := by
  obtain ⟨F, hF, hFv⟩ := net_joint (D := D) W (fun p a => decide (p < (f a).length)) s
    (fun p _ => (h p).1)
  obtain ⟨G, hG, hGv⟩ := net_joint (D := D) W (fun p a => (f a).getD p false) s
    (fun p _ => (h p).2)
  refine ⟨_, (Net.append hF hG).mono (le_of_eq (by ring)), fun a => ?_⟩
  simp [code, hFv, hGv]

lemma PS.iterate (hn : PB z (fun i => (D i).n)) {T W : I → ℕ} (hT : PB z T) (hW : PB z W)
    (st : ∀ i, ℕ → (D i).α → Bits) (stp : ∀ i, ℕ → (D i).α → Bits → Bits)
    (hinit : PS D z (fun i a => st i 0 a))
    (hbound : ∀ i l a, l ≤ T i → (st i l a).length ≤ W i)
    (hstep : PS (fun j : Σ i, Fin (T i) => (D j.1).ext (W j.1)) (fun j => z j.1)
      (fun j p => stp j.1 j.2.val p.1 p.2.val))
    (heq : ∀ i l a, l < T i → st i (l + 1) a = stp i l a (st i l a)) :
    PS D z (fun i a => st i (T i) a) := by
  obtain ⟨M0, s0, hM0, hs0, k0⟩ := hinit
  obtain ⟨M1, s1, _, ⟨c, d, hs1⟩, k1⟩ := hstep
  set u : I → ℕ := fun i => c * (z i + 1) ^ d with hu
  have hub : PB z u := PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d)
  have main : ∀ i l, l ≤ T i → ∃ F : (ℕ → Bool) → List Bool,
      Net F ((D i).n + 2 * W i * s0 i + l * ((D i).n + 2 * W i * u i)) ∧
      ∀ a, F ((D i).w a) =
        List.ofFn (fun m : Fin (D i).n => (D i).w a m) ++ code (W i) (st i l a) := by
    intro i l
    induction l with
    | zero =>
      intro _
      obtain ⟨F, hF, hFv⟩ := net_code (D := D i) (W i) (fun a => st i 0 a) (s0 i) (k0 i).2
      refine ⟨_, (Net.append (net_inputs (D i).n) hF).mono (by omega), fun a => ?_⟩
      rw [hFv]
    | succ l ih =>
      intro hl
      obtain ⟨F, hF, hFv⟩ := ih (by omega)
      let j : Σ i, Fin (T i) := ⟨i, ⟨l, by omega⟩⟩
      obtain ⟨G, hG, hGv⟩ := net_code (D := (D i).ext (W i)) (W i)
        (fun p => stp i l p.1 p.2.val) (u i) (fun q =>
          ⟨(((k1 j).2 q).1).mono (hs1 j), (((k1 j).2 q).2).mono (hs1 j)⟩)
      have hG' := Net.append (net_inputs (D i).n) hG
      refine ⟨_, (Net.comp hF hG').mono (by rw [Nat.add_mul, one_mul]; omega), fun a => ?_⟩
      let v : {v : Bits // v.length ≤ W i} := ⟨st i l a, hbound i l a (by omega)⟩
      have hw : (fun m => (F ((D i).w a)).getD m false) = ((D i).ext (W i)).w (a, v) := by
        funext m
        show _ = (if m < (D i).n then (D i).w a m else (code (W i) (st i l a)).getD _ false)
        rw [hFv]
        by_cases hm : m < (D i).n
        · rw [if_pos hm, List.getD_append _ _ _ _ (by simpa using hm),
            List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_ofFn]
        · rw [if_neg hm, List.getD_append_right _ _ _ _ (by simpa using hm), List.length_ofFn]
      rw [hw, heq i l a (by omega)]
      have h2 := hGv (a, v)
      show List.ofFn (fun m : Fin (D i).n => ((D i).ext (W i)).w (a, v) m) ++ _ = _
      rw [h2]
      congr 1
      congr 1
      funext m
      show (if m.val < (D i).n then (D i).w a m else _) = _
      rw [if_pos m.2]
  choose F hF hFv using fun i => main i (T i) le_rfl
  have hsize : PB z (fun i => (D i).n + 2 * W i * s0 i + T i * ((D i).n + 2 * W i * u i) + 1) :=
    PB.add (PB.add (PB.add hn (PB.mul (PB.mul (PB.const z 2) hW) hs0))
      (PB.mul hT (PB.add hn (PB.mul (PB.mul (PB.const z 2) hW) hub)))) (PB.const z 1)
  have hlen : ∀ i a, (st i (T i) a).length ≤ W i := fun i a => hbound i _ a le_rfl
  refine ⟨W, _, hW, hsize, fun i => ⟨hlen i, fun p => ?_⟩⟩
  by_cases hp : p < W i
  · constructor
    · refine ⟨_, Net.get (hF i) ((D i).n + p), fun a => ?_⟩
      rw [hFv, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
        Nat.add_sub_cancel_left, code_getD_pres _ _ _ hp]
    · refine ⟨_, Net.get (hF i) ((D i).n + (W i + p)), fun a => ?_⟩
      rw [hFv, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
        Nat.add_sub_cancel_left, code_getD_data _ _ _ hp]
  · have hl : ∀ a, (st i (T i) a).length ≤ p := fun a => (hlen i a).trans (by omega)
    constructor
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      have := hl a; simp; omega
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      rw [List.getD_eq_default _ _ (hl a)]

/-! ## Derived operations -/

/-- A uniform width bound over a range index. -/
lemma PS.width_range {T : I → ℕ} {f : ∀ i, ℕ → (D i).α → Bits}
    (hf : PS (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => f j.1 j.2.val a)) :
    ∃ U : I → ℕ, PB z U ∧ ∀ i l a, l < T i → (f i l a).length ≤ U i := by
  obtain ⟨M, _, ⟨c, d, hM⟩, _, k⟩ := hf
  refine ⟨fun i => c * (z i + 1) ^ d,
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d), fun i l a hl => ?_⟩
  exact ((k ⟨i, ⟨l, hl⟩⟩).1 a).trans (hM ⟨i, ⟨l, hl⟩⟩)

lemma PS.concat (hn : PB z (fun i => (D i).n)) {T : I → ℕ} (hT : PB z T)
    {f : ∀ i, ℕ → (D i).α → Bits}
    (hf : PS (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => f j.1 j.2.val a)) :
    PS D z (fun i a => (List.range (T i)).flatMap (fun l => f i l a)) := by
  obtain ⟨U, hU, hlen⟩ := PS.width_range hf
  refine PS.iterate hn (T := T) (W := fun i => T i * U i) hT (PB.mul hT hU)
    (fun i l a => (List.range l).flatMap (fun m => f i m a)) (fun i l a v => v ++ f i l a)
    (PS.nil.congr fun i a => by simp) (fun i l a hl => ?_) ?_ (fun i l a _ => ?_)
  · rw [List.length_flatMap]
    refine le_trans (List.sum_le_card_nsmul _ (U i) fun x hx => ?_) ?_
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact hlen i m a (lt_of_lt_of_le (List.mem_range.1 hm) hl)
    · simp only [List.length_map, List.length_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hl
  · refine PS.append (PS.state (fun j : Σ i, Fin (T i) => T j.1 * U j.1)
      (PB.comp (PB.mul hT hU) (fun j : Σ i, Fin (T i) => j.1)) (fun j => D j.1)) ?_
    have hn' : PB (fun j : Σ i, Fin (T i) => z j.1) (fun j => (D j.1).n) :=
      PB.comp hn (fun j : Σ i, Fin (T i) => j.1)
    exact PS.ext (D := fun j : Σ i, Fin (T i) => D j.1) (z := fun j => z j.1)
      (f := fun j a => f j.1 j.2.val a) hf hn' (fun j => j) (fun j => T j.1 * U j.1)
  · simp [List.range_succ]

lemma PS.tails (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PS D z (fun i a => Dev.L37.tailS^[k i] (f i a)) := by
  obtain ⟨M, hM, hlen⟩ := hf.width
  have hb : ∀ i l a, (Dev.L37.tailS^[l] (f i a)).length ≤ M i := by
    intro i l a
    induction l with
    | zero => exact hlen i a
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact (length_tailS_le _).trans ih
  refine PS.iterate hn (T := k) (W := M) hk hM (fun i l a => Dev.L37.tailS^[l] (f i a))
    (fun _ _ _ v => Dev.L37.tailS v) hf (fun i l a _ => hb i l a) ?_
    (fun i l a _ => Function.iterate_succ_apply' _ _ _)
  exact PS.tailS (PS.state (fun j : Σ i, Fin (k i) => M j.1)
    (PB.comp hM (fun j : Σ i, Fin (k i) => j.1)) (fun j => D j.1))

lemma PS.item (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PS D z (fun i a => (unpack (f i a)).getD (k i) []) :=
  (PS.headS (PS.tails hn hf hk)).congr fun _ _ => (item_eq _ _).symm

lemma PBl.hasItem (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PBl D z (fun i a => decide (k i < (unpack (f i a)).length)) :=
  (PBl.hasS (PS.tails hn hf hk)).congr fun _ _ => (has_item_eq _ _).symm

lemma PS.mark {b : ∀ i, (D i).α → Bool} (h : PBl D z b) :
    PS D z (fun i a => if b i a then [true] else []) :=
  PS.ite h (PS.single (PBl.const (fun _ => true))) PS.nil

/-- A count in unary. -/
lemma flatMap_mark (l : List ℕ) (p : ℕ → Bool) :
    l.flatMap (fun j => if p j then [true] else []) = List.replicate (l.countP p) true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.countP_cons]
    cases p a
    · simp
    · simp [List.replicate_succ]

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Circuits for the encrypted verifier `V̂`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

/-! ## `pack` and `unpack` -/

lemma pack_nil : pack [] = [] := rfl

lemma pack_cons (a : Bits) (l : List Bits) :
    pack (a :: l) = TightPQRepetition.Main.packOne a ++ pack l := by
  simp [pack]

lemma hasS_packOne (a r : Bits) :
    hasS (TightPQRepetition.Main.packOne a ++ r) = true ∧
      headS (TightPQRepetition.Main.packOne a ++ r) = a ∧
      tailS (TightPQRepetition.Main.packOne a ++ r) = r := by
  induction a with
  | nil => simp [TightPQRepetition.Main.packOne, hasS, headS, tailS]
  | cons b a ih =>
    have e : TightPQRepetition.Main.packOne (b :: a) ++ r =
        true :: b :: (TightPQRepetition.Main.packOne a ++ r) := by
      simp [TightPQRepetition.Main.packOne]
    rw [e]
    simp only [hasS, headS, tailS, ih.1, if_true, ih.2.1, ih.2.2, and_self]

lemma unpack_nil : unpack [] = [] := rfl

lemma unpack_packOne_append (a r : Bits) :
    unpack (TightPQRepetition.Main.packOne a ++ r) = a :: unpack r := by
  obtain ⟨h1, h2, h3⟩ := hasS_packOne a r
  rw [unpack_eq, h1, h2, h3, if_pos rfl]

lemma unpack_pack_append (l : List Bits) (r : Bits) : unpack (pack l ++ r) = l ++ unpack r := by
  induction l with
  | nil => simp [pack_nil]
  | cons a l ih => rw [pack_cons, List.append_assoc, unpack_packOne_append, ih]; rfl

lemma unpack_pack (l : List Bits) : unpack (pack l) = l := by
  have := unpack_pack_append l []
  simpa [unpack_nil] using this

lemma length_unpack_le (x : Bits) : (unpack x).length ≤ x.length := by
  suffices ∀ n (x : Bits), x.length ≤ n → (unpack x).length ≤ x.length from this _ x le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    have : x = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [unpack_nil]
  | succ n ih =>
    intro x hx
    rw [unpack_eq]
    cases hs : hasS x
    · simp
    · have h1 := congrArg List.length (headS_tailS_spec x hs)
      rw [List.length_append, length_packOne] at h1
      have := ih (tailS x) (by omega)
      simp only [if_true, List.length_cons]
      omega

lemma flatMap_range_guard (m N : ℕ) (h : m ≤ N) (F : ℕ → Bits) :
    (List.range N).flatMap (fun j => if decide (j < m) then F j else []) =
      (List.range m).flatMap F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.flatMap_append]
  have h1 : (List.range m).flatMap (fun j => if decide (j < m) then F j else []) =
      (List.range m).flatMap F := by
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_range.1 hj]
  have h2 : ((List.range d).map (m + ·)).flatMap (fun j => if decide (j < m) then F j else []) =
      [] := by
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hj
    simp
  rw [h1, h2, List.append_nil]

lemma pack_map_range (k : ℕ) (g : ℕ → Bits) :
    pack ((List.range k).map g) =
      (List.range k).flatMap (fun j => TightPQRepetition.Main.packOne (g j)) := by
  simp [pack, List.flatMap_map]

/-! ## Bounds from `PolyBound` -/

variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma pb_poly {s : ℕ → ℕ} (hs : PolyBound s) {g : I → ℕ} (hg : PB z g) :
    ∃ h : I → ℕ, PB z h ∧ ∀ i m, m ≤ g i → s m ≤ h i := by
  obtain ⟨P, hP⟩ := hs
  refine ⟨fun i => P.eval (g i), PB.polyBound (polyBound_eval P) hg (fun i => le_rfl),
    fun i m hm => (hP m).trans (eval_mono P hm)⟩

lemma pb_of_le_poly {s : ℕ → ℕ} (hs : PolyBound s) {g h : I → ℕ} (hg : PB z g)
    (e : ∀ i, ∃ m, m ≤ g i ∧ h i ≤ s m) : PB z h := by
  obtain ⟨u, hu, k⟩ := pb_poly hs hg
  refine PB.le hu fun i => ?_
  obtain ⟨m, hm, hh⟩ := e i
  exact hh.trans (k i m hm)

/-- Calling a polynomial-size family whose size depends on a parameter plus the input length. -/
lemma PS.callPoly {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (g : I → Bits → Bits) {s : ℕ → ℕ}
    (hs : PolyBound s) {p : I → ℕ} (hp : PB z p)
    (hg : ∀ i m, ComputedBySize (g i) m (s (p i + m))) : PS D z (fun i a => g i (f i a)) := by
  obtain ⟨M, hM, hlen⟩ := hf.width
  obtain ⟨u, hu, k⟩ := pb_poly hs (PB.add hp hM)
  refine PS.call hf g M u hu hlen fun i m hm => ?_
  exact computedBySize_mono (hg i m) (k i _ (by omega))

/-- From the calculus to `ComputedBySize`. -/
lemma computed_of_PS {n : I → ℕ} {f : I → Bits → Bits}
    (h : PS (fun i => Dom.str (n i)) z (fun i a => f i a.1)) :
    ∃ S : I → ℕ, PB z S ∧ ∀ i, ComputedBySize (f i) (n i) (S i) := by
  have h' := PS.packOne h
  obtain ⟨M, s, hM, hs, k⟩ := h'
  refine ⟨fun i => M i * (M i * s i + 2) + M i, PB.add (PB.mul hM (PB.add (PB.mul hM hs)
    (PB.const z 2))) hM, fun i => ?_⟩
  obtain ⟨F, hF, hFv⟩ := net_joint (D := Dom.str (n i)) (M i)
    (fun p a => (TightPQRepetition.Main.packOne (f i a.1)).getD p false) (s i)
    (fun p _ => ((k i).2 p).2)
  refine computedBySize_of_net (L := M i) hF fun x hx => ?_
  let a : (Dom.str (n i)).α := ⟨x, hx⟩
  have e : (Dom.str (n i)).w a = inp x := rfl
  have hl := (k i).1 a
  refine ⟨hl, fun p hp => ?_⟩
  rw [← e, hFv a, List.getD_eq_getElem (List.ofFn _) _ (by simpa using hp), List.getElem_ofFn]

/-! ## The encrypted verifier -/

section Hat

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

include hE in
lemma gen_PS {lam : I → ℕ} (hlam : PB z lam) {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => pack [(E.gen (lam i) (f i a)).1, (E.gen (lam i) (f i a)).2]) := by
  obtain ⟨_, _, _, _, _, _, ⟨s, hs, hg⟩, _, _⟩ := hE
  exact PS.callPoly hf (fun i x => pack [(E.gen (lam i) x).1, (E.gen (lam i) x).2]) hs hlam
    (fun i m => hg (lam i) m)

include hE in
lemma enc_PS {lam : I → ℕ} (hlam : PB z lam) {pk m r : ∀ i, (D i).α → Bits} (h1 : PS D z pk)
    (h2 : PS D z m) (h3 : PS D z r) :
    PS D z (fun i a => E.enc (lam i) (pk i a) (m i a) (r i a)) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨s, hs, hg⟩, _⟩ := hE
  have hin := PS.append (PS.append (PS.packOne h1) (PS.packOne h2)) (PS.packOne h3)
  refine (PS.callPoly hin (fun i x => E.enc (lam i) ((unpack x).getD 0 []) ((unpack x).getD 1 [])
    ((unpack x).getD 2 [])) hs hlam (fun i m => hg (lam i) m)).congr fun i a => ?_
  have e : TightPQRepetition.Main.packOne (pk i a) ++ TightPQRepetition.Main.packOne (m i a) ++
      TightPQRepetition.Main.packOne (r i a) = pack [pk i a, m i a, r i a] := by
    simp [pack]
  simp [e, unpack_pack]

include hE in
lemma dec_PS {lam : I → ℕ} (hlam : PB z lam) {sk ct : ∀ i, (D i).α → Bits} (h1 : PS D z sk)
    (h2 : PS D z ct) : PS D z (fun i a => E.dec (lam i) (sk i a) (ct i a)) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨s, hs, hg⟩⟩ := hE
  have hin := PS.append (PS.packOne h1) (PS.packOne h2)
  refine (PS.callPoly hin (fun i x => E.dec (lam i) ((unpack x).getD 0 []) ((unpack x).getD 1 []))
    hs hlam (fun i m => hg (lam i) m)).congr fun i a => ?_
  have e : TightPQRepetition.Main.packOne (sk i a) ++ TightPQRepetition.Main.packOne (ct i a) =
      pack [sk i a, ct i a] := by simp [pack]
  simp [e, unpack_pack]

include hV in
lemma query_PS {lam j : I → ℕ} (hlam : PB z lam) (hj : PB z j) {r A : ∀ i, (D i).α → Bits}
    (as : ∀ i, (D i).α → List Bits) (h1 : PS D z r) (h2 : PS D z A)
    (hA : ∀ i a, A i a = pack (as i a)) :
    PS D z (fun i a => V.query (lam i) (r i a) (j i) (as i a)) := by
  obtain ⟨_, _, _, _, ⟨s, hs, hg⟩, _⟩ := hV
  have hin := PS.append (PS.packOne h1) h2
  refine (PS.callPoly hin (fun i x => V.query (lam i) ((unpack x).headD []) (j i) (unpack x).tail)
    hs (PB.add hlam hj) (fun i m => hg (lam i) (j i) m)).congr fun i a => ?_
  rw [hA, unpack_packOne_append, unpack_pack]
  rfl

include hV in
lemma verdict_PS {lam : I → ℕ} (hlam : PB z lam) {r T : ∀ i, (D i).α → Bits}
    (τ : ∀ i, (D i).α → List (Bits × Bits)) (h1 : PS D z r) (h2 : PS D z T)
    (hT : ∀ i a, T i a = pack (flattenPairs (τ i a))) :
    PBl D z (fun i a => V.verdict (lam i) (r i a) (τ i a)) := by
  obtain ⟨_, _, _, _, _, ⟨s, hs, hg⟩⟩ := hV
  have hin := PS.append (PS.packOne h1) h2
  have h := PS.callPoly hin (fun i x => [V.verdict (lam i) ((unpack x).headD [])
    (pairUp (unpack x).tail)]) hs hlam (fun i m => hg (lam i) m)
  refine (PS.bit h (fun _ => 0)).congr fun i a => ?_
  have pu : ∀ l : List (Bits × Bits), pairUp (flattenPairs l) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      show pairUp (p.1 :: p.2 :: flattenPairs l) = p :: l
      rw [pairUp, ih]
  rw [hT, unpack_packOne_append, unpack_pack]
  simp [pu]

/-- The decrypting key of round `l`. -/
noncomputable def skOf (lam : ℕ) (r : Bits) (l : ℕ) : Bits := (hatKeys E V lam r l).2

include hE in
lemma keys_PS {lam l : I → ℕ} (hlam : PB z lam) {r : ∀ i, (D i).α → Bits} (h : PS D z r) :
    PS D z (fun i a => pack [(hatKeys E V (lam i) (r i a) (l i)).1,
      (hatKeys E V (lam i) (r i a) (l i)).2]) := by
  have hblk : PS D z (fun i a => genPart E (lam i)
      (blockAt E V (lam i) (l i) (hatBlocks V (lam i) (r i a)))) :=
    PS.take (PS.take (PS.drop (PS.drop h (fun i => V.coins (lam i)))
      (fun i => blocksBefore E V (lam i) (l i))) (fun i => blockLen E V (lam i) (l i)))
      (fun i => E.genCoins (lam i))
  exact gen_PS E hE hlam hblk

include hE in
lemma sk_PS (hn : PB z (fun i => (D i).n)) {lam l : I → ℕ} (hlam : PB z lam)
    {r : ∀ i, (D i).α → Bits} (h : PS D z r) :
    PS D z (fun i a => skOf E V (lam i) (r i a) (l i)) := by
  refine (PS.item hn (keys_PS E V hE (l := l) hlam h) (k := fun _ => 1) (PB.const z 1)).congr
    fun i a => ?_
  rw [unpack_pack]; rfl

include hE in
lemma pk_PS (hn : PB z (fun i => (D i).n)) {lam l : I → ℕ} (hlam : PB z lam)
    {r : ∀ i, (D i).α → Bits} (h : PS D z r) :
    PS D z (fun i a => (hatKeys E V (lam i) (r i a) (l i)).1) := by
  refine (PS.item hn (keys_PS E V hE (l := l) hlam h) (k := fun _ => 0) (PB.const z 0)).congr
    fun i a => ?_
  rw [unpack_pack]; rfl

include hE in
/-- The decrypted answers, packed. -/
lemma plain_PS (hn : PB z (fun i => (D i).n)) {lam : I → ℕ} (hlam : PB z lam)
    {r A : ∀ i, (D i).α → Bits} (as : ∀ i, (D i).α → List Bits) (h1 : PS D z r) (h2 : PS D z A)
    (hA : ∀ i a, unpack (A i a) = as i a) :
    PS D z (fun i a => pack (plainAnswers E V (lam i) (r i a) (as i a))) := by
  obtain ⟨M, hM, hlen⟩ := h2.width
  let g : (Σ i, Fin (M i)) → I := fun x => x.1
  have hn' : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => (D x.1).n) := PB.comp hn g
  have hlam' : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => lam x.1) := PB.comp hlam g
  have hidx : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => x.2.val) := by
    obtain ⟨c, d, k⟩ := hM
    exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩
  have hsk : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => skOf E V (lam x.1) (r x.1 a) x.2.val) :=
    sk_PS (D := fun x : Σ i, Fin (M i) => D x.1) E V hE hn' (l := fun x => x.2.val) hlam'
      (r := fun x => r x.1) (PS.reindex h1 g)
  have hit : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => (unpack (A x.1 a)).getD x.2.val []) :=
    PS.item (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1) (PS.reindex h2 g)
      hidx
  have hguard : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => decide (x.2.val < (unpack (A x.1 a)).length)) :=
    PBl.hasItem (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1)
      (PS.reindex h2 g) hidx
  have hbody := PS.ite hguard (PS.packOne (dec_PS E hE hlam' hsk hit)) PS.nil
  have := PS.concat hn hM (f := fun i l a => if decide (l < (unpack (A i a)).length) then
    TightPQRepetition.Main.packOne (E.dec (lam i) (skOf E V (lam i) (r i a) l)
      ((unpack (A i a)).getD l [])) else []) hbody
  refine this.congr fun i a => ?_
  have hle : (as i a).length ≤ M i := by
    rw [← hA i a]; exact (length_unpack_le _).trans (hlen i a)
  simp only [hA]
  rw [flatMap_range_guard _ _ hle]
  have e : plainAnswers E V (lam i) (r i a) (as i a) =
      (List.range (as i a).length).map
        (fun l => E.dec (lam i) (skOf E V (lam i) (r i a) l) ((as i a).getD l [])) := by
    unfold plainAnswers
    refine List.ext_getElem (by simp) fun l h1 h2 => ?_
    have hl : l < (as i a).length := by simpa using h1
    simp [skOf, hl]
  rw [e, pack_map_range]

include hE hV in
lemma hatQuery_PS (hn : PB z (fun i => (D i).n)) {lam j : I → ℕ} (hlam : PB z lam) (hj : PB z j)
    {r A : ∀ i, (D i).α → Bits} (as : ∀ i, (D i).α → List Bits) (h1 : PS D z r) (h2 : PS D z A)
    (hA : ∀ i a, unpack (A i a) = as i a) :
    PS D z (fun i a => (hatV E V).query (lam i) (r i a) (j i) (as i a)) := by
  have hq : PS D z (fun i a => V.query (lam i) (hatQueryCoins V (lam i) (r i a)) (j i)
      (plainAnswers E V (lam i) (r i a) (as i a))) :=
    query_PS V hV hlam hj (fun i a => plainAnswers E V (lam i) (r i a) (as i a))
      (PS.take h1 (fun i => V.coins (lam i))) (plain_PS E V hE hn hlam as h1 h2 hA)
      (fun _ _ => rfl)
  have hblk : PS D z (fun i a => blockAt E V (lam i) (j i) (hatBlocks V (lam i) (r i a))) :=
    PS.take (PS.drop (PS.drop h1 (fun i => V.coins (lam i)))
      (fun i => blocksBefore E V (lam i) (j i))) (fun i => blockLen E V (lam i) (j i))
  have hpk := pk_PS E V hE hn (l := j) hlam h1
  have hsk := sk_PS E V hE hn (l := fun i => j i - 1) hlam h1
  have hencP : PS D z (fun i a => encPart E V (lam i) (j i)
      (blockAt E V (lam i) (j i) (hatBlocks V (lam i) (r i a)))) :=
    PS.take (PS.drop hblk (fun i => E.genCoins (lam i)))
      (fun i => E.encCoins (lam i) (V.qLen (lam i) (j i)))
  have hskP : PS D z (fun i a => skEncPart E V (lam i) (j i)
      (blockAt E V (lam i) (j i) (hatBlocks V (lam i) (r i a)))) :=
    PS.drop hblk (fun i => E.genCoins (lam i) + E.encCoins (lam i) (V.qLen (lam i) (j i)))
  have h3 := PS.ite (PBl.const (D := D) (z := z) (fun i => decide (j i = 0))) PS.nil
    (enc_PS E hE hlam hpk hsk hskP)
  have all := PS.append (PS.append (PS.packOne hpk)
    (PS.packOne (enc_PS E hE hlam hpk hq hencP))) (PS.packOne h3)
  refine all.congr fun i a => ?_
  show hatMessage E V (lam i) (j i) _ _ _ = _
  unfold hatMessage
  simp [pack, hatKeys, genPart, skOf]

include hV in
lemma qLen_bound : ∃ s : ℕ → ℕ, PolyBound s ∧ ∀ lam j, V.qLen lam j ≤ s (lam + j) := by
  obtain ⟨_, _, _, hlen, ⟨s, hs, hg⟩, _⟩ := hV
  refine ⟨s, hs, fun lam j => ?_⟩
  obtain ⟨L, C, hL, _, h⟩ := hg lam j 0
  have := (h [] rfl).1
  rw [length_packOne] at this
  have e : (V.query lam ((unpack []).headD []) j (unpack []).tail).length = V.qLen lam j :=
    hlen _ _ _ _
  change 2 * (V.query lam ((unpack []).headD []) j (unpack []).tail).length + 1 ≤ L at this
  simp only [Nat.add_zero] at hL
  omega

include hE hV in
/-- The length of a message of `V̂` is polynomial in `λ` and the round. -/
lemma hatQuery_len : ∃ P : Polynomial ℕ, ∀ lam j r as,
    ((hatV E V).query lam r j as).length ≤ P.eval (lam + j) := by
  obtain ⟨sq, ⟨Q, hQ⟩, hq⟩ := qLen_bound V hV
  obtain ⟨⟨Pk, hPk⟩, ⟨Sk, hSk⟩, _, ⟨s, ⟨S, hS⟩, hs⟩, hgl, hel, _, _, _⟩ := hE
  obtain ⟨_, _, _, hlen, _, _⟩ := hV
  refine ⟨2 * Pk + 2 * S.comp (Polynomial.X + Q) + 2 * S.comp (Polynomial.X + Sk) + 3,
    fun lam j r as => ?_⟩
  set m := lam + j with hm
  have hlm : lam ≤ m := by omega
  have key : ∀ (b p sk : Bits), p.length = V.qLen lam j → sk.length = E.skLen lam →
      (hatMessage E V lam j b p sk).length ≤
        (2 * Pk + 2 * S.comp (Polynomial.X + Q) + 2 * S.comp (Polynomial.X + Sk) + 3).eval m := by
    intro b p sk hp hsk
    have h1 : (E.gen lam (genPart E lam b)).1.length ≤ Pk.eval m := by
      rw [(hgl lam _).1]; exact (hPk lam).trans (eval_mono _ hlm)
    have hct : ∀ L R, L ≤ R.eval m → E.ctLen lam L ≤ (S.comp (Polynomial.X + R)).eval m := by
      intro L R hL
      refine (hs lam L).2.trans ((hS _).trans ?_)
      rw [Polynomial.eval_comp]
      exact eval_mono _ (by simp; omega)
    have h2 : E.ctLen lam p.length ≤ (S.comp (Polynomial.X + Q)).eval m := by
      refine hct _ Q ?_
      rw [hp]; exact (hq lam j).trans (hQ _)
    have h3 : E.ctLen lam sk.length ≤ (S.comp (Polynomial.X + Sk)).eval m := by
      refine hct _ Sk ?_
      rw [hsk]; exact (hSk lam).trans (eval_mono _ hlm)
    unfold hatMessage
    simp only [pack_cons, pack_nil, List.append_nil, List.length_append, length_packOne, hel]
    have h4 : (if j = 0 then ([] : Bits) else
        E.enc lam (E.gen lam (genPart E lam b)).1 sk (skEncPart E V lam j b)).length ≤
        (S.comp (Polynomial.X + Sk)).eval m := by
      split
      · simp
      · rw [hel]; exact h3
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  exact key _ _ _ (hlen _ _ _ _) (hgl _ _).2

end Hat

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! The cost of the simulating adversary `A_S`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

variable {I : Type} {D : I → Dom} {z : I → ℕ}

/-! ## The simulating adversary -/

section Sim

variable (E : EncScheme) (V : Verifier)

variable {E V}

variable (P : Polynomial ℕ)

variable (E V)

variable {E V}

variable (E V)

variable {E V}

/-- A key chain has polynomially many bits. -/
lemma chain_bound (hE : E.IsEfficient) (hV : V.IsEfficient) :
    ∃ C : ℕ → ℕ, PolyBound C ∧ Monotone C ∧ ∀ lam, chainCoins E V lam ≤ C lam := by
  obtain ⟨sq, ⟨Q, hQ⟩, hq⟩ := qLen_bound V hV
  obtain ⟨_, ⟨Sk, hSk⟩, ⟨G, hG⟩, ⟨s, ⟨Se, hSe⟩, hs⟩, _, _, _, _, _⟩ := hE
  obtain ⟨⟨R, hR⟩, _⟩ := hV
  let T : Polynomial ℕ := R * (G + Se.comp (Polynomial.X + Q.comp (Polynomial.X + R)) +
    Se.comp (Polynomial.X + Sk))
  refine ⟨fun n => T.eval n, polyBound_eval T, fun a b h => eval_mono T h, fun lam => ?_⟩
  have hbl : ∀ l ∈ (List.range (V.rounds lam)).map (blockLen E V lam),
      l ≤ (G + Se.comp (Polynomial.X + Q.comp (Polynomial.X + R)) +
        Se.comp (Polynomial.X + Sk)).eval lam := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have hl' := List.mem_range.1 hl
    have e1 : E.encCoins lam (V.qLen lam l) ≤
        (Se.comp (Polynomial.X + Q.comp (Polynomial.X + R))).eval lam := by
      refine (hs lam _).1.trans ((hSe _).trans ?_)
      rw [Polynomial.eval_comp]
      refine eval_mono _ ?_
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_comp]
      refine Nat.add_le_add_left ((hq lam l).trans ((hQ _).trans (eval_mono _ ?_))) _
      rw [Polynomial.eval_add, Polynomial.eval_X]
      have := hR lam
      omega
    have e2 : E.encCoins lam (E.skLen lam) ≤ (Se.comp (Polynomial.X + Sk)).eval lam := by
      refine (hs lam _).1.trans ((hSe _).trans ?_)
      rw [Polynomial.eval_comp]
      refine eval_mono _ ?_
      rw [Polynomial.eval_add, Polynomial.eval_X]
      exact Nat.add_le_add_left (hSk lam) _
    have e3 := hG lam
    unfold blockLen
    simp only [Polynomial.eval_add]
    split <;> omega
  unfold chainCoins blocksBefore
  refine (List.sum_le_card_nsmul _ _ hbl).trans ?_
  simp only [List.length_map, List.length_range, smul_eq_mul, T, Polynomial.eval_mul]
  exact Nat.mul_le_mul_right _ (hR lam)

end Sim

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! The preprocessor `T` of Lemma 3.7 and its circuits. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT TightPQRepetition.Main.PreImpl

section Params

variable (E : EncScheme) (V : Verifier)

/-! ## State invariants -/

end Params

/-! ## Circuits -/

section Circuits

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma pb_idx {T : I → ℕ} (hT : PB z T) :
    PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => x.2.val) := by
  obtain ⟨c, d, k⟩ := hT
  exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩

lemma pb_sg {T g : I → ℕ} (hg : PB z g) :
    PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => g x.1) :=
  PB.comp hg (fun x : Σ i, Fin (T i) => x.1)

lemma PS.sg {T : I → ℕ} {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    PS (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1) (fun x => f x.1) :=
  PS.reindex h (fun x : Σ i, Fin (T i) => x.1)

/-- Counting in unary over a range. -/
lemma count_PS (hn : PB z (fun i => (D i).n)) {T : I → ℕ} (hT : PB z T)
    (p : ∀ i, ℕ → (D i).α → Bool)
    (hp : PBl (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1) (fun x a => p x.1 x.2.val a)) :
    PS D z (fun i a => List.replicate ((List.range (T i)).countP (fun j => p i j a)) true) := by
  have := PS.concat hn hT (f := fun i l a => if p i l a then [true] else []) (PS.mark hp)
  exact this.congr fun i a => (flatMap_mark _ _).symm

include hV in
lemma pb_vc {lam : I → ℕ} (hlam : PB z lam) : PB z (fun i => V.coins (lam i)) :=
  pb_of_le_poly (g := lam) hV.2.1 hlam (fun _ => ⟨_, le_rfl, le_rfl⟩)

include hV in
lemma pb_rounds {lam : I → ℕ} (hlam : PB z lam) : PB z (fun i => V.rounds (lam i)) :=
  pb_of_le_poly (g := lam) hV.1 hlam (fun _ => ⟨_, le_rfl, le_rfl⟩)

include hE hV in
lemma accJ_PS (hn : PB z (fun i => (D i).n)) (ix : I → PreIndex)
    (hlam : PB z (fun i => (ix i).lam)) {j : I → ℕ} (hj : PB z j)
    {r A : ∀ i, (D i).α → Bits} (hr : PS D z r) (hA : PS D z A) :
    PBl D z (fun i a => accJ E V (ix i) (j i) (r i a) (A i a)) := by
  set lam : I → ℕ := fun i => (ix i).lam with hl
  set m : I → ℕ := fun i => V.rounds (lam i) with hm'
  have hm : PB z m := pb_rounds V hV hlam
  let rj : ∀ i, (D i).α → Bits := fun i a => coordCoins (wI E V (ix i)) (j i) (r i a)
  have hrj : PS D z rj :=
    PS.take (PS.drop hr (fun i => j i * wI E V (ix i))) (fun i => wI E V (ix i))
  let ans : ∀ i, (D i).α → List Bits := fun i a =>
    (List.range (m i)).map fun l => coordMsg (j i) ((unpack (A i a)).getD l [])
  have hans : PS D z (fun i a => pack (ans i a)) := by
    have hl' := pb_idx (z := z) hm
    have h1 := PS.item (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1)
      (pb_sg hn) (f := fun x => A x.1) (PS.sg (T := m) hA) hl'
    have h2 := PS.item (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1)
      (pb_sg hn) h1 (k := fun x => j x.1) (pb_sg hj)
    have := PS.concat hn hm (f := fun i l a => TightPQRepetition.Main.packOne
      ((unpack ((unpack (A i a)).getD l [])).getD (j i) [])) (PS.packOne h2)
    refine this.congr fun i a => ?_
    simp only [ans]
    rw [pack_map_range]
    rfl
  let plain : ∀ i, (D i).α → List Bits := fun i a =>
    plainAnswers E V (lam i) (rj i a) (ans i a)
  have hplain : PS D z (fun i a => pack (plain i a)) :=
    plain_PS E V hE hn hlam ans hrj hans (fun _ _ => unpack_pack _)
  have hplen : ∀ i a, (plain i a).length = m i := by
    intro i a; simp [plain, ans, plainAnswers]
  let rq : ∀ i, (D i).α → Bits := fun i a => hatQueryCoins V (lam i) (rj i a)
  have hrq : PS D z rq := PS.take hrj (fun i => V.coins (lam i))
  -- the transcript
  let τ : ∀ i, (D i).α → List (Bits × Bits) := fun i a =>
    (List.range (m i)).map fun l =>
      (V.query (lam i) (rq i a) l ((plain i a).take l), (plain i a).getD l [])
  have hτ : PS D z (fun i a => pack (flattenPairs (τ i a))) := by
    have hl' := pb_idx (z := z) hm
    have hn' : PB (fun x : Σ i, Fin (m i) => z x.1) (fun x => (D x.1).n) := pb_sg hn
    have hpi := PS.item (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1) hn'
      (f := fun x a => pack (plain x.1 a)) (PS.sg (T := m) hplain) hl'
    have htake : PS (fun x : Σ i, Fin (m i) => D x.1) (fun x => z x.1)
        (fun x a => pack ((plain x.1 a).take x.2.val)) := by
      have hn'' : PB (fun y : Σ x : (Σ i, Fin (m i)), Fin x.2.val => z y.1.1)
          (fun y => (D y.1.1).n) := pb_sg (T := fun x : Σ i, Fin (m i) => x.2.val) hn'
      have h3 := PS.item (D := fun y : Σ x : (Σ i, Fin (m i)), Fin x.2.val => D y.1.1)
        (z := fun y => z y.1.1) hn'' (f := fun y a => pack (plain y.1.1 a))
        (PS.sg (T := fun x : Σ i, Fin (m i) => x.2.val)
          (PS.sg (T := m) hplain)) (pb_idx (z := fun x : Σ i, Fin (m i) => z x.1) hl')
      have := PS.concat (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1) hn'
        (T := fun x => x.2.val) hl' (f := fun x l a => TightPQRepetition.Main.packOne
          ((unpack (pack (plain x.1 a))).getD l [])) (PS.packOne h3)
      refine this.congr fun x a => ?_
      have hle : x.2.val ≤ (plain x.1 a).length := by rw [hplen]; exact le_of_lt x.2.2
      simp only [unpack_pack]
      have e : (plain x.1 a).take x.2.val =
          (List.range x.2.val).map (fun l => (plain x.1 a).getD l []) := by
        refine List.ext_getElem (by simp; omega) fun l h1 h2 => ?_
        have : l < (plain x.1 a).length := by simp at h1; omega
        simp [this]
      rw [e, pack_map_range]
    have hq := query_PS (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1) V hV
      (lam := fun x => lam x.1) (j := fun x => x.2.val) (pb_sg hlam) hl'
      (r := fun x => rq x.1) (fun x a => (plain x.1 a).take x.2.val) (PS.sg (T := m) hrq) htake
      (fun _ _ => rfl)
    have := PS.concat hn hm (f := fun i l a =>
      TightPQRepetition.Main.packOne (V.query (lam i) (rq i a) l ((plain i a).take l)) ++
        TightPQRepetition.Main.packOne ((unpack (pack (plain i a))).getD l []))
      (PS.append (PS.packOne hq) (PS.packOne hpi))
    refine this.congr fun i a => ?_
    have hu : ∀ l : List Bits, unpack (l.flatMap TightPQRepetition.Main.packOne) = l := unpack_pack
    simp only [τ, flattenPairs, pack, List.flatMap_assoc, List.flatMap_map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hu]
  have hv := verdict_PS V hV hlam τ hrq hτ (fun _ _ => rfl)
  refine hv.congr fun i a => ?_
  unfold accJ
  have e1 : (tauOf V (ix i).lam (j i) (A i a)).map Prod.snd = ans i a := by
    simp [tauOf, ans, lam, m, Function.comp]
  have e2 : (tauOf V (ix i).lam (j i) (A i a)).length = m i := by simp [tauOf, m, lam]
  simp only [hatV, e1, e2]
  rfl

include hV in
lemma pb_chain (hE : E.IsEfficient) {lam : I → ℕ} (hlam : PB z lam) :
    PB z (fun i => chainCoins E V (lam i)) := by
  obtain ⟨C, hC, hCm, hCb⟩ := chain_bound (E := E) (V := V) hE hV
  exact pb_of_le_poly (g := lam) hC hlam (fun _ => ⟨_, le_rfl, hCb _⟩)

end Circuits

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Polynomial-size netlists for the classical functions of Algorithm 1: the joint query, the
acceptance test of the other coordinates, and the sampler of the first coordinate. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.L37 TightPQRepetition.Main.PreImpl

/-! ### Polynomial bounds -/

/-- A uniform bound for a family indexed over the security parameter. -/
lemma PB.uniform {I : Type} {z g : I → ℕ} (h : PB z g) :
    ∃ T : ℕ → ℕ, PolyBound T ∧ ∀ i, g i ≤ T (z i) := by
  obtain ⟨c, d, k⟩ := h
  refine ⟨fun n => c * (n + 1) ^ d, polyBound_mul (polyBound_const c)
    (polyBound_pow (polyBound_add polyBound_id (polyBound_const 1)) d), k⟩

/-! ### The strategy -/

lemma step_sizes (S : Strategy) (a : ℕ) :
    (S.stepAt a).inW.length + (S.stepAt a).circ.length + (S.stepAt a).outW.length ≤ S.size := by
  unfold Strategy.stepAt Strategy.size
  by_cases h : a < S.steps.length
  · rw [List.getD_eq_getElem _ _ h]
    have : (S.steps[a].inW.length + S.steps[a].circ.size + S.steps[a].outW.length) ≤
        (S.steps.map fun s => s.inW.length + s.circ.size + s.outW.length).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
    simp only [Circuit.size] at this ⊢
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    show 0 + 0 + 0 ≤ _
    omega

lemma n_le_size (S : Strategy) : S.n ≤ S.size := by unfold Strategy.size; omega

/-- The answers in `Z_a`, read from the wires of `B` given as a string. -/
def zz (S : Strategy) (w : Bits) (a : ℕ) : Bits := (S.stepAt a).outW.map fun j => w.getD j.val false

lemma zAt_eq (x : RedCtx) (w : x.Wq) (a : ℕ) : x.zAt w a = zz x.B (toBits w) a := by
  unfold RedCtx.zAt zz
  refine List.map_congr_left fun j _ => ?_
  rw [toBits, List.getD_eq_getElem (List.ofFn w) _ (by simp), List.getElem_ofFn]

section Net

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable (B : ℕ → Strategy)
variable {J : Type} {D : J → Dom} {z : J → ℕ}

lemma zz_PS (hn : PB z (fun j => (D j).n)) {lam a : J → ℕ}
    (hout : PB z (fun j => ((B (lam j)).stepAt (a j)).outW.length))
    {wS : ∀ j, (D j).α → Bits} (hw : PS D z wS) :
    PS D z (fun j α => zz (B (lam j)) (wS j α) (a j)) := by
  set len : J → ℕ := fun j => ((B (lam j)).stepAt (a j)).outW.length with hlen
  have h1 : PS (fun y : Σ j, Fin (len j) => D y.1) (fun y => z y.1)
      (fun y α => [(wS y.1 α).getD
        ((((B (lam y.1)).stepAt (a y.1)).outW.map Fin.val).getD y.2.val 0) false]) :=
    PS.single (PS.bit (PS.sg (T := len) hw)
      (fun y => (((B (lam y.1)).stepAt (a y.1)).outW.map Fin.val).getD y.2.val 0))
  have := PS.concat hn hout (f := fun j l α => [(wS j α).getD
    ((((B (lam j)).stepAt (a j)).outW.map Fin.val).getD l 0) false]) h1
  refine this.congr fun j α => ?_
  unfold zz
  have e : ∀ (l : List ℕ) (g : ℕ → Bool),
      (List.range l.length).flatMap (fun k => [g (l.getD k 0)]) = l.map g := by
    intro l g
    rw [← List.map_eq_flatMap]
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    have hk : k < l.length := by simpa using h1
    simp [hk]
  have := e (((B (lam j)).stepAt (a j)).outW.map Fin.val) (fun p => (wS j α).getD p false)
  rw [List.length_map, List.map_map] at this
  exact this.symm

/-- The query of an internal verifier with coins `r`, coordinate `i + 1`, round `l`. -/
def imF (lam : ℕ) (r : Bits) (i l : ℕ) (w : Bits) : Bits :=
  (hatV E V).query lam r l ((List.range l).map fun a => coordMsg (i + 1) (zz (B lam) w a))

include hE hV in
lemma imF_PS (hn : PB z (fun j => (D j).n)) {lam i l : J → ℕ} (hlam : PB z lam) (hi : PB z i)
    (hl : PB z l) (hsize : PB z (fun j => (B (lam j)).size)) {rS wS : ∀ j, (D j).α → Bits}
    (hr : PS D z rS) (hw : PS D z wS) :
    PS D z (fun j α => imF E V B (lam j) (rS j α) (i j) (l j) (wS j α)) := by
  have hl' := pb_idx (z := z) hl
  have hn' : PB (fun y : Σ j, Fin (l j) => z y.1) (fun y => (D y.1).n) := pb_sg hn
  have hout : PB (fun y : Σ j, Fin (l j) => z y.1)
      (fun y => ((B (lam y.1)).stepAt y.2.val).outW.length) :=
    PB.le (pb_sg (T := l) hsize) fun y => by
      have := step_sizes (B (lam y.1)) y.2.val
      omega
  have hz := zz_PS B (D := fun y : Σ j, Fin (l j) => D y.1) (z := fun y => z y.1) hn'
    (lam := fun y => lam y.1) (a := fun y => y.2.val) hout (wS := fun y => wS y.1)
    (PS.sg (T := l) hw)
  have hit := PS.item (D := fun y : Σ j, Fin (l j) => D y.1) (z := fun y => z y.1) hn' hz
    (k := fun y => i y.1 + 1) (PB.add (pb_sg (T := l) hi) (PB.const _ 1))
  have hA := PS.concat hn hl (f := fun j a α => TightPQRepetition.Main.packOne
    (coordMsg (i j + 1) (zz (B (lam j)) (wS j α) a))) (PS.packOne hit)
  refine (hatQuery_PS E V hE hV hn hlam hl
    (fun j α => (List.range (l j)).map fun a => coordMsg (i j + 1) (zz (B (lam j)) (wS j α) a))
    hr hA (fun j α => ?_)).congr fun j α => rfl
  rw [← pack_map_range, unpack_pack]

end Net

/-! ### The two netlists -/

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable (B : ℕ → Strategy) (k' t' : ℕ → ℕ)

/-- Coins of the internal verifiers. -/
abbrev RV (lam : ℕ) := Fin (k' lam - 1) → Qubits ((hatV E V).coins lam)

/-- The joint query of round `l`. -/
def queryF (lam : ℕ) (rv : RV E V k' lam) (l : ℕ) (e w : Bits) : Bits :=
  pack (e :: List.ofFn fun i => imF E V B lam (toBits (rv i)) i l w)

/-- The number of accepting internal verifiers. -/
def countF (lam : ℕ) (rv : RV E V k' lam) (w : Bits) : ℕ :=
  (List.finRange (k' lam - 1)).countP fun i =>
    (hatV E V).verdict lam (toBits (rv i))
      ((List.range (V.rounds lam)).map fun l =>
        (imF E V B lam (toBits (rv i)) i l w, coordMsg (i.val + 1) (zz (B lam) w l)))

/-- Exactly `t' - 1` internal verifiers accept. -/
def accF (lam : ℕ) (rv : RV E V k' lam) (w : Bits) : Bool :=
  decide ((countF E V B k' lam rv w : ℤ) = (t' lam : ℤ) - 1)

/-- The length of the message of round `l`. -/
def eL (lam l : ℕ) : ℕ := (hatV E V).qLen lam l

include hE hV in
lemma query_length (lam l : ℕ) (r : Bits) (as : List Bits) :
    ((hatV E V).query lam r l as).length = eL E V lam l := by
  have henc := hE.2.2.2.2.2.1
  have hgen := hE.2.2.2.2.1
  have hvq := hV.2.2.2.1
  have hq : eL E V lam l = (pack [zeros (E.pkLen lam), zeros (E.ctLen lam (V.qLen lam l)),
      zeros (if l = 0 then 0 else E.ctLen lam (E.skLen lam))]).length := rfl
  have hk : (hatKeys E V lam r (l - 1)).2.length = E.skLen lam := (hgen _ _).2
  rw [hq]
  show (hatMessage E V lam l _ _ _).length = _
  unfold hatMessage
  simp only [pack_cons, pack_nil, List.append_nil, List.length_append, length_packOne]
  by_cases h0 : l = 0
  · simp [h0, zeros, hgen, henc, hvq]
  · simp [h0, zeros, hgen, henc, hvq, hk]

include hE hV in
lemma pb_eL {I : Type} {z lam l : I → ℕ} (hlam : PB z lam) (hl : PB z l) :
    PB z (fun i => eL E V (lam i) (l i)) := by
  obtain ⟨P, hP⟩ := hatQuery_len E V hE hV
  refine PB.polyBound (polyBound_eval P) (PB.add hlam hl) fun i => ?_
  rw [← query_length E V hE hV (lam i) (l i) [] []]
  exact hP _ _ _ _

include hE hV in
lemma pb_hcoins {I : Type} {z lam : I → ℕ} (hlam : PB z lam) :
    PB z (fun i => (hatV E V).coins (lam i)) := by
  show PB z (fun i => V.coins (lam i) + chainCoins E V (lam i))
  exact PB.add (pb_vc V hV hlam) (pb_chain E V hV hE hlam)

lemma pb_k {I : Type} {z lam : I → ℕ} {k : ℕ → ℕ} (hk : PolyBound k) (hlam : PB z lam) :
    PB z (fun i => k (lam i)) :=
  PB.polyBound hk hlam fun _ => le_rfl

include hE hV in
/-- The netlist of the joint query. -/
lemma query_net (hB : PolyBound fun lam => (B lam).size) (hk : PolyBound k') :
    ∃ T : ℕ → ℕ, PolyBound T ∧ ∀ (lam : ℕ) (rv : RV E V k' lam) (l : Fin (V.rounds lam)),
      ∃ G : (ℕ → Bool) → List Bool, Net G (T lam) ∧
        ∀ y : Bits, y.length = eL E V lam l + (B lam).n →
          G (inp y) = List.ofFn fun p : Fin ((B lam).stepAt l).inW.length =>
            (queryF E V B k' lam rv l (y.take (eL E V lam l)) (y.drop (eL E V lam l))).getD
              p false := by
  let I := Σ lam : ℕ, (RV E V k' lam × Fin (V.rounds lam))
  let z : I → ℕ := fun i => i.1
  let lam : I → ℕ := fun i => i.1
  let l : I → ℕ := fun i => i.2.2.val
  let n : I → ℕ := fun i => eL E V i.1 i.2.2 + (B i.1).n
  have hlam : PB z lam := PB.self z
  have hm : PB z (fun i => V.rounds (lam i)) := pb_rounds V hV hlam
  have hl : PB z l := PB.le hm fun i => le_of_lt i.2.2.2
  have hsize : PB z (fun i => (B (lam i)).size) := PB.polyBound hB hlam fun _ => le_rfl
  have hel : PB z (fun i => eL E V (lam i) (l i)) := pb_eL E V hE hV hlam hl
  have hn : PB z n := PB.add hel (PB.le hsize fun i => n_le_size _)
  let D : I → Dom := fun i => Dom.str (n i)
  have hnD : PB z (fun i => (D i).n) := hn
  have hin : PS D z (fun _ a => a.1) := PS.input hn
  have heS : PS D z (fun i a => a.1.take (eL E V (lam i) (l i))) :=
    PS.take hin (fun i => eL E V (lam i) (l i))
  have hwS : PS D z (fun i a => a.1.drop (eL E V (lam i) (l i))) :=
    PS.drop hin (fun i => eL E V (lam i) (l i))
  have hk1 : PB z (fun i => k' (lam i) - 1) :=
    PB.le (pb_k hk hlam) fun i => Nat.sub_le _ _
  -- the internal messages
  let rS : (i : I) → ℕ → Bits := fun i j =>
    if h : j < k' i.1 - 1 then toBits (i.2.1 ⟨j, h⟩) else []
  have hr : PS (fun y : Σ i, Fin (k' (lam i) - 1) => D y.1) (fun y => z y.1)
      (fun y _ => rS y.1 y.2.val) := by
    refine PS.const _ (M := fun y => (hatV E V).coins (lam y.1))
      (pb_sg (T := fun i => k' (lam i) - 1) (pb_hcoins E V hE hV hlam)) fun y => ?_
    simp only [rS]
    split_ifs
    · exact le_of_eq (by simp [toBits, lam])
    · exact Nat.zero_le _
  have him := imF_PS E V hE hV B (D := fun y : Σ i, Fin (k' (lam i) - 1) => D y.1)
    (z := fun y => z y.1) (pb_sg hnD) (lam := fun y => lam y.1) (i := fun y => y.2.val)
    (l := fun y => l y.1) (pb_sg hlam) (pb_idx hk1) (pb_sg hl) (pb_sg hsize)
    (rS := fun y _ => rS y.1 y.2.val)
    (wS := fun y a => a.1.drop (eL E V (lam y.1) (l y.1)))
    hr (PS.sg (T := fun i => k' (lam i) - 1) hwS)
  have hc := PS.concat hnD hk1 (f := fun i j a => TightPQRepetition.Main.packOne
    (imF E V B (lam i) (rS i j) j (l i) (a.1.drop (eL E V (lam i) (l i))))) (PS.packOne him)
  have hq : PS D z (fun i a => queryF E V B k' i.1 i.2.1 i.2.2 (a.1.take (eL E V (lam i) (l i)))
      (a.1.drop (eL E V (lam i) (l i)))) := by
    refine (PS.append (PS.packOne heS) hc).congr fun i a => ?_
    unfold queryF
    have : (List.ofFn fun j : Fin (k' i.1 - 1) => imF E V B i.1 (toBits (i.2.1 j)) j i.2.2
          (a.1.drop (eL E V (lam i) (l i))))
        = (List.range (k' i.1 - 1)).map fun j => imF E V B (lam i) (rS i j) j (l i)
          (a.1.drop (eL E V (lam i) (l i))) := by
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      have hj : j < k' i.1 - 1 := by simpa using h1
      simp [rS, hj, lam, l]
    rw [this, pack_cons, pack_map_range]
  obtain ⟨Mb, s, _, hs, kq⟩ := hq
  have hM : PB z (fun i => ((B i.1).stepAt i.2.2).inW.length) :=
    PB.le hsize fun i => by
      show ((B i.1).stepAt i.2.2).inW.length ≤ (B i.1).size
      have := step_sizes (B i.1) i.2.2
      omega
  obtain ⟨T, hT, hTb⟩ := PB.uniform (PB.mul hM hs)
  refine ⟨T, hT, fun lam0 rv l0 => ?_⟩
  let i : I := ⟨lam0, rv, l0⟩
  obtain ⟨F, hF, hFv⟩ := net_joint (D := D i) ((B lam0).stepAt l0).inW.length
    (fun p a => (queryF E V B k' lam0 rv l0 (a.1.take (eL E V lam0 l0))
      (a.1.drop (eL E V lam0 l0))).getD p false) (s i) (fun p _ => ((kq i).2 p).2)
  exact ⟨F, hF.mono (hTb i), fun y hy => hFv ⟨y, hy⟩⟩

include hE hV in
/-- The netlist of the acceptance test of the other coordinates. -/
lemma acc_net (hB : PolyBound fun lam => (B lam).size) (hk : PolyBound k') :
    ∃ T : ℕ → ℕ, PolyBound T ∧ ∀ (lam : ℕ) (rv : RV E V k' lam),
      ∃ G : (ℕ → Bool) → List Bool, Net G (T lam) ∧
        ∀ y : Bits, y.length = (B lam).n → G (inp y) = [accF E V B k' t' lam rv y] := by
  let I := Σ lam : ℕ, RV E V k' lam
  let z : I → ℕ := fun i => i.1
  let lam : I → ℕ := fun i => i.1
  let n : I → ℕ := fun i => (B i.1).n
  have hlam : PB z lam := PB.self z
  have hm : PB z (fun i => V.rounds (lam i)) := pb_rounds V hV hlam
  have hsize : PB z (fun i => (B (lam i)).size) := PB.polyBound hB hlam fun _ => le_rfl
  have hn : PB z n := PB.le hsize fun i => n_le_size _
  let D : I → Dom := fun i => Dom.str (n i)
  have hnD : PB z (fun i => (D i).n) := hn
  have hin : PS D z (fun _ a => a.1) := PS.input hn
  have hk1 : PB z (fun i => k' (lam i) - 1) :=
    PB.le (pb_k hk hlam) fun i => Nat.sub_le _ _
  have hW : PB z (fun i => (hatV E V).coins (lam i)) := pb_hcoins E V hE hV hlam
  let J := Σ i : I, Fin (k' (lam i) - 1)
  let DJ : J → Dom := fun y => D y.1
  let zJ : J → ℕ := fun y => z y.1
  have hnJ : PB zJ (fun y => (DJ y).n) := pb_sg hnD
  have hj : PB zJ (fun y => y.2.val + 1) := PB.add (pb_idx hk1) (PB.const _ 1)
  let ix : J → PreIndex := fun y => ⟨y.1.1, 0, 0, 0⟩
  let rr : J → Bits := fun y =>
    zeros ((y.2.val + 1) * (hatV E V).coins y.1.1) ++ toBits (y.1.2 y.2)
  have hr : PS DJ zJ (fun y _ => rr y) := by
    refine PS.const _ (M := fun y => (y.2.val + 1) * (hatV E V).coins y.1.1
        + (hatV E V).coins y.1.1)
      (PB.add (PB.mul hj (pb_sg (T := fun i => k' (lam i) - 1) hW))
        (pb_sg (T := fun i => k' (lam i) - 1) hW)) fun y => ?_
    simp [rr, zeros, toBits]
  -- the answers
  have hmJ : PB zJ (fun y => V.rounds y.1.1) := pb_sg (T := fun i => k' (lam i) - 1) hm
  let K := Σ y : J, Fin (V.rounds y.1.1)
  have hnK : PB (fun x : K => zJ x.1) (fun x => (DJ x.1).n) := pb_sg hnJ
  have hout : PB (fun x : K => zJ x.1) (fun x => ((B x.1.1.1).stepAt x.2.val).outW.length) := by
    refine PB.le (pb_sg (T := fun y : J => V.rounds y.1.1)
      (pb_sg (T := fun i => k' (lam i) - 1) hsize)) fun x => ?_
    show _ ≤ (B x.1.1.1).size
    have := step_sizes (B x.1.1.1) x.2.val
    omega
  have hz := zz_PS B (D := fun x : K => DJ x.1) (z := fun x => zJ x.1) hnK
    (lam := fun x => x.1.1.1) (a := fun x => x.2.val) hout (wS := fun _ a => a.1)
    (PS.sg (T := fun y : J => V.rounds y.1.1) (PS.sg (T := fun i => k' (lam i) - 1) hin))
  have hA := PS.concat hnJ hmJ (f := fun y l a => TightPQRepetition.Main.packOne
    (zz (B y.1.1) a.1 l)) (PS.packOne hz)
  have hacc := accJ_PS E V hE hV (D := DJ) (z := zJ) hnJ ix
    (pb_sg (T := fun i => k' (lam i) - 1) hlam) (j := fun y => y.2.val + 1) hj hr hA
  -- the value of `accJ`
  have val : ∀ (y : J) (a : (DJ y).α),
      accJ E V (ix y) (y.2.val + 1) (rr y)
        ((List.range (V.rounds y.1.1)).flatMap fun l => TightPQRepetition.Main.packOne
          (zz (B y.1.1) a.1 l))
      = (hatV E V).verdict y.1.1 (toBits (y.1.2 y.2))
          ((List.range (V.rounds y.1.1)).map fun l =>
            (imF E V B y.1.1 (toBits (y.1.2 y.2)) y.2 l a.1,
              coordMsg (y.2.val + 1) (zz (B y.1.1) a.1 l))) := by
    intro y a
    have hc : coordCoins (wI E V (ix y)) (y.2.val + 1) (rr y) = toBits (y.1.2 y.2) := by
      have hw : wI E V (ix y) = (hatV E V).coins y.1.1 := rfl
      unfold coordCoins
      rw [hw]
      simp only [rr]
      rw [List.drop_left' (by simp [zeros]), List.take_of_length_le (by simp [toBits])]
    unfold accJ
    rw [hc]
    have vs : ∀ τ τ' : List (Bits × Bits), τ.map Prod.snd = τ'.map Prod.snd →
        (hatV E V).verdict y.1.1 (toBits (y.1.2 y.2)) τ
          = (hatV E V).verdict y.1.1 (toBits (y.1.2 y.2)) τ' := by
      intro τ τ' h
      have hlen : τ.length = τ'.length := by simpa using congrArg List.length h
      simp only [hatV, h, hlen]
    refine vs _ _ ?_
    unfold tauOf
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun l hl => ?_
    have hl' := List.mem_range.1 hl
    show coordMsg (y.2.val + 1) _ = coordMsg (y.2.val + 1) (zz (B y.1.1) a.1 l)
    rw [← pack_map_range, unpack_pack]
    simp [ix, hl']
  -- counting
  let p : (i : I) → ℕ → (D i).α → Bool := fun i j a =>
    if h : j < k' i.1 - 1 then
      (hatV E V).verdict i.1 (toBits (i.2 ⟨j, h⟩))
        ((List.range (V.rounds i.1)).map fun l =>
          (imF E V B i.1 (toBits (i.2 ⟨j, h⟩)) j l a.1,
            coordMsg (j + 1) (zz (B i.1) a.1 l)))
    else false
  have hp : PBl DJ zJ (fun y a => p y.1 y.2.val a) := by
    refine hacc.congr fun y a => ?_
    have hy : y.2.val < k' y.1.1 - 1 := y.2.2
    simp only [p, dif_pos hy]
    exact (val y a).symm
  have hcnt := count_PS (D := D) (z := z) hnD hk1 p hp
  have hlen := PS.isLen hcnt (fun i => t' (lam i) - 1)
  have hfin : PBl D z (fun i a => accF E V B k' t' i.1 i.2 a.1) := by
    refine (PBl.and (PBl.const (D := D) (z := z) (fun i => decide (0 < t' i.1))) hlen).congr
      fun i a => ?_
    have hc : countF E V B k' i.1 i.2 a.1
        = (List.range (k' i.1 - 1)).countP (fun j => p i j a) := by
      unfold countF
      rw [show List.range (k' i.1 - 1) = (List.finRange (k' i.1 - 1)).map Fin.val from
        List.map_coe_finRange_eq_range.symm, List.countP_map]
      refine List.countP_congr fun j _ => ?_
      have hj : j.val < k' i.1 - 1 := j.2
      simp only [Function.comp, p, dif_pos hj, Fin.eta]
    unfold accF
    rw [hc, List.length_replicate]
    change decide _ = (decide (0 < t' i.1) &&
      decide ((List.range (k' i.1 - 1)).countP (fun j => p i j a) = t' i.1 - 1))
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  obtain ⟨s, hs, kk⟩ := hfin
  obtain ⟨T, hT, hTb⟩ := PB.uniform hs
  refine ⟨T, hT, fun lam0 rv => ?_⟩
  obtain ⟨F, hF, hFv⟩ := kk ⟨lam0, rv⟩
  exact ⟨F, hF.mono (hTb ⟨lam0, rv⟩), fun y hy => hFv ⟨y, hy⟩⟩

/-! ### The sampler -/

end TightPQRepetition.Main.Dev.L54
end

section
set_option autoImplicit false

/-! Claim 5.4.1: the hybrid argument. -/

namespace TightPQRepetition.Main.Dev.C541

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev

/-! ## `unpack` -/

lemma unpackAux_pairs (x rest cur : Bits) :
    unpackAux (pairs x ++ rest) cur = unpackAux rest (x.reverse ++ cur) := by
  induction x generalizing cur with
  | nil => simp [pairs]
  | cons b x ih =>
    have : pairs (b :: x) ++ rest = true :: b :: (pairs x ++ rest) := by simp [pairs]
    rw [this, unpackAux, ih]
    simp

lemma unpack_pack (l : List Bits) : unpack (pack l) = l := by
  unfold unpack
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : pack (a :: l) = pairs a ++ (false :: pack l) := by
      simp [pack, packOne_eq]
    rw [this, unpackAux_pairs, unpackAux, ih]
    simp

lemma pack_two (u v : Bits) : pack [u, v] = packOne u ++ packOne v := by simp [pack]

lemma length_pack_two (u v : Bits) : (pack [u, v]).length = 2 * u.length + 2 * v.length + 2 := by
  rw [pack_two, List.length_append, length_packOne, length_packOne]; omega

lemma getD_pack_fst (u v : Bits) (i : ℕ) (hi : i < u.length) :
    (pack [u, v]).getD (2 * i + 1) false = u.getD i false := by
  rw [pack_two, List.getD_append _ _ _ _ (by rw [length_packOne]; omega), getD_packOne_odd]

lemma getD_pack_snd (u v : Bits) (i : ℕ) :
    (pack [u, v]).getD (2 * u.length + 1 + (2 * i + 1)) false = v.getD i false := by
  rw [pack_two, List.getD_append_right _ _ _ _ (by rw [length_packOne]; omega), length_packOne,
    Nat.add_sub_cancel_left, getD_packOne_odd]

lemma ofFn_getD (s : Bits) (L : ℕ) (h : s.length = L) :
    List.ofFn (fun i : Fin L => s.getD i false) = s := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

/-! ## Averages over coins -/

lemma toBits_length {n : ℕ} (x : Qubits n) : (toBits x).length = n := by simp [toBits]

lemma avgCoins_congr (c : ℕ) {g h : Bits → ℝ} (H : ∀ r : Bits, r.length = c → g r = h r) :
    avgCoins c g = avgCoins c h := by
  unfold avgCoins
  rw [Finset.sum_congr rfl fun r _ => H (toBits r) (toBits_length r)]

lemma avgCoins_const (c : ℕ) (a : ℝ) : avgCoins c (fun _ => a) = a := by
  unfold avgCoins
  rw [Finset.sum_const, Finset.card_univ]
  simp

lemma avgCoins_comm (a b : ℕ) (f : Bits → Bits → ℝ) :
    avgCoins a (fun u => avgCoins b (fun v => f u v)) =
      avgCoins b (fun v => avgCoins a (fun u => f u v)) := by
  unfold avgCoins
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  ring

lemma avgCoins_append (a b : ℕ) (f : Bits → ℝ) :
    avgCoins (a + b) f = avgCoins a (fun u => avgCoins b (fun v => f (u ++ v))) := by
  unfold avgCoins
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← pow_add, ← Fintype.sum_prod_type']
  congr 1
  refine (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ (fun p => ?_)).symm
  simp [toBits, Fin.appendEquiv, List.ofFn_fin_append]

/-- Overwrite the bits of `r` from position `p` by `u`. -/
def splice (r : Bits) (p : ℕ) (u : Bits) : Bits := r.take p ++ (u ++ r.drop (p + u.length))

lemma avgCoins_resample (N p k : ℕ) (h : p + k ≤ N) (f : Bits → ℝ) :
    avgCoins N f = avgCoins N (fun r => avgCoins k (fun u => f (splice r p u))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : ∀ g : Bits → ℝ, avgCoins (p + k + q) g =
      avgCoins p (fun u1 => avgCoins k (fun u2 => avgCoins q (fun u3 => g (u1 ++ (u2 ++ u3))))) := by
    intro g
    rw [Nat.add_assoc, avgCoins_append]
    simp only [avgCoins_append k q]
  rw [key, key]
  refine avgCoins_congr p fun u1 h1 => ?_
  have e : avgCoins k (fun u2 => avgCoins q (fun u3 =>
        avgCoins k (fun u => f (splice (u1 ++ (u2 ++ u3)) p u)))) =
      avgCoins k (fun _ => avgCoins q (fun u3 => avgCoins k (fun u => f (u1 ++ (u ++ u3))))) := by
    refine avgCoins_congr k fun u2 h2 => ?_
    refine congrArg (avgCoins q) (funext fun u3 => ?_)
    refine avgCoins_congr k fun u hu => ?_
    have : splice (u1 ++ (u2 ++ u3)) p u = u1 ++ (u ++ u3) := by
      unfold splice
      rw [List.take_left' h1, ← List.append_assoc u1 u2, List.drop_left' (by simp [h1, h2, hu])]
    rw [this]
  rw [e, avgCoins_const, avgCoins_comm q k]

lemma exists_abs_avg_le (c : ℕ) (g h : Bits → ℝ) :
    ∃ r : Bits, r.length = c ∧ |avgCoins c g - avgCoins c h| ≤ |g r - h r| := by
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (Qubits c))
    (fun r => |g (toBits r) - h (toBits r)|) Finset.univ_nonempty
  refine ⟨toBits r, toBits_length r, ?_⟩
  set M := |g (toBits r) - h (toBits r)|
  have h2 : (0 : ℝ) < 2 ^ c := by positivity
  unfold avgCoins
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 h2),
    inv_mul_le_iff₀ h2]
  calc _ ≤ ∑ s : Qubits c, |g (toBits s) - h (toBits s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Qubits c, M := Finset.sum_le_sum fun s _ => hr s (Finset.mem_univ s)
    _ = 2 ^ c * M := by simp

/-! ## Slices -/

def slice (r : Bits) (a n : ℕ) : Bits := (r.drop a).take n

lemma length_splice (r u : Bits) (p : ℕ) (h : p + u.length ≤ r.length) :
    (splice r p u).length = r.length := by
  simp [splice]; omega

lemma slice_splice_same (r u : Bits) (p : ℕ) (h : p + u.length ≤ r.length) :
    slice (splice r p u) p u.length = u := by
  unfold slice splice
  rw [List.drop_left' (by simp; omega), List.take_left' rfl]

lemma slice_splice_disj (r u : Bits) (p a n : ℕ) (h : p + u.length ≤ r.length)
    (hd : a + n ≤ p ∨ p + u.length ≤ a) : slice (splice r p u) a n = slice r a n := by
  have hp : (r.take p).length = p := by simp; omega
  refine List.ext_getElem? fun i => ?_
  simp only [slice, splice, List.getElem?_take, List.getElem?_drop]
  split_ifs with hi
  · rcases hd with hd | hd
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_drop, hp]
      congr 1; omega
  · rfl

lemma take_slice (r : Bits) (a n g : ℕ) (h : g ≤ n) : (slice r a n).take g = slice r a g := by
  unfold slice; rw [List.take_take, min_eq_left h]

lemma take_drop_slice (r : Bits) (a n g e : ℕ) (h : g + e ≤ n) :
    ((slice r a n).drop g).take e = slice r (a + g) e := by
  unfold slice
  rw [List.drop_take, List.drop_drop, List.take_take, min_eq_left (by omega)]

lemma drop_slice (r : Bits) (a n g : ℕ) : (slice r a n).drop g = slice r (a + g) (n - g) := by
  unfold slice
  rw [List.drop_take, List.drop_drop]

/-! ## Blocks -/

section
variable (E : EncScheme) (V : Verifier) (lam : ℕ)

lemma blocksBefore_succ (ℓ : ℕ) :
    blocksBefore E V lam (ℓ + 1) = blocksBefore E V lam ℓ + blockLen E V lam ℓ := by
  simp [blocksBefore, List.range_succ]

lemma blocksBefore_mono : Monotone (blocksBefore E V lam) :=
  monotone_nat_of_le_succ fun n => by rw [blocksBefore_succ]; omega

lemma block_le (t : ℕ) (ht : t < V.rounds lam) :
    blocksBefore E V lam t + blockLen E V lam t ≤ chainCoins E V lam := by
  rw [← blocksBefore_succ]
  exact blocksBefore_mono E V lam ht

lemma blockAt_splice_ne (r u : Bits) (p t ℓ : ℕ) (hr : r.length = chainCoins E V lam)
    (ht : t < V.rounds lam) (hp : blocksBefore E V lam t ≤ p)
    (hu : p + u.length ≤ blocksBefore E V lam t + blockLen E V lam t) (hne : ℓ ≠ t) :
    blockAt E V lam ℓ (splice r p u) = blockAt E V lam ℓ r := by
  refine slice_splice_disj r u p _ _ (by have := block_le E V lam t ht; omega) ?_
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left
    have := blocksBefore_mono E V lam (Nat.succ_le_of_lt h)
    rw [blocksBefore_succ] at this
    omega
  · right
    have := blocksBefore_mono E V lam (Nat.succ_le_of_lt h)
    rw [blocksBefore_succ] at this
    omega

/-! ## The hybrids -/

/-- The secret key of round `ℓ`. -/
def skAt (r : Bits) (ℓ : ℕ) : Bits := (E.gen lam (genPart E lam (blockAt E V lam ℓ r))).2

/-- The sample rebuilt from a challenge: round `t` is replaced by `mid`. -/
def rebuilt (t : ℕ) (mid : Bits) (other : ℕ → Bits) : Bits :=
  pack ((List.range (V.rounds lam)).map fun ℓ => if ℓ = t then mid else other ℓ)

/-- The sample for the step `t - 1 → t`, `t ≥ 1`, from the challenge `(pk, ct)`. -/
def skMid (t : ℕ) (r pk ct : Bits) : Bits :=
  pack [pk, E.enc lam pk (zeros (V.qLen lam t)) (encPart E V lam t (blockAt E V lam t r)), ct]

end

/-! ## The reduction test -/

/-- Challenge inputs of the right lengths. -/
abbrev Chal (P C : ℕ) := {a : Bits × Bits // a.1.length = P ∧ a.2.length = C}

/-! ## Negligibility -/

lemma negligible_mul (δ f : ℕ → ℝ) (hδ : Negligible δ) (hf0 : ∀ n, 0 ≤ f n) (P : Polynomial ℕ)
    (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg : ∀ n, g n ≤ f n * δ n)
    (hf : ∀ n, f n ≤ ((P.eval n : ℕ) : ℝ)) : Negligible g := by
  obtain ⟨k, K, hK⟩ : ∃ k K : ℕ, ∀ n : ℕ, P.eval n ≤ K * (n + 1) ^ k := by
    refine ⟨P.natDegree, ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have : i ≤ P.natDegree := by
      have := Finset.mem_range.1 hi; omega
    exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans (Nat.pow_le_pow_right (Nat.succ_pos n) this)
  refine ⟨hg0, fun c => ?_⟩
  obtain ⟨N, hN⟩ := hδ.2 (c + k + 1)
  refine ⟨max N (K + 1), fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 : K + 1 ≤ n := le_trans (le_max_right _ _) hn
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfK : f n ≤ (K : ℝ) * ((n : ℝ) + 1) ^ k := by
    refine (hf n).trans ?_
    exact_mod_cast hK n
  have hKx : (K : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : K < n + 1)
  calc g n ≤ f n * δ n := hg n
    _ ≤ ((K : ℝ) * ((n : ℝ) + 1) ^ k) * (1 / ((n : ℝ) + 1) ^ (c + k + 1)) :=
        mul_le_mul hfK h1.le (hδ.1 n) (by positivity)
    _ = (K : ℝ) / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ c) := by
        rw [pow_succ, pow_add]
        field_simp
    _ < 1 * (1 / ((n : ℝ) + 1) ^ c) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        rw [div_lt_one x0]; exact hKx
    _ = _ := one_mul _

/-! ## The claim -/

end TightPQRepetition.Main.Dev.C541

namespace TightPQRepetition.Main

end TightPQRepetition.Main
end

section
set_option autoImplicit false

/-! Lemma 5.4: assembly. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.L56
open scoped ComplexConjugate Classical ComplexOrder

/-! ### The encrypted state is the state of the sampler -/

section Sampler

variable (x : RedCtx)

lemma sum_take_eq (f : ℕ → ℕ) (m l : ℕ) (hl : l ≤ m) :
    ((List.ofFn fun i : Fin m => f i).take l).sum = ((List.range l).map f).sum := by
  have : (List.ofFn fun i : Fin m => f i) = (List.range m).map f := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [this, ← List.map_take, List.take_range, min_eq_left hl]

lemma offs_rf (l : Fin x.m) : offs (rf x) l = blocksBefore x.E x.V x.lam l :=
  sum_take_eq (blockLen x.E x.V x.lam) x.m l l.2.le

lemma chain_eq : chainCoins x.E x.V x.lam = cc x := by
  have h := sum_take_eq (blockLen x.E x.V x.lam) x.m x.m le_rfl
  rw [List.take_of_length_le (by simp), List.sum_ofFn] at h
  exact h.symm

lemma blockAt_cat (r : x.Rr) (l : Fin x.m) :
    blockAt x.E x.V x.lam l (toBits (catE (rf x) r)) = toBits (r l) := by
  rw [toBits_catE, ← catL_slice (rf x) r l, offs_rf]
  rfl

variable {c0 : ℝ} (h : x.Standing c0) (hd : ℕ → Bits)
  (hhd : (hd x.lam).length = x.V.qLen x.lam 0)

end Sampler

/-! ### The oracle circuit of one attempt -/

section Orac

variable (x : RedCtx) (S : ℕ) (rv : x.RVer) (N : Nets x S rv)

noncomputable def fadv0 (f : x.Wq → x.RE → ℂ) : x.Tp × Bool → ℂ :=
  fun p => if p.1.2 = 0 ∧ p.2 = false then f p.1.1.1 p.1.1.2 else 0

noncomputable def phiI : EuclideanSpace ℂ (Qubits (ii x S)) :=
  WithLp.toLp 2 fun z =>
    if clean x S z ∧ z (iA x S) = false then x.B.init (fun a => z (iW x S a)) else 0

lemma norm_extend {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (j : α → β)
    (hj : Function.Injective j) (g : β → ℂ) (f : α → ℂ) (h1 : ∀ a, g (j a) = f a)
    (h2 : ∀ b, b ∉ Set.range j → g b = 0) :
    ∑ b, ‖g b‖ ^ 2 = ∑ a, ‖f a‖ ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j)),
    Finset.sum_image fun a _ b _ e => hj e]
  · simp only [h1]
  · intro b _ hb
    rw [h2 b (fun ⟨a, ha⟩ => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩))]
    simp

lemma norm_Vv (f : x.Tp × Bool → ℂ) :
    ∑ y, ‖Vv x S f y‖ ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  refine norm_extend (jj x S) (jj_inj x S) _ _ (Vv_jj x S f) fun y hy => ?_
  unfold Vv
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Pi.smul_apply, Pi.single_eq_of_ne (fun e => hy ⟨p, e.symm⟩), smul_zero]

lemma norm_init (hB : ‖x.B.init‖ = 1) : ∑ w, ‖x.B.init w‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, hB, one_pow]

def iof (w : x.Wq) : Qubits (ii x S) := mkI x S w false

lemma iof_inj : Function.Injective (iof x S) := by
  intro a b h
  funext k
  have := congrFun h (iW x S k)
  simpa [iof] using this

lemma phiI_state (hB : ‖x.B.init‖ = 1) : IsState (phiI x S) := by
  unfold IsState
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq, ← norm_init x hB]
  refine norm_extend (iof x S) (iof_inj x S) _ _ (fun w => ?_) fun z hz => ?_
  · show (if clean x S (iof x S w) ∧ iof x S w (iA x S) = false then
      x.B.init (fun a => iof x S w (iW x S a)) else 0) = x.B.init w
    rw [if_pos ⟨fun k => mkI_S x S _ _ k, mkI_A x S _ _⟩]
    exact congrArg (fun v : x.Wq => x.B.init v) (funext fun a => mkI_W x S _ _ a)
  · refine if_neg fun h => hz ⟨fun a => z (iW x S a), ?_⟩
    have := mkI_eta x S z h.1
    rw [h.2] at this
    exact this

lemma input_eq (D : Bits → Bits) (φ : EuclideanSpace ℂ x.RE)
    (ham : ∀ (r : x.Rr) (e : x.Ee),
      sampleAmp (cc x) (ee x) D (catE (rf x) r) (catE (ef x) e) = φ (r, e)) :
    WithLp.ofLp (oreiInput (cc x) (ee x) (ii x S) D (phiI x S))
      = Vv x S (fadv0 x (fun w re => x.B.init w * φ re)) := by
  funext y
  obtain ⟨o, r, e, z, rfl⟩ := basis_cases x S y
  rw [Vv_assemble]
  show (if sliceO (assemble (q1 o) (catE (rf x) r) (catE (ef x) e) z) = (fun _ => false) then
      sampleAmp (cc x) (ee x) D (sliceR (assemble (q1 o) (catE (rf x) r) (catE (ef x) e) z))
        (sliceE (assemble (q1 o) (catE (rf x) r) (catE (ef x) e) z))
        * phiI x S (sliceI (assemble (q1 o) (catE (rf x) r) (catE (ef x) e) z)) else 0) = _
  simp only [Dev.L43.sliceO_assemble, Dev.L43.sliceR_assemble, Dev.L43.sliceE_assemble, Dev.L43.sliceI_assemble, ham]
  have ho : (q1 o = fun _ => false) ↔ o = 0 := by
    constructor
    · intro h
      have := congrFun h 0
      fin_cases o
      · rfl
      · simp [q1] at this
    · rintro rfl
      funext k
      simp [q1]
  simp only [ho, phiI]
  unfold fadv0
  by_cases h1 : clean x S z <;> by_cases h2 : z (iA x S) = false <;> by_cases h3 : o = 0 <;>
    simp [h1, h2, h3, mul_comm]

def kap (a : x.WO) : Qubits 1 × Qubits (ii x S) := (q1 a.2, mkI x S a.1 true)

lemma kap_inj : Function.Injective (kap x S) := by
  rintro ⟨w, o⟩ ⟨w', o'⟩ h
  simp only [kap, Prod.mk.injEq] at h
  have e1 := q1_inj h.1
  have e2 : w = w' := funext fun k => by
    have := congrFun h.2 (iW x S k)
    simpa using this
  rw [e1, e2]

/-- The returned state restricted to the branch `A = 1` is the state of one attempt. -/
lemma returned_sub (D : Bits → Bits) (hD : ∀ r : Bits, r.length = cc x → (D r).length = ee x)
    (φ : EuclideanSpace ℂ x.RE) (hφ : ∑ y, φ y * conj (φ y) = 1)
    (ham : ∀ (r : x.Rr) (e : x.Ee),
      sampleAmp (cc x) (ee x) D (catE (rf x) r) (catE (ef x) e) = φ (r, e))
    (ψ : EuclideanSpace ℂ (Qubits (NN x S))) (g : x.Tp × Bool → ℂ)
    (hψ : WithLp.ofLp ψ = Vv x S g) (χ : EuclideanSpace ℂ x.Tp) (hχ : ∀ t, g (t, true) = χ t) :
    (returnedState (cc x) (ee x) (ii x S) D ψ).submatrix (kap x S) (kap x S)
      = x.discardRE (rk (ap (x.lift (x.projRE φ)) χ)) := by
  set u : x.WO → ℂ := fun a => ∑ y : x.RE, conj (φ y) * χ ((a.1, y), a.2) with hu
  have huv : ∀ a : x.WO, Dev.L43.uvec (cc x) (ee x) (ii x S) D (WithLp.ofLp ψ) (kap x S a) = u a := by
    intro a
    unfold Dev.L43.uvec kap
    rw [← (catE (rf x)).sum_comp, hu]
    simp only [← (catE (ef x)).sum_comp (fun e' => conj (Dev.L43.amp (cc x) (ee x) D _ e') *
      (WithLp.ofLp ψ) (assemble (q1 a.2) _ e' (mkI x S a.1 true)))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
    have h1 : Dev.L43.amp (cc x) (ee x) D (catE (rf x) r) (catE (ef x) e) = φ (r, e) := ham r e
    have h2 : (WithLp.ofLp ψ) (assemble (q1 a.2) (catE (rf x) r) (catE (ef x) e) (mkI x S a.1 true))
        = χ ((a.1, (r, e)), a.2) := by
      rw [hψ, Vv_assemble, if_pos (show clean x S (mkI x S a.1 true) from
        fun k => mkI_S x S _ _ k), ← hχ]
      simp only [mkI_W, mkI_A]
    rw [h1, h2]
  have hl : ∀ (y : x.RE) (a : x.WO),
      ap (x.lift (x.projRE φ)) χ ((a.1, y), a.2) = φ y * u a := by
    intro y a
    show ∑ t', x.lift (x.projRE φ) ((a.1, y), a.2) t' * χ t' = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a.1]
    · rw [hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.sum_eq_single a.2]
      · simp only [RedCtx.lift, RedCtx.projRE, Matrix.of_apply, if_true]
        ring
      · intro o _ ho
        simp [RedCtx.lift, Ne.symm ho]
      · simp
    · intro w _ hw
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun o _ => ?_
      simp [RedCtx.lift, RedCtx.projRE, Ne.symm hw]
    · simp
  ext a b
  rw [Matrix.submatrix_apply, Dev.L43.returnedState_apply hD, huv, huv]
  show _ = ∑ y : x.RE, rk (ap (x.lift (x.projRE φ)) χ) ((a.1, y), a.2) ((b.1, y), b.2)
  have : ∀ y : x.RE, rk (ap (x.lift (x.projRE φ)) χ) ((a.1, y), a.2) ((b.1, y), b.2)
      = (φ y * conj (φ y)) * (u a * conj (u b)) := by
    intro y
    unfold rk
    rw [Matrix.vecMulVec_apply, Pi.star_apply, hl, hl, star_mul']
    simp only [Complex.star_def]
    ring
  simp only [this]
  rw [← Finset.sum_mul, hφ, one_mul]

lemma flagged_herm (D : Bits → Bits) (hD : ∀ r : Bits, r.length = cc x → (D r).length = ee x)
    (ψ : EuclideanSpace ℂ (Qubits (NN x S))) :
    (flaggedReturn (cc x) (ee x) (ii x S) D ψ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q => ?_
  unfold flaggedReturn flagged
  rcases p with _ | p <;> rcases q with _ | q <;> simp only [Matrix.of_apply]
  · simp
  · simp
  · simp
  · rw [Dev.L43.returnedState_apply hD, Dev.L43.returnedState_apply hD]
    simp [mul_comm]

/-! ### The distinguisher for the first test -/

noncomputable def Mblk (K : x.Ee → Matrix x.Wq x.Wq ℂ) : Matrix x.Sp x.Sp ℂ :=
  Matrix.of fun s s' => if s.2 = s'.2 then K s.2.2 s.1 s'.1 else 0

lemma Mblk_mulVec (K : x.Ee → Matrix x.Wq x.Wq ℂ) (v : x.Sp → ℂ) (w : x.Wq) (re : x.RE) :
    (Mblk x K *ᵥ v) (w, re) = (K re.2 *ᵥ fun w' => v (w', re)) w := by
  show ∑ s', Mblk x K (w, re) s' * v s' = ∑ w', K re.2 w w' * v (w', re)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_eq_single re]
  · simp [Mblk]
  · intro y _ hy
    simp [Mblk, Ne.symm hy]
  · simp

lemma Mblk_mul (A B : x.Ee → Matrix x.Wq x.Wq ℂ) :
    Mblk x A * Mblk x B = Mblk x (fun e => A e * B e) := by
  ext ⟨w, re⟩ ⟨w', re'⟩
  have : (Mblk x A * Mblk x B) (w, re) (w', re')
      = (Mblk x A *ᵥ fun s => Mblk x B s (w', re')) (w, re) := rfl
  rw [this, Mblk_mulVec]
  show ∑ k, A re.2 w k * Mblk x B (k, re) (w', re') = _
  unfold Mblk
  simp only [Matrix.of_apply]
  split_ifs with h
  · rfl
  · simp

lemma Mblk_one : Mblk x (fun _ => 1) = 1 := by
  ext ⟨w, re⟩ ⟨w', re'⟩
  unfold Mblk
  simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : re = re' <;> by_cases h2 : w = w' <;> simp [h1, h2]

lemma uChain_blk (r0 : ℕ) : ∃ K : x.Ee → Matrix x.Wq x.Wq ℂ, x.uChain rv r0 = Mblk x K := by
  have key : ∀ L : List (Fin x.m), ∃ K, (L.map (x.uVer rv)).reverse.prod = Mblk x K := by
    intro L
    induction L with
    | nil => exact ⟨fun _ => 1, by simp [Mblk_one]⟩
    | cons l L ih =>
      obtain ⟨K, hK⟩ := ih
      have hv : x.uVer rv l = Mblk x (fun e => Matrix.of fun w w' =>
          (x.B.stepAt l).op (x.fullQuery rv (toBits (e l)) l w') w w') := by
        ext ⟨w, re⟩ ⟨w', re'⟩
        unfold RedCtx.uVer Mblk
        simp only [Matrix.of_apply]
        split_ifs with h
        · subst h
          rfl
        · rfl
      refine ⟨fun e => K e * Matrix.of (fun w w' =>
          (x.B.stepAt l).op (x.fullQuery rv (toBits (e l)) l w') w w'), ?_⟩
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, hK, hv, Mblk_mul]
  exact key _

end Orac

end TightPQRepetition.Main.Dev.L54
end

section
set_option autoImplicit false

/-! Rounds `2, …, m` of the hybrid argument: the intermediate hybrids and the exact chaining
`H₁,₄` of round `r` = `H₀` of round `r + 1`.

Rounds are numbered from `0`. A *node* at depth `r` records the classical outcomes of the first `r`
rounds of one attempt, and the (subnormalized) state of the prover's wires `W`. -/

namespace TightPQRepetition.Main.Dev.T51H

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.RedCtx
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L54
open scoped ComplexConjugate Classical ComplexOrder

variable (x : RedCtx)

/-- The classical record and the prover's wires after some rounds of one attempt. -/
structure Node (x : RedCtx) where
  acc : x.Partial
  ans : List Bits
  sk : Bits
  psi : x.Wq → ℂ

noncomputable def root : Node x := ⟨x.noRecord, [], [], fun w => x.B.init w⟩

/-- The prover's unitary of round `l` when `E_l` holds `e`. -/
noncomputable def Kb (rv : x.RVer) (l : Fin x.m) (e : Bits) : Matrix x.Wq x.Wq ℂ :=
  Matrix.of fun w w' => (x.B.stepAt l).op (x.fullQuery rv e l w') w w'

/-- The query of round `r` to coordinate `0`. -/
def qr (rq : Qubits (x.V.coins x.lam)) (r : ℕ) (n : Node x) : Bits :=
  x.V.query x.lam (toBits rq) r n.ans

/-- The message of coordinate `0` in round `r` for the coins `a`. -/
def msgB (rq : Qubits (x.V.coins x.lam)) (r : Fin x.m) (n : Node x) (a : Qubits (x.rLen r)) :
    Qubits (x.eLen r) :=
  ofBits _ (hatMessage x.E x.V x.lam r (toBits a) (qr x rq r n) n.sk)

noncomputable def child (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (r : Fin x.m) (n : Node x)
    (a : Qubits (x.rLen r)) (c : Qubits (x.B.outLen r)) : Node x :=
  ⟨(Function.update n.acc.1 r a, Function.update n.acc.2.1 r (msgB x rq r n a),
      Function.update n.acc.2.2 r c),
    n.ans ++ [x.E.dec x.lam (x.skOf (toBits a)) (coordMsg 0 (toBits c))],
    x.skOf (toBits a),
    fun w => if x.zAt w r = toBits c then
      (Kb x rv r (toBits (msgB x rq r n a)) *ᵥ n.psi) w else 0⟩

abbrev Path (r : ℕ) := (i : Fin r) → Qubits (x.rLen i) × Qubits (x.B.outLen i)

noncomputable def node (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) :
    (r : ℕ) → r ≤ x.m → Path x r → Node x
  | 0, _, _ => root x
  | r + 1, h, p =>
    child x rq rv ⟨r, h⟩ (node rq rv r (Nat.le_of_succ_le h) (fun i => p i.castSucc))
      (p (Fin.last r)).1 (p (Fin.last r)).2

noncomputable def wt (r : ℕ) : ℝ := ∏ i : Fin r, ((2 : ℝ) ^ x.rLen i)⁻¹

lemma wt_nonneg (r : ℕ) : 0 ≤ wt x r := Finset.prod_nonneg fun _ _ => by positivity

/-- The sum over the nodes at depth `r`, with the probabilities of the coins. -/
noncomputable def Sn (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (r : ℕ) (h : r ≤ x.m)
    {β : Type} [AddCommMonoid β] [Module ℝ β] (F : Node x → β) : β :=
  wt x r • ∑ p : Path x r, F (node x rq rv r h p)

section Sn

variable (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)

lemma Sn_zero (h : 0 ≤ x.m) {β : Type} [AddCommMonoid β] [Module ℝ β] (F : Node x → β) :
    Sn x rq rv 0 h F = F (root x) := by
  unfold Sn wt
  rw [Fintype.sum_unique]
  simp [node]

lemma Sn_succ (r : ℕ) (h : r + 1 ≤ x.m) {β : Type} [AddCommMonoid β] [Module ℝ β]
    (F : Node x → β) :
    Sn x rq rv (r + 1) h F
      = Sn x rq rv r (Nat.le_of_succ_le h) (fun n => ((2 : ℝ) ^ x.rLen r)⁻¹ •
          ∑ a : Qubits (x.rLen r), ∑ c : Qubits (x.B.outLen r),
            F (child x rq rv ⟨r, h⟩ n a c)) := by
  unfold Sn
  have hw : wt x (r + 1) = wt x r * ((2 : ℝ) ^ x.rLen r)⁻¹ := by
    unfold wt
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [hw, ← Finset.smul_sum, smul_smul]
  congr 1
  rw [← (Fin.snocEquiv (fun i : Fin (r + 1) =>
    Qubits (x.rLen i) × Qubits (x.B.outLen i))).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  have e1 : ∀ q : Qubits (x.rLen r) × Qubits (x.B.outLen r),
      (fun i : Fin r => (Fin.snocEquiv (fun i : Fin (r + 1) =>
        Qubits (x.rLen i) × Qubits (x.B.outLen i))) (q, p) i.castSucc) = p := by
    intro q
    funext i
    exact Fin.snoc_castSucc (α := fun i : Fin (r + 1) =>
      Qubits (x.rLen i) × Qubits (x.B.outLen i)) q p i
  have e2 : ∀ q : Qubits (x.rLen r) × Qubits (x.B.outLen r),
      (Fin.snocEquiv (fun i : Fin (r + 1) =>
        Qubits (x.rLen i) × Qubits (x.B.outLen i))) (q, p) (Fin.last r) = q := by
    intro q
    exact Fin.snoc_last (α := fun i : Fin (r + 1) =>
      Qubits (x.rLen i) × Qubits (x.B.outLen i)) q p
  show F (node x rq rv (r + 1) h _) = _
  simp only [node, e1, e2]

lemma Sn_congr (r : ℕ) (h : r ≤ x.m) {β : Type} [AddCommMonoid β] [Module ℝ β]
    (F G : Node x → β) (e : ∀ p, F (node x rq rv r h p) = G (node x rq rv r h p)) :
    Sn x rq rv r h F = Sn x rq rv r h G := by
  unfold Sn
  rw [Finset.sum_congr rfl fun p _ => e p]

lemma Sn_add (r : ℕ) (h : r ≤ x.m) {β : Type} [AddCommMonoid β] [Module ℝ β]
    (F G : Node x → β) :
    Sn x rq rv r h (fun n => F n + G n) = Sn x rq rv r h F + Sn x rq rv r h G := by
  unfold Sn
  rw [Finset.sum_add_distrib, smul_add]

lemma Sn_mono (r : ℕ) (h : r ≤ x.m) (F G : Node x → ℝ)
    (e : ∀ p, F (node x rq rv r h p) ≤ G (node x rq rv r h p)) :
    Sn x rq rv r h F ≤ Sn x rq rv r h G := by
  unfold Sn
  exact smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun p _ => e p) (wt_nonneg x r)

lemma Sn_nonneg (r : ℕ) (h : r ≤ x.m) (F : Node x → ℝ)
    (e : ∀ p, 0 ≤ F (node x rq rv r h p)) : 0 ≤ Sn x rq rv r h F := by
  unfold Sn
  exact smul_nonneg (wt_nonneg x r) (Finset.sum_nonneg fun p _ => e p)

lemma Sn_mul_const (r : ℕ) (h : r ≤ x.m) (F : Node x → ℝ) (t : ℝ) :
    Sn x rq rv r h (fun n => F n * t) = Sn x rq rv r h F * t := by
  unfold Sn
  rw [← Finset.sum_mul, smul_mul_assoc]

lemma Sn_sub (r : ℕ) (h : r ≤ x.m) (F G : Node x → ℝ) :
    Sn x rq rv r h (fun n => F n - G n) = Sn x rq rv r h F - Sn x rq rv r h G := by
  unfold Sn
  rw [Finset.sum_sub_distrib, smul_sub]

end Sn

/-! ### Preservation of the wires of other rounds -/

/-- The operator `M` never changes the value of the wire `a`. -/
def Keeps {n : ℕ} (a : Fin n) (M : Matrix (Qubits n) (Qubits n) ℂ) : Prop :=
  ∀ u v, M u v ≠ 0 → u a = v a

lemma keeps_one {n : ℕ} (a : Fin n) : Keeps a (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  intro u v h
  by_cases e : u = v
  · rw [e]
  · exact absurd (Matrix.one_apply_ne e) h

lemma keeps_mul {n : ℕ} (a : Fin n) {M N : Matrix (Qubits n) (Qubits n) ℂ} (hM : Keeps a M)
    (hN : Keeps a N) : Keeps a (M * N) := by
  intro u v h
  rw [Matrix.mul_apply] at h
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hM u w (left_ne_zero_of_mul hw)).trans (hN w v (right_ne_zero_of_mul hw))

lemma keeps_circuit {n : ℕ} (a : Fin n) (c : QCircuit n) (h : ∀ g ∈ c, ∀ i, g.wires i ≠ a) :
    Keeps a c.unitary := by
  unfold Circuit.unitary
  have key : ∀ L : List (Matrix (Qubits n) (Qubits n) ℂ), (∀ M ∈ L, Keeps a M) →
      Keeps a L.prod := by
    intro L
    induction L with
    | nil => intro _; simpa using keeps_one a
    | cons M L ih =>
      intro hL
      rw [List.prod_cons]
      exact keeps_mul a (hL M (by simp)) (ih fun N hN => hL N (by simp [hN]))
  refine key _ fun M hM => ?_
  simp only [List.mem_reverse, List.mem_map] at hM
  obtain ⟨g, hg, rfl⟩ := hM
  intro u v huv
  simp only [embedOp, Matrix.of_apply] at huv
  split_ifs at huv with hag
  · exact hag a (fun ⟨i, hi⟩ => h g hg i hi)
  · exact absurd rfl huv

lemma op_keeps (hN : x.B.IsNormalForm x.m) (r l : Fin x.m) (hrl : r ≠ l) (q : Bits)
    (w w' : x.Wq) (h : (x.B.stepAt l).op q w w' ≠ 0) : x.zAt w r = x.zAt w' r := by
  rw [op_apply] at h
  unfold RedCtx.zAt
  refine List.map_congr_left fun a ha => ?_
  have hlr : (l : ℕ) ≠ (r : ℕ) := fun e => hrl (Fin.ext e.symm)
  obtain ⟨_, hin, hg⟩ := hN.2.2.2.2 l r l.2 r.2 hlr a ha
  have := keeps_circuit a _ hg _ _ h
  rw [this, flipMask_not_mem _ _ a hin, Bool.xor_false]

/-! ### The block structure of the operators -/

lemma uVer_Mblk (rv : x.RVer) (l : Fin x.m) :
    x.uVer rv l = Mblk x (fun e => Kb x rv l (toBits (e l))) := by
  ext ⟨w, re⟩ ⟨w', re'⟩
  unfold RedCtx.uVer Mblk Kb
  simp only [Matrix.of_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma Mblk_star (K : x.Ee → Matrix x.Wq x.Wq ℂ) :
    (Mblk x K)ᴴ = Mblk x (fun e => (K e)ᴴ) := by
  ext ⟨w, re⟩ ⟨w', re'⟩
  simp only [Mblk, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_zero]
  by_cases h : re = re'
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma Kb_unitary (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (l : Fin x.m)
    (b : Qubits (x.eLen l)) : (Kb x rv l (toBits b))ᴴ * Kb x rv l (toBits b) = 1 := by
  have h := uVer_unitary x hN rv l
  rw [uVer_Mblk, Mblk_star, Mblk_mul] at h
  set e : x.Ee := Function.update (fun _ _ => false) l b with he
  have hel : e l = b := by rw [he, Function.update_self]
  ext w w'
  have := congrFun (congrFun h (w, ((fun _ _ => false), e))) (w', ((fun _ _ => false), e))
  simp only [Mblk, Matrix.of_apply, if_true, hel] at this
  rw [this]
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true]

/-! ### Squared norms -/

noncomputable def nsq (v : x.Wq → ℂ) : ℝ := ∑ w, ‖v w‖ ^ 2

lemma nsq_nonneg (v : x.Wq → ℂ) : 0 ≤ nsq x v := Finset.sum_nonneg fun _ _ => by positivity

lemma nsq_eq (v : x.Wq → ℂ) : nsq x v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma nsq_child_sum (hN : x.B.IsNormalForm x.m) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (n : Node x) (a : Qubits (x.rLen r)) :
    ∑ c : Qubits (x.B.outLen r), nsq x (child x rq rv r n a c).psi = nsq x n.psi := by
  have h1 : nsq x (Kb x rv r (toBits (msgB x rq r n a)) *ᵥ n.psi) = nsq x n.psi := by
    rw [nsq_eq, nsq_eq]
    exact congrArg (· ^ 2) (norm_ap_unitary _ (Kb_unitary x hN rv r _) (WithLp.toLp 2 n.psi))
  rw [← h1]
  unfold nsq child
  simp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hlen : (x.zAt w r).length = x.B.outLen r := by simp [RedCtx.zAt, Strategy.outLen]
  rw [Finset.sum_eq_single (ofBits (x.B.outLen r) (x.zAt w r))]
  · rw [if_pos (Dev.L56.toBits_ofBits _ _ hlen).symm]
  · intro c _ hc
    rw [if_neg, norm_zero, zero_pow two_ne_zero]
    intro h
    apply hc
    apply Dev.L56.toBits_injective
    rw [Dev.L56.toBits_ofBits _ _ hlen, h]
  · simp

lemma Sn_nsq (h : x.B.IsNormalForm x.m) (hB : ‖x.B.init‖ = 1) (rq : Qubits (x.V.coins x.lam))
    (rv : x.RVer) (r : ℕ) (hr : r ≤ x.m) :
    Sn x rq rv r hr (fun n => nsq x n.psi) = 1 := by
  induction r with
  | zero =>
    rw [Sn_zero]
    show nsq x (fun w => x.B.init w) = 1
    rw [nsq_eq]
    show ‖x.B.init‖ ^ 2 = 1
    rw [hB, one_pow]
  | succ r ih =>
    rw [Sn_succ, ← ih (Nat.le_of_succ_le hr)]
    refine Sn_congr x rq rv _ _ _ _ fun p => ?_
    set n := node x rq rv r (Nat.le_of_succ_le hr) p
    rw [Finset.sum_congr rfl fun a _ => nsq_child_sum x h rq rv ⟨r, hr⟩ n a]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    have : (Fintype.card (Qubits (x.rLen r)) : ℝ) = 2 ^ x.rLen r := by simp [Qubits]
    change ((2 : ℝ) ^ x.rLen r)⁻¹ * ((Fintype.card (Qubits (x.rLen r)) : ℝ) * nsq x n.psi) = _
    rw [this, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-! ### Invariants of the nodes -/

lemma node_sk (hE : x.E.IsEfficient) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (r : ℕ)
    (h : r ≤ x.m) (p : Path x r) (h0 : r ≠ 0) :
    (node x rq rv r h p).sk.length = x.E.skLen x.lam := by
  cases r with
  | zero => exact absurd rfl h0
  | succ r => exact (hE.2.2.2.2.1 _ _).2

/-! ### Product states -/

noncomputable def Phi (v : x.Wq → ℂ) (φ : EuclideanSpace ℂ x.RE) : EuclideanSpace ℂ x.Sp :=
  WithLp.toLp 2 fun s => v s.1 * φ s.2

def Unit1 (φ : EuclideanSpace ℂ x.RE) : Prop := ∑ y : x.RE, φ y * conj (φ y) = 1

lemma unit_norm {φ : EuclideanSpace ℂ x.RE} (h : Unit1 x φ) : ∑ y, ‖φ y‖ ^ 2 = 1 := by
  have : ∀ y, φ y * conj (φ y) = ((‖φ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold Unit1 at h
  simp only [this] at h
  exact_mod_cast h

lemma norm_Phi (v : x.Wq → ℂ) {φ : EuclideanSpace ℂ x.RE} (h : Unit1 x φ) :
    ‖Phi x v φ‖ ^ 2 = nsq x v := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Phi, norm_mul, mul_pow, ← Finset.mul_sum, unit_norm x h, mul_one]
  rfl

/-- The query state and the dummy state of round `r` at a node. -/
noncomputable def phiQ (rq : Qubits (x.V.coins x.lam)) (r : Fin x.m) (n : Node x) :
    EuclideanSpace ℂ x.RE :=
  x.encState r (qr x rq r n) n.sk

noncomputable def phi0 (r : Fin x.m) (n : Node x) : EuclideanSpace ℂ x.RE :=
  x.encZero r n.sk

section Std

variable {c0 : ℝ} (h : x.Standing c0)

include h

lemma phiQ_unit (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (r : Fin x.m) (p : Path x r) :
    Unit1 x (phiQ x rq r (node x rq rv r r.2.le p)) := by
  refine encState_sum x h.scheme h.verifier r _ _ (h.verifier.2.2.2.1 _ _ _ _) ?_
  by_cases h0 : (r : ℕ) = 0
  · exact Or.inl h0
  · exact Or.inr (node_sk x h.scheme rq rv r _ p h0)

lemma phi0_unit (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (r : Fin x.m) (p : Path x r) :
    Unit1 x (phi0 x r (node x rq rv r r.2.le p)) := by
  refine encState_sum x h.scheme h.verifier r _ _ (Dev.L56.zeros_length _) ?_
  by_cases h0 : (r : ℕ) = 0
  · exact Or.inl h0
  · exact Or.inr (node_sk x h.scheme rq rv r _ p h0)

end Std

/-! ### The intermediate hybrids -/

noncomputable def phiP (st : RedCtx.Stage) (rq : Qubits (x.V.coins x.lam)) (r : Fin x.m)
    (n : Node x) : EuclideanSpace ℂ x.RE :=
  if st = .h0 then phi0 x r n else phiQ x rq r n

/-- `RedCtx.afterAccept`, in round `r` at the node `n`. -/
noncomputable def after (st : RedCtx.Stage) (r : Fin x.m) (rq : Qubits (x.V.coins x.lam))
    (rv : x.RVer) (n : Node x) (ρ : Matrix x.Tp x.Tp ℂ) : x.Law :=
  let φq := phiQ x rq r n
  let φp := phiP x st rq r n
  let PA := x.piAcc rv r
  let rotP := x.rot (x.projRE φp) PA
  let rotQ := x.rot (x.projRE φq) PA
  let Pp := x.lift (x.projRE φp)
  let cont := x.tail rq rv x.m r n.acc n.ans
  match st with
  | .h14 => cont ρ
  | .h13 => cont (RedCtx.conjOp rotQᴴ (RedCtx.conjOp rotQ ρ))
  | .h12 =>
    x.abortLaw (RedCtx.weight (RedCtx.conjOp (1 - Pp) (RedCtx.conjOp rotP ρ))) +
      cont (RedCtx.conjOp rotQᴴ (RedCtx.conjOp Pp (RedCtx.conjOp rotP ρ)))
  | _ =>
    x.abortLaw (RedCtx.weight (RedCtx.conjOp (1 - Pp) (RedCtx.conjOp rotP ρ))) +
      cont (RedCtx.conjOp rotQᴴ
        (x.appendRE (x.discardRE (RedCtx.conjOp Pp (RedCtx.conjOp rotP ρ))) φq))

/-- The state of the test of one attempt of round `r` at the node `n`. -/
noncomputable def rho0 (st : RedCtx.Stage) (rq : Qubits (x.V.coins x.lam)) (r : Fin x.m)
    (n : Node x) : Matrix x.Tp x.Tp ℂ :=
  rk (emb x (Phi x n.psi (phiP x st rq r n)))

noncomputable def att (st : RedCtx.Stage) (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) :
    ℕ → x.Law
  | 0 => x.abortLaw 1
  | s + 1 => x.avgVer fun rv =>
    let P := x.lift (x.piAcc rv r)
    Sn x rq rv r r.2.le (fun n => RedCtx.weight (RedCtx.conjOp (1 - P) (rho0 x st rq r n)))
        • att st r rq s
      + Sn x rq rv r r.2.le (fun n => after x st r rq rv n (RedCtx.conjOp P (rho0 x st rq r n)))

noncomputable def hyb (st : RedCtx.Stage) (r : Fin x.m) : x.Law :=
  ((2 : ℝ) ^ x.V.coins x.lam)⁻¹ • ∑ rq : Qubits (x.V.coins x.lam), att x st r rq x.N

/-! ### Round `0` is the published hybrid -/

lemma rho0_root (st : RedCtx.Stage) (rq : Qubits (x.V.coins x.lam)) (r : Fin x.m) :
    x.appendRE x.freshCopy (phiP x st rq r (root x)) = rho0 x st rq r (root x) := by
  unfold rho0
  ext ⟨⟨w, y⟩, o⟩ ⟨⟨w', y'⟩, o'⟩
  simp only [RedCtx.appendRE, RedCtx.freshCopy, Matrix.of_apply, rk, vecMulVec_apply,
    Pi.star_apply, emb, Phi, root]
  by_cases ho : o = 0 <;> by_cases ho' : o' = 0 <;> simp [ho, ho']
  ring

lemma att_zero_round (st : RedCtx.Stage) (r0 : Fin x.m) (hr0 : (r0 : ℕ) = 0)
    (rq : Qubits (x.V.coins x.lam)) (s : ℕ) : att x st r0 rq s = x.attempts st r0 rq s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hS : ∀ (rv : x.RVer) {β : Type} [AddCommMonoid β] [Module ℝ β] (F : Node x → β)
        (h : (r0 : ℕ) ≤ x.m), Sn x rq rv r0 h F = F (root x) := by
      intro rv β _ _ F h
      have : ∀ (k : ℕ) (hk : k ≤ x.m), k = 0 → Sn x rq rv k hk F = F (root x) := by
        rintro k hk rfl
        exact Sn_zero x rq rv _ _
      exact this _ h hr0
    unfold att RedCtx.attempts
    rw [ih]
    refine congrArg x.avgVer (funext fun rv => ?_)
    simp only [hS]
    have hφ : (if st = .h0 then x.encZero r0 []
        else x.encState r0 (x.V.query x.lam (toBits rq) r0 []) []) = phiP x st rq r0 (root x) := by
      unfold phiP phi0 phiQ qr root
      rw [hr0]
    rw [hφ, rho0_root]
    congr 1

lemma hyb_zero_round (st : RedCtx.Stage) (r0 : Fin x.m) (hr0 : (r0 : ℕ) = 0) :
    hyb x st r0 = x.hybrid st r0 := by
  unfold hyb RedCtx.hybrid
  rw [Finset.sum_congr rfl fun rq _ => att_zero_round x st r0 hr0 rq x.N]

/-! ### The tail does not depend on the spare fuel -/

lemma tail_fuel (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (f : ℕ) :
    ∀ (g : ℕ) (rnd : Fin x.m), x.m - (rnd : ℕ) ≤ f → x.m - (rnd : ℕ) ≤ g →
      x.tail rq rv f rnd = x.tail rq rv g rnd := by
  induction f with
  | zero =>
    intro g rnd hf _
    have := rnd.2
    omega
  | succ f ih =>
    intro g rnd hf hg
    cases g with
    | zero =>
      have := rnd.2
      omega
    | succ g =>
      funext acc ans ρ
      simp only [RedCtx.tail]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      split_ifs with h
      · congr 1
        rw [ih g ⟨(rnd : ℕ) + 1, h⟩ (by simp only; omega) (by simp only; omega)]
      · rfl

/-! ### Linearity -/

lemma tail_smul (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (f : ℕ) (rnd : Fin x.m)
    (acc : x.Partial) (ans : List Bits) (s : ℝ) (ρ : Matrix x.Tp x.Tp ℂ) :
    x.tail rq rv f rnd acc ans ((s : ℂ) • ρ) = s • x.tail rq rv f rnd acc ans ρ := by
  have := tail_lin x rq rv f rnd acc ans s 0 ρ ρ
  simpa using this

lemma conj_smul {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (s : ℂ) (ρ : Matrix ι ι ℂ) :
    RedCtx.conjOp A (s • ρ) = s • RedCtx.conjOp A ρ := by
  unfold RedCtx.conjOp
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma weight_smul {ι : Type} [Fintype ι] (s : ℝ) (ρ : Matrix ι ι ℂ) :
    RedCtx.weight ((s : ℂ) • ρ) = s * RedCtx.weight ρ := by
  unfold RedCtx.weight
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma abort_smul (s a : ℝ) : x.abortLaw (s * a) = s • x.abortLaw a := by
  unfold RedCtx.abortLaw
  rw [← smul_eq_mul, Pi.single_smul]

lemma discard_smul (s : ℂ) (ρ : Matrix x.Tp x.Tp ℂ) :
    x.discardRE (s • ρ) = s • x.discardRE ρ := by
  ext a b
  simp only [RedCtx.discardRE, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma append_smul (s : ℂ) (σ : Matrix x.WO x.WO ℂ) (φ : EuclideanSpace ℂ x.RE) :
    x.appendRE (s • σ) φ = s • x.appendRE σ φ := by
  ext p q
  simp only [RedCtx.appendRE, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma after_smul (st : RedCtx.Stage) (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (n : Node x) (s : ℝ) (ρ : Matrix x.Tp x.Tp ℂ) :
    after x st r rq rv n ((s : ℂ) • ρ) = s • after x st r rq rv n ρ := by
  cases st <;>
    simp only [after, conj_smul, weight_smul, abort_smul, discard_smul, append_smul, tail_smul,
      smul_add]

/-! ### The product of the later unitaries -/

lemma filter_finRange_succ (m r : ℕ) (hr : r < m) :
    (List.finRange m).filter (fun l : Fin m => decide (r ≤ (l : ℕ)))
      = (⟨r, hr⟩ : Fin m) :: (List.finRange m).filter (fun l : Fin m => decide (r + 1 ≤ (l : ℕ))) := by
  have s1 : ((List.finRange m).filter (fun l : Fin m => decide (r ≤ (l : ℕ)))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange m).filter _
  have s2 : ((⟨r, hr⟩ : Fin m) ::
      (List.finRange m).filter (fun l : Fin m => decide (r + 1 ≤ (l : ℕ)))).Pairwise (· < ·) := by
    refine List.pairwise_cons.2 ⟨fun a ha => ?_, (List.pairwise_lt_finRange m).filter _⟩
    have := (List.mem_filter.1 ha).2
    simp only [decide_eq_true_eq] at this
    exact Fin.lt_def.2 (by simp only; omega)
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (lt_asymm h2)) s1 s2 ?_
  refine (List.perm_ext_iff_of_nodup (s1.imp fun h => ne_of_lt h) (s2.imp fun h => ne_of_lt h)).2
    fun a => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons,
    Fin.ext_iff]
  omega

lemma uChain_succ (rv : x.RVer) (r : Fin x.m) :
    x.uChain rv r = x.uChain rv ((r : ℕ) + 1) * x.uVer rv r := by
  unfold RedCtx.uChain
  rw [filter_finRange_succ x.m r r.2, List.map_cons, List.reverse_cons, List.prod_append,
    List.prod_singleton]

lemma uChain_m (rv : x.RVer) : x.uChain rv x.m = 1 := by
  unfold RedCtx.uChain
  have : (List.finRange x.m).filter (fun l : Fin x.m => decide (x.m ≤ (l : ℕ))) = [] := by
    refine List.filter_eq_nil_iff.2 fun l _ => ?_
    simp
  rw [this]
  rfl

lemma piAcc_m (rv : x.RVer) : x.piAcc rv x.m = x.piVer rv := by
  unfold RedCtx.piAcc
  rw [uChain_m, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

lemma uVer_piAcc (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (r : Fin x.m) :
    x.uVer rv r * x.piAcc rv r = x.piAcc rv ((r : ℕ) + 1) * x.uVer rv r := by
  have hU : x.uVer rv r * (x.uVer rv r)ᴴ = 1 := mul_eq_one_comm.1 (uVer_unitary x hN rv r)
  unfold RedCtx.piAcc
  rw [uChain_succ, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (x.uVer rv r), hU, Matrix.one_mul]

/-- Block-diagonal in `R E`, depending on the `E_l` for `l > r` only, and keeping `Z_r`. -/
def Later (r : Fin x.m) (A : Matrix x.Sp x.Sp ℂ) : Prop :=
  ∃ K : x.Ee → Matrix x.Wq x.Wq ℂ, A = Mblk x K ∧
    (∀ e e' : x.Ee, (∀ l : Fin x.m, r < l → e l = e' l) → K e = K e') ∧
    ∀ e w w', K e w w' ≠ 0 → x.zAt w r = x.zAt w' r

lemma later_one (r : Fin x.m) : Later x r 1 := by
  refine ⟨fun _ => 1, (Mblk_one x).symm, fun _ _ _ => rfl, fun _ w w' h => ?_⟩
  by_cases e : w = w'
  · rw [e]
  · exact absurd (Matrix.one_apply_ne e) h

lemma later_mul (r : Fin x.m) {A B : Matrix x.Sp x.Sp ℂ} (hA : Later x r A) (hB : Later x r B) :
    Later x r (A * B) := by
  obtain ⟨K, e1, d1, k1⟩ := hA
  obtain ⟨L, e2, d2, k2⟩ := hB
  refine ⟨fun e => K e * L e, by rw [e1, e2, Mblk_mul], fun e e' h => ?_, fun e w w' h => ?_⟩
  · show K e * L e = K e' * L e'
    rw [d1 e e' h, d2 e e' h]
  · change (K e * L e) w w' ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (k1 e w u (left_ne_zero_of_mul hu)).trans (k2 e u w' (right_ne_zero_of_mul hu))

lemma later_star (r : Fin x.m) {A : Matrix x.Sp x.Sp ℂ} (hA : Later x r A) : Later x r Aᴴ := by
  obtain ⟨K, e1, d1, k1⟩ := hA
  refine ⟨fun e => (K e)ᴴ, by rw [e1, Mblk_star], fun e e' h => ?_, fun e w w' h => ?_⟩
  · show (K e)ᴴ = (K e')ᴴ
    rw [d1 e e' h]
  · change (K e)ᴴ w w' ≠ 0 at h
    rw [Matrix.conjTranspose_apply, ne_eq, star_eq_zero] at h
    exact (k1 e w' w h).symm

lemma later_piVer (r : Fin x.m) (rv : x.RVer) : Later x r (x.piVer rv) := by
  refine ⟨fun _ => Matrix.diagonal fun w =>
    if (x.otherAccepts rv w : ℤ) = (x.t' : ℤ) - 1 then 1 else 0, ?_, fun _ _ _ => rfl,
    fun _ w w' h => ?_⟩
  · ext ⟨w, re⟩ ⟨w', re'⟩
    unfold RedCtx.piVer Mblk
    simp only [Matrix.diagonal_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : re = re' <;> by_cases h2 : w = w' <;> simp [h1, h2]
  · by_cases e : w = w'
    · rw [e]
    · exact absurd (Matrix.diagonal_apply_ne _ e) h

lemma later_uVer (hN : x.B.IsNormalForm x.m) (r l : Fin x.m) (hrl : r < l) (rv : x.RVer) :
    Later x r (x.uVer rv l) := by
  refine ⟨_, uVer_Mblk x rv l, fun e e' h => ?_, fun e w w' h => ?_⟩
  · show Kb x rv l (toBits (e l)) = Kb x rv l (toBits (e' l))
    rw [h l hrl]
  · exact op_keeps x hN r l (ne_of_lt hrl) _ w w' h

lemma later_piAcc (hN : x.B.IsNormalForm x.m) (r : Fin x.m) (rv : x.RVer) :
    Later x r (x.piAcc rv ((r : ℕ) + 1)) := by
  have hU : Later x r (x.uChain rv ((r : ℕ) + 1)) := by
    unfold RedCtx.uChain
    have key : ∀ L : List (Matrix x.Sp x.Sp ℂ), (∀ A ∈ L, Later x r A) → Later x r L.prod := by
      intro L
      induction L with
      | nil => intro _; simpa using later_one x r
      | cons A L ih =>
        intro hL
        rw [List.prod_cons]
        exact later_mul x r (hL A (by simp)) (ih fun B hB => hL B (by simp [hB]))
    refine key _ fun A hA => ?_
    simp only [List.mem_reverse, List.mem_map, List.mem_filter, decide_eq_true_eq] at hA
    obtain ⟨l, ⟨_, hl⟩, rfl⟩ := hA
    exact later_uVer x hN r l (Fin.lt_def.2 (by omega)) rv
  exact later_mul x r (later_mul x r (later_star x r hU) (later_piVer x r rv)) hU

/-! ### The measurement of `R_r E_r Z_r` -/

lemma meas_apply (r : Fin x.m) (a : Qubits (x.rLen r)) (b : Qubits (x.eLen r))
    (c : Qubits (x.B.outLen r)) (v : x.Sp → ℂ) (w : x.Wq) (rr : x.Rr) (e : x.Ee) :
    (x.measOp r a b c *ᵥ v) (w, (rr, e))
      = if rr r = (fun _ => false) ∧ e r = (fun _ => false) ∧ x.zAt w r = toBits c then
          v (w, (Function.update rr r a, Function.update e r b)) else 0 := by
  set s0 : x.Sp := (w, (Function.update rr r a, Function.update e r b)) with hs0
  have key : ∀ s : x.Sp, x.measOp r a b c (w, (rr, e)) s
      = if s = s0 ∧ (rr r = (fun _ => false) ∧ e r = (fun _ => false) ∧ x.zAt w r = toBits c)
          then 1 else 0 := by
    intro s
    obtain ⟨w', rr', e'⟩ := s
    unfold RedCtx.measOp
    simp only [Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      simp only [Prod.mk.injEq] at h4
      obtain ⟨hw, hr, he⟩ := h4
      subst hw
      have u1 : Function.update rr r a = rr' := by
        rw [hr, Function.update_idem, ← h1, Function.update_eq_self]
      have u2 : Function.update e r b = e' := by
        rw [he, Function.update_idem, ← h2, Function.update_eq_self]
      refine ⟨?_, ?_, ?_, h3⟩
      · rw [hs0, u1, u2]
      · rw [hr, Function.update_self]
      · rw [he, Function.update_self]
    · rintro ⟨hs, h1, h2, h3⟩
      simp only [hs0, Prod.mk.injEq] at hs
      obtain ⟨hw, hr, he⟩ := hs
      subst hw hr he
      refine ⟨Function.update_self .., Function.update_self .., h3, ?_⟩
      simp only [Prod.mk.injEq, true_and, Function.update_idem]
      constructor
      · rw [← h1, Function.update_eq_self]
      · rw [← h2, Function.update_eq_self]
  show ∑ s, x.measOp r a b c (w, (rr, e)) s * v s = _
  simp only [key, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · simp only [h, and_true, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp only [h, and_false, if_false, Finset.sum_const_zero]

lemma meas_Later (r : Fin x.m) {A : Matrix x.Sp x.Sp ℂ} (hA : Later x r A)
    (a : Qubits (x.rLen r)) (b : Qubits (x.eLen r)) (c : Qubits (x.B.outLen r)) :
    x.measOp r a b c * A = A * x.measOp r a b c := by
  obtain ⟨K, rfl, hd, hk⟩ := hA
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext ⟨w, rr, e⟩
  rw [meas_apply, Mblk_mulVec, Mblk_mulVec]
  have hK : K (Function.update e r b) = K e :=
    hd _ _ fun l hl => Function.update_of_ne (ne_of_gt hl) _ _
  simp only [hK]
  have hz : ∀ w', K e w w' ≠ 0 → x.zAt w r = x.zAt w' r := fun w' => hk e w w'
  have hm : ∀ w', ∑ s, x.measOp r a b c (w', (rr, e)) s * v s
      = if rr r = (fun _ => false) ∧ e r = (fun _ => false) ∧ x.zAt w' r = toBits c then
          v (w', (Function.update rr r a, Function.update e r b)) else 0 :=
    fun w' => meas_apply x r a b c v w' rr e
  show _ = ∑ w', K e w w' * ∑ s, x.measOp r a b c (w', (rr, e)) s * v s
  simp only [hm]
  split_ifs with h
  · refine Finset.sum_congr rfl fun w' _ => ?_
    by_cases hne : K e w w' = 0
    · simp [hne]
    · rw [if_pos ⟨h.1, h.2.1, (hz w' hne) ▸ h.2.2⟩]
  · symm
    refine Finset.sum_eq_zero fun w' _ => ?_
    by_cases hne : K e w w' = 0
    · simp [hne]
    · rw [if_neg, mul_zero]
      exact fun h' => h ⟨h'.1, h'.2.1, (hz w' hne).symm ▸ h'.2.2⟩

/-! ### The state left for the later rounds -/

/-- The state of `R E` once `R_r E_r` have been measured with coins `a`: `|Enc(0)_{r+1}⟩`, and the
all-zero basis state after the last round. -/
noncomputable def zeta (r : Fin x.m) (a : Qubits (x.rLen r)) : EuclideanSpace ℂ x.RE :=
  WithLp.toLp 2 fun p =>
    if (∀ l : Fin x.m, (l : ℕ) ≤ r → p.1 l = (fun _ => false) ∧ p.2 l = (fun _ => false)) ∧
        (∀ l : Fin x.m, (r : ℕ) < l → toBits (p.2 l) =
          hatMessage x.E x.V x.lam l (toBits (p.1 l)) (zeros (x.V.qLen x.lam l))
            (if (l : ℕ) = r + 1 then x.skOf (toBits a) else
              if h : (l : ℕ) - 1 < x.m then x.skOf (toBits (p.1 ⟨(l : ℕ) - 1, h⟩)) else []))
    then ((((Real.sqrt 2) ^ (∑ l : Fin x.m, if (r : ℕ) < l then x.rLen l else 0))⁻¹ : ℝ) : ℂ)
    else 0

lemma zeta_succ (r : Fin x.m) (a : Qubits (x.rLen r)) (h : (r : ℕ) + 1 < x.m) :
    zeta x r a = x.encState ⟨(r : ℕ) + 1, h⟩ (zeros (x.V.qLen x.lam ((r : ℕ) + 1)))
      (x.skOf (toBits a)) := by
  ext p
  unfold zeta RedCtx.encState
  have hsum : (∑ l : Fin x.m, if (r : ℕ) < l then x.rLen l else 0)
      = ∑ l : Fin x.m, if (⟨(r : ℕ) + 1, h⟩ : Fin x.m) ≤ l then x.rLen l else 0 := by
    refine Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
    exact Iff.rfl
  simp only [hsum]
  refine if_congr (and_congr ?_ ?_) rfl rfl
  · exact ⟨fun k l hl => k l (Nat.le_of_lt_succ hl), fun k l hl => k l (Nat.lt_succ_of_le hl)⟩
  · have hm : ∀ l : Fin x.m, (r : ℕ) < l →
        hatMessage x.E x.V x.lam l (toBits (p.1 l)) (zeros (x.V.qLen x.lam l))
            (if (l : ℕ) = r + 1 then x.skOf (toBits a) else
              if h : (l : ℕ) - 1 < x.m then x.skOf (toBits (p.1 ⟨(l : ℕ) - 1, h⟩)) else [])
          = x.msgAt ⟨(r : ℕ) + 1, h⟩ (zeros (x.V.qLen x.lam ((r : ℕ) + 1)))
              (x.skOf (toBits a)) p.1 l := by
      intro l _
      unfold RedCtx.msgAt
      by_cases e : l = ⟨(r : ℕ) + 1, h⟩
      · subst e
        simp only [if_true]
      · have : (l : ℕ) ≠ (r : ℕ) + 1 := fun h' => e (Fin.ext h')
        simp only [if_neg e, if_neg this]
    constructor
    · intro k l hl
      have hl' : (r : ℕ) < l := Nat.lt_of_succ_le hl
      rw [← hm l hl']
      exact k l hl'
    · intro k l hl
      rw [hm l hl]
      exact k l (Nat.succ_le_of_lt hl)

lemma zeta_unit {c0 : ℝ} (h : x.Standing c0) (r : Fin x.m) (a : Qubits (x.rLen r)) :
    Unit1 x (zeta x r a) := by
  by_cases hr : (r : ℕ) + 1 < x.m
  · rw [zeta_succ x r a hr]
    exact encState_sum x h.scheme h.verifier _ _ _ (Dev.L56.zeros_length _)
      (Or.inr (h.scheme.2.2.2.2.1 _ _).2)
  · have hz : ∀ p : x.RE, zeta x r a p = if p = (fun _ _ => false, fun _ _ => false) then 1 else 0 := by
      intro p
      have hs : (∑ l : Fin x.m, if (r : ℕ) < l then x.rLen l else 0) = 0 := by
        refine Finset.sum_eq_zero fun l _ => if_neg ?_
        have := l.2
        omega
      unfold zeta
      simp only [hs, pow_zero, inv_one, Complex.ofReal_one]
      refine if_congr ?_ rfl rfl
      constructor
      · intro k
        refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
        · exact (k.1 l (by have := l.2; omega)).1
        · exact (k.1 l (by have := l.2; omega)).2
      · rintro rfl
        refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun l hl => ?_⟩
        have := l.2
        omega
    unfold Unit1
    simp only [hz, apply_ite (starRingEnd ℂ), map_one, map_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (fun _ _ => false, fun _ _ => false)]
    · simp
    · intro p _ hp; rw [if_neg hp]
    · simp

/-- Measuring `R_r E_r Z_r` after `U_{Ver,r}` on `ψ ⊗ |Enc(q)_r⟩`. -/
lemma meas_step {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (p : Path x r) (a : Qubits (x.rLen r)) (b : Qubits (x.eLen r))
    (c : Qubits (x.B.outLen r)) :
    let n := node x rq rv r r.2.le p
    ap (x.measOp r a b c) (ap (x.uVer rv r) (Phi x n.psi (phiQ x rq r n)))
      = if b = msgB x rq r n a then
          ((((Real.sqrt 2) ^ x.rLen r)⁻¹ : ℝ) : ℂ) •
            Phi x (child x rq rv r n a c).psi (zeta x r a)
        else 0 := by
  intro n
  have hmlen : (hatMessage x.E x.V x.lam r (toBits a) (qr x rq r n) n.sk).length = x.eLen r := by
    have hsk : (r : ℕ) = 0 ∨ n.sk.length = x.E.skLen x.lam := by
      by_cases h0 : (r : ℕ) = 0
      · exact Or.inl h0
      · exact Or.inr (node_sk x h.scheme rq rv r _ p h0)
    have := msgAt_length x h.scheme h.verifier r (qr x rq r n) n.sk
      (h.verifier.2.2.2.1 _ _ _ _) hsk (Function.update (fun _ _ => false) r a) r
    simpa [RedCtx.msgAt] using this
  have hmsg : toBits (msgB x rq r n a)
      = hatMessage x.E x.V x.lam r (toBits a) (qr x rq r n) n.sk :=
    Dev.L56.toBits_ofBits _ _ hmlen
  have hbm : (toBits b = hatMessage x.E x.V x.lam r (toBits a) (qr x rq r n) n.sk)
      ↔ b = msgB x rq r n a := by
    rw [← hmsg]
    exact ⟨fun e => Dev.L56.toBits_injective e, fun e => by rw [e]⟩
  -- the factorization of the encrypted state
  have fac : ∀ (rr : x.Rr) (e : x.Ee), rr r = (fun _ => false) → e r = (fun _ => false) →
      phiQ x rq r n (Function.update rr r a, Function.update e r b)
        = if b = msgB x rq r n a then
            ((((Real.sqrt 2) ^ x.rLen r)⁻¹ : ℝ) : ℂ) * zeta x r a (rr, e) else 0 := by
    intro rr e hr0 he0
    set R := Function.update rr r a with hR
    set E' := Function.update e r b with hE'
    have hRr : R r = a := Function.update_self ..
    have hEr : E' r = b := Function.update_self ..
    have hRne : ∀ l : Fin x.m, l ≠ r → R l = rr l := fun l hl => Function.update_of_ne hl _ _
    have hEne : ∀ l : Fin x.m, l ≠ r → E' l = e l := fun l hl => Function.update_of_ne hl _ _
    set CZ : Prop := (∀ l : Fin x.m, (l : ℕ) ≤ r → rr l = (fun _ => false) ∧ e l = (fun _ => false)) ∧
        (∀ l : Fin x.m, (r : ℕ) < l → toBits (e l) =
          hatMessage x.E x.V x.lam l (toBits (rr l)) (zeros (x.V.qLen x.lam l))
            (if (l : ℕ) = r + 1 then x.skOf (toBits a) else
              if h : (l : ℕ) - 1 < x.m then x.skOf (toBits (rr ⟨(l : ℕ) - 1, h⟩)) else [])) with hCZ
    have later : ∀ l : Fin x.m, (r : ℕ) < l →
        x.msgAt r (qr x rq r n) n.sk R l
          = hatMessage x.E x.V x.lam l (toBits (rr l)) (zeros (x.V.qLen x.lam l))
            (if (l : ℕ) = r + 1 then x.skOf (toBits a) else
              if h : (l : ℕ) - 1 < x.m then x.skOf (toBits (rr ⟨(l : ℕ) - 1, h⟩)) else []) := by
      intro l hl
      have hlr : l ≠ r := fun e => by rw [e] at hl; exact lt_irrefl _ hl
      unfold RedCtx.msgAt
      rw [if_neg hlr, if_neg hlr, hRne l hlr]
      congr 1
      have hlt : (l : ℕ) - 1 < x.m := by have := l.2; omega
      rw [dif_pos hlt, dif_pos hlt]
      by_cases h1 : (l : ℕ) = r + 1
      · rw [if_pos h1]
        have : (⟨(l : ℕ) - 1, hlt⟩ : Fin x.m) = r := Fin.ext (by simp only; omega)
        rw [this, hRr]
      · rw [if_neg h1]
        have : (⟨(l : ℕ) - 1, hlt⟩ : Fin x.m) ≠ r := fun e => by
          have := congrArg Fin.val e
          simp only at this
          omega
        rw [hRne _ this]
    have at_r : x.msgAt r (qr x rq r n) n.sk R r
        = hatMessage x.E x.V x.lam r (toBits a) (qr x rq r n) n.sk := by
      unfold RedCtx.msgAt
      rw [if_pos rfl, if_pos rfl, hRr]
    have cond : ((∀ l : Fin x.m, l < r → R l = (fun _ => false) ∧ E' l = (fun _ => false)) ∧
        (∀ l : Fin x.m, r ≤ l → toBits (E' l) = x.msgAt r (qr x rq r n) n.sk R l))
        ↔ (b = msgB x rq r n a ∧ CZ) := by
      constructor
      · rintro ⟨k1, k2⟩
        refine ⟨?_, fun l hl => ?_, fun l hl => ?_⟩
        · have := k2 r le_rfl
          rw [hEr, at_r] at this
          exact hbm.1 this
        · rcases lt_or_eq_of_le (show l ≤ r from hl) with h' | h'
          · have := k1 l h'
            rwa [hRne l (ne_of_lt h'), hEne l (ne_of_lt h')] at this
          · rw [h']
            exact ⟨hr0, he0⟩
        · have := k2 l (le_of_lt hl)
          have hlr : l ≠ r := fun e => by rw [e] at hl; exact lt_irrefl _ hl
          rw [hEne l hlr, later l hl] at this
          exact this
      · rintro ⟨hb, k1, k2⟩
        refine ⟨fun l hl => ?_, fun l hl => ?_⟩
        · rw [hRne l (ne_of_lt hl), hEne l (ne_of_lt hl)]
          exact k1 l (le_of_lt hl)
        · rcases lt_or_eq_of_le hl with h' | h'
          · rw [hEne l (ne_of_gt h'), later l h']
            exact k2 l h'
          · rw [← h', hEr, at_r]
            exact hbm.2 hb
    have hsum : (∑ l : Fin x.m, if r ≤ l then x.rLen l else 0)
        = x.rLen r + ∑ l : Fin x.m, if (r : ℕ) < l then x.rLen l else 0 := by
      have : ∀ l : Fin x.m, (if r ≤ l then x.rLen l else 0)
          = (if l = r then x.rLen r else 0) + (if (r : ℕ) < l then x.rLen l else 0) := by
        intro l
        by_cases h1 : l = r
        · rw [h1]
          simp
        · have h2 : r ≤ l ↔ (r : ℕ) < l :=
            ⟨fun hl => lt_of_le_of_ne hl ((fun e => h1 (Fin.ext e.symm))), fun hl => le_of_lt hl⟩
          simp only [h2, if_neg h1, zero_add]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have v1 : phiQ x rq r n (R, E')
        = if b = msgB x rq r n a ∧ CZ then
            ((((Real.sqrt 2) ^ (∑ l : Fin x.m, if r ≤ l then x.rLen l else 0))⁻¹ : ℝ) : ℂ) else 0 :=
      if_congr cond rfl rfl
    have v2 : zeta x r a (rr, e)
        = if CZ then
            ((((Real.sqrt 2) ^ (∑ l : Fin x.m, if (r : ℕ) < l then x.rLen l else 0))⁻¹ : ℝ) : ℂ)
          else 0 := rfl
    rw [v1, v2, hsum, pow_add, mul_inv, Complex.ofReal_mul]
    by_cases hb : b = msgB x rq r n a
    · simp only [hb, true_and, if_true, mul_ite, mul_zero]
    · simp only [hb, false_and, if_false]
  -- the action
  have hact : ∀ (w : x.Wq) (re : x.RE), (x.uVer rv r *ᵥ (Phi x n.psi (phiQ x rq r n)).ofLp) (w, re)
      = (Kb x rv r (toBits (re.2 r)) *ᵥ n.psi) w * phiQ x rq r n re := by
    intro w re
    rw [uVer_Mblk, Mblk_mulVec]
    have : (fun w' => (Phi x n.psi (phiQ x rq r n)).ofLp (w', re))
        = phiQ x rq r n re • n.psi := by
      funext w'
      simp [Phi, mul_comm]
    rw [this, Matrix.mulVec_smul]
    exact mul_comm _ _
  ext ⟨w, rr, e⟩
  have lhs : (ap (x.measOp r a b c) (ap (x.uVer rv r) (Phi x n.psi (phiQ x rq r n)))) (w, (rr, e))
      = if rr r = (fun _ => false) ∧ e r = (fun _ => false) ∧ x.zAt w r = toBits c then
          (Kb x rv r (toBits b) *ᵥ n.psi) w
            * phiQ x rq r n (Function.update rr r a, Function.update e r b) else 0 := by
    show (x.measOp r a b c *ᵥ (x.uVer rv r *ᵥ (Phi x n.psi (phiQ x rq r n)).ofLp)) (w, (rr, e)) = _
    rw [meas_apply, hact]
    simp only [Function.update_self]
  rw [lhs]
  have zz : ¬ (rr r = (fun _ => false) ∧ e r = (fun _ => false)) → zeta x r a (rr, e) = 0 := by
    intro hne
    exact if_neg fun k => hne (k.1 r le_rfl)
  by_cases hb : b = msgB x rq r n a
  swap
  · rw [if_neg hb]
    show _ = (0 : ℂ)
    split_ifs with h1
    · rw [fac rr e h1.1 h1.2.1, if_neg hb, mul_zero]
    · rfl
  rw [if_pos hb]
  show _ = ((((Real.sqrt 2) ^ x.rLen r)⁻¹ : ℝ) : ℂ)
    * ((child x rq rv r n a c).psi w * zeta x r a (rr, e))
  have hpsi : (child x rq rv r n a c).psi w
      = if x.zAt w r = toBits c then (Kb x rv r (toBits b) *ᵥ n.psi) w else 0 := by
    rw [hb]
    rfl
  rw [hpsi]
  by_cases h1 : rr r = (fun _ => false) ∧ e r = (fun _ => false)
  · by_cases h2 : x.zAt w r = toBits c
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h2, fac rr e h1.1 h1.2, if_pos hb]
      ring
    · rw [if_neg (fun k => h2 k.2.2), if_neg h2, zero_mul, mul_zero]
  · rw [if_neg (fun k => h1 ⟨k.1, k.2.1⟩), zz h1, mul_zero, mul_zero]

/-! ### The chaining of the rounds -/

lemma rk_smul {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℝ) (u : EuclideanSpace ℂ ι) :
    rk ((s : ℂ) • u) = ((s ^ 2 : ℝ) : ℂ) • rk u := by
  ext i j
  simp only [rk, vecMulVec_apply, Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
  push_cast
  ring

lemma rk_zero {ι : Type} [Fintype ι] [DecidableEq ι] : rk (0 : EuclideanSpace ℂ ι) = 0 := by
  ext i j
  simp [rk, vecMulVec_apply]

lemma emb_smul (s : ℂ) (u : EuclideanSpace ℂ x.Sp) : emb x (s • u) = s • emb x u := by
  ext p
  simp only [emb, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_zero]

lemma emb_zero : emb x 0 = 0 := by
  ext p
  simp [emb]

lemma sqrt_inv_sq (L : ℕ) : (((Real.sqrt 2) ^ L)⁻¹ : ℝ) ^ 2 = ((2 : ℝ) ^ L)⁻¹ := by
  rw [inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

lemma ap_mul' {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    ap A (ap B u) = ap (A * B) u := by
  unfold ap
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

lemma ap_smul' {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (s : ℂ) (u : EuclideanSpace ℂ ι) :
    ap A (s • u) = s • ap A u := by
  unfold ap
  rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]

lemma ap_zero' {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : ap A (0 : EuclideanSpace ℂ ι) = 0 := by
  unfold ap
  simp

/-- The measured and accepted state of round `r`. -/
lemma rhoc_eq {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (p : Path x r) (a : Qubits (x.rLen r)) (b : Qubits (x.eLen r))
    (c : Qubits (x.B.outLen r)) :
    let n := node x rq rv r r.2.le p
    ap (x.measOp r a b c) (ap (x.uVer rv r) (ap (x.piAcc rv r) (Phi x n.psi (phiQ x rq r n))))
      = if b = msgB x rq r n a then
          ((((Real.sqrt 2) ^ x.rLen r)⁻¹ : ℝ) : ℂ) •
            ap (x.piAcc rv ((r : ℕ) + 1)) (Phi x (child x rq rv r n a c).psi (zeta x r a))
        else 0 := by
  intro n
  rw [ap_mul' (x.uVer rv r), uVer_piAcc x h.normal, ← ap_mul', ap_mul' (x.measOp r a b c),
    meas_Later x r (later_piAcc x h.normal r rv), ← ap_mul']
  rw [meas_step x h rq rv r p a b c]
  split_ifs
  · rw [ap_smul']
  · rw [ap_zero']

noncomputable def pass (rv : x.RVer) (k : ℕ) (v : x.Wq → ℂ) (φ : EuclideanSpace ℂ x.RE) : ℝ :=
  ‖ap (x.piAcc rv k) (Phi x v φ)‖ ^ 2

lemma pass_bounds (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (k : ℕ) (v : x.Wq → ℂ)
    {φ : EuclideanSpace ℂ x.RE} (hφ : Unit1 x φ) :
    0 ≤ pass x rv k v φ ∧ pass x rv k v φ ≤ nsq x v := by
  have hP := piAcc_proj x hN rv k
  refine ⟨by unfold pass; positivity, ?_⟩
  rw [← norm_Phi x v hφ]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_ap_proj _ hP.1 hP.2 _) 2

lemma weight_reject (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (k : ℕ) (v : x.Wq → ℂ)
    {φ : EuclideanSpace ℂ x.RE} (hφ : Unit1 x φ) :
    RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv k)) (rk (emb x (Phi x v φ))))
      = nsq x v - pass x rv k v φ := by
  have hP := lift_proj x _ (piAcc_proj x hN rv k)
  have h1 := weight_proj _ (rk (emb x (Phi x v φ))) hP.1 hP.2
  rw [conjOp_rk (x.lift (x.piAcc rv k)), lift_emb, weight_rk, weight_rk, norm_emb, norm_emb,
    norm_Phi x v hφ] at h1
  unfold pass
  linarith

/-- The acceptance probability of round `r` splits over the outcomes of the measurement. -/
lemma pass_split {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (p : Path x r) :
    let n := node x rq rv r r.2.le p
    pass x rv r n.psi (phiQ x rq r n)
      = ((2 : ℝ) ^ x.rLen r)⁻¹ * ∑ a : Qubits (x.rLen r), ∑ c : Qubits (x.B.outLen r),
          pass x rv ((r : ℕ) + 1) (child x rq rv r n a c).psi (zeta x r a) := by
  intro n
  set u := ap (x.piAcc rv r) (Phi x n.psi (phiQ x rq r n)) with hu
  have hU := uVer_unitary x h.normal rv r
  have h1 : pass x rv r n.psi (phiQ x rq r n)
      = RedCtx.weight (rk (emb x (ap (x.uVer rv r) u))) := by
    unfold pass
    rw [weight_rk, norm_emb, norm_ap_unitary _ hU]
  rw [h1, ← weight_meas x r]
  have h2 : ∀ a b c, RedCtx.weight (RedCtx.conjOp (x.lift (x.measOp r a b c))
        (rk (emb x (ap (x.uVer rv r) u))))
      = if b = msgB x rq r n a then
          ((2 : ℝ) ^ x.rLen r)⁻¹ *
            pass x rv ((r : ℕ) + 1) (child x rq rv r n a c).psi (zeta x r a)
        else 0 := by
    intro a b c
    rw [conjOp_rk, lift_emb, weight_rk, norm_emb, hu, rhoc_eq x h rq rv r p a b c]
    split_ifs
    · rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sqrt_inv_sq]
      rfl
    · simp
  simp only [h2]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]

/-- The `H₁,₄` continuation: no abort, then the measurement. -/
lemma after14 {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (p : Path x r) :
    let n := node x rq rv r r.2.le p
    after x .h14 r rq rv n (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n))
      = ∑ a : Qubits (x.rLen r), ∑ b : Qubits (x.eLen r), ∑ c : Qubits (x.B.outLen r),
        let ρc := if b = msgB x rq r n a then (((((2 : ℝ) ^ x.rLen r)⁻¹ : ℝ)) : ℂ) •
            rk (emb x (ap (x.piAcc rv ((r : ℕ) + 1))
              (Phi x (child x rq rv r n a c).psi (zeta x r a)))) else 0
        let acc' : x.Partial := (Function.update n.acc.1 r a, Function.update n.acc.2.1 r b,
          Function.update n.acc.2.2 r c)
        let sk := x.skOf (toBits a)
        let ans' := n.ans ++ [x.E.dec x.lam sk (coordMsg 0 (toBits c))]
        if h : (r : ℕ) + 1 < x.m then
          let nxt : Fin x.m := ⟨(r : ℕ) + 1, h⟩
          let ρd := RedCtx.conjOp (x.rot (x.projRE (x.encZero nxt sk)) (x.piAcc rv nxt)) ρc
          let Pl := x.lift (x.projRE (x.encZero nxt sk))
          let φ := x.encState nxt (x.V.query x.lam (toBits rq) nxt ans') sk
          x.abortLaw (RedCtx.weight (RedCtx.conjOp (1 - Pl) ρd)) +
            x.tail rq rv (x.m - 1) nxt acc' ans'
              (RedCtx.conjOp (x.rot (x.projRE φ) (x.piAcc rv nxt))ᴴ
                (x.appendRE (x.discardRE (RedCtx.conjOp Pl ρd)) φ))
        else
          Pi.single (some (rq, rv, acc'.1, acc'.2.1, acc'.2.2)) (RedCtx.weight ρc) := by
  intro n
  set Φ := Phi x n.psi (phiQ x rq r n) with hΦ
  have hA := piAcc_proj x h.normal rv r
  have hσ : RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n)
      = rk (emb x (ap (x.piAcc rv r) Φ)) := by
    unfold rho0 phiP
    rw [if_neg (by decide), conjOp_rk, lift_emb]
  have hPP : ap (x.piAcc rv r) (ap (x.piAcc rv r) Φ) = ap (x.piAcc rv r) Φ := by
    rw [ap_mul', hA.2]
  have hσ2 : RedCtx.conjOp (x.lift (x.piAcc rv r)) (rk (emb x (ap (x.piAcc rv r) Φ)))
      = rk (emb x (ap (x.piAcc rv r) Φ)) := by
    rw [conjOp_rk, lift_emb, hPP]
  have habort : x.abortLaw (RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv r))
      (rk (emb x (ap (x.piAcc rv r) Φ))))) = 0 := by
    have hP := lift_proj x _ hA
    have := weight_proj _ (rk (emb x (ap (x.piAcc rv r) Φ))) hP.1 hP.2
    rw [hσ2] at this
    have e : RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv r))
        (rk (emb x (ap (x.piAcc rv r) Φ)))) = 0 := by linarith
    rw [e]
    unfold RedCtx.abortLaw
    exact Pi.single_zero _
  have hfuel : x.tail rq rv x.m r = x.tail rq rv ((x.m - 1) + 1) r := by
    have : (x.m - 1) + 1 = x.m := by have := r.2; omega
    rw [this]
  have hρc : ∀ a b c, RedCtx.conjOp (x.lift (x.measOp r a b c))
        (RedCtx.conjOp (x.lift (x.uVer rv r)) (rk (emb x (ap (x.piAcc rv r) Φ))))
      = if b = msgB x rq r n a then (((((2 : ℝ) ^ x.rLen r)⁻¹ : ℝ)) : ℂ) •
          rk (emb x (ap (x.piAcc rv ((r : ℕ) + 1))
            (Phi x (child x rq rv r n a c).psi (zeta x r a)))) else 0 := by
    intro a b c
    rw [conjOp_rk, lift_emb, conjOp_rk, lift_emb, hΦ, rhoc_eq x h rq rv r p a b c]
    split_ifs
    · rw [emb_smul, rk_smul, sqrt_inv_sq]
    · rw [emb_zero, rk_zero]
  show x.tail rq rv x.m r n.acc n.ans
      (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n)) = _
  rw [hσ, hfuel]
  simp only [RedCtx.tail]
  rw [habort, zero_add, hσ2]
  simp only [hρc]

lemma chain_step {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (hr : (r : ℕ) + 1 < x.m) (p : Path x r) :
    let n := node x rq rv r r.2.le p
    let nxt : Fin x.m := ⟨(r : ℕ) + 1, hr⟩
    after x .h14 r rq rv n (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n))
      = ((2 : ℝ) ^ x.rLen r)⁻¹ • ∑ a : Qubits (x.rLen r), ∑ c : Qubits (x.B.outLen r),
          after x .h0 nxt rq rv (child x rq rv r n a c)
            (RedCtx.conjOp (x.lift (x.piAcc rv nxt))
              (rho0 x .h0 rq nxt (child x rq rv r n a c))) := by
  intro n nxt
  rw [after14 x h rq rv r p, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [dif_pos hr]
  rw [Finset.sum_eq_single (msgB x rq r n a)]
  swap
  · intro b _ hb
    have hb' : b ≠ msgB x rq r (node x rq rv r r.2.le p) a := hb
    simp only [if_neg hb']
    have z1 : ∀ A : Matrix x.Tp x.Tp ℂ, RedCtx.conjOp A 0 = 0 := fun A => by
      simp [RedCtx.conjOp]
    have z2 : x.discardRE 0 = 0 := by
      have := discard_smul x 0 0
      simpa using this
    have z3 : ∀ φ, x.appendRE 0 φ = 0 := fun φ => by
      have := append_smul x 0 0 φ
      simpa using this
    have z4 : ∀ acc ans (nx : Fin x.m), x.tail rq rv (x.m - 1) nx acc ans 0 = 0 := by
      intro acc ans nx
      have := tail_smul x rq rv (x.m - 1) nx acc ans 0 0
      simpa using this
    have z5 : x.abortLaw (RedCtx.weight (0 : Matrix x.Tp x.Tp ℂ)) = 0 := by
      have : RedCtx.weight (0 : Matrix x.Tp x.Tp ℂ) = 0 := by simp [RedCtx.weight]
      rw [this]
      exact Pi.single_zero _
    simp only [z1, z2, z3, z4, z5, add_zero]
  swap
  · simp
  have hb' : msgB x rq r n a = msgB x rq r (node x rq rv r r.2.le p) a := rfl
  simp only [if_pos hb']
  have hnext : RedCtx.conjOp (x.lift (x.piAcc rv nxt))
        (rho0 x .h0 rq nxt (child x rq rv r n a c))
      = rk (emb x (ap (x.piAcc rv ((r : ℕ) + 1))
          (Phi x (child x rq rv r n a c).psi (zeta x r a)))) := by
    unfold rho0 phiP phi0
    rw [if_pos rfl, conjOp_rk, lift_emb, zeta_succ x r a hr]
    rfl
  have hfuel : x.tail rq rv (x.m - 1) nxt = x.tail rq rv x.m nxt :=
    tail_fuel x rq rv (x.m - 1) x.m nxt (by simp only [nxt]; omega) (by simp only [nxt]; omega)
  rw [hnext]
  simp only [conj_smul, weight_smul, abort_smul, discard_smul, append_smul, tail_smul]
  rw [← smul_add]
  congr 1
  rw [hfuel]
  rfl

lemma chain_att {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam))
    (r : Fin x.m) (hr : (r : ℕ) + 1 < x.m) (s : ℕ) :
    att x .h14 r rq s = att x .h0 ⟨(r : ℕ) + 1, hr⟩ rq s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold att
    rw [ih]
    refine congrArg x.avgVer (funext fun rv => ?_)
    set nxt : Fin x.m := ⟨(r : ℕ) + 1, hr⟩ with hnxt
    have e1 : Sn x rq rv r r.2.le (fun n => RedCtx.weight
          (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n)))
        = Sn x rq rv nxt nxt.2.le (fun n => RedCtx.weight
          (RedCtx.conjOp (1 - x.lift (x.piAcc rv nxt)) (rho0 x .h0 rq nxt n))) := by
      show _ = Sn x rq rv ((r : ℕ) + 1) hr.le _
      rw [Sn_succ]
      refine Sn_congr x rq rv _ _ _ _ fun p => ?_
      set n := node x rq rv r r.2.le p with hn
      change RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n))
        = ((2 : ℝ) ^ x.rLen r)⁻¹ • ∑ a : Qubits (x.rLen r), ∑ c : Qubits (x.B.outLen r),
          RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv nxt))
            (rho0 x .h0 rq nxt (child x rq rv r n a c)))
      have l : RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n))
          = nsq x n.psi - pass x rv r n.psi (phiQ x rq r n) := by
        unfold rho0 phiP
        rw [if_neg (by decide)]
        exact weight_reject x h.normal rv r _ (phiQ_unit x h rq rv r p)
      have rr : ∀ a c, RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv nxt))
            (rho0 x .h0 rq nxt (child x rq rv r n a c)))
          = nsq x (child x rq rv r n a c).psi
            - pass x rv ((r : ℕ) + 1) (child x rq rv r n a c).psi (zeta x r a) := by
        intro a c
        have hz : phiP x .h0 rq nxt (child x rq rv r n a c) = zeta x r a := by
          unfold phiP phi0
          rw [if_pos rfl, zeta_succ x r a hr]
          rfl
        unfold rho0
        rw [hz]
        exact weight_reject x h.normal rv _ _ (zeta_unit x h r a)
      rw [l, pass_split x h rq rv r p]
      simp only [rr, Finset.sum_sub_distrib, smul_eq_mul]
      rw [mul_sub]
      congr 1
      rw [Finset.sum_congr rfl fun a _ => nsq_child_sum x h.normal rq rv r n a,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : (Fintype.card (Qubits (x.rLen r)) : ℝ) = 2 ^ x.rLen r := by simp [Qubits]
      rw [this, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have e2 : Sn x rq rv r r.2.le (fun n => after x .h14 r rq rv n
          (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n)))
        = Sn x rq rv nxt nxt.2.le (fun n => after x .h0 nxt rq rv n
          (RedCtx.conjOp (x.lift (x.piAcc rv nxt)) (rho0 x .h0 rq nxt n))) := by
      show _ = Sn x rq rv ((r : ℕ) + 1) hr.le _
      rw [Sn_succ]
      refine Sn_congr x rq rv _ _ _ _ fun p => ?_
      exact chain_step x h rq rv r hr p
    simp only [e1, e2]

lemma chain_hyb {c0 : ℝ} (h : x.Standing c0) (r : Fin x.m) (hr : (r : ℕ) + 1 < x.m) :
    hyb x .h14 r = hyb x .h0 ⟨(r : ℕ) + 1, hr⟩ := by
  unfold hyb
  rw [Finset.sum_congr rfl fun rq _ => chain_att x h rq r hr x.N]

end TightPQRepetition.Main.Dev.T51H
end

section
set_option autoImplicit false

/-! After the last round, `H₁,₄` succeeds exactly with probability `hmAccept`. -/

namespace TightPQRepetition.Main.Dev.T51H

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.RedCtx
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L54
  TightPQRepetition.Main.Dev.C541
open scoped ComplexConjugate Classical ComplexOrder

variable (x : RedCtx)

/-- The indicator that the first subverifier accepts the output `o`. -/
noncomputable def ind (o : x.Out) : ℝ :=
  if x.V.verdict x.lam (toBits o.1)
      ((List.range x.m).map fun i =>
        let ans := List.ofFn fun l : Fin x.m =>
          x.E.dec x.lam (x.skOf (toBits (o.2.2.1 l))) (coordMsg 0 (toBits (o.2.2.2.2 l)))
        (x.V.query x.lam (toBits o.1) i (ans.take i), ans.getD i [])) = true
    then 1 else 0

lemma ind_nonneg (o : x.Out) : 0 ≤ ind x o := by
  unfold ind
  split_ifs <;> norm_num

lemma ind_le (o : x.Out) : ind x o ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

noncomputable def succP (p : x.Law) : ℝ := ∑ o : x.Out, p (some o) * ind x o

lemma succ_add (p q : x.Law) : succP x (p + q) = succP x p + succP x q := by
  unfold succP
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => by rw [Pi.add_apply, add_mul]

lemma succ_smul (s : ℝ) (p : x.Law) : succP x (s • p) = s * succP x p := by
  unfold succP
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

noncomputable def succL : x.Law →ₗ[ℝ] ℝ where
  toFun := succP x
  map_add' := succ_add x
  map_smul' := fun s p => by rw [succ_smul]; rfl

lemma succ_sum {ι : Type} (s : Finset ι) (f : ι → x.Law) :
    succP x (∑ i ∈ s, f i) = ∑ i ∈ s, succP x (f i) :=
  map_sum (succL x) f s

lemma succ_abort (a : ℝ) : succP x (x.abortLaw a) = 0 := by
  unfold succP RedCtx.abortLaw
  refine Finset.sum_eq_zero fun o _ => ?_
  rw [Pi.single_eq_of_ne (by simp), zero_mul]

lemma succ_single (o : x.Out) (w : ℝ) : succP x (Pi.single (some o) w) = w * ind x o := by
  unfold succP
  rw [Finset.sum_eq_single o]
  · rw [Pi.single_eq_same]
  · intro p _ hp
    rw [Pi.single_eq_of_ne (fun e => hp (Option.some.inj e)), zero_mul]
  · simp

lemma succ_Sn (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (r : ℕ) (h : r ≤ x.m)
    (F : Node x → x.Law) :
    succP x (Sn x rq rv r h F) = Sn x rq rv r h (fun n => succP x (F n)) := by
  unfold Sn
  rw [succ_smul, succ_sum]
  rfl

/-- The weight of `Π_Ver` at a node. -/
noncomputable def Gw (rv : x.RVer) (n : Node x) : ℝ :=
  ∑ w : x.Wq, if (x.otherAccepts rv w : ℤ) = (x.t' : ℤ) - 1 then ‖n.psi w‖ ^ 2 else 0

noncomputable def outOf (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x) : x.Out :=
  (rq, rv, n.acc.1, n.acc.2.1, n.acc.2.2)

section Std

variable {c0 : ℝ} (h : x.Standing c0)
include h

lemma pass_m (rv : x.RVer) (v : x.Wq → ℂ) {φ : EuclideanSpace ℂ x.RE} (hφ : Unit1 x φ)
    (n : Node x) (hv : n.psi = v) : pass x rv x.m v φ = Gw x rv n := by
  unfold pass Gw
  rw [piAcc_m, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hv]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : ∀ y : x.RE, (ap (x.piVer rv) (Phi x v φ)) (w, y)
      = (if (x.otherAccepts rv w : ℤ) = (x.t' : ℤ) - 1 then (1 : ℂ) else 0) * (v w * φ y) := by
    intro y
    show (x.piVer rv *ᵥ (Phi x v φ).ofLp) (w, y) = _
    unfold RedCtx.piVer
    rw [Matrix.mulVec_diagonal]
    rfl
  simp only [e]
  split_ifs
  · simp only [one_mul, norm_mul, mul_pow, ← Finset.mul_sum, unit_norm x hφ, mul_one]
  · simp

lemma after_last (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (r : Fin x.m)
    (hr : (r : ℕ) + 1 = x.m) (p : Path x r) :
    let n := node x rq rv r r.2.le p
    succP x (after x .h14 r rq rv n (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n)))
      = ((2 : ℝ) ^ x.rLen r)⁻¹ * ∑ a : Qubits (x.rLen r), ∑ c : Qubits (x.B.outLen r),
          Gw x rv (child x rq rv r n a c) * ind x (outOf x rq rv (child x rq rv r n a c)) := by
  intro n
  rw [after14 x h rq rv r p, Finset.mul_sum]
  rw [succ_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [succ_sum]
  simp only [succ_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hnot : ¬ (r : ℕ) + 1 < x.m := by omega
  simp only [dif_neg hnot, succ_single]
  rw [Finset.sum_eq_single (msgB x rq r n a)]
  swap
  · intro b _ hb
    have hb' : b ≠ msgB x rq r (node x rq rv r r.2.le p) a := hb
    simp only [if_neg hb']
    have : RedCtx.weight (0 : Matrix x.Tp x.Tp ℂ) = 0 := by simp [RedCtx.weight]
    rw [this, zero_mul]
  swap
  · simp
  have hb' : msgB x rq r n a = msgB x rq r (node x rq rv r r.2.le p) a := rfl
  simp only [if_pos hb']
  rw [weight_smul, weight_rk, norm_emb]
  have hp := pass_m x h rv (child x rq rv r n a c).psi (zeta_unit x h r a)
    (child x rq rv r n a c) rfl
  unfold pass at hp
  rw [hr, hp]
  rw [mul_assoc]
  rfl

lemma Sn_last (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (r : Fin x.m)
    (hr : (r : ℕ) + 1 = x.m) (F : Node x → ℝ) :
    Sn x rq rv x.m le_rfl F
      = Sn x rq rv r r.2.le (fun n => ((2 : ℝ) ^ x.rLen r)⁻¹ *
          ∑ a : Qubits (x.rLen r), ∑ c : Qubits (x.B.outLen r), F (child x rq rv r n a c)) := by
  have : ∀ (k : ℕ) (hk : k ≤ x.m), k = (r : ℕ) + 1 →
      Sn x rq rv k hk F = Sn x rq rv ((r : ℕ) + 1) r.2 F := by
    rintro k hk rfl
    rfl
  rw [this x.m le_rfl hr.symm, Sn_succ]
  rfl

lemma att_last_succ (rq : Qubits (x.V.coins x.lam)) (r : Fin x.m) (hr : (r : ℕ) + 1 = x.m)
    (s : ℕ) :
    succP x (att x .h14 r rq (s + 1))
      = ((Fintype.card x.RVer : ℝ))⁻¹ * ∑ rv : x.RVer,
          ((1 - Sn x rq rv x.m le_rfl (Gw x rv)) * succP x (att x .h14 r rq s)
            + Sn x rq rv x.m le_rfl (fun n => Gw x rv n * ind x (outOf x rq rv n))) := by
  rw [att]
  unfold RedCtx.avgVer
  rw [succ_smul, succ_sum]
  congr 1
  refine Finset.sum_congr rfl fun rv _ => ?_
  rw [succ_add, succ_smul, succ_Sn]
  congr 1
  · congr 1
    have e : Sn x rq rv r r.2.le (fun n => RedCtx.weight
          (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x .h14 rq r n)))
        = Sn x rq rv r r.2.le (fun n => nsq x n.psi) -
          Sn x rq rv r r.2.le (fun n => pass x rv r n.psi (phiQ x rq r n)) := by
      rw [← Sn_sub]
      refine Sn_congr x rq rv _ _ _ _ fun p => ?_
      unfold rho0 phiP
      rw [if_neg (by decide)]
      exact weight_reject x h.normal rv r _ (phiQ_unit x h rq rv r p)
    rw [e, Sn_nsq x h.normal h.valid.1 rq rv r r.2.le, Sn_last x h rq rv r hr]
    congr 1
    refine Sn_congr x rq rv _ _ _ _ fun p => ?_
    rw [pass_split x h rq rv r p]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hr]
    exact pass_m x h rv _ (zeta_unit x h r a) _ rfl
  · rw [Sn_last x h rq rv r hr]
    refine Sn_congr x rq rv _ _ _ _ fun p => ?_
    exact after_last x h rq rv r hr p

end Std

/-! ### The run of the prover against the repeated verifier -/

noncomputable def parCoins (rq : Qubits (x.V.coins x.lam)) (a : x.Rr) (rv : x.RVer) : Bits :=
  (toBits rq ++ catL (rf x) a) ++ catL (fun _ : Fin (x.k' - 1) => x.hat.coins x.lam) rv

lemma hat_coins : x.hat.coins x.lam = x.V.coins x.lam + cc x := by
  show x.V.coins x.lam + blocksBefore x.E x.V x.lam (x.V.rounds x.lam) = _
  rw [← chain_eq x]
  rfl

lemma block0_length (rq : Qubits (x.V.coins x.lam)) (a : x.Rr) :
    (toBits rq ++ catL (rf x) a).length = x.hat.coins x.lam := by
  rw [List.length_append, length_catL, hat_coins]
  simp [toBits, cc, rf]

lemma coord_zero (rq : Qubits (x.V.coins x.lam)) (a : x.Rr) (rv : x.RVer) :
    coordCoins (x.hat.coins x.lam) 0 (parCoins x rq a rv) = toBits rq ++ catL (rf x) a := by
  unfold coordCoins parCoins
  rw [zero_mul, List.drop_zero, List.take_left' (block0_length x rq a)]

lemma coord_succ (rq : Qubits (x.V.coins x.lam)) (a : x.Rr) (rv : x.RVer) (i : Fin (x.k' - 1)) :
    coordCoins (x.hat.coins x.lam) ((i : ℕ) + 1) (parCoins x rq a rv) = toBits (rv i) := by
  unfold coordCoins parCoins
  have e : ((i : ℕ) + 1) * x.hat.coins x.lam
      = (toBits rq ++ catL (rf x) a).length + (i : ℕ) * x.hat.coins x.lam := by
    rw [block0_length]
    ring
  rw [e, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left]
  have h := catL_slice (fun _ : Fin (x.k' - 1) => x.hat.coins x.lam) rv i
  have o : offs (fun _ : Fin (x.k' - 1) => x.hat.coins x.lam) i
      = (i : ℕ) * x.hat.coins x.lam := by
    unfold offs
    rw [List.ofFn_const, List.take_replicate, List.sum_replicate, smul_eq_mul,
      Nat.min_eq_left i.2.le]
  rw [o] at h
  exact h

lemma query_coords (rq : Qubits (x.V.coins x.lam)) (a : x.Rr) :
    hatQueryCoins x.V x.lam (toBits rq ++ catL (rf x) a) = toBits rq ∧
      hatBlocks x.V x.lam (toBits rq ++ catL (rf x) a) = catL (rf x) a := by
  have h : (toBits rq).length = x.V.coins x.lam := by simp [toBits]
  exact ⟨List.take_left' h, List.drop_left' h⟩

lemma blockAt_catL (a : x.Rr) (l : Fin x.m) :
    blockAt x.E x.V x.lam l (catL (rf x) a) = toBits (a l) := by
  have := blockAt_cat x a l
  rwa [toBits_catE] at this

lemma map_range_dif {β : Type} (m : ℕ) (f : Fin m → β) (d : β) (r : ℕ) (h : r ≤ m) :
    (List.range r).map (fun i => if hi : i < m then f ⟨i, hi⟩ else d)
      = List.ofFn (fun i : Fin r => f ⟨i, lt_of_lt_of_le i.2 h⟩) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.map_append, ih (Nat.le_of_succ_le h), List.ofFn_succ',
      List.concat_eq_append, List.map_cons, List.map_nil, dif_pos (show r < m from h)]
    rfl

/-- The state of the run after `r` rounds. -/
structure Matches (rq : Qubits (x.V.coins x.lam)) (a : x.Rr) (rv : x.RVer) (c : x.Zs)
    (r : ℕ) (n : Node x) (st : RunState x.B.n) : Prop where
  ket : st.ket = WithLp.toLp 2 n.psi
  answers : st.answers = (List.range r).map (fun i =>
    if h : i < x.m then toBits (c ⟨i, h⟩) else [])
  len : st.hist.length = r
  query : ∀ (i : ℕ) (hi : i < r) (hm : i < x.m) (w : x.Wq),
    (∀ (l : Fin x.m), (l : ℕ) < i → x.zAt w l = toBits (c l)) →
    (st.hist.map Prod.fst).getD i [] =
      x.fullQuery rv ((st.hist.map Prod.fst).getD i [] |> unpack |>.headD []) i w
  head : ∀ (i : ℕ), i < r → ∀ (hm : i < x.m),
    ((st.hist.map Prod.fst).getD i [] |> unpack |>.headD []) = toBits (n.acc.2.1 ⟨i, hm⟩)
  ans : n.ans = (List.range r).map (fun i =>
    if h : i < x.m then
      x.E.dec x.lam (x.skOf (toBits (a ⟨i, h⟩))) (coordMsg 0 (toBits (c ⟨i, h⟩))) else [])
  sk : ∀ (i : ℕ) (hm : i < x.m), r = i + 1 → n.sk = x.skOf (toBits (a ⟨i, hm⟩))
  acc : ∀ l : Fin x.m, (l : ℕ) < r → n.acc.1 l = a l ∧ n.acc.2.2 l = c l
  supp : ∀ w, n.psi w ≠ 0 → ∀ l : Fin x.m, (l : ℕ) < r → x.zAt w l = toBits (c l)

def pathOf (a : x.Rr) (c : x.Zs) (r : ℕ) (h : r ≤ x.m) : Path x r :=
  fun i => (a ⟨i, lt_of_lt_of_le i.2 h⟩, c ⟨i, lt_of_lt_of_le i.2 h⟩)

noncomputable def nodeOf (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (a : x.Rr) (c : x.Zs)
    (r : ℕ) (h : r ≤ x.m) : Node x :=
  node x rq rv r h (pathOf x a c r h)

lemma nodeOf_succ (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (a : x.Rr) (c : x.Zs)
    (r : ℕ) (h : r + 1 ≤ x.m) :
    nodeOf x rq rv a c (r + 1) h
      = child x rq rv ⟨r, h⟩ (nodeOf x rq rv a c r (Nat.le_of_succ_le h)) (a ⟨r, h⟩)
          (c ⟨r, h⟩) := rfl

noncomputable def cl (c : x.Zs) (r : ℕ) : List Bits :=
  (List.range r).map (fun i => if h : i < x.m then toBits (c ⟨i, h⟩) else [])

lemma cl_succ (c : x.Zs) (r : ℕ) (h : r < x.m) :
    cl x c (r + 1) = cl x c r ++ [toBits (c ⟨r, h⟩)] := by
  unfold cl
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, dif_pos h]

lemma getLast_view (u : Bits) (hist : List (Bits × Bits)) (q : Bits) :
    (unpack (pack (controllerView u hist ++ [q]))).getLastD [] = q := by
  rw [unpack_pack, List.getLastD_eq_getLast?, List.getLast?_append]
  rfl

lemma getLast_view' (u : Bits) (hist : List (Bits × Bits)) (q c : Bits) :
    (unpack (pack (controllerView u (hist ++ [(q, c)])))).getLastD [] = c := by
  have : controllerView u (hist ++ [(q, c)]) = (controllerView u hist ++ [q]) ++ [c] := by
    simp [controllerView, flattenPairs, List.flatMap_append]
  rw [this, unpack_pack, List.getLastD_eq_getLast?, List.getLast?_append]
  rfl

lemma hat_query_zero {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (a : x.Rr)
    (rv : x.RVer) (c : x.Zs) (r : ℕ) (hr : r < x.m) (n : Node x)
    (hans : n.ans = (List.range r).map (fun i =>
      if h : i < x.m then
        x.E.dec x.lam (x.skOf (toBits (a ⟨i, h⟩))) (coordMsg 0 (toBits (c ⟨i, h⟩))) else []))
    (hsk : ∀ (i : ℕ) (hm : i < x.m), r = i + 1 → n.sk = x.skOf (toBits (a ⟨i, hm⟩)))
    (hsk0 : r ≠ 0 → n.sk.length = x.E.skLen x.lam) :
    x.hat.query x.lam (toBits rq ++ catL (rf x) a) r (coordAnswers 0 (cl x c r))
      = toBits (msgB x rq ⟨r, hr⟩ n (a ⟨r, hr⟩)) := by
  have hlen : (hatMessage x.E x.V x.lam r (toBits (a ⟨r, hr⟩)) (qr x rq r n) n.sk).length
      = x.eLen r := by
    have hs : r = 0 ∨ n.sk.length = x.E.skLen x.lam := by
      by_cases h0 : r = 0
      · exact Or.inl h0
      · exact Or.inr (hsk0 h0)
    have := msgAt_length x h.scheme h.verifier ⟨r, hr⟩ (qr x rq r n) n.sk
      (h.verifier.2.2.2.1 _ _ _ _) hs (Function.update (fun _ _ => false) ⟨r, hr⟩ (a ⟨r, hr⟩))
      ⟨r, hr⟩
    simpa [RedCtx.msgAt] using this
  have e : toBits (msgB x rq ⟨r, hr⟩ n (a ⟨r, hr⟩))
      = hatMessage x.E x.V x.lam r (toBits (a ⟨r, hr⟩)) (qr x rq r n) n.sk :=
    Dev.L56.toBits_ofBits _ _ hlen
  rw [e]
  have key : ∀ j, j < x.m → (hatKeys x.E x.V x.lam (toBits rq ++ catL (rf x) a) j).2
      = if h : j < x.m then x.skOf (toBits (a ⟨j, h⟩)) else [] := by
    intro j hj
    unfold hatKeys RedCtx.skOf
    rw [dif_pos hj, (query_coords x rq a).2, blockAt_catL x a ⟨j, hj⟩]
  have plain : plainAnswers x.E x.V x.lam (toBits rq ++ catL (rf x) a)
      (coordAnswers 0 (cl x c r)) = n.ans := by
    have hrm : r ≤ x.m := hr.le
    rw [hans]
    unfold plainAnswers coordAnswers cl
    rw [map_range_dif x.m (fun i => toBits (c i)) [] r hrm,
      map_range_dif x.m (fun i => x.E.dec x.lam (x.skOf (toBits (a i)))
        (coordMsg 0 (toBits (c i)))) [] r hrm]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < r := by simpa using h2
    have him : i < x.m := lt_of_lt_of_le hi hrm
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add]
    rw [key i him, dif_pos him]
  show hatMessage x.E x.V x.lam r
      (blockAt x.E x.V x.lam r (hatBlocks x.V x.lam (toBits rq ++ catL (rf x) a)))
      (x.V.query x.lam (hatQueryCoins x.V x.lam (toBits rq ++ catL (rf x) a)) r
        (plainAnswers x.E x.V x.lam (toBits rq ++ catL (rf x) a) (coordAnswers 0 (cl x c r))))
      (hatKeys x.E x.V x.lam (toBits rq ++ catL (rf x) a) (r - 1)).2 = _
  rw [plain, (query_coords x rq a).1, (query_coords x rq a).2, blockAt_catL x a ⟨r, hr⟩]
  by_cases h0 : r = 0
  · unfold hatMessage qr
    rw [if_pos h0, if_pos h0]
  · have h1 : r - 1 < x.m := by omega
    rw [key _ h1, dif_pos h1, hsk (r - 1) h1 (by omega)]
    rfl

lemma ofFn_k {β : Type} (k : ℕ) (hk : 1 ≤ k) (f : Fin k → β) :
    List.ofFn f = f ⟨0, hk⟩ :: List.ofFn (fun i : Fin (k - 1) => f ⟨(i : ℕ) + 1, by omega⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [List.ofFn_succ]
  rfl

lemma run_matches {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (a : x.Rr)
    (rv : x.RVer) (c : x.Zs) (r : ℕ) (hr : r ≤ x.m) :
    Matches x rq a rv c r (nodeOf x rq rv a c r hr)
      (x.B.run (x.par.query x.lam (parCoins x rq a rv)) [] (cl x c r)) := by
  induction r with
  | zero =>
    refine ⟨rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _), rfl, fun i _ hi => absurd hi (by omega),
      fun l hl => absurd hl (Nat.not_lt_zero _), fun _ _ l hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ r ih =>
    have hr' : r < x.m := hr
    have M := ih (Nat.le_of_succ_le hr)
    set n := nodeOf x rq rv a c r (Nat.le_of_succ_le hr) with hn
    set st := x.B.run (x.par.query x.lam (parCoins x rq a rv)) [] (cl x c r) with hst
    have hrun : x.B.run (x.par.query x.lam (parCoins x rq a rv)) [] (cl x c (r + 1))
        = x.B.runStep (x.par.query x.lam (parCoins x rq a rv)) [] st (toBits (c ⟨r, hr'⟩)) := by
      rw [cl_succ x c r hr', hst]
      unfold Strategy.run
      rw [List.foldl_append]
      rfl
    set q := x.par.query x.lam (parCoins x rq a rv) r st.answers with hq
    have hsk0 : r ≠ 0 → n.sk.length = x.E.skLen x.lam := fun h0 =>
      node_sk x h.scheme rq rv r _ _ h0
    set msg := msgB x rq ⟨r, hr'⟩ n (a ⟨r, hr'⟩) with hmsg
    have hq' : q = pack (toBits msg :: List.ofFn fun i : Fin (x.k' - 1) =>
        x.hat.query x.lam (toBits (rv i)) r (coordAnswers ((i : ℕ) + 1) (cl x c r))) := by
      have hans : st.answers = cl x c r := M.answers
      rw [hq, hans]
      show pack (List.ofFn fun i : Fin x.k' => x.hat.query x.lam
        (coordCoins (x.hat.coins x.lam) i (parCoins x rq a rv)) r
        (coordAnswers i (cl x c r))) = _
      rw [ofFn_k x.k' h.one_le]
      congr 2
      · rw [coord_zero]
        exact hat_query_zero x h rq a rv c r hr' n M.ans M.sk hsk0
      · refine congrArg List.ofFn (funext fun i => ?_)
        rw [coord_succ]
    have hfull : ∀ w : x.Wq, (∀ (l : Fin x.m), (l : ℕ) < r → x.zAt w l = toBits (c l)) →
        q = x.fullQuery rv (toBits msg) r w := by
      intro w hw
      rw [hq']
      unfold RedCtx.fullQuery RedCtx.internalMsg
      congr 2
      refine congrArg List.ofFn (funext fun i => ?_)
      congr 1
      unfold coordAnswers cl
      rw [List.map_map]
      refine List.map_congr_left fun l hl => ?_
      have hl' : l < r := List.mem_range.1 hl
      have hlm : l < x.m := lt_trans hl' hr'
      simp only [Function.comp, dif_pos hlm]
      rw [hw ⟨l, hlm⟩ hl']
    have hhead : (unpack q).headD [] = toBits msg := by
      rw [hq', unpack_pack]
      rfl
    have hcore : x.B.toCore st.hist.length (pack (controllerView [] st.hist ++
        [x.par.query x.lam (parCoins x rq a rv) st.hist.length st.answers])) = q := by
      rw [h.normal.2.2.1, getLast_view, M.len]
    have hst' : x.B.run (x.par.query x.lam (parCoins x rq a rv)) [] (cl x c (r + 1))
        = ⟨act (outcomeProj (x.B.stepAt r).outW (toBits (c ⟨r, hr'⟩)) * (x.B.stepAt r).op q) st.ket,
            st.hist ++ [(q, toBits (c ⟨r, hr'⟩))], st.answers ++ [toBits (c ⟨r, hr'⟩)]⟩ := by
      rw [hrun]
      unfold Strategy.runStep
      simp only [hcore]
      rw [h.normal.2.2.2.1, getLast_view', M.len]
    have hnode : nodeOf x rq rv a c (r + 1) hr
        = child x rq rv ⟨r, hr'⟩ n (a ⟨r, hr'⟩) (c ⟨r, hr'⟩) := nodeOf_succ x rq rv a c r hr
    have hpsi : (child x rq rv ⟨r, hr'⟩ n (a ⟨r, hr'⟩) (c ⟨r, hr'⟩)).psi
        = (outcomeProj (x.B.stepAt r).outW (toBits (c ⟨r, hr'⟩)) * (x.B.stepAt r).op q) *ᵥ n.psi := by
      funext w
      rw [← Matrix.mulVec_mulVec]
      unfold outcomeProj
      rw [Matrix.mulVec_diagonal]
      show (if x.zAt w r = toBits (c ⟨r, hr'⟩) then
          (Kb x rv ⟨r, hr'⟩ (toBits msg) *ᵥ n.psi) w else 0)
        = (if (x.B.stepAt r).outW.map w = toBits (c ⟨r, hr'⟩) then 1 else 0)
          * ((x.B.stepAt r).op q *ᵥ n.psi) w
      have e : (Kb x rv ⟨r, hr'⟩ (toBits msg) *ᵥ n.psi) w
          = ((x.B.stepAt r).op q *ᵥ n.psi) w := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        show (x.B.stepAt r).op (x.fullQuery rv (toBits msg) r w') w w' * n.psi w'
          = (x.B.stepAt r).op q w w' * n.psi w'
        by_cases hz : n.psi w' = 0
        · rw [hz, mul_zero, mul_zero]
        · rw [hfull w' (M.supp w' hz)]
      rw [e]
      unfold RedCtx.zAt
      split_ifs <;> simp
    rw [hnode, hst']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show act _ st.ket = _
      rw [M.ket]
      unfold act
      rw [hpsi]
    · show st.answers ++ [toBits (c ⟨r, hr'⟩)] = cl x c (r + 1)
      rw [cl_succ x c r hr', M.answers]
      rfl
    · show (st.hist ++ [(q, toBits (c ⟨r, hr'⟩))]).length = r + 1
      rw [List.length_append, M.len]
      rfl
    · intro i hi hm w hw
      show ((st.hist ++ [(q, toBits (c ⟨r, hr'⟩))]).map Prod.fst).getD i [] = _
      rw [List.map_append]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · have hlen : i < (st.hist.map Prod.fst).length := by rw [List.length_map, M.len]; exact hi'
        rw [List.getD_append _ _ _ _ hlen]
        exact M.query i hi' hm w hw
      · have hlen : (st.hist.map Prod.fst).length = i := by rw [List.length_map, M.len]
        rw [List.getD_append_right _ _ _ _ (le_of_eq hlen), hlen, Nat.sub_self]
        show q = x.fullQuery rv ((unpack q).headD []) i w
        rw [hhead]
        exact hfull w hw
    · intro i hi hm
      show ((unpack (((st.hist ++ [(q, toBits (c ⟨r, hr'⟩))]).map Prod.fst).getD i [])).headD [])
        = toBits ((child x rq rv ⟨r, hr'⟩ n (a ⟨r, hr'⟩) (c ⟨r, hr'⟩)).acc.2.1 ⟨i, hm⟩)
      rw [List.map_append]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
      · have hlen : i < (st.hist.map Prod.fst).length := by rw [List.length_map, M.len]; exact hi'
        have hne : (⟨i, hm⟩ : Fin x.m) ≠ ⟨r, hr'⟩ := fun e => by
          have := congrArg Fin.val e
          simp only at this
          omega
        rw [List.getD_append _ _ _ _ hlen]
        show _ = toBits (Function.update n.acc.2.1 ⟨r, hr'⟩ msg ⟨i, hm⟩)
        rw [Function.update_of_ne hne]
        exact M.head i hi' hm
      · subst hi'
        have hlen : (st.hist.map Prod.fst).length = i := by rw [List.length_map, M.len]
        rw [List.getD_append_right _ _ _ _ (le_of_eq hlen), hlen, Nat.sub_self]
        show (unpack q).headD [] = toBits (Function.update n.acc.2.1 ⟨i, hr'⟩ msg ⟨i, hm⟩)
        rw [Function.update_self, hhead]
    · show n.ans ++ [x.E.dec x.lam (x.skOf (toBits (a ⟨r, hr'⟩)))
          (coordMsg 0 (toBits (c ⟨r, hr'⟩)))] = _
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, dif_pos hr', M.ans]
    · intro i hm hi
      have : i = r := by omega
      subst this
      rfl
    · intro l hl
      show Function.update n.acc.1 ⟨r, hr'⟩ (a ⟨r, hr'⟩) l = a l ∧
        Function.update n.acc.2.2 ⟨r, hr'⟩ (c ⟨r, hr'⟩) l = c l
      by_cases e : l = ⟨r, hr'⟩
      · subst e
        simp only [Function.update_self, and_self]
      · have hlr : (l : ℕ) < r := by
          have : (l : ℕ) ≠ r := fun e' => e (Fin.ext e')
          omega
        rw [Function.update_of_ne e, Function.update_of_ne e]
        exact M.acc l hlr
    · intro w hw l hl
      change (if x.zAt w r = toBits (c ⟨r, hr'⟩) then
        (Kb x rv ⟨r, hr'⟩ (toBits msg) *ᵥ n.psi) w else 0) ≠ 0 at hw
      split_ifs at hw with hz
      swap
      · exact absurd rfl hw
      by_cases e : l = ⟨r, hr'⟩
      · subst e
        exact hz
      have hlr : (l : ℕ) < r := by
        have : (l : ℕ) ≠ r := fun e' => e (Fin.ext e')
        omega
      obtain ⟨w', _, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have h1 : Kb x rv ⟨r, hr'⟩ (toBits msg) w w' ≠ 0 := left_ne_zero_of_mul hw'
      have h2 : n.psi w' ≠ 0 := right_ne_zero_of_mul hw'
      rw [op_keeps x h.normal l ⟨r, hr'⟩ e _ w w' h1]
      exact M.supp w' h2 l hlr

/-- The run with all `m` rounds. -/
noncomputable def fin_run (rq : Qubits (x.V.coins x.lam)) (a : x.Rr) (rv : x.RVer) (c : x.Zs) :
    RunState x.B.n :=
  x.B.run (x.par.query x.lam (parCoins x rq a rv)) [] (cl x c x.m)

lemma cl_eq (c : x.Zs) : cl x c x.m = List.ofFn (fun i : Fin x.m => toBits (c i)) :=
  map_range_dif x.m (fun i => toBits (c i)) [] x.m le_rfl

lemma outcomeList_eq (c : x.Zs) : x.B.outcomeList (m := x.m) c = cl x c x.m :=
  (cl_eq x c).symm

section Final

variable {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (a : x.Rr)
  (rv : x.RVer) (c : x.Zs)
include h

lemma fin_matches : Matches x rq a rv c x.m (nodeOf x rq rv a c x.m le_rfl)
    (fin_run x rq a rv c) :=
  run_matches x h rq a rv c x.m le_rfl

lemma transcript_eq : transcriptOf (fin_run x rq a rv c)
    = ((fin_run x rq a rv c).hist.map Prod.fst).zip (cl x c x.m) := by
  unfold transcriptOf
  rw [show (fin_run x rq a rv c).answers = cl x c x.m from (fin_matches x h rq a rv c).answers]

lemma transcript_coord (w : x.Wq)
    (hw : ∀ l : Fin x.m, x.zAt w l = toBits (c l)) (i : Fin (x.k' - 1)) :
    coordTranscript ((i : ℕ) + 1) (transcriptOf (fin_run x rq a rv c))
      = x.internalTranscript rv i w := by
  have M := fin_matches x h rq a rv c
  rw [transcript_eq x h]
  unfold coordTranscript RedCtx.internalTranscript
  have hl : ((fin_run x rq a rv c).hist.map Prod.fst).length = x.m := by
    rw [List.length_map]; exact M.len
  refine List.ext_getElem (by simp [hl, cl]) fun l h1 h2 => ?_
  have hlm : l < x.m := by simpa using h2
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
  have hq := M.query l hlm hlm w (fun l' _ => hw l')
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hlm), List.getElem_map] at hq
  have hc : (cl x c x.m)[l]'(by simpa [cl] using hlm) = toBits (c ⟨l, hlm⟩) := by
    simp only [cl_eq, List.getElem_ofFn]
  rw [hc]
  refine Prod.ext ?_ ?_
  · show coordMsg ((i : ℕ) + 1) (((fin_run x rq a rv c).hist[l]'_).1) = _
    rw [hq]
    unfold coordMsg RedCtx.fullQuery
    rw [unpack_pack, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · show coordMsg ((i : ℕ) + 1) (toBits (c ⟨l, hlm⟩)) = coordMsg ((i : ℕ) + 1) (x.zAt w l)
    rw [hw ⟨l, hlm⟩]

lemma acceptCount_eq (w : x.Wq) (hw : ∀ l : Fin x.m, x.zAt w l = toBits (c l)) :
    x.hat.acceptCount x.lam (List.range x.k').tail (parCoins x rq a rv)
      (transcriptOf (fin_run x rq a rv c)) = x.otherAccepts rv w := by
  have e : (List.range x.k').tail = (List.finRange (x.k' - 1)).map (fun i : Fin (x.k' - 1) => i.val + 1) := by
    obtain ⟨n, hn⟩ : ∃ n, x.k' = n + 1 := ⟨x.k' - 1, by have := h.one_le; omega⟩
    rw [hn, Nat.add_sub_cancel, List.range_succ_eq_map, List.tail_cons]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  unfold Verifier.acceptCount RedCtx.otherAccepts
  rw [e, List.countP_map]
  refine List.countP_congr fun i _ => ?_
  simp only [Function.comp, Verifier.coordVerdict]
  rw [coord_succ, transcript_coord x h rq a rv c w hw]

lemma coordVerdict_eq :
    (x.hat.coordVerdict x.lam 0 (parCoins x rq a rv) (transcriptOf (fin_run x rq a rv c)) = true)
      ↔ x.V.verdict x.lam (toBits rq)
          ((List.range x.m).map fun i =>
            let ans := List.ofFn fun l : Fin x.m =>
              x.E.dec x.lam (x.skOf (toBits (a l))) (coordMsg 0 (toBits (c l)))
            (x.V.query x.lam (toBits rq) i (ans.take i), ans.getD i [])) = true := by
  have M := fin_matches x h rq a rv c
  set τ := transcriptOf (fin_run x rq a rv c) with hτ
  have hlen : τ.length = x.m := by
    rw [hτ, transcript_eq x h, List.length_zip, List.length_map]
    have : (fin_run x rq a rv c).hist.length = x.m := M.len
    rw [this]
    simp [cl]
  have hsnd : (coordTranscript 0 τ).map Prod.snd = coordAnswers 0 (cl x c x.m) := by
    unfold coordTranscript coordAnswers
    rw [hτ, transcript_eq x h, List.map_map]
    have hl : (cl x c x.m).length ≤ ((fin_run x rq a rv c).hist.map Prod.fst).length := by
      have : (fin_run x rq a rv c).hist.length = x.m := M.len
      rw [List.length_map, this]
      simp [cl]
    conv_rhs => rw [← List.map_snd_zip hl]
    rw [List.map_map]
    rfl
  have plain : plainAnswers x.E x.V x.lam (toBits rq ++ catL (rf x) a)
      ((coordTranscript 0 τ).map Prod.snd)
      = List.ofFn fun l : Fin x.m =>
          x.E.dec x.lam (x.skOf (toBits (a l))) (coordMsg 0 (toBits (c l))) := by
    rw [hsnd, cl_eq]
    unfold plainAnswers coordAnswers
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have him : i < x.m := by simpa using h2
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn]
    have e1 : (hatKeys x.E x.V x.lam (toBits rq ++ catL (rf x) a) i).2
        = x.skOf (toBits (a ⟨i, him⟩)) := by
      unfold hatKeys RedCtx.skOf
      rw [(query_coords x rq a).2, blockAt_catL x a ⟨i, him⟩]
    rw [e1]
  unfold Verifier.coordVerdict
  rw [coord_zero]
  show x.V.verdict x.lam (hatQueryCoins x.V x.lam (toBits rq ++ catL (rf x) a))
      ((List.range (coordTranscript 0 τ).length).map fun i =>
        (x.V.query x.lam (hatQueryCoins x.V x.lam (toBits rq ++ catL (rf x) a)) i
            ((plainAnswers x.E x.V x.lam (toBits rq ++ catL (rf x) a)
              ((coordTranscript 0 τ).map Prod.snd)).take i),
          (plainAnswers x.E x.V x.lam (toBits rq ++ catL (rf x) a)
            ((coordTranscript 0 τ).map Prod.snd)).getD i [])) = true ↔ _
  have hl0 : (coordTranscript 0 τ).length = x.m := by
    unfold coordTranscript
    rw [List.length_map, hlen]
  rw [plain, (query_coords x rq a).1, hl0]

lemma outOf_nodeOf : outOf x rq rv (nodeOf x rq rv a c x.m le_rfl)
    = (rq, rv, a, (nodeOf x rq rv a c x.m le_rfl).acc.2.1, c) := by
  have M := fin_matches x h rq a rv c
  have e1 : (nodeOf x rq rv a c x.m le_rfl).acc.1 = a := funext fun l => (M.acc l l.2).1
  have e2 : (nodeOf x rq rv a c x.m le_rfl).acc.2.2 = c := funext fun l => (M.acc l l.2).2
  unfold outOf
  rw [e1, e2]

/-- The summand of the event probability, as the weight of `Π_Ver` at the node. -/
lemma event_hit :
    (if (x.hat.acceptCount x.lam (List.range x.k').tail (parCoins x rq a rv)
          (transcriptOf (fin_run x rq a rv c)) : ℤ) = (x.t' : ℤ) - 1
      then ‖(fin_run x rq a rv c).ket‖ ^ 2 else 0)
      = Gw x rv (nodeOf x rq rv a c x.m le_rfl) := by
  have M := fin_matches x h rq a rv c
  set n := nodeOf x rq rv a c x.m le_rfl with hn
  rw [M.ket, ← nsq_eq]
  have key : ∀ w, n.psi w ≠ 0 → x.hat.acceptCount x.lam (List.range x.k').tail
      (parCoins x rq a rv) (transcriptOf (fin_run x rq a rv c)) = x.otherAccepts rv w :=
    fun w hw => acceptCount_eq x h rq a rv c w fun l => M.supp w hw l l.2
  unfold Gw nsq
  split_ifs with hc
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : n.psi w = 0
    · simp [hw]
    · rw [key w hw] at hc
      rw [if_pos hc]
  · symm
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : n.psi w = 0
    · simp [hw]
    · rw [key w hw] at hc
      rw [if_neg hc]

lemma event_win :
    (if (x.hat.acceptCount x.lam (List.range x.k').tail (parCoins x rq a rv)
          (transcriptOf (fin_run x rq a rv c)) : ℤ) = (x.t' : ℤ) - 1 ∧
        x.hat.coordVerdict x.lam 0 (parCoins x rq a rv)
          (transcriptOf (fin_run x rq a rv c)) = true
      then ‖(fin_run x rq a rv c).ket‖ ^ 2 else 0)
      = Gw x rv (nodeOf x rq rv a c x.m le_rfl)
          * ind x (outOf x rq rv (nodeOf x rq rv a c x.m le_rfl)) := by
  rw [← event_hit x h rq a rv c, outOf_nodeOf x h rq a rv c]
  unfold ind
  simp only [coordVerdict_eq x h rq a rv c, ite_and]
  split_ifs <;> simp

end Final

/-! ### The averages -/

lemma Sn_all (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (F : Node x → ℝ) :
    Sn x rq rv x.m le_rfl F
      = ((2 : ℝ) ^ cc x)⁻¹ * ∑ a : x.Rr, ∑ c : x.Zs, F (nodeOf x rq rv a c x.m le_rfl) := by
  unfold Sn wt
  rw [smul_eq_mul]
  congr 1
  · rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  · rw [← (Equiv.arrowProdEquivProdArrow (Fin x.m) (fun i => Qubits (x.rLen i))
      (fun i => Qubits (x.B.outLen i))).symm.sum_comp, Fintype.sum_prod_type]
    rfl

set_option maxHeartbeats 1000000 in
/-- The probability of an event of the repeated protocol, conditionally on `r_Query,1 = rq`. -/
lemma cond_event {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam))
    (Ev : Bits → List (Bits × Bits) → Prop) (F : x.RVer → Node x → ℝ)
    (hF : ∀ (a : x.Rr) (rv : x.RVer) (c : x.Zs),
      (if Ev (parCoins x rq a rv) (transcriptOf (fin_run x rq a rv c))
        then ‖(fin_run x rq a rv c).ket‖ ^ 2 else 0) = F rv (nodeOf x rq rv a c x.m le_rfl)) :
    (2 : ℝ) ^ x.V.coins x.lam * x.B.eventProb x.par x.lam (fun r τ =>
        hatQueryCoins x.V x.lam r = toBits rq ∧ Ev r τ)
      = ((Fintype.card x.RVer : ℝ))⁻¹ * ∑ rv : x.RVer, Sn x rq rv x.m le_rfl (F rv) := by
  classical
  set H := x.hat.coins x.lam with hH
  set K := ∑ _i : Fin (x.k' - 1), H with hK
  have hpar : x.par.coins x.lam = x.V.coins x.lam + cc x + K := by
    show x.k' * H = _
    rw [← hat_coins, hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨n, hn⟩ : ∃ n, x.k' = n + 1 := ⟨x.k' - 1, by have := h.one_le; omega⟩
    rw [hn, Nat.add_sub_cancel]
    ring
  unfold Strategy.eventProb
  rw [h.normal.1]
  have h0 : ∀ g : Bits → ℝ, avgCoins 0 g = g [] := by
    intro g
    unfold avgCoins
    rw [pow_zero, inv_one, one_mul, Fintype.sum_unique]
    rfl
  simp only [h0]
  set G : Bits → ℝ := fun r => ∑ f : x.B.Outcomes (x.par.rounds x.lam),
    if hatQueryCoins x.V x.lam r = toBits rq ∧
        Ev r (transcriptOf (x.B.runAgainst x.par x.lam r [] (x.B.outcomeList f))) then
      ‖(x.B.runAgainst x.par x.lam r [] (x.B.outcomeList f)).ket‖ ^ 2 else 0 with hG
  refine Eq.trans (b := (2 : ℝ) ^ x.V.coins x.lam * avgCoins (x.par.coins x.lam) G) ?_ ?_
  · congr 2
    funext r
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> rfl
  rw [hpar, avgCoins_append, avgCoins_append]
  set g : Bits → ℝ := fun u => avgCoins (cc x) fun v => avgCoins K fun w => G (u ++ v ++ w)
    with hg
  have hzero : ∀ q : Qubits (x.V.coins x.lam), q ≠ rq → g (toBits q) = 0 := by
    intro q hq
    have : ∀ v w : Bits, G (toBits q ++ v ++ w) = 0 := by
      intro v w
      refine Finset.sum_eq_zero fun f _ => if_neg fun k => hq ?_
      have k1 := k.1
      rw [List.append_assoc] at k1
      unfold hatQueryCoins at k1
      rw [List.take_left' (by simp [toBits])] at k1
      exact Dev.L56.toBits_injective k1
    rw [hg]
    simp only [this, Dev.C541.avgCoins_const]
  have h1 : (2 : ℝ) ^ x.V.coins x.lam * avgCoins (x.V.coins x.lam) g = g (toBits rq) := by
    unfold avgCoins
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
      Finset.sum_eq_single rq (fun q _ hq => hzero q hq) (by simp)]
  rw [h1, hg]
  simp only
  have hcard : (Fintype.card x.RVer : ℝ) = 2 ^ K := by
    have : Fintype.card x.RVer = 2 ^ K := by
      rw [hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      change Fintype.card (Fin (x.k' - 1) → (Fin H → Bool)) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
        ← pow_mul, Nat.mul_comm]
    rw [this]
    push_cast
    rfl
  have h2 : ∀ φ : Bits → ℝ, avgCoins (cc x) φ
      = ((2 : ℝ) ^ cc x)⁻¹ * ∑ a : x.Rr, φ (catL (rf x) a) := by
    intro φ
    unfold avgCoins
    congr 1
    refine ((catE (rf x)).sum_comp (fun r => φ (toBits r))).symm.trans ?_
    exact Finset.sum_congr rfl fun a _ => by rw [toBits_catE]
  have h3 : ∀ φ : Bits → ℝ, avgCoins K φ
      = ((2 : ℝ) ^ K)⁻¹ * ∑ rv : x.RVer, φ (catL (fun _ : Fin (x.k' - 1) => H) rv) := by
    intro φ
    unfold avgCoins
    congr 1
    refine ((catE (fun _ : Fin (x.k' - 1) => H)).sum_comp (fun r => φ (toBits r))).symm.trans ?_
    exact Finset.sum_congr rfl fun rv _ => by rw [toBits_catE]
  rw [h2]
  simp only [h3]
  have hG' : ∀ (a : x.Rr) (rv : x.RVer),
      G (toBits rq ++ catL (rf x) a ++ catL (fun _ : Fin (x.k' - 1) => H) rv)
        = ∑ c : x.Zs, F rv (nodeOf x rq rv a c x.m le_rfl) := by
    intro a rv
    refine Finset.sum_congr rfl fun c _ => ?_
    have hrun : x.B.runAgainst x.par x.lam (parCoins x rq a rv) []
        (x.B.outcomeList (m := x.m) c) = fin_run x rq a rv c := by
      unfold Strategy.runAgainst fin_run
      exact congrArg (x.B.run (x.par.query x.lam (parCoins x rq a rv)) []) (outcomeList_eq x c)
    have hq : hatQueryCoins x.V x.lam (parCoins x rq a rv) = toBits rq := by
      unfold parCoins hatQueryCoins
      rw [List.append_assoc, List.take_left' (by simp [toBits])]
    rw [← hF a rv c, ← hrun]
    refine if_congr (and_iff_right hq) rfl rfl
  simp only [hG']
  simp only [Sn_all]
  rw [hcard]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma hit_avg {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) :
    ((Fintype.card x.RVer : ℝ))⁻¹ * ∑ rv : x.RVer, Sn x rq rv x.m le_rfl (Gw x rv)
      = x.hitProb (toBits rq) := by
  unfold RedCtx.hitProb
  exact (cond_event x h rq _ (fun rv => Gw x rv) fun a rv c => by convert event_hit x h rq a rv c).symm

lemma win_avg {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) :
    ((Fintype.card x.RVer : ℝ))⁻¹ * ∑ rv : x.RVer,
        Sn x rq rv x.m le_rfl (fun n => Gw x rv n * ind x (outOf x rq rv n))
      = x.winProb (toBits rq) := by
  unfold RedCtx.winProb
  exact (cond_event x h rq _ (fun rv n => Gw x rv n * ind x (outOf x rq rv n))
    fun a rv c => by convert event_win x h rq a rv c).symm

lemma att_last {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (r : Fin x.m)
    (hr : (r : ℕ) + 1 = x.m) (s : ℕ) :
    succP x (att x .h14 r rq s) = x.hmSuccess (toBits rq) s := by
  induction s with
  | zero =>
    show succP x (x.abortLaw 1) = 0
    exact succ_abort x 1
  | succ s ih =>
    rw [att_last_succ x h rq r hr, ih]
    show _ = x.winProb (toBits rq) + (1 - x.hitProb (toBits rq)) * x.hmSuccess (toBits rq) s
    rw [← hit_avg x h, ← win_avg x h]
    have hc : (Fintype.card x.RVer : ℝ) ≠ 0 := by
      have : Nonempty x.RVer := ⟨fun _ _ => false⟩
      exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
    ring

lemma succ_last {c0 : ℝ} (h : x.Standing c0) (r : Fin x.m) (hr : (r : ℕ) + 1 = x.m) :
    succP x (hyb x .h14 r) = x.hmAccept := by
  unfold hyb RedCtx.hmAccept avgCoins
  rw [succ_smul, succ_sum]
  rw [Finset.sum_congr rfl fun rq _ => att_last x h rq r hr x.N]

end TightPQRepetition.Main.Dev.T51H
end

section
set_option autoImplicit false

/-! `H₁,₁ = H₁,₂`, `H₁,₃ = H₁,₄`, and the distance of `H₁,₂` and `H₁,₃`, in every round. -/

namespace TightPQRepetition.Main.Dev.T51H

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.RedCtx
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L54
  TightPQRepetition.Main.Dev.C541
open scoped ComplexConjugate Classical ComplexOrder

variable (x : RedCtx)

lemma hyb_of_N_zero (hN : x.N = 0) (st st' : RedCtx.Stage) (r : Fin x.m) :
    hyb x st r = hyb x st' r := by
  unfold hyb
  rw [hN]
  rfl

lemma N_zero (hl : x.lam = 0) : x.N = 0 := by simp [RedCtx.N, hl]

lemma append_discard (φ : EuclideanSpace ℂ x.RE) (hφ : Unit1 x φ) (σ : Matrix x.Tp x.Tp ℂ) :
    x.appendRE (x.discardRE (RedCtx.conjOp (x.lift (x.projRE φ)) σ)) φ
      = RedCtx.conjOp (x.lift (x.projRE φ)) σ := by
  have hL : ∀ (w : x.Wq) (y : x.RE) (o : Fin 2) (M : Matrix x.Tp x.Tp ℂ) (q : x.Tp),
      (x.lift (x.projRE φ) * M) ((w, y), o) q
        = φ y * ∑ z : x.RE, conj (φ z) * M ((w, z), o) q := by
    intro w y o M q
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [RedCtx.lift, RedCtx.projRE, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single w]
    · simp only [if_true, Finset.sum_ite_eq, Finset.mem_univ]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    · intro b _ hb
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun o' _ => ?_
      simp [Ne.symm hb]
    · simp
  have hR : ∀ (M : Matrix x.Tp x.Tp ℂ) (p : x.Tp) (w : x.Wq) (y : x.RE) (o : Fin 2),
      (M * (x.lift (x.projRE φ))ᴴ) p ((w, y), o)
        = conj (φ y) * ∑ z : x.RE, M p ((w, z), o) * φ z := by
    intro M p w y o
    have h1 : (M * (x.lift (x.projRE φ))ᴴ) p ((w, y), o)
        = conj ((x.lift (x.projRE φ) * Mᴴ) ((w, y), o) p) := by
      have : M * (x.lift (x.projRE φ))ᴴ = (x.lift (x.projRE φ) * Mᴴ)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [this, conjTranspose_apply]
      rfl
    rw [h1, hL, map_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, Complex.conj_conj, conjTranspose_apply, mul_comm]
    congr 1
    exact Complex.conj_conj _
  set τ : Matrix x.WO x.WO ℂ := Matrix.of fun a b =>
    ∑ z : x.RE, ∑ z' : x.RE, conj (φ z) * σ ((a.1, z), a.2) ((b.1, z'), b.2) * φ z' with hτ
  have key : ∀ (w w' : x.Wq) (y y' : x.RE) (o o' : Fin 2),
      RedCtx.conjOp (x.lift (x.projRE φ)) σ ((w, y), o) ((w', y'), o')
        = τ (w, o) (w', o') * φ y * conj (φ y') := by
    intro w w' y y' o o'
    unfold RedCtx.conjOp
    rw [hR]
    simp only [hL, hτ, Matrix.of_apply]
    have : ∑ z' : x.RE, φ y * (∑ z : x.RE, conj (φ z) * σ ((w, z), o) ((w', z'), o')) * φ z'
        = φ y * ∑ z : x.RE, ∑ z' : x.RE, conj (φ z) * σ ((w, z), o) ((w', z'), o') * φ z' := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
      ring
    rw [this]
    ring
  have hd : x.discardRE (RedCtx.conjOp (x.lift (x.projRE φ)) σ) = τ := by
    ext ⟨w, o⟩ ⟨w', o'⟩
    simp only [RedCtx.discardRE, Matrix.of_apply, key]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [hφ, mul_one]
  rw [hd]
  ext ⟨⟨w, y⟩, o⟩ ⟨⟨w', y'⟩, o'⟩
  rw [key]
  rfl

lemma after_11_12 {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (p : Path x r) (σ : Matrix x.Tp x.Tp ℂ) :
    after x .h11 r rq rv (node x rq rv r r.2.le p) σ
      = after x .h12 r rq rv (node x rq rv r r.2.le p) σ := by
  have hφ := phiQ_unit x h rq rv r p
  have e1 : phiP x .h11 rq r (node x rq rv r r.2.le p) = phiQ x rq r (node x rq rv r r.2.le p) :=
    if_neg (by decide)
  have e2 : phiP x .h12 rq r (node x rq rv r r.2.le p) = phiQ x rq r (node x rq rv r r.2.le p) :=
    if_neg (by decide)
  unfold after
  rw [e1, e2]
  generalize node x rq rv r r.2.le p = n at hφ ⊢
  obtain ⟨φ, hq⟩ : ∃ φ, phiQ x rq r n = φ := ⟨_, rfl⟩
  rw [hq] at hφ ⊢
  dsimp only
  rw [append_discard x φ hφ]

lemma att_11_12 {c0 : ℝ} (h : x.Standing c0) (rq : Qubits (x.V.coins x.lam)) (r : Fin x.m)
    (s : ℕ) : att x .h11 r rq s = att x .h12 r rq s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [att, att, ih]
    refine congrArg x.avgVer (funext fun rv => ?_)
    have e : ∀ n, rho0 x .h11 rq r n = rho0 x .h12 rq r n := fun n => rfl
    simp only [e]
    refine congrArg₂ (fun a b : x.Law => a + b) rfl ?_
    refine Sn_congr x rq rv _ _ _ _ fun p => ?_
    exact after_11_12 x h rq rv r p _

lemma hyb_11_12 {c0 : ℝ} (h : x.Standing c0) (r : Fin x.m) : hyb x .h11 r = hyb x .h12 r := by
  unfold hyb
  rw [Finset.sum_congr rfl fun rq _ => att_11_12 x h rq r x.N]

lemma att_13_14 {c0 : ℝ} (h : x.Standing c0) (hl : 1 ≤ x.lam) (rq : Qubits (x.V.coins x.lam))
    (r : Fin x.m) (s : ℕ) : att x .h13 r rq s = att x .h14 r rq s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [att, att, ih]
    refine congrArg x.avgVer (funext fun rv => ?_)
    have e : ∀ n, rho0 x .h13 rq r n = rho0 x .h14 rq r n := fun n => rfl
    simp only [e]
    refine congrArg₂ (fun a b : x.Law => a + b) rfl ?_
    refine Sn_congr x rq rv _ _ _ _ fun p => ?_
    have e1 : phiP x .h13 rq r (node x rq rv r r.2.le p) = phiQ x rq r (node x rq rv r r.2.le p) :=
      if_neg (by decide)
    have hφ := phiQ_unit x h rq rv r p
    unfold after
    rw [e1]
    generalize node x rq rv r r.2.le p = n at hφ ⊢
    obtain ⟨φ, hq⟩ : ∃ φ, phiQ x rq r n = φ := ⟨_, rfl⟩
    rw [hq] at hφ ⊢
    have hRu := rot_unitary x c0 h hl _ _ (piAcc_proj x h.normal rv r) (projRE_proj x φ hφ)
    dsimp only
    rw [conjOp_inv x _ _ hRu]

lemma hyb_13_14 {c0 : ℝ} (h : x.Standing c0) (r : Fin x.m) : hyb x .h13 r = hyb x .h14 r := by
  by_cases hl : 1 ≤ x.lam
  · unfold hyb
    rw [Finset.sum_congr rfl fun rq _ => att_13_14 x h hl rq r x.N]
  · exact hyb_of_N_zero x (N_zero x (by omega)) _ _ r

/-! ### The test of the rotated state -/

noncomputable def beta : ℝ := 3 * (x.delta + 3 / 2 * Real.sqrt x.epsQ)

set_option maxHeartbeats 2000000 in
/-- The error of one attempt, for a unit vector on the prover's wires. -/
lemma after_bound_unit {c0 : ℝ} (h : x.Standing c0) (hl : 1 ≤ x.lam) (r : Fin x.m)
    (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x) (φ : EuclideanSpace ℂ x.RE)
    (hq : phiQ x rq r n = φ) (hφ : Unit1 x φ) (v : x.Wq → ℂ) (hv : nsq x v = 1) :
    let ρ := RedCtx.conjOp (x.lift (x.piAcc rv r)) (rk (emb x (Phi x v φ)))
    ∑ o, |after x .h12 r rq rv n ρ o - after x .h13 r rq rv n ρ o| ≤ beta x := by
  intro ρ
  obtain ⟨e1, e2⟩ := epsQ_pos x hl
  obtain ⟨d1, d2⟩ := delta_pos x c0 h hl
  have hA := piAcc_proj x h.normal rv r
  have hB := projRE_proj x φ hφ
  set PA := x.piAcc rv r with hPA
  set PB := x.projRE φ with hPB
  set ψ : EuclideanSpace ℂ x.Sp := Phi x v φ with hψdef
  have hψ : ‖ψ‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [hψdef, norm_Phi x v hφ, hv, one_pow]
  have hmem : ap PB ψ = ψ := by
    ext ⟨w, y⟩
    simp only [ap, hψdef, Phi, Matrix.mulVec, dotProduct, hPB, RedCtx.projRE, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp only [if_true]
      have : ∀ z, φ y * conj (φ z) * (v w * φ z) = v w * φ y * (φ z * conj (φ z)) :=
        fun z => by ring
      have hφ' : ∑ z : x.RE, φ z * conj (φ z) = 1 := hφ
      simp only [this, ← Finset.mul_sum, hφ', mul_one]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  set a := emb x (ap PA ψ) with ha
  have hρ : ρ = rk a := by
    simp only [ρ]
    rw [conjOp_rk, lift_emb]
  set R := x.rot PB PA with hR
  have hRu : Rᴴ * R = 1 := rot_unitary x c0 h hl _ _ hA hB
  have hRu' : R * Rᴴ = 1 := mul_eq_one_comm.1 hRu
  have hRu'' : (Rᴴ)ᴴ * Rᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hRu'
  set Pp := x.lift PB with hPp
  have hPpp := lift_proj x _ hB
  set b := ap R a with hb
  set d := ap Pp b with hd
  set c' := ap Rᴴ d with hc'
  set T : Matrix x.Tp x.Tp ℂ → x.Law := x.tail rq rv x.m r n.acc n.ans with hT
  have ep : ∀ st : RedCtx.Stage, st ≠ .h0 → phiP x st rq r n = φ :=
    fun st hst => (if_neg hst).trans hq
  have h13 : after x .h13 r rq rv n ρ = T (rk a) := by
    have : after x .h13 r rq rv n ρ = T (RedCtx.conjOp Rᴴ (RedCtx.conjOp R ρ)) := by
      unfold after
      rw [ep .h13 (by decide), hq]
    rw [this, conjOp_inv x _ _ hRu, hρ]
  have h12 : after x .h12 r rq rv n ρ
      = x.abortLaw (RedCtx.weight (RedCtx.conjOp (1 - Pp) (RedCtx.conjOp R ρ)))
        + T (RedCtx.conjOp Rᴴ (RedCtx.conjOp Pp (RedCtx.conjOp R ρ))) := by
    unfold after
    rw [ep .h12 (by decide), hq]
  rw [hρ] at h12
  simp only [conjOp_rk, ← hb, ← hd, ← hc', weight_rk] at h12
  rw [← hρ] at h12
  set e : ℝ := ‖ap (1 - Pp) b‖ ^ 2 with he
  have hsub : ap (1 - Pp) b = b - d := by
    rw [hd]
    ext p
    simp [ap, sub_mulVec]
  have heb : e ≤ x.delta ^ 2 + 2 * x.epsQ := by
    rw [he, hsub]
    exact error_bound x c0 h hl PA PB hA hB ψ hψ hmem
  have han : ‖a‖ ≤ 1 := by
    rw [ha, norm_emb, ← hψ]
    exact norm_ap_proj PA hA.1 hA.2 ψ
  have hbn : ‖b‖ = ‖a‖ := norm_ap_unitary R hRu a
  have hcn : ‖c'‖ ≤ 1 := by
    rw [hc', norm_ap_unitary _ hRu'']
    exact (norm_ap_proj Pp hPpp.1 hPpp.2 b).trans (hbn ▸ han)
  have hac : ‖a - c'‖ = Real.sqrt e := by
    have h1 : a = ap Rᴴ b := by
      ext p
      simp only [hb, ap, WithLp.ofLp_toLp, mulVec_mulVec, hRu, one_mulVec]
    have h2 : a - c' = ap Rᴴ (b - d) := by
      rw [h1, hc']
      ext p
      simp [ap, mulVec_sub]
    rw [h2, norm_ap_unitary _ hRu'', he, hsub, Real.sqrt_sq (norm_nonneg _)]
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := by
    have hq : (1 - Pp)ᴴ = 1 - Pp ∧ (1 - Pp) * (1 - Pp) = 1 - Pp := by
      refine ⟨by rw [conjTranspose_sub, conjTranspose_one, hPpp.1], ?_⟩
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPpp.2, sub_self,
        sub_zero]
    have : ‖ap (1 - Pp) b‖ ≤ 1 := (norm_ap_proj _ hq.1 hq.2 b).trans (hbn ▸ han)
    rw [he]
    nlinarith [norm_nonneg (ap (1 - Pp) b)]
  have hse : e ≤ Real.sqrt e := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsb : Real.sqrt e ≤ x.delta + 3 / 2 * Real.sqrt x.epsQ := by
    refine (Real.sqrt_le_left (by positivity)).2 (heb.trans ?_)
    have h1 := Real.sq_sqrt e1.le
    have h2 : 0 ≤ x.delta * Real.sqrt x.epsQ := mul_nonneg d1.le (Real.sqrt_nonneg _)
    nlinarith
  have hdist := pure_dist T (tail_lin x rq rv x.m r n.acc n.ans)
    (tail_pos x c0 h hl rq rv x.m r n.acc n.ans) a c'
  have hsum : ‖a + c'‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  rw [h12, h13]
  unfold beta
  calc ∑ o, |(x.abortLaw e + T (rk c')) o - T (rk a) o|
      ≤ ∑ o, (x.abortLaw e o + |T (rk c') o - T (rk a) o|) := by
        refine Finset.sum_le_sum fun o _ => ?_
        rw [Pi.add_apply, add_sub_assoc]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (abort_nonneg x e he0 o)]
    _ = e + ∑ o, |T (rk c') o - T (rk a) o| := by
        rw [Finset.sum_add_distrib, sum_abort]
    _ ≤ Real.sqrt e + 2 * Real.sqrt e := by
        refine add_le_add hse (hdist.trans ?_)
        rw [hac]
        exact mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)
    _ ≤ _ := by linarith

/-- The error of one attempt at a node. -/
lemma after_bound_node {c0 : ℝ} (h : x.Standing c0) (hl : 1 ≤ x.lam) (r : Fin x.m)
    (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (p : Path x r) :
    let n := node x rq rv r r.2.le p
    ∑ o, |after x .h12 r rq rv n (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h12 rq r n)) o
        - after x .h13 r rq rv n (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h13 rq r n)) o|
      ≤ nsq x n.psi * beta x := by
  intro n
  have hφ : Unit1 x (phiQ x rq r n) := phiQ_unit x h rq rv r p
  have e12 : rho0 x .h12 rq r n = rk (emb x (Phi x n.psi (phiQ x rq r n))) := by
    unfold rho0 phiP
    rw [if_neg (by decide)]
  have e13 : rho0 x .h13 rq r n = rk (emb x (Phi x n.psi (phiQ x rq r n))) := by
    unfold rho0 phiP
    rw [if_neg (by decide)]
  rw [e12, e13]
  -- normalize
  set t : ℝ := Real.sqrt (nsq x n.psi) with ht
  have ht2 : t ^ 2 = nsq x n.psi := Real.sq_sqrt (nsq_nonneg x _)
  obtain ⟨v, hv1, hv2⟩ : ∃ v : x.Wq → ℂ, nsq x v = 1 ∧ n.psi = fun w => (t : ℂ) * v w := by
    by_cases h0 : t = 0
    · refine ⟨fun w => x.B.init w, ?_, ?_⟩
      · rw [nsq_eq]
        show ‖x.B.init‖ ^ 2 = 1
        rw [h.valid.1, one_pow]
      · have hz : nsq x n.psi = 0 := by rw [← ht2, h0]; ring
        unfold nsq at hz
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hz
        funext w
        rw [h0, Complex.ofReal_zero, zero_mul]
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hz w (Finset.mem_univ _)))
    · refine ⟨fun w => (t : ℂ)⁻¹ * n.psi w, ?_, ?_⟩
      · unfold nsq
        simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow,
          sq_abs, ← Finset.mul_sum]
        change (t ^ 2)⁻¹ * nsq x n.psi = 1
        rw [← ht2, inv_mul_cancel₀ (pow_ne_zero 2 h0)]
      · funext w
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 h0), one_mul]
  have hΦ : Phi x n.psi (phiQ x rq r n) = (t : ℂ) • Phi x v (phiQ x rq r n) := by
    ext s
    show n.psi s.1 * _ = (t : ℂ) * (v s.1 * _)
    rw [hv2, mul_assoc]
  have hσ : RedCtx.conjOp (x.lift (x.piAcc rv r)) (rk (emb x (Phi x n.psi (phiQ x rq r n))))
      = ((nsq x n.psi : ℝ) : ℂ) • RedCtx.conjOp (x.lift (x.piAcc rv r))
          (rk (emb x (Phi x v (phiQ x rq r n)))) := by
    rw [hΦ, emb_smul, rk_smul, ht2, conj_smul]
  rw [hσ]
  simp only [after_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (nsq_nonneg x _), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (after_bound_unit x h hl r rq rv n _ rfl hφ v hv1) (nsq_nonneg x _)

lemma att_12_13 {c0 : ℝ} (h : x.Standing c0) (hl : 1 ≤ x.lam) (r : Fin x.m)
    (rq : Qubits (x.V.coins x.lam)) (s : ℕ) :
    ∑ o, |att x .h12 r rq s o - att x .h13 r rq s o| ≤ s * beta x := by
  have hβ : 0 ≤ beta x := by
    have := (delta_pos x c0 h hl).1
    unfold beta
    positivity
  induction s with
  | zero => simp [att]
  | succ s ih =>
    have hcard : (0 : ℝ) < Fintype.card x.RVer := by
      have : Nonempty x.RVer := ⟨fun _ _ => false⟩
      exact_mod_cast Fintype.card_pos
    rw [att, att]
    unfold RedCtx.avgVer
    refine (avg_bound _ _ ((s : ℝ) * beta x + beta x) hcard.ne' fun rv => ?_).trans
      (le_of_eq (by push_cast; ring))
    have e : ∀ n, rho0 x .h13 rq r n = rho0 x .h12 rq r n := fun n => rfl
    set W : ℝ := Sn x rq rv r r.2.le (fun n => RedCtx.weight
      (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x .h12 rq r n))) with hW
    have eW : Sn x rq rv r r.2.le (fun n => RedCtx.weight
        (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x .h13 rq r n))) = W := by
      simp only [e, hW]
    have hrej : ∀ p : Path x r,
        let n := node x rq rv r r.2.le p
        0 ≤ RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x .h12 rq r n)) ∧
          RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x .h12 rq r n))
            ≤ nsq x n.psi := by
      intro p n
      have hφ : Unit1 x (phiQ x rq r n) := phiQ_unit x h rq rv r p
      have : rho0 x .h12 rq r n = rk (emb x (Phi x n.psi (phiQ x rq r n))) := by
        unfold rho0 phiP
        rw [if_neg (by decide)]
      rw [this, weight_reject x h.normal rv r _ hφ]
      have := pass_bounds x h.normal rv r n.psi hφ
      constructor <;> linarith
    have hW0 : 0 ≤ W := Sn_nonneg x rq rv _ _ _ fun p => (hrej p).1
    have hW1 : W ≤ 1 := by
      rw [hW, ← Sn_nsq x h.normal h.valid.1 rq rv r r.2.le]
      exact Sn_mono x rq rv _ _ _ _ fun p => (hrej p).2
    set A : x.Law := Sn x rq rv r r.2.le (fun n => after x .h12 r rq rv n
      (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h12 rq r n))) with hA
    set B : x.Law := Sn x rq rv r r.2.le (fun n => after x .h13 r rq rv n
      (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h13 rq r n))) with hB
    have hAB : ∑ o, |A o - B o| ≤ beta x := by
      have h1 : ∀ o, |A o - B o| ≤ Sn x rq rv r r.2.le (fun n =>
          |after x .h12 r rq rv n
              (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h12 rq r n)) o
            - after x .h13 r rq rv n
              (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h13 rq r n)) o|) := by
        intro o
        rw [hA, hB]
        unfold Sn
        rw [Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (wt_nonneg x r)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (wt_nonneg x r)
      refine (Finset.sum_le_sum fun o _ => h1 o).trans ?_
      have h2 : ∀ F : Option x.Out → Node x → ℝ,
          ∑ o, Sn x rq rv r r.2.le (F o) = Sn x rq rv r r.2.le (fun n => ∑ o, F o n) := by
        intro F
        unfold Sn
        rw [← Finset.smul_sum, Finset.sum_comm]
      rw [h2]
      have h3 := Sn_mono x rq rv r r.2.le (fun n => ∑ o, |after x .h12 r rq rv n
              (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h12 rq r n)) o
            - after x .h13 r rq rv n
              (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x .h13 rq r n)) o|)
        (fun n => nsq x n.psi * beta x) (fun p => after_bound_node x h hl r rq rv p)
      rw [Sn_mul_const, Sn_nsq x h.normal h.valid.1, one_mul] at h3
      exact h3
    rw [eW]
    calc ∑ o, |(W • att x .h12 r rq s + A) o - (W • att x .h13 r rq s + B) o|
        ≤ ∑ o, (W * |att x .h12 r rq s o - att x .h13 r rq s o| + |A o - B o|) := by
          refine Finset.sum_le_sum fun o _ => ?_
          rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          have : ∀ a b c d : ℝ, W * a + c - (W * b + d) = W * (a - b) + (c - d) := by
            intros; ring
          rw [this]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hW0]
      _ = W * ∑ o, |att x .h12 r rq s o - att x .h13 r rq s o| + ∑ o, |A o - B o| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 1 * (s * beta x) + beta x :=
          add_le_add (mul_le_mul hW1 ih (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            zero_le_one) hAB
      _ = s * beta x + beta x := by ring

lemma mu_nonneg {c0 : ℝ} (h : x.Standing c0) : 0 ≤ x.mu := by
  have := h.nu_pos
  unfold RedCtx.mu
  positivity

lemma hyb_12_13 {c0 : ℝ} (h : x.Standing c0) (r : Fin x.m) :
    ∑ o, |hyb x .h12 r o - hyb x .h13 r o|
      ≤ x.mu + 9 / 2 * (x.N : ℝ) * Real.sqrt x.epsQ := by
  have hmu0 : 0 ≤ x.mu := mu_nonneg x h
  have hrhs : 0 ≤ x.mu + 9 / 2 * (x.N : ℝ) * Real.sqrt x.epsQ := by positivity
  by_cases hl : 1 ≤ x.lam
  swap
  · have : hyb x .h12 r = hyb x .h13 r := hyb_of_N_zero x (N_zero x (by omega)) _ _ r
    rw [this]
    simpa using hrhs
  have hcard : Fintype.card (Qubits (x.V.coins x.lam)) = 2 ^ x.V.coins x.lam := by
    simp [Qubits]
  have hsum : ∑ o, |hyb x .h12 r o - hyb x .h13 r o| ≤ x.N * beta x := by
    unfold hyb
    have e : ((2 : ℝ) ^ x.V.coins x.lam) = (Fintype.card (Qubits (x.V.coins x.lam)) : ℝ) := by
      rw [hcard]; push_cast; rfl
    rw [e]
    have hne : ((Fintype.card (Qubits (x.V.coins x.lam)) : ℝ)) ≠ 0 := by
      rw [← e]; positivity
    exact avg_bound _ _ _ hne fun rq => att_12_13 x h hl r rq x.N
  have hN : 3 * (x.N : ℝ) * x.delta ≤ x.mu := by
    have hmu1 : x.mu ≤ 1 / 10 := by
      have hk : (1 : ℝ) ≤ x.k := by exact_mod_cast h.one_le.trans h.le_k
      have hm : (1 : ℝ) ≤ x.m := by exact_mod_cast h.rounds
      have hνk := h.nu_le
      unfold RedCtx.mu
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ x.k by positivity)]
    rcases Nat.eq_zero_or_pos x.N with h0 | h0
    · simp [h0, hmu0]
    have h1 : (1 : ℝ) ≤ x.N := by exact_mod_cast h0
    have e : 3 * (x.N : ℝ) * x.delta = 3 / 2 * x.mu ^ 2 / x.N := by
      unfold RedCtx.delta
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hmu0]
  have : (x.N : ℝ) * beta x = 3 * (x.N : ℝ) * x.delta + 9 / 2 * (x.N : ℝ) * Real.sqrt x.epsQ := by
    unfold beta; ring
  linarith

/-! ### One round -/

lemma succ_diff (p q : x.Law) : succP x p - succP x q ≤ ∑ o, |p o - q o| := by
  unfold succP
  rw [← Finset.sum_sub_distrib, Fintype.sum_option]
  refine le_add_of_nonneg_of_le (abs_nonneg _) (Finset.sum_le_sum fun o _ => ?_)
  rw [← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_nonneg (ind_nonneg x o)]
  exact mul_le_of_le_one_right (abs_nonneg _) (ind_le x o)

/-- `Pr[H₁,₄ succeeds] ≤ Pr[H₀ succeeds] + |H₀ − H₁,₁| + μ + …`, in every round. -/
lemma round_step {c0 : ℝ} (h : x.Standing c0) (r : Fin x.m) (η : ℝ)
    (hη : ∑ o, |hyb x .h0 r o - hyb x .h11 r o| ≤ η) :
    succP x (hyb x .h14 r)
      ≤ succP x (hyb x .h0 r) + η + x.mu + 9 / 2 * (x.N : ℝ) * Real.sqrt x.epsQ := by
  rw [← hyb_13_14 x h r]
  have h1 := succ_diff x (hyb x .h13 r) (hyb x .h12 r)
  have h2 : ∑ o, |hyb x .h13 r o - hyb x .h12 r o|
      ≤ x.mu + 9 / 2 * (x.N : ℝ) * Real.sqrt x.epsQ := by
    rw [Finset.sum_congr rfl fun o _ => abs_sub_comm _ _]
    exact hyb_12_13 x h r
  have h3 := succ_diff x (hyb x .h11 r) (hyb x .h0 r)
  have h4 : ∑ o, |hyb x .h11 r o - hyb x .h0 r o| ≤ η := by
    rw [Finset.sum_congr rfl fun o _ => abs_sub_comm _ _]
    exact hη
  rw [← hyb_11_12 x h r] at h1
  rw [← hyb_11_12 x h r] at h2
  linarith

/-- The chain over all the rounds. -/
lemma rounds_chain {c0 : ℝ} (h : x.Standing c0) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ r : Fin x.m, ∑ o, |hyb x .h0 r o - hyb x .h11 r o| ≤ η) (r0 : Fin x.m)
    (hr0 : (r0 : ℕ) = 0) :
    x.hmAccept ≤ succP x (x.hybrid .h14 r0) + ((x.m : ℝ) - 1) * x.mu
      + (x.m : ℝ) * (η + 9 / 2 * (x.N : ℝ) * Real.sqrt x.epsQ) := by
  set κ : ℝ := η + 9 / 2 * (x.N : ℝ) * Real.sqrt x.epsQ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have key : ∀ (k : ℕ) (hk : k < x.m),
      succP x (hyb x .h14 ⟨k, hk⟩) ≤ succP x (hyb x .h14 r0) + (k : ℝ) * (x.mu + κ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have : (⟨0, hk⟩ : Fin x.m) = r0 := Fin.ext hr0.symm
      rw [this]
      simp
    | succ k ih =>
      intro hk
      have hk' : k < x.m := Nat.lt_of_succ_lt hk
      have h1 := round_step x h ⟨k + 1, hk⟩ η (hη _)
      have h2 : hyb x .h14 ⟨k, hk'⟩ = hyb x .h0 ⟨k + 1, hk⟩ := chain_hyb x h ⟨k, hk'⟩ hk
      rw [← h2] at h1
      have h3 := ih hk'
      push_cast
      rw [hκ] at *
      linarith
  have hm := h.rounds
  have hlast := key (x.m - 1) (by omega)
  rw [succ_last x h ⟨x.m - 1, by omega⟩ (by simp only; omega), hyb_zero_round x _ r0 hr0] at hlast
  have e : ((x.m - 1 : ℕ) : ℝ) = (x.m : ℝ) - 1 := by
    rw [Nat.cast_sub hm]
    simp
  rw [e] at hlast
  nlinarith [mu_nonneg x h]

end TightPQRepetition.Main.Dev.T51H
end

section
set_option autoImplicit false

/-! Lemma 5.4: the families and the conclusion. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L37
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Elementary facts -/

lemma pbound_le {f g : ℕ → ℕ} (hg : PolyBound g) (h : ∀ n, f n ≤ g n) : PolyBound f := by
  obtain ⟨P, hP⟩ := hg
  exact ⟨P, fun n => (h n).trans (hP n)⟩

lemma negl_add {f g : ℕ → ℝ} (hf : Negligible f) (hg : Negligible g) :
    Negligible fun n => f n + g n := by
  refine ⟨fun n => add_nonneg (hf.1 n) (hg.1 n), fun c => ?_⟩
  obtain ⟨N1, h1⟩ := hf.2 (c + 1)
  obtain ⟨N2, h2⟩ := hg.2 (c + 1)
  refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
  have a1 := h1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have a2 := h2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hp : (0 : ℝ) < ((n : ℝ) + 1) ^ c := by positivity
  have e : 1 / ((n : ℝ) + 1) ^ (c + 1) + 1 / ((n : ℝ) + 1) ^ (c + 1) ≤ 1 / ((n : ℝ) + 1) ^ c := by
    rw [pow_succ, ← add_div, div_le_div_iff₀ (by positivity) hp]
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ n + 1 by linarith) hp.le]
  linarith

lemma prog_length (p : RotationProgram) : p.length = p.callsA + p.callsB + p.gates := by
  unfold RotationProgram.callsA RotationProgram.callsB RotationProgram.gates
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simp [List.countP_cons] <;> omega

/-! ### Changing the sampler of the indistinguishability -/

/-- Positions of the bits of the items inside `pack`. -/
def wire : List ℕ → List ℕ
  | [] => []
  | n :: L => (List.range n).map (fun p => 2 * p + 1) ++ (wire L).map (· + (2 * n + 1))

lemma wire_length (L : List ℕ) : (wire L).length = L.sum := by
  induction L with
  | nil => rfl
  | cons n L ih => simp [wire, ih]

lemma pack_cons' (a : Bits) (M : List Bits) : pack (a :: M) = packOne a ++ pack M := by
  simp [pack]

lemma pack_len' (M : List Bits) : (pack M).length = 2 * (M.map List.length).sum + M.length := by
  induction M with
  | nil => rfl
  | cons a M ih =>
    rw [pack_cons', List.length_append, length_packOne, ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

lemma wire_get (M : List Bits) :
    (wire (M.map List.length)).map (fun i => (pack M).getD i false) = M.flatten := by
  induction M with
  | nil => rfl
  | cons a M ih =>
    simp only [List.map_cons, wire, List.map_append, List.map_map, List.flatten_cons]
    have hl := length_packOne a
    congr 1
    · apply List.ext_getElem
      · simp
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      rw [pack_cons', List.getD_append _ _ _ _ (by omega), getD_packOne_odd,
        List.getD_eq_getElem _ _ h2]
    · rw [← ih]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp]
      rw [pack_cons', List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel]

section Indist

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

def msgLens (lam : ℕ) : List ℕ := (List.range (V.rounds lam)).map (eL E V lam)

end Indist

/-! ### The main statement -/

lemma queryF_eq (x : RedCtx) (rv : x.RVer) (l : ℕ) (e : Bits) (w : x.Wq) :
    queryF x.E x.V (fun _ => x.B) (fun _ => x.k') x.lam rv l e (toBits w)
      = x.fullQuery rv e l w := by
  unfold queryF RedCtx.fullQuery
  congr 2
  refine congrArg List.ofFn (funext fun i => ?_)
  unfold imF RedCtx.internalMsg
  simp only [zAt_eq]
  rfl

end TightPQRepetition.Main.Dev.L54

namespace TightPQRepetition.Main

open QAlgorithms Matrix TightPQRepetition.Main.Dev.Circ TightPQRepetition.Main.Dev.L56
  TightPQRepetition.Main.Dev.L54
open scoped ComplexConjugate Classical ComplexOrder

end TightPQRepetition.Main

end

section
set_option autoImplicit false

/-! The circuits of `L54D` and `L54` for the test of an arbitrary round (copied; there the round is
the first one). -/

namespace TightPQRepetition.Main.Dev.T51H

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L54
open scoped ComplexConjugate Classical ComplexOrder

variable (x : RedCtx) (S : ℕ) (rv : x.RVer) (N : Nets x S rv)

section
variable {c0 : ℝ} (hS : x.Standing c0)

include N hS in
lemma uChain_circ' (M : ℕ) (hM : ∀ l : Fin x.m, 18 * (N.tq + x.eLen l + x.B.n)
      + (x.B.stepAt l).inW.length + (x.B.stepAt l).circ.length ≤ M)
    (r0 : ℕ) : ∃ q : QCircuit (NN x S), q.length ≤ x.m * M ∧ On (Off x S) q ∧
      ∀ f, Circuit.unitary q *ᵥ Vv x S f = Vv x S (actSp x (x.uChain rv r0) f) := by
  have key : ∀ L : List (Fin x.m), ∃ q : QCircuit (NN x S), q.length ≤ L.length * M ∧
      On (Off x S) q ∧ ∀ f, Circuit.unitary q *ᵥ Vv x S f
        = Vv x S (actSp x ((L.map (x.uVer rv)).reverse.prod) f) := by
    intro L
    induction L with
    | nil =>
      refine ⟨[], by simp, fun g hg => by simp at hg, fun f => ?_⟩
      rw [unitary_nil, Matrix.one_mulVec]
      simp [actSp_one]
    | cons l L ih =>
      obtain ⟨q, hq, hOn, h⟩ := ih
      obtain ⟨q', hq', hOn', h'⟩ := uVer_circ x S rv N hS l
      refine ⟨q' ++ q, ?_, hOn'.append hOn, fun f => ?_⟩
      · simp only [List.length_append, List.length_cons, Nat.add_mul, one_mul]
        have := hq'.trans (hM l)
        omega
      · rw [unitary_append, ← Matrix.mulVec_mulVec, h', h, actSp_actSp]
        simp
  obtain ⟨q, hq, hOn, h⟩ := key ((List.finRange x.m).filter fun l : Fin x.m => decide (r0 ≤ (l : ℕ)))
  refine ⟨q, hq.trans (Nat.mul_le_mul_right _ ?_), hOn, fun f => ?_⟩
  · simpa using List.length_filter_le (fun l : Fin x.m => decide (r0 ≤ (l : ℕ))) (List.finRange x.m)
  rw [h]
  rfl

include N hS in
/-- The two controlled versions of `Π_{Acc,1}`. -/
lemma piAcc_circ' (M : ℕ) (hM : ∀ l : Fin x.m, 18 * (N.tq + x.eLen l + x.B.n)
      + (x.B.stepAt l).inW.length + (x.B.stepAt l).circ.length ≤ M)
    (r0 : ℕ) :
    (∃ q : QCircuit (NN x S), q.length ≤ 2 * (x.m * M) + (18 * N.ta + 1) ∧ On (Off x S) q ∧
      ∀ f, Circuit.unitary q *ᵥ Vv x S f = Vv x S (fun p =>
        actSp x (x.piAcc rv r0) f (p.1, !p.2) + actSp x (1 - x.piAcc rv r0) f p)) ∧
    ∃ q : QCircuit (NN x S), q.length ≤ 2 * (x.m * M) + (18 * N.ta + 1) ∧ On (Off x S) q ∧
      ∀ f, Circuit.unitary q *ᵥ Vv x S f = Vv x S
        (actT x (flatten (cNot (x.piAcc rv r0))) f) := by
  obtain ⟨u, hu, uOn, hU⟩ := uChain_circ' x S rv N hS M hM r0
  have hUu := uChain_unitary x hS.normal rv r0
  have hUi := Real_inv x S hUu hU
  obtain ⟨a, ha, aOn, hA⟩ := accA_circ x S rv N
  obtain ⟨o, ho, oOn, hO⟩ := accO_circ x S rv N
  set U := x.uChain rv r0 with hUdef
  have hPi : x.piAcc rv r0 = Uᴴ * x.piVer rv * U := rfl
  constructor
  · refine ⟨u ++ a ++ cinv u, ?_, (uOn.append aOn).append uOn.cinv, fun f => ?_⟩
    · simp only [List.length_append, length_cinv]
      omega
    rw [unitary_append, unitary_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hU, hA, hUi]
    congr 1
    funext p
    obtain ⟨⟨s, ob⟩, b⟩ := p
    have := sandwich x rv U hUu (fun s' => f ((s', ob), b)) (fun s' => f ((s', ob), !b)) s
    rw [← hPi] at this
    refine (Finset.sum_congr rfl fun s' _ => ?_).trans this
    congr 1
    simp only [flA]
    cases test x rv s'.1
    · simp only [Bool.xor_false, if_false, Bool.false_eq_true]
      rfl
    · simp only [Bool.xor_true, if_true]
      rfl
  · refine ⟨u ++ o ++ cinv u, ?_, (uOn.append oOn).append uOn.cinv, fun f => ?_⟩
    · simp only [List.length_append, length_cinv]
      omega
    rw [unitary_append, unitary_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hU, hO, hUi]
    congr 1
    funext p
    obtain ⟨⟨s, ob⟩, b⟩ := p
    have := sandwich x rv U hUu (fun s' => f ((s', ob), b)) (fun s' => f ((s', ob.rev), b)) s
    rw [← hPi] at this
    have h1 : actSp x Uᴴ (fun p => actSp x U f (flO x rv p)) ((s, ob), b)
        = ∑ s', Uᴴ s s' * (if test x rv s'.1 then (U *ᵥ fun s'' => f ((s'', ob.rev), b)) s'
            else (U *ᵥ fun s'' => f ((s'', ob), b)) s') := by
      refine Finset.sum_congr rfl fun s' _ => ?_
      congr 1
      simp only [flO]
      cases test x rv s'.1
      · simp only [Bool.false_eq_true, if_false]
        rfl
      · simp only [if_true]
        rfl
    rw [h1, this]
    unfold actT
    rw [flat_cNot x _ (fun t' => f (t', b)), add_comm]
    rfl

end

include N in
/-- The oracle circuit and the amplitudes of its output on the branch `A = 1`. -/
lemma circ_exists' {c0 : ℝ} (hS : x.Standing c0) (M : ℕ)
    (hM : ∀ l : Fin x.m, 18 * (N.tq + x.eLen l + x.B.n)
      + (x.B.stepAt l).inW.length + (x.B.stepAt l).circ.length ≤ M)
    (r0 : Fin x.m) (p : RotationProgram)
    (hp : ∀ g, RotationInstr.gate g ∈ p → g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ C : OC x S, IsRespectful C ∧
      C.length ≤ (2 * (x.m * M) + (18 * N.ta + 1))
        + p.length * (2 * (x.m * M) + (18 * N.ta + 1) + 1) ∧
      ∀ (D : Bits → Bits) (φ : EuclideanSpace ℂ x.RE),
        (∀ (r : x.Rr) (e : x.Ee),
          sampleAmp (cc x) (ee x) D (catE (rf x) r) (catE (ef x) e) = φ (r, e)) →
        ∃ g : x.Tp × Bool → ℂ,
          WithLp.ofLp (oracleOutput (cc x) (ee x) (ii x S) D C (phiI x S)) = Vv x S g ∧
          ∀ t : x.Tp, g (t, true)
            = ∑ t' : x.Tp, flatten (programOp (x.piAcc rv r0) (x.projRE φ) p) t t' *
                (if t'.2 = 0 then
                  (x.piAcc rv r0 *ᵥ fun s => x.B.init s.1 * φ s.2) t'.1 else 0) := by
  obtain ⟨⟨qA, hqA, onA, hA⟩, ⟨qPi, hqPi, onPi, hPi⟩⟩ := piAcc_circ' x S rv N hS M hM r0
  refine ⟨gates x S qA ++ progC x S qPi p, ?_, ?_, fun D φ ham => ?_⟩
  · rw [Dev.L43.isRespectful_iff]
    intro st hst
    rcases List.mem_append.1 hst with hst | hst
    · exact gates_resp x S qA onA st hst
    obtain ⟨i, _, hst⟩ := List.mem_flatMap.1 hst
    cases i with
    | callA => exact gates_resp x S qPi onPi st hst
    | callB =>
      rw [instrC, List.mem_singleton] at hst
      rw [hst]
      exact qStep_resp x S hS
    | gate g =>
      simp only [instrC] at hst
      split_ifs at hst with hg
      · refine gates_resp x S [oneApp x S g hg] (fun a ha => ?_) st hst
        rw [List.mem_singleton] at ha
        rw [ha]
        intro b
        exact off_O x S
      · simp at hst
  · rw [List.length_append]
    have h1 : (gates x S qA).length = qA.length := List.length_map _
    have h2 : (progC x S qPi p).length ≤ p.length * (2 * (x.m * M) + (18 * N.ta + 1) + 1) := by
      unfold progC
      rw [List.length_flatMap]
      have := List.sum_le_card_nsmul (p.map fun i => (instrC x S qPi i).length)
        (2 * (x.m * M) + (18 * N.ta + 1) + 1) (fun n hn => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 hn
          cases i with
          | callA =>
            have : (instrC x S qPi .callA).length = qPi.length := List.length_map _
            omega
          | callB =>
            have : (instrC x S qPi .callB).length = 1 := rfl
            omega
          | gate g =>
            simp only [instrC]
            split_ifs
            · have : (gates x S [oneApp x S g ‹_›]).length = 1 := rfl
              omega
            · simp)
      simpa using this
    omega
  · set U := reflectionOracle (cc x) (ee x) D with hU
    have rA : Real x S U (gates x S qA) (fun f => fun p =>
        actSp x (x.piAcc rv r0) f (p.1, !p.2) + actSp x (1 - x.piAcc rv r0) f p) :=
      Real_gates x S hA
    have rPi : Real x S U (gates x S qPi) (actT x (flatten (cNot (x.piAcc rv r0)))) :=
      Real_gates x S hPi
    have rP := prog_real x S U qPi (x.piAcc rv r0) (x.projRE φ) rPi
      (query_real x S D φ ham) p hp
    have rAll := Real.append x S rA rP
    set f0 := fadv0 x (fun w re => x.B.init w * φ re) with hf0
    refine ⟨actT x (flatten (programOp (x.piAcc rv r0) (x.projRE φ) p))
      (fun p => actSp x (x.piAcc rv r0) f0 (p.1, !p.2) + actSp x (1 - x.piAcc rv r0) f0 p),
      ?_, fun t => ?_⟩
    · show (OREICircuit.op _ U) *ᵥ WithLp.ofLp (oreiInput (cc x) (ee x) (ii x S) D (phiI x S)) = _
      rw [input_eq x S D φ ham]
      exact rAll f0
    · unfold actT
      refine Finset.sum_congr rfl fun t' _ => ?_
      congr 1
      obtain ⟨s, o⟩ := t'
      have h0 : actSp x (1 - x.piAcc rv r0) f0 ((s, o), true) = 0 := by
        refine Finset.sum_eq_zero fun s' _ => ?_
        have : f0 ((s', o), true) = 0 := if_neg (by simp)
        rw [this, mul_zero]
      show actSp x (x.piAcc rv r0) f0 ((s, o), false) + actSp x (1 - x.piAcc rv r0) f0 ((s, o), true)
        = _
      rw [h0, add_zero]
      unfold actSp
      by_cases ho : o = 0
      · subst ho
        simp only [if_true]
        refine Finset.sum_congr rfl fun s' _ => ?_
        have : f0 ((s', 0), false) = x.B.init s'.1 * φ s'.2 := if_pos ⟨rfl, rfl⟩
        rw [this]
      · simp only [if_neg ho]
        refine Finset.sum_eq_zero fun s' _ => ?_
        have : f0 ((s', o), false) = 0 := if_neg (fun h => ho h.1)
        rw [this, mul_zero]

lemma accept_exists' {c0 : ℝ} (hS : x.Standing c0) (N : Nets x S rv) (M : ℕ)
    (hM : ∀ l : Fin x.m, 18 * (N.tq + x.eLen l + x.B.n)
      + (x.B.stepAt l).inW.length + (x.B.stepAt l).circ.length ≤ M)
    (r0 : Fin x.m) :
    ∃ T : QTest, IsState T.advice ∧ T.inW.Nodup ∧ T.out.length = 1 ∧
      T.size ≤ NN x S + ee x + (x.m * M + (18 * N.ta + 1)) ∧
      ∀ (D : Bits → Bits), (∀ r : Bits, r.length = cc x → (D r).length = ee x) →
        ∀ (φ : EuclideanSpace ℂ x.RE),
        (∀ (r : x.Rr) (e : x.Ee),
          sampleAmp (cc x) (ee x) D (catE (rf x) r) (catE (ef x) e) = φ (r, e)) →
        avgCoins (cc x) (fun r => T.accept (D r))
          = ‖ap (x.piAcc rv r0) (WithLp.toLp 2 fun s => x.B.init s.1 * φ s.2)‖ ^ 2 := by
  obtain ⟨u, hu, _, hU⟩ := uChain_circ' x S rv N hS M hM r0
  obtain ⟨a, ha, _, hA⟩ := accA_circ x S rv N
  have hB : ‖x.B.init‖ = 1 := hS.valid.1
  set zr : x.Rr := fun _ _ => false with hzr
  set ze : x.Ee := fun _ _ => false with hze
  set fadv : x.Tp × Bool → ℂ := fadv0 x (fun w re => if re = (zr, ze) then x.B.init w else 0)
    with hfadv
  have hwE : Function.Injective (wE x S) := fun a b h =>
    Fin.ext (by simpa [wE] using congrArg Fin.val h)
  let T : QTest := ⟨NN x S, WithLp.toLp 2 (Vv x S fadv), List.ofFn (wE x S), u ++ a, [wA x S]⟩
  refine ⟨T, ?_, List.nodup_ofFn.2 hwE, rfl, ?_, fun D hD φ ham => ?_⟩
  · show ‖WithLp.toLp 2 (Vv x S fadv)‖ = 1
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    show ∑ y, ‖Vv x S fadv y‖ ^ 2 = 1
    rw [norm_Vv, ← norm_init x hB]
    refine norm_extend (fun w : x.Wq => (((w, (zr, ze)), (0 : Fin 2)), false))
      (fun a b h => congrArg (fun p : x.Tp × Bool => p.1.1.1) h) _ _ (fun w => ?_) fun p hp => ?_
    · rw [hfadv]
      simp [fadv0]
    · obtain ⟨⟨⟨w, re⟩, o⟩, b⟩ := p
      rw [hfadv]
      show (if o = 0 ∧ b = false then (if re = (zr, ze) then x.B.init w else 0) else 0) = 0
      split_ifs with h1 h2
      · obtain ⟨h1, h3⟩ := h1
        exact absurd ⟨w, by rw [h1, h2, h3]⟩ hp
      · rfl
      · rfl
  · show NN x S + (List.ofFn (wE x S)).length + (u ++ a).length ≤ _
    rw [List.length_ofFn, List.length_append]
    omega
  · obtain ⟨K, hK⟩ := uChain_blk x rv (r0 : ℕ)
    set U := x.uChain rv r0 with hUdef
    set G : x.Ee → ℝ := fun e => ∑ w : x.Wq,
      if test x rv w then ‖(K e *ᵥ fun w' => x.B.init w') w‖ ^ 2 else 0 with hG
    -- the acceptance probability on the input `e`
    have hacc : ∀ e : x.Ee, T.accept (toBits (catE (ef x) e)) = G e := by
      intro e
      set fx : x.Tp × Bool → ℂ := fadv0 x (fun w re => if re.1 = zr ∧ re.2 = e then x.B.init w
        else 0) with hfx
      have h1 : loadX (List.ofFn (wE x S)) (toBits (catE (ef x) e)) *ᵥ Vv x S fadv
          = Vv x S fx := by
        funext y
        rw [loadX_mulVec]
        obtain ⟨o, r, e', z, rfl⟩ := basis_cases x S y
        have hmask : (fun b => xor (assemble (q1 o) (catE (rf x) r) (catE (ef x) e') z b)
              (flipMask (List.ofFn (wE x S)) (toBits (catE (ef x) e)) b))
            = assemble (q1 o) (catE (rf x) r)
                (fun k => xor (catE (ef x) e' k) (catE (ef x) e k)) z := by
          have hm : ∀ k : Fin (ee x), flipMask (List.ofFn (wE x S)) (toBits (catE (ef x) e))
              (wE x S k) = catE (ef x) e k := by
            intro k
            rw [Bool.eq_iff_iff, flipMask_iff]
            constructor
            · rintro ⟨i, h1, h2⟩
              rw [List.getElem?_ofFn] at h1
              split_ifs at h1 with hi
              have : i = k.val := congrArg Fin.val (hwE (Option.some.inj h1))
              subst this
              unfold toBits at h2
              rw [List.getElem?_ofFn, dif_pos hi] at h2
              exact Option.some.inj h2
            · intro h
              refine ⟨k.val, ?_, ?_⟩
              · rw [List.getElem?_ofFn, dif_pos k.2]
              · unfold toBits
                rw [List.getElem?_ofFn, dif_pos k.2]
                exact congrArg some h
          have hn : ∀ b, b ∉ Set.range (wE x S) →
              flipMask (List.ofFn (wE x S)) (toBits (catE (ef x) e)) b = false := by
            intro b hb
            refine flipMask_notMem _ _ _ fun h => hb ?_
            exact List.mem_ofFn.1 h
          have hI : ∀ k : Fin (ii x S), Fin.natAdd (1 + cc x + ee x) k ∉ Set.range (wE x S) := by
            rintro k ⟨j, hj⟩
            have := congrArg Fin.val hj
            simp only [wE, Fin.val_natAdd] at this
            have := j.2
            omega
          have hOR : ∀ k : Fin (1 + cc x),
              Fin.castAdd (ii x S) (Fin.castAdd (ee x) k) ∉ Set.range (wE x S) := by
            rintro k ⟨j, hj⟩
            have := congrArg Fin.val hj
            simp only [wE, Fin.val_castAdd] at this
            have := k.2
            omega
          funext b
          unfold assemble
          induction b using Fin.addCases with
          | right b => rw [hn _ (hI b), Bool.xor_false]; simp only [Fin.append_right]
          | left b =>
            induction b using Fin.addCases with
            | left b => rw [hn _ (hOR b), Bool.xor_false]; simp only [Fin.append_left]
            | right b =>
              have : Fin.castAdd (ii x S) (Fin.natAdd (1 + cc x) b) = wE x S b := Fin.ext rfl
              rw [this, hm]
              rw [← this]
              simp only [Fin.append_left, Fin.append_right]
        rw [hmask]
        set e'' : x.Ee := (catE (ef x)).symm (fun k => xor (catE (ef x) e' k) (catE (ef x) e k))
          with he''
        have h2 : (fun k => xor (catE (ef x) e' k) (catE (ef x) e k)) = catE (ef x) e'' := by
          rw [he'', Equiv.apply_symm_apply]
        rw [h2, Vv_assemble, Vv_assemble]
        have h3 : e'' = ze ↔ e' = e := by
          have hz : catE (ef x) ze = fun _ => false := by
            have : toBits (catE (ef x) ze) = toBits (fun _ : Fin (ee x) => false) := by
              rw [toBits_catE]
              have e1 : toBits (fun _ : Fin (ee x) => false) = List.replicate (ee x) false := by
                simp [toBits, List.ofFn_const]
              rw [e1]
              refine List.eq_replicate_iff.2 ⟨length_catL (ef x) ze, fun b hb => ?_⟩
              unfold catL at hb
              obtain ⟨l, hl, hb⟩ := List.mem_flatten.1 hb
              obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
              obtain ⟨j, hj⟩ := List.mem_ofFn.1 hb
              exact hj.symm
            exact toBits_injective this
          constructor
          · intro h
            have h4 := h2
            rw [h, hz] at h4
            apply (catE (ef x)).injective
            funext k
            have := congrFun h4 k
            revert this
            cases catE (ef x) e' k <;> cases catE (ef x) e k <;> simp
          · intro h
            apply (catE (ef x)).injective
            rw [← h2, h, hz]
            simp
        split_ifs with hc
        swap
        · rfl
        have h5 : ((r, e'') = (zr, ze)) ↔ (r = zr ∧ e' = e) := by
          rw [Prod.mk.injEq, h3]
        simp only [hfadv, hfx, fadv0, h5]
      have h6 : Circuit.unitary (u ++ a) *ᵥ Vv x S fx
          = Vv x S (fun p => actSp x U fx (flA x rv p)) := by
        rw [unitary_append, ← Matrix.mulVec_mulVec, hU, hA]
      have h7 : outcomeProj [wA x S] [true] *ᵥ Vv x S (fun p => actSp x U fx (flA x rv p))
          = Vv x S (fun p => if p.2 then actSp x U fx (flA x rv p) else 0) := by
        funext y
        obtain ⟨o, r, e', z, rfl⟩ := basis_cases x S y
        unfold outcomeProj
        rw [Matrix.mulVec_diagonal, Vv_assemble, Vv_assemble]
        have h8 : assemble (q1 o) (catE (rf x) r) (catE (ef x) e') z (wA x S) = z (iA x S) := by
          rw [wA_eq, assemble_I]
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, h8]
        split_ifs <;> simp
      have h9 : T.accept (toBits (catE (ef x) e))
          = ∑ p : x.Tp × Bool, ‖if p.2 then actSp x U fx (flA x rv p) else 0‖ ^ 2 := by
        show ‖act (outcomeProj [wA x S] [true] * Circuit.unitary (u ++ a)
          * loadX (List.ofFn (wE x S)) (toBits (catE (ef x) e)))
          (WithLp.toLp 2 (Vv x S fadv))‖ ^ 2 = _
        rw [← norm_Vv x S, EuclideanSpace.norm_sq_eq]
        unfold act
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h6, h7]
      rw [h9, hG, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hg : ∀ (s : x.Sp) (o : Fin 2), actSp x U fx (flA x rv ((s, o), true))
          = if test x rv s.1 = true ∧ o = 0 then
              (if s.2.1 = zr ∧ s.2.2 = e then (K e *ᵥ fun w' => x.B.init w') s.1 else 0)
            else 0 := by
        intro s o
        have hfl : flA x rv ((s, o), true) = ((s, o), !test x rv s.1) := by
          simp [flA]
        rw [hfl]
        have hb : actSp x U fx ((s, o), !test x rv s.1)
            = (U *ᵥ fun s' => fx ((s', o), !test x rv s.1)) s := rfl
        rw [hb]
        by_cases ht : test x rv s.1 = true
        swap
        · rw [if_neg (fun h => ht h.1)]
          have ht' : test x rv s.1 = false := by simpa using ht
          have : (fun s' => fx ((s', o), !test x rv s.1)) = 0 := by
            funext s'
            rw [hfx, ht']
            exact if_neg (by simp)
          rw [this, Matrix.mulVec_zero]
          rfl
        by_cases ho : o = 0
        swap
        · rw [if_neg (fun h => ho h.2)]
          have : (fun s' => fx ((s', o), !test x rv s.1)) = 0 := by
            funext s'
            rw [hfx]
            exact if_neg (fun h => ho h.1)
          rw [this, Matrix.mulVec_zero]
          rfl
        rw [if_pos ⟨ht, ho⟩, ht, ho]
        have : (fun s' : x.Sp => fx ((s', 0), !true))
            = fun s' => if s'.2.1 = zr ∧ s'.2.2 = e then x.B.init s'.1 else 0 := by
          funext s'
          rw [hfx]
          exact if_pos ⟨rfl, rfl⟩
        rw [this, hK]
        obtain ⟨w, re⟩ := s
        rw [Mblk_mulVec]
        simp only
        split_ifs with h
        · rw [h.2]
        · show ∑ w', _ * (0 : ℂ) = 0
          simp
      simp only [hg]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (zr, e)]
      · rw [Fin.sum_univ_two]
        cases test x rv w <;> simp
      · intro re _ hre
        refine Finset.sum_eq_zero fun o _ => ?_
        have : ¬(re.1 = zr ∧ re.2 = e) := fun h => hre (Prod.ext h.1 h.2)
        simp only [if_neg this, ite_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      · simp
    -- the acceptance probability of one attempt
    have hR : ‖ap (x.piAcc rv r0) (WithLp.toLp 2 fun s => x.B.init s.1 * φ s.2)‖ ^ 2
        = ∑ re : x.RE, ‖φ re‖ ^ 2 * G re.2 := by
      have hUu : Uᴴ * U = 1 := uChain_unitary x hS.normal rv r0
      set ψ : EuclideanSpace ℂ x.Sp := WithLp.toLp 2 fun s => x.B.init s.1 * φ s.2 with hψ
      have h1 : ap (x.piAcc rv r0) ψ = ap Uᴴ (ap (x.piVer rv) (ap U ψ)) := by
        have hpa : x.piAcc rv r0 = Uᴴ * x.piVer rv * U := rfl
        unfold ap
        simp only [hpa, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h2 : Uᴴᴴ * Uᴴ = 1 := by
        rw [Matrix.conjTranspose_conjTranspose]
        exact mul_eq_one_comm.1 hUu
      rw [h1, norm_ap_unitary _ h2, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun re _ => ?_
      rw [hG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h3 : (ap (x.piVer rv) (ap U ψ)) (w, re)
          = if test x rv w then φ re * (K re.2 *ᵥ fun w' => x.B.init w') w else 0 := by
        have h4 : (ap U ψ) (w, re) = φ re * (K re.2 *ᵥ fun w' => x.B.init w') w := by
          show (U *ᵥ fun s => x.B.init s.1 * φ s.2) (w, re) = _
          rw [hK, Mblk_mulVec]
          have : (fun w' => x.B.init w' * φ re) = φ re • fun w' => x.B.init w' := by
            funext w'
            simp [mul_comm]
          rw [this, Matrix.mulVec_smul]
          rfl
        show (x.piVer rv *ᵥ WithLp.ofLp (ap U ψ)) (w, re) = _
        unfold RedCtx.piVer
        rw [Matrix.mulVec_diagonal, h4]
        unfold test
        simp only [decide_eq_true_eq]
        split_ifs <;> simp
      rw [h3]
      split_ifs
      · rw [norm_mul, mul_pow]
      · simp
    rw [hR]
    unfold avgCoins
    rw [← (catE (rf x)).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    set er : x.Ee := (catE (ef x)).symm (ofBits (ee x) (D (toBits (catE (rf x) r)))) with her
    have hlen : (D (toBits (catE (rf x) r))).length = ee x := hD _ (by simp [toBits])
    have h1 : toBits (catE (ef x) er) = D (toBits (catE (rf x) r)) := by
      rw [her, Equiv.apply_symm_apply, Dev.L56.toBits_ofBits _ _ hlen]
    show _ * T.accept (D (toBits (catE (rf x) r))) = _
    rw [← h1, hacc]
    have h2 : ∀ e : x.Ee, ‖φ (r, e)‖ ^ 2 = if e = er then ((2 : ℝ) ^ cc x)⁻¹ else 0 := by
      intro e
      rw [← ham]
      unfold sampleAmp
      have : (toBits (catE (ef x) e) = D (toBits (catE (rf x) r))) ↔ e = er := by
        rw [← h1]
        constructor
        · intro h
          exact (catE (ef x)).injective (toBits_injective h)
        · rintro rfl
          rfl
      simp only [this]
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, ← pow_mul, mul_comm,
          pow_mul, Real.sq_sqrt (by norm_num)]
      · simp
    simp only [h2, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]


end TightPQRepetition.Main.Dev.T51H
end

section
set_option autoImplicit false

/-! Claim 5.4.1 for the sample of an arbitrary round: the rounds before `r` carry zeros, round `r`
encrypts `head` and the given previous secret key, the later rounds encrypt zeros and the previous
secret key of the sample. -/

namespace TightPQRepetition.Main.Dev.T51H

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.C541

/-- `exists_test` with a further encryption of an arbitrary plaintext `p` in the sample. -/
lemma exists_test' (T : QTest) (hs : IsState T.advice) (hnd : T.inW.Nodup)
    (E : EncScheme) (V : Verifier) (lam P C q S : ℕ) (p coins : Bits) (hp : p.length = q)
    (hlen : ∀ pk : Bits, (E.enc lam pk p coins).length = E.ctLen lam q)
    (henc : ComputedBySize (fun y => E.enc lam ((unpack y).getD 0 []) ((unpack y).getD 1 [])
      ((unpack y).getD 2 [])) (2 * P + 2 * q + 2 * coins.length + 3) S)
    (t : ℕ) (other : ℕ → Bits) (mid : Bits → Bits → List Bits)
    (hmid : mid = (fun pk ct => [pk, E.enc lam pk p coins, ct]) ∨
      mid = (fun pk ct => [pk, ct, E.enc lam pk p coins]) ∨
      mid = (fun pk ct => [pk, ct, []])) :
    ∃ T' : QTest, IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = T.out.length ∧
      T'.size ≤ 2 * (2 * P + 2 * C + 2) + 10 * (2 * (2 * P + 2 * C + 2) + 4 + S * (S + 1)) +
        2 * T.size ∧
      ∀ pk ct : Bits, pk.length = P → ct.length = C →
        T'.accept (pack [pk, ct]) =
          T.accept (rebuilt V lam t (pack (mid pk ct)) other) := by
  set nx := 2 * P + 2 * C + 2 with hnx
  let X : Chal P C → Bits := fun a => pack [a.1.1, a.1.2]
  have hX : ∀ a, (X a).length = nx := fun a => by
    simp only [X, length_pack_two, a.2.1, a.2.2, hnx]
  let V0 : Chal P C → ℕ → Bool := fun a i =>
    (List.ofFn (fun i : Fin nx => inp (X a) i)).getD i false
  have hV0 : ∀ a i, V0 a i = (X a).getD i false := by
    intro a i
    show (List.ofFn (fun i : Fin nx => (X a).getD i false)).getD i false = _
    rw [ofFn_getD _ _ (hX a)]
  have wpk0 : Wired V0 (fun a => a.1.1) := by
    refine Wired.vars P (fun i => 2 * i.val + 1) (fun a => ?_)
    have : (fun i : Fin P => V0 a (2 * i.val + 1)) = fun i : Fin P => a.1.1.getD i false := by
      funext i
      rw [hV0]
      exact getD_pack_fst _ _ _ (by rw [a.2.1]; exact i.2)
    rw [this, ofFn_getD _ _ a.2.1]
  have wg : Wired V0 (fun a => pack [a.1.1, p, coins]) := by
    have := Wired.pack (V := V0) [(0 : ℕ), 1, 2]
      (fun i a => if i = 0 then a.1.1 else if i = 1 then p else coins) (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · simpa using wpk0
        · simpa using Wired.const V0 p
        · simpa using Wired.const V0 coins)
    simpa using this
  obtain ⟨lg, hlg⟩ := wg
  have netG := net_rewire (net_inputs nx) lg
  obtain ⟨F2, netF2, hF2⟩ := net_of_computedBySize henc
  have net0 := Net.append (net_inputs nx) (Net.comp netG netF2)
  set W : (ℕ → Bool) → List Bool := fun x =>
    List.ofFn (fun i : Fin nx => x i) ++
      F2 (fun i => (lg.map (Sum.elim id
        (fun k => (List.ofFn (fun i : Fin nx => x i)).getD k false))).getD i false) with hW
  let Vw : Chal P C → ℕ → Bool := fun a i => (W (inp (X a))).getD i false
  have hVw1 : ∀ a i, i < nx → Vw a i = (X a).getD i false := by
    intro a i hi
    show (W (inp (X a))).getD i false = _
    rw [hW]
    dsimp only
    rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hi)]
    exact hV0 a i
  have hVw2 : ∀ a i, i < E.ctLen lam q →
      Vw a (nx + (2 * i + 1)) = (E.enc lam a.1.1 p coins).getD i false := by
    intro a i _
    show (W (inp (X a))).getD _ false = _
    rw [hW]
    dsimp only
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn,
      Nat.add_sub_cancel_left]
    have e1 : lg.map (Sum.elim id
        (fun k => (List.ofFn (fun i : Fin nx => inp (X a) i)).getD k false)) =
        pack [a.1.1, p, coins] := (hlg a).symm
    rw [e1]
    have l1 : (pack [a.1.1, p, coins]).length = 2 * P + 2 * q + 2 * coins.length + 3 := by
      simp [pack, length_packOne, a.2.1, hp]; omega
    have h := (hF2 _ l1).2 (2 * i + 1)
    refine h.trans ?_
    rw [getD_packOne_odd, unpack_pack]
    rfl
  have wpk : Wired Vw (fun a => a.1.1) := by
    refine Wired.vars P (fun i => 2 * i.val + 1) (fun a => ?_)
    have : (fun i : Fin P => Vw a (2 * i.val + 1)) = fun i : Fin P => a.1.1.getD i false := by
      funext i
      have := i.2
      rw [hVw1 _ _ (by omega)]
      exact getD_pack_fst _ _ _ (by rw [a.2.1]; exact i.2)
    rw [this, ofFn_getD _ _ a.2.1]
  have wct : Wired Vw (fun a => a.1.2) := by
    refine Wired.vars C (fun i => 2 * P + 1 + (2 * i.val + 1)) (fun a => ?_)
    have : (fun i : Fin C => Vw a (2 * P + 1 + (2 * i.val + 1))) =
        fun i : Fin C => a.1.2.getD i false := by
      funext i
      have := i.2
      rw [hVw1 _ _ (by omega)]
      have h := getD_pack_snd a.1.1 a.1.2 i.val
      rwa [a.2.1] at h
    rw [this, ofFn_getD _ _ a.2.2]
  have wc : Wired Vw (fun a => E.enc lam a.1.1 p coins) := by
    refine Wired.vars (E.ctLen lam q) (fun i => nx + (2 * i.val + 1)) (fun a => ?_)
    have : (fun i : Fin (E.ctLen lam q) => Vw a (nx + (2 * i.val + 1))) =
        fun i : Fin (E.ctLen lam q) => (E.enc lam a.1.1 p coins).getD i false := by
      funext i
      exact hVw2 a i.val i.2
    rw [this, ofFn_getD _ _ (hlen _)]
  have w3 : ∀ f g k : Chal P C → Bits, Wired Vw f → Wired Vw g → Wired Vw k →
      Wired Vw (fun a => pack [f a, g a, k a]) := by
    intro f g k hf hg hk
    have := Wired.pack (V := Vw) [(0 : ℕ), 1, 2]
      (fun i a => if i = 0 then f a else if i = 1 then g a else k a) (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · simpa using hf
        · simpa using hg
        · simpa using hk)
    simpa using this
  have wmid : Wired Vw (fun a => pack (mid a.1.1 a.1.2)) := by
    rcases hmid with h | h | h <;> subst h
    · exact w3 _ _ _ wpk wc wct
    · exact w3 _ _ _ wpk wct wc
    · exact w3 _ _ _ wpk wct (Wired.const Vw [])
  have wR : Wired Vw (fun a => rebuilt V lam t (pack (mid a.1.1 a.1.2)) other) := by
    refine Wired.pack (V := Vw) (List.range (V.rounds lam))
      (fun ℓ a => if ℓ = t then pack (mid a.1.1 a.1.2) else other ℓ) (fun ℓ _ => ?_)
    by_cases h : ℓ = t
    · simpa [h] using wmid
    · simpa [h] using Wired.const Vw (other ℓ)
  obtain ⟨lR, hlR⟩ := wR
  have netR := net_rewire net0 lR
  obtain ⟨T', h1, h2, h3, h4, h5⟩ := exists_precompose T hs hnd _ _ netR nx
  refine ⟨T', h1, h2, h3, ?_, fun pk ct hpk hct => ?_⟩
  · refine h4.trans ?_
    have : nx + (nx + 2 + S * (S + 1)) + 2 = 2 * nx + 4 + S * (S + 1) := by omega
    rw [this]
  · let a : Chal P C := ⟨(pk, ct), hpk, hct⟩
    rw [h5 (pack [pk, ct]) (hX a)]
    exact congrArg T.accept (hlR a).symm

/-! ## The sample of round `r` -/

section Sample
variable (E : EncScheme) (V : Verifier) (lam : ℕ)

/-- The message of round `ℓ`; later previous secret keys are really encrypted for `ℓ ≤ j`. -/
def gmsg (r : ℕ) (head prev c : Bits) (j ℓ : ℕ) : Bits :=
  if ℓ < r then zeros ((hatV E V).qLen lam ℓ)
  else hatMessage E V lam ℓ (blockAt E V lam ℓ c)
    (if ℓ = r then head else zeros (V.qLen lam ℓ))
    (if ℓ = r then prev else if ℓ ≤ j then skAt E V lam c (ℓ - 1) else zeros (E.skLen lam))

def ghyb (r : ℕ) (head prev : Bits) (j : ℕ) (c : Bits) : Bits :=
  pack ((List.range (V.rounds lam)).map (gmsg E V lam r head prev c j))

def chainG (r : ℕ) (head prev c : Bits) : Bits := ghyb E V lam r head prev (V.rounds lam) c

lemma ghyb_low (r : ℕ) (head prev c : Bits) (j : ℕ) (hj : j ≤ r) :
    ghyb E V lam r head prev j c = ghyb E V lam r head prev 0 c := by
  unfold ghyb
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  unfold gmsg
  split_ifs <;> first | rfl | omega

lemma ghyb_sk (r : ℕ) (head prev c rg re : Bits) (j j' : ℕ) (hrj : r ≤ j)
    (hr : c.length = chainCoins E V lam) (ht : j + 1 < V.rounds lam)
    (hrg : rg.length = E.genCoins lam) (hre : re.length = E.encCoins lam (E.skLen lam))
    (hj : j' = j ∨ j' = j + 1) :
    ghyb E V lam r head prev j'
        (splice (splice c (blocksBefore E V lam (j + 1)) rg)
          (blocksBefore E V lam (j + 1) + E.genCoins lam +
            E.encCoins lam (V.qLen lam (j + 1))) re) =
      rebuilt V lam (j + 1)
        (skMid E V lam (j + 1) c (E.gen lam rg).1
          (E.enc lam (E.gen lam rg).1
            (if j' = j then zeros (E.skLen lam) else skAt E V lam c j) re))
        (gmsg E V lam r head prev c j) := by
  set t := j + 1 with htdef
  set bb := blocksBefore E V lam t with hbb
  set g := E.genCoins lam with hg
  set e := E.encCoins lam (V.qLen lam t) with he
  set es := E.encCoins lam (E.skLen lam) with hes
  have hbl : blockLen E V lam t = g + e + es := by
    simp [blockLen, htdef, hg, he, hes]
  have hle : bb + (g + e + es) ≤ chainCoins E V lam := hbl ▸ block_le E V lam t ht
  set r1 := splice c bb rg with hr1
  have l1 : r1.length = chainCoins E V lam := by
    rw [hr1, length_splice _ _ _ (by omega), hr]
  set r2 := splice r1 (bb + g + e) re with hr2
  have other : ∀ ℓ, ℓ ≠ t → blockAt E V lam ℓ r2 = blockAt E V lam ℓ c := by
    intro ℓ hℓ
    rw [hr2, blockAt_splice_ne E V lam r1 re _ t ℓ l1 ht (by omega) (by omega) hℓ, hr1,
      blockAt_splice_ne E V lam c rg _ t ℓ hr ht (by omega) (by omega) hℓ]
  have gp : genPart E lam (blockAt E V lam t r2) = rg := by
    show (slice r2 bb (blockLen E V lam t)).take g = rg
    rw [take_slice _ _ _ _ (by omega), hr2, slice_splice_disj _ _ _ _ _ (by omega)
      (Or.inl (by omega)), hr1, ← hrg]
    exact slice_splice_same _ _ _ (by omega)
  have ep : encPart E V lam t (blockAt E V lam t r2) =
      encPart E V lam t (blockAt E V lam t c) := by
    show ((slice r2 bb (blockLen E V lam t)).drop g).take e =
      ((slice c bb (blockLen E V lam t)).drop g).take e
    rw [take_drop_slice _ _ _ _ _ (by omega), take_drop_slice _ _ _ _ _ (by omega), hr2,
      slice_splice_disj _ _ _ _ _ (by omega) (Or.inl (by omega)), hr1,
      slice_splice_disj _ _ _ _ _ (by omega) (Or.inr (by omega))]
  have sp : skEncPart E V lam t (blockAt E V lam t r2) = re := by
    show (slice r2 bb (blockLen E V lam t)).drop (g + e) = re
    rw [drop_slice, show blockLen E V lam t - (g + e) = re.length by omega,
      show bb + (g + e) = bb + g + e by omega, hr2]
    exact slice_splice_same _ _ _ (by omega)
  unfold ghyb rebuilt
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  by_cases hℓ : ℓ = t
  · rw [if_pos hℓ, hℓ]
    have t0 : t ≠ 0 := by omega
    have tr : ¬ t < r := by omega
    have tr' : t ≠ r := by omega
    unfold gmsg hatMessage skMid
    simp only [if_neg t0, if_neg tr, if_neg tr', gp, ep, sp]
    have hsk : skAt E V lam r2 (t - 1) = skAt E V lam c j := by
      have : t - 1 = j := by omega
      rw [this]; unfold skAt; rw [other j (by omega)]
    rw [hsk]
    rcases hj with h | h
    · have : ¬ t ≤ j' := by omega
      rw [if_neg this, if_pos h]
    · have : t ≤ j' := by omega
      rw [if_pos this, if_neg (by omega : j' ≠ j)]
  · rw [if_neg hℓ]
    unfold gmsg
    by_cases h1 : ℓ < r
    · rw [if_pos h1, if_pos h1]
    rw [if_neg h1, if_neg h1, other ℓ hℓ]
    congr 1
    by_cases h2 : ℓ = r
    · rw [if_pos h2, if_pos h2]
    rw [if_neg h2, if_neg h2]
    have : (ℓ ≤ j') ↔ (ℓ ≤ j) := by omega
    simp only [this]
    by_cases h3 : ℓ ≤ j
    · rw [if_pos h3, if_pos h3]
      unfold skAt
      rw [other (ℓ - 1) (by omega)]
    · rw [if_neg h3, if_neg h3]

/-- The third component of the message of round `r`. -/
def third (r : ℕ) (prev c : Bits) (pk : Bits) : Bits :=
  if r = 0 then [] else E.enc lam pk prev (skEncPart E V lam r (blockAt E V lam r c))

lemma ghyb_head (r : ℕ) (head head' prev c rg re : Bits) (hr : c.length = chainCoins E V lam)
    (ht : r < V.rounds lam) (hrg : rg.length = E.genCoins lam)
    (hre : re.length = E.encCoins lam (V.qLen lam r)) :
    ghyb E V lam r head prev 0
        (splice (splice c (blocksBefore E V lam r) rg)
          (blocksBefore E V lam r + E.genCoins lam) re) =
      rebuilt V lam r
        (pack [(E.gen lam rg).1, E.enc lam (E.gen lam rg).1 head re,
          third E V lam r prev c (E.gen lam rg).1])
        (gmsg E V lam r head' prev c 0) := by
  set g := E.genCoins lam with hg
  set e := E.encCoins lam (V.qLen lam r) with he
  set bb := blocksBefore E V lam r with hbb
  have hbl : blockLen E V lam r = g + e + (if r = 0 then 0 else E.encCoins lam (E.skLen lam)) := by
    simp [blockLen, hg, he]
  have hble := block_le E V lam r ht
  have hle : bb + (g + e) ≤ chainCoins E V lam := by
    rw [← hbb] at hble
    omega
  set r1 := splice c bb rg with hr1
  have l1 : r1.length = chainCoins E V lam := by
    rw [hr1, length_splice _ _ _ (by omega), hr]
  set r2 := splice r1 (bb + g) re with hr2
  have other : ∀ ℓ, ℓ ≠ r → blockAt E V lam ℓ r2 = blockAt E V lam ℓ c := by
    intro ℓ hℓ
    rw [hr2, blockAt_splice_ne E V lam r1 re _ r ℓ l1 ht (by omega) (by omega) hℓ, hr1,
      blockAt_splice_ne E V lam c rg _ r ℓ hr ht (by omega) (by omega) hℓ]
  have gp : genPart E lam (blockAt E V lam r r2) = rg := by
    show (slice r2 bb (blockLen E V lam r)).take g = rg
    rw [take_slice _ _ _ _ (by omega), hr2, slice_splice_disj _ _ _ _ _ (by omega)
      (Or.inl (by omega)), hr1, ← hrg]
    exact slice_splice_same _ _ _ (by omega)
  have ep : encPart E V lam r (blockAt E V lam r r2) = re := by
    show ((slice r2 bb (blockLen E V lam r)).drop g).take e = re
    rw [take_drop_slice _ _ _ _ _ (by omega), hr2, ← hre]
    exact slice_splice_same _ _ _ (by omega)
  have sp : skEncPart E V lam r (blockAt E V lam r r2)
      = skEncPart E V lam r (blockAt E V lam r c) := by
    show (slice r2 bb (blockLen E V lam r)).drop (g + e)
      = (slice c bb (blockLen E V lam r)).drop (g + e)
    rw [drop_slice, drop_slice, hr2, slice_splice_disj _ _ _ _ _ (by omega)
      (Or.inr (by omega)), hr1, slice_splice_disj _ _ _ _ _ (by omega) (Or.inr (by omega))]
  unfold ghyb rebuilt
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  by_cases hℓ : ℓ = r
  · rw [if_pos hℓ, hℓ]
    unfold gmsg hatMessage third
    simp only [lt_irrefl, if_false, if_true, gp, ep, sp]
  · rw [if_neg hℓ]
    unfold gmsg
    by_cases h1 : ℓ < r
    · rw [if_pos h1, if_pos h1]
    have h0 : ¬ ℓ ≤ 0 := by omega
    rw [if_neg h1, if_neg h1, other ℓ hℓ]
    simp only [if_neg hℓ, if_neg h0]

end Sample

/-- The claim at round `r lam`. -/
theorem claimG (E : EncScheme) (hE : E.IsEfficient) (hsec : E.IsSemanticallySecure)
    (V : Verifier) (hV : V.IsEfficient) (r : ℕ → ℕ) (hrm : ∀ lam, r lam < V.rounds lam)
    (q0 q1 prev : ℕ → Bits)
    (hq0 : ∀ lam, (q0 lam).length = V.qLen lam (r lam))
    (hq1 : ∀ lam, (q1 lam).length = V.qLen lam (r lam))
    (hprev : ∀ lam, (prev lam).length = E.skLen lam) :
    CompIndist (chainCoins E V) (chainCoins E V)
      (fun lam => chainG E V lam (r lam) (q0 lam) (prev lam))
      (fun lam => chainG E V lam (r lam) (q1 lam) (prev lam)) := by
  intro T hT
  obtain ⟨hTv, ⟨PT, hPT⟩⟩ := hT
  obtain ⟨⟨Ppk, hpk⟩, ⟨Psk, hsk⟩, ⟨Pg, hgc⟩, ⟨sE, ⟨Q, hQ⟩, hct⟩, hgen, henclen, _, hEenc, _⟩ := hE
  obtain ⟨⟨Pm, hm⟩, _, ⟨sV, ⟨PV, hPV⟩, hqlen⟩, _, _, _⟩ := hV
  obtain ⟨sc, ⟨Q3, hQ3⟩, hcomp⟩ := hEenc
  set P1 : Polynomial ℕ := Ppk + Psk + Pg + PV with hP1
  set P2 : Polynomial ℕ := Q.comp (Polynomial.X + P1) with hP2
  set Bx : Polynomial ℕ := 2 * P1 + 2 * P2 + 2 with hBx
  set Bn : Polynomial ℕ := 4 * P1 + 2 * P2 + 3 with hBn
  set Sp : Polynomial ℕ := Q3.comp (Polynomial.X + Bn) with hSp
  set bnd : Polynomial ℕ := 2 * Bx + 10 * (2 * Bx + 4 + Sp * (Sp + 1)) + 2 * PT with hbnd
  have b1 : ∀ lam, E.pkLen lam ≤ P1.eval lam ∧ E.skLen lam ≤ P1.eval lam ∧
      E.genCoins lam ≤ P1.eval lam := by
    intro lam
    have := hpk lam
    have := hsk lam
    have := hgc lam
    simp only [hP1, Polynomial.eval_add]
    omega
  have bq : ∀ lam j, j < V.rounds lam → V.qLen lam j ≤ P1.eval lam := by
    intro lam j hj
    have := (hqlen lam j hj).trans (hPV lam)
    simp only [hP1, Polynomial.eval_add]
    omega
  have b2 : ∀ lam L, L ≤ P1.eval lam →
      E.encCoins lam L ≤ P2.eval lam ∧ E.ctLen lam L ≤ P2.eval lam := by
    intro lam L hL
    have h : sE (lam + L) ≤ P2.eval lam := by
      refine (hQ _).trans ?_
      simp only [hP2, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      exact eval_mono Q (by omega)
    exact ⟨(hct lam L).1.trans h, (hct lam L).2.trans h⟩
  let A : ℕ → ℕ → Bits → ℝ := fun lam j head =>
    avgCoins (chainCoins E V lam) fun c =>
      (T lam).accept (ghyb E V lam (r lam) head (prev lam) j c)
  let hd : ℕ → Bool → Bits := fun lam b => if b then q1 lam else q0 lam
  let gap : (lam : ℕ) → Option (Bool × Fin (V.rounds lam)) → ℝ := fun lam i =>
    match i with
    | none => |A lam 0 (q0 lam) - A lam 0 (q1 lam)|
    | some (b, j) => |A lam (j.val + 1) (hd lam b) - A lam j.val (hd lam b)|
  have red : ∀ lam i, ∃ (T' : QTest) (m0 m1 : Bits),
      IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = 1 ∧ T'.size ≤ bnd.eval lam ∧
      m0.length = m1.length ∧ m0.length ≤ P1.eval lam ∧
      gap lam i ≤ |E.challengeAccept T' lam m0 - E.challengeAccept T' lam m1| := by
    intro lam i
    have triv : gap lam i = 0 → ∃ (T' : QTest) (m0 m1 : Bits),
        IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = 1 ∧ T'.size ≤ bnd.eval lam ∧
        m0.length = m1.length ∧ m0.length ≤ P1.eval lam ∧
        gap lam i ≤ |E.challengeAccept T' lam m0 - E.challengeAccept T' lam m1| := by
      intro h
      refine ⟨T lam, [], [], (hTv lam).1, (hTv lam).2.1, (hTv lam).2.2, ?_, rfl, by simp,
        by rw [h]; exact abs_nonneg _⟩
      have : (T lam).size ≤ PT.eval lam := hPT lam
      simp only [hbnd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega
    have test : ∀ (L t : ℕ) (p : Bits), L ≤ P1.eval lam → t < V.rounds lam →
        p.length ≤ P1.eval lam →
        ∀ (coins : Bits), coins.length ≤ P2.eval lam → ∀ (other : ℕ → Bits)
          (mid : Bits → Bits → List Bits),
          (mid = (fun pk ct => [pk, E.enc lam pk p coins, ct]) ∨
            mid = (fun pk ct => [pk, ct, E.enc lam pk p coins]) ∨
            mid = (fun pk ct => [pk, ct, []])) →
          ∃ T' : QTest, IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = 1 ∧
            T'.size ≤ bnd.eval lam ∧
            ∀ pk ct : Bits, pk.length = E.pkLen lam → ct.length = E.ctLen lam L →
              T'.accept (pack [pk, ct]) =
                (T lam).accept (rebuilt V lam t (pack (mid pk ct)) other) := by
      intro L t p hL ht hp coins hcoins other mid hmid
      set n' := 2 * E.pkLen lam + 2 * p.length + 2 * coins.length + 3 with hn'
      have hn : n' ≤ Bn.eval lam := by
        have := (b1 lam).1
        simp only [hBn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
        omega
      have hS : sc (lam + n') ≤ Sp.eval lam := by
        refine (hQ3 _).trans ?_
        simp only [hSp, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact eval_mono Q3 (by omega)
      have henc := computedBySize_mono (hcomp lam n') hS
      obtain ⟨T', h1, h2, h3, h4, h5⟩ := exists_test' (T lam) (hTv lam).1 (hTv lam).2.1 E V lam
        (E.pkLen lam) (E.ctLen lam L) p.length (Sp.eval lam) p coins rfl
        (fun pk => henclen _ _ _ _) henc t other mid hmid
      refine ⟨T', h1, h2, h3.trans (hTv lam).2.2, h4.trans ?_, h5⟩
      have hx : 2 * E.pkLen lam + 2 * E.ctLen lam L + 2 ≤ Bx.eval lam := by
        have := (b1 lam).1
        have := (b2 lam L hL).2
        simp only [hBx, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
        omega
      have : (T lam).size ≤ PT.eval lam := hPT lam
      simp only [hbnd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega
    have pklen : ∀ rg, (E.gen lam rg).1.length = E.pkLen lam := fun rg => (hgen lam rg).1
    cases i with
    | none =>
      set t := r lam with htdef
      have ht : t < V.rounds lam := hrm lam
      set L := V.qLen lam t with hLdef
      have hL : L ≤ P1.eval lam := bq lam t ht
      let other : Bits → ℕ → Bits := fun c ℓ => gmsg E V lam t [] (prev lam) c 0 ℓ
      let coins : Bits → Bits := fun c => skEncPart E V lam t (blockAt E V lam t c)
      let mid : Bits → Bits → Bits → List Bits := fun c pk ct =>
        [pk, ct, third E V lam t (prev lam) c pk]
      have hmid : ∀ c : Bits, c.length = chainCoins E V lam → ∃ T' : QTest,
          IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = 1 ∧ T'.size ≤ bnd.eval lam ∧
            ∀ pk ct : Bits, pk.length = E.pkLen lam → ct.length = E.ctLen lam L →
              T'.accept (pack [pk, ct]) =
                (T lam).accept (rebuilt V lam t (pack (mid c pk ct)) (other c)) := by
        intro c _
        have hp : (prev lam).length ≤ P1.eval lam := by
          rw [hprev]; exact (b1 lam).2.1
        by_cases h0 : t = 0
        · refine test L t [] hL ht (by simp) [] (by simp) (other c) (mid c) (Or.inr (Or.inr ?_))
          funext pk ct
          simp only [mid, third, if_pos h0]
        · have hc : (coins c).length ≤ P2.eval lam := by
            have : (coins c).length ≤ E.encCoins lam (E.skLen lam) := by
              simp only [coins, skEncPart, blockAt, List.length_drop, List.length_take]
              have : blockLen E V lam t = E.genCoins lam + E.encCoins lam (V.qLen lam t)
                  + E.encCoins lam (E.skLen lam) := by simp [blockLen, h0]
              omega
            exact this.trans (b2 lam _ (b1 lam).2.1).1
          refine test L t (prev lam) hL ht hp (coins c) hc (other c) (mid c)
            (Or.inr (Or.inl ?_))
          funext pk ct
          simp only [mid, third, if_neg h0, coins]
      have T'ex : ∀ c : Bits, ∃ T' : QTest, c.length = chainCoins E V lam →
          IsState T'.advice ∧ T'.inW.Nodup ∧ T'.out.length = 1 ∧ T'.size ≤ bnd.eval lam ∧
            ∀ pk ct : Bits, pk.length = E.pkLen lam → ct.length = E.ctLen lam L →
              T'.accept (pack [pk, ct]) =
                (T lam).accept (rebuilt V lam t (pack (mid c pk ct)) (other c)) := by
        intro c
        by_cases hc : c.length = chainCoins E V lam
        · obtain ⟨T', hT'⟩ := hmid c hc
          exact ⟨T', fun _ => hT'⟩
        · exact ⟨T lam, fun h => absurd h hc⟩
      choose T' hT' using T'ex
      have hA : ∀ h : Bits, h.length = L → A lam 0 h =
          avgCoins (chainCoins E V lam) (fun c => E.challengeAccept (T' c) lam h) := by
        intro h hh
        have hbl : blocksBefore E V lam t + E.genCoins lam + E.encCoins lam L
            ≤ chainCoins E V lam := by
          have := block_le E V lam t ht
          have e : blockLen E V lam t = E.genCoins lam + E.encCoins lam L +
              (if t = 0 then 0 else E.encCoins lam (E.skLen lam)) := by
            simp [blockLen, ← hLdef]
          omega
        simp only [A, ← htdef]
        rw [avgCoins_resample (chainCoins E V lam)
            (blocksBefore E V lam t + E.genCoins lam) (E.encCoins lam L) hbl,
          avgCoins_resample (chainCoins E V lam) (blocksBefore E V lam t) (E.genCoins lam)
            (by omega)]
        refine avgCoins_congr _ fun c hc => ?_
        unfold EncScheme.challengeAccept
        rw [hh]
        refine avgCoins_congr _ fun rg hrg => ?_
        refine avgCoins_congr _ fun re hre => ?_
        rw [(hT' c hc).2.2.2.2 _ _ (pklen rg) (by rw [henclen, hh]),
          ghyb_head E V lam t h [] (prev lam) c rg re hc ht hrg (by rw [hre])]
      have hz : (q0 lam).length = L := hq0 lam
      have hq' : (q1 lam).length = L := hq1 lam
      have hex : ∃ c : Bits, c.length = chainCoins E V lam ∧
          |avgCoins (chainCoins E V lam) (fun c => E.challengeAccept (T' c) lam (q0 lam))
            - avgCoins (chainCoins E V lam) (fun c => E.challengeAccept (T' c) lam (q1 lam))|
          ≤ |E.challengeAccept (T' c) lam (q0 lam) - E.challengeAccept (T' c) lam (q1 lam)| :=
        exists_abs_avg_le (chainCoins E V lam)
          (fun c => E.challengeAccept (T' c) lam (q0 lam))
          (fun c => E.challengeAccept (T' c) lam (q1 lam))
      obtain ⟨c, hc, hr⟩ := hex
      obtain ⟨a1, a2, a3, a4, _⟩ := hT' c hc
      refine ⟨T' c, q0 lam, q1 lam, a1, a2, a3, a4, by rw [hz, hq'], by omega, ?_⟩
      simp only [gap]
      rw [hA _ hz, hA _ hq']
      exact hr
    | some p =>
      obtain ⟨b, j⟩ := p
      by_cases hj : j.val + 1 < V.rounds lam ∧ r lam ≤ j.val
      swap
      · refine triv ?_
        have : ghyb E V lam (r lam) (hd lam b) (prev lam) (j.val + 1)
            = ghyb E V lam (r lam) (hd lam b) (prev lam) j.val := by
          funext c
          by_cases h1 : r lam ≤ j.val
          · have h2 : ¬ j.val + 1 < V.rounds lam := fun h => hj ⟨h, h1⟩
            unfold ghyb
            congr 1
            refine List.map_congr_left fun ℓ hℓ => ?_
            have := List.mem_range.1 hℓ
            have e : (ℓ ≤ j.val + 1) ↔ (ℓ ≤ j.val) := by omega
            unfold gmsg
            simp only [e]
          · rw [ghyb_low E V lam _ _ _ c (j.val + 1) (by omega),
              ghyb_low E V lam _ _ _ c j.val (by omega)]
        simp only [gap, A, this, sub_self, abs_zero]
      obtain ⟨hj, hrj⟩ := hj
      set t := j.val + 1 with htdef
      set L := E.skLen lam with hLdef
      have hL : L ≤ P1.eval lam := (b1 lam).2.1
      let other : Bits → ℕ → Bits := fun c ℓ =>
        gmsg E V lam (r lam) (hd lam b) (prev lam) c j.val ℓ
      let coins : Bits → Bits := fun c => encPart E V lam t (blockAt E V lam t c)
      let mid : Bits → Bits → Bits → List Bits := fun c pk ct =>
        [pk, E.enc lam pk (zeros (V.qLen lam t)) (coins c), ct]
      have hcoins : ∀ c, (coins c).length ≤ P2.eval lam := fun c => by
        refine le_trans ?_ (b2 lam _ (bq lam t hj)).1
        simp only [coins, encPart, List.length_take]
        exact min_le_left _ _
      have T'ex := fun c => test L t (zeros (V.qLen lam t)) hL hj
        (by simpa [zeros] using bq lam t hj) (coins c) (hcoins c) (other c) (mid c) (Or.inl rfl)
      choose T' h1 h2 h3 h4 h5 using T'ex
      let msg : Bits → ℕ → Bits := fun c j' => if j' = j.val then zeros L else skAt E V lam c j.val
      have msglen : ∀ c j', (msg c j').length = L := by
        intro c j'
        simp only [msg]
        split_ifs
        · simp [zeros]
        · exact (hgen lam _).2
      have hA : ∀ j', (j' = j.val ∨ j' = t) → A lam j' (hd lam b) =
          avgCoins (chainCoins E V lam) (fun c => E.challengeAccept (T' c) lam (msg c j')) := by
        intro j' hj'
        have hbl : blocksBefore E V lam t + E.genCoins lam + E.encCoins lam (V.qLen lam t) +
            E.encCoins lam L ≤ chainCoins E V lam := by
          have := block_le E V lam t hj
          have e : blockLen E V lam t = E.genCoins lam + E.encCoins lam (V.qLen lam t) +
              E.encCoins lam L := by simp [blockLen, htdef, hLdef]
          omega
        simp only [A]
        rw [avgCoins_resample (chainCoins E V lam)
            (blocksBefore E V lam t + E.genCoins lam + E.encCoins lam (V.qLen lam t))
            (E.encCoins lam L) hbl,
          avgCoins_resample (chainCoins E V lam) (blocksBefore E V lam t) (E.genCoins lam)
            (by omega)]
        refine avgCoins_congr _ fun c hc => ?_
        unfold EncScheme.challengeAccept
        rw [msglen]
        refine avgCoins_congr _ fun rg hrg => ?_
        refine avgCoins_congr _ fun re hre => ?_
        rw [h5 c _ _ (pklen rg) (by rw [henclen, msglen]),
          ghyb_sk E V lam (r lam) (hd lam b) (prev lam) c rg re j.val j' hrj hc hj hrg hre hj']
        rfl
      obtain ⟨c, _, hr⟩ := exists_abs_avg_le (chainCoins E V lam)
        (fun c => E.challengeAccept (T' c) lam (msg c t))
        (fun c => E.challengeAccept (T' c) lam (msg c j.val))
      refine ⟨T' c, msg c t, msg c j.val, h1 c, h2 c, h3 c, h4 c, by rw [msglen, msglen],
        by rw [msglen]; exact hL, ?_⟩
      simp only [gap]
      rw [← htdef, hA t (Or.inr rfl), hA j.val (Or.inl rfl)]
      exact hr
  have worst : ∀ lam, ∃ i, ∀ i', gap lam i' ≤ gap lam i := fun lam => by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Option (Bool × Fin (V.rounds lam)))) (gap lam) Finset.univ_nonempty
    exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩
  choose iw hiw using worst
  have red' := fun lam => red lam (iw lam)
  choose T' m0 m1 c1 c2 c3 c4 c5 c6 c7 using red'
  have hneg := hsec T' ⟨fun lam => ⟨c1 lam, c2 lam, c3 lam⟩, bnd, c4⟩ m0 m1 c5 ⟨P1, c6⟩
  refine negligible_mul _ (fun lam => 2 * (V.rounds lam : ℝ) + 1) hneg
    (fun _ => by positivity) (2 * Pm + 1) _ (fun _ => abs_nonneg _) (fun lam => ?_) (fun lam => ?_)
  · set δ := |E.challengeAccept (T' lam) lam (m0 lam) - E.challengeAccept (T' lam) lam (m1 lam)|
      with hδ
    have hgap : ∀ i, gap lam i ≤ δ := fun i => (hiw lam i).trans (c7 lam)
    have e0 : ∀ h, avgCoins (chainCoins E V lam)
        (fun c => (T lam).accept (chainG E V lam (r lam) h (prev lam) c))
          = A lam (V.rounds lam) h := fun h => rfl
    have tele : ∀ b, |A lam (V.rounds lam) (hd lam b) - A lam 0 (hd lam b)| ≤
        (V.rounds lam : ℝ) * δ := by
      intro b
      rw [← Finset.sum_range_sub (fun j => A lam j (hd lam b))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ δ fun j hj => ?_).trans (by simp)
      exact hgap (some (b, ⟨j, Finset.mem_range.1 hj⟩))
    have t0 : |A lam (V.rounds lam) (q0 lam) - A lam 0 (q0 lam)| ≤ (V.rounds lam : ℝ) * δ :=
      tele false
    have t1 : |A lam (V.rounds lam) (q1 lam) - A lam 0 (q1 lam)| ≤ (V.rounds lam : ℝ) * δ :=
      tele true
    have th : |A lam 0 (q0 lam) - A lam 0 (q1 lam)| ≤ δ := hgap none
    show |avgCoins (chainCoins E V lam)
          (fun c => (T lam).accept (chainG E V lam (r lam) (q0 lam) (prev lam) c)) -
        avgCoins (chainCoins E V lam)
          (fun c => (T lam).accept (chainG E V lam (r lam) (q1 lam) (prev lam) c))| ≤
      (2 * (V.rounds lam : ℝ) + 1) * δ
    rw [e0, e0]
    rw [abs_le] at t0 t1 th ⊢
    constructor <;> nlinarith [t0.1, t0.2, t1.1, t1.2, th.1, th.2]
  · have : V.rounds lam ≤ Pm.eval lam := hm lam
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    push_cast
    have : (V.rounds lam : ℝ) ≤ ((Pm.eval lam : ℕ) : ℝ) := by exact_mod_cast this
    linarith

end TightPQRepetition.Main.Dev.T51H
end

section
set_option autoImplicit false

/-! The sampler of an arbitrary round: the messages concatenated, its circuits, and the transfer of
computational indistinguishability from the `pack` form. -/

namespace TightPQRepetition.Main.Dev.T51H

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.L54
  TightPQRepetition.Main.Dev.L37 TightPQRepetition.Main.Dev.C541

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

/-- The message of round `l` of the sample of round `r lam`. -/
def gc (r : ℕ → ℕ) (hd prev : ℕ → Bits) (lam : ℕ) (c : Bits) (l : ℕ) : Bits :=
  gmsg E V lam (r lam) (hd lam) (prev lam) c (V.rounds lam) l

def sampG (r : ℕ → ℕ) (hd prev : ℕ → Bits) (lam : ℕ) (c : Bits) : Bits :=
  (List.range (V.rounds lam)).flatMap fun l => gc E V r hd prev lam c l

include hE in
lemma hatMessage_length (lam l : ℕ) (b p sk : Bits) (hp : p.length = V.qLen lam l)
    (hsk : l = 0 ∨ sk.length = E.skLen lam) :
    (hatMessage E V lam l b p sk).length = eL E V lam l := by
  have henc := hE.2.2.2.2.2.1
  have hgen := hE.2.2.2.2.1
  have hq : eL E V lam l = (pack [zeros (E.pkLen lam), zeros (E.ctLen lam (V.qLen lam l)),
      zeros (if l = 0 then 0 else E.ctLen lam (E.skLen lam))]).length := rfl
  rw [hq]
  unfold hatMessage
  simp only [pack_cons, pack_nil, List.append_nil, List.length_append, length_packOne]
  by_cases h0 : l = 0
  · simp only [if_pos h0, henc, hgen, hp, zeros, List.length_replicate, List.length_nil]
  · have h1 := hsk.resolve_left h0
    simp only [if_neg h0, henc, hgen, hp, h1, zeros, List.length_replicate]

include hE in
lemma gc_length (r : ℕ → ℕ) (hd prev : ℕ → Bits) (lam : ℕ) (c : Bits) (l : ℕ)
    (hhd : (hd lam).length = V.qLen lam (r lam)) (hprev : (prev lam).length = E.skLen lam) :
    (gc E V r hd prev lam c l).length = eL E V lam l := by
  have hgen := hE.2.2.2.2.1
  unfold gc gmsg
  by_cases h1 : l < r lam
  · rw [if_pos h1]
    show (zeros ((hatV E V).qLen lam l)).length = _
    simp [zeros, eL]
  rw [if_neg h1]
  refine hatMessage_length E V hE lam l _ _ _ ?_ (Or.inr ?_)
  · split_ifs with h2
    · rw [hhd, h2]
    · simp [zeros]
  · split_ifs
    · exact hprev
    · exact (hgen _ _).2
    · simp [zeros]

include hE hV in
lemma sampG_efficient (r : ℕ → ℕ) (hd prev : ℕ → Bits)
    (hrm : ∀ lam, r lam < V.rounds lam)
    (hhd : ∀ lam, (hd lam).length = V.qLen lam (r lam))
    (hprev : ∀ lam, (prev lam).length = E.skLen lam) :
    Efficient (sampG E V r hd prev) := by
  let I := ℕ × ℕ
  let z : I → ℕ := fun i => i.1 + i.2
  let lam : I → ℕ := fun i => i.1
  let n : I → ℕ := fun i => i.2
  have hlam : PB z lam := PB.le (PB.self z) fun i => Nat.le_add_right _ _
  have hn : PB z n := PB.le (PB.self z) fun i => Nat.le_add_left _ _
  let D : I → Dom := fun i => Dom.str (n i)
  have hnD : PB z (fun i => (D i).n) := hn
  have hin : PS D z (fun _ a => a.1) := PS.input hn
  have hm : PB z (fun i => V.rounds (lam i)) := pb_rounds V hV hlam
  obtain ⟨sq, hsq, hq⟩ := qLen_bound V hV
  have hsk0 : PB z (fun i => E.skLen (lam i)) := PB.polyBound hE.2.1 hlam fun _ => le_rfl
  let J := Σ i : I, Fin (V.rounds (lam i))
  let DJ : J → Dom := fun y => D y.1
  let zJ : J → ℕ := fun y => z y.1
  have hnJ : PB zJ (fun y => (DJ y).n) := pb_sg hnD
  have hlamJ : PB zJ (fun y => lam y.1) := pb_sg hlam
  have hl : PB zJ (fun y => y.2.val) := pb_idx hm
  have hr : PS DJ zJ (fun _ a => a.1) := PS.sg (T := fun i => V.rounds (lam i)) hin
  have hblk : ∀ l : J → ℕ, PS DJ zJ (fun y a => blockAt E V (lam y.1) (l y) a.1) := fun l =>
    PS.take (PS.drop hr (fun y => blocksBefore E V (lam y.1) (l y)))
      (fun y => blockLen E V (lam y.1) (l y))
  have hgen : ∀ (l : J → ℕ) (k : ℕ), PS DJ zJ (fun y a => (unpack (pack
      [(E.gen (lam y.1) (genPart E (lam y.1) (blockAt E V (lam y.1) (l y) a.1))).1,
        (E.gen (lam y.1) (genPart E (lam y.1) (blockAt E V (lam y.1) (l y) a.1))).2])).getD
          k []) := fun l k =>
    PS.item hnJ (gen_PS E hE hlamJ (PS.take (hblk l) (fun y => E.genCoins (lam y.1))))
      (k := fun _ => k) (PB.const _ k)
  have hpk : PS DJ zJ (fun y a => (E.gen (lam y.1)
      (genPart E (lam y.1) (blockAt E V (lam y.1) y.2.val a.1))).1) :=
    (hgen (fun y => y.2.val) 0).congr fun y a => by rw [C541.unpack_pack]; rfl
  have hsk : PS DJ zJ (fun y a => (E.gen (lam y.1)
      (genPart E (lam y.1) (blockAt E V (lam y.1) (y.2.val - 1) a.1))).2) :=
    (hgen (fun y => y.2.val - 1) 1).congr fun y a => by rw [C541.unpack_pack]; rfl
  have hsklen : PB zJ (fun y => E.skLen (lam y.1)) :=
    pb_sg (T := fun i => V.rounds (lam i)) hsk0
  have hprevJ : PS DJ zJ (fun y _ => prev (lam y.1)) :=
    PS.const _ (M := fun y => E.skLen (lam y.1)) hsklen fun y => le_of_eq (hprev _)
  have hql : PB zJ (fun y => V.qLen (lam y.1) y.2.val) :=
    PB.polyBound hsq (PB.add hlamJ hl) fun y => hq _ _
  have hp : PS DJ zJ (fun y _ => if y.2.val = r (lam y.1) then hd (lam y.1)
      else zeros (V.qLen (lam y.1) y.2.val)) := by
    refine PS.const _ (M := fun y => V.qLen (lam y.1) y.2.val) hql fun y => ?_
    split_ifs with h
    · rw [hhd, h]
    · simp [zeros]
  have hencP : PS DJ zJ (fun y a => encPart E V (lam y.1) y.2.val
      (blockAt E V (lam y.1) y.2.val a.1)) :=
    PS.take (PS.drop (hblk fun y => y.2.val) (fun y => E.genCoins (lam y.1)))
      (fun y => E.encCoins (lam y.1) (V.qLen (lam y.1) y.2.val))
  have hskP : PS DJ zJ (fun y a => skEncPart E V (lam y.1) y.2.val
      (blockAt E V (lam y.1) y.2.val a.1)) :=
    PS.drop (hblk fun y => y.2.val)
      (fun y => E.genCoins (lam y.1) + E.encCoins (lam y.1) (V.qLen (lam y.1) y.2.val))
  have hsk' := PS.ite (PBl.const (D := DJ) (z := zJ)
    (fun y => decide (y.2.val = r (lam y.1)))) hprevJ hsk
  have h3 := PS.ite (PBl.const (D := DJ) (z := zJ) (fun y => decide (y.2.val = 0))) PS.nil
    (enc_PS E hE hlamJ hpk hsk' hskP)
  have all := PS.append (PS.append (PS.packOne hpk)
    (PS.packOne (enc_PS E hE hlamJ hpk hp hencP))) (PS.packOne h3)
  have heL : PB zJ (fun y => eL E V (lam y.1) y.2.val) := pb_eL E V hE hV hlamJ hl
  have hz : PS DJ zJ (fun y _ => zeros (eL E V (lam y.1) y.2.val)) :=
    PS.const _ (M := fun y => eL E V (lam y.1) y.2.val) heL fun y => by simp [zeros]
  have hfull := PS.ite (PBl.const (D := DJ) (z := zJ)
    (fun y => decide (y.2.val < r (lam y.1)))) hz all
  have hmsg : PS DJ zJ (fun y a => gc E V r hd prev (lam y.1) a.1 y.2.val) := by
    refine hfull.congr fun y a => ?_
    have hle : y.2.val ≤ V.rounds (lam y.1) := le_of_lt y.2.2
    unfold gc gmsg hatMessage skAt
    simp only [decide_eq_true_eq]
    by_cases h1 : y.2.val < r (lam y.1)
    · rw [if_pos h1, if_pos h1]
      rfl
    rw [if_neg h1, if_neg h1]
    simp [pack, hle]
  have hs := PS.concat hnD hm (f := fun i l a => gc E V r hd prev (lam i) a.1 l) hmsg
  have hs' : PS (fun i => Dom.str (n i)) z (fun i a => sampG E V r hd prev (lam i) a.1) := hs
  obtain ⟨S, hS, hc⟩ := computed_of_PS (f := fun i x => sampG E V r hd prev (lam i) x) hs'
  obtain ⟨c, d, hb⟩ := hS
  refine ⟨fun m => c * (m + 1) ^ d, polyBound_mul (polyBound_const c)
    (polyBound_pow (polyBound_add polyBound_id (polyBound_const 1)) d), fun lam0 n0 => ?_⟩
  exact computedBySize_mono (hc (lam0, n0)) (hb (lam0, n0))

include hE hV in
/-- Indistinguishability of the `pack` forms gives it for the concatenated forms. -/
lemma indist_transfer' (c : ℕ → ℕ) (msg0 msg1 : ℕ → Bits → ℕ → Bits)
    (h0 : ∀ lam r l, (msg0 lam r l).length = eL E V lam l)
    (h1 : ∀ lam r l, (msg1 lam r l).length = eL E V lam l)
    (hb : PolyBound fun lam => (msgLens E V lam).sum)
    (hr : PolyBound fun lam => V.rounds lam)
    (h : CompIndist c c (fun lam r => pack ((List.range (V.rounds lam)).map (msg0 lam r)))
      (fun lam r => pack ((List.range (V.rounds lam)).map (msg1 lam r)))) :
    CompIndist c c (fun lam r => (List.range (V.rounds lam)).flatMap (msg0 lam r))
      (fun lam r => (List.range (V.rounds lam)).flatMap (msg1 lam r)) := by
  intro T hT
  set nx : ℕ → ℕ := fun lam => 2 * (msgLens E V lam).sum + V.rounds lam with hnx
  have key : ∀ lam, ∃ T' : QTest, IsState T'.advice ∧ T'.inW.Nodup ∧
      T'.out.length = (T lam).out.length ∧
      T'.size ≤ 2 * nx lam + 10 * (msgLens E V lam).sum + 2 * (T lam).size ∧
      ∀ M : List Bits, M.length = V.rounds lam → M.map List.length = msgLens E V lam →
        T'.accept (pack M) = (T lam).accept M.flatten := by
    intro lam
    set ps := wire (msgLens E V lam) with hps
    set F : (ℕ → Bool) → List Bool := fun z => List.ofFn fun i : Fin ps.length => z (ps.get i)
      with hF
    have hN : Net F (msgLens E V lam).sum := by
      have := Net.ofFn (fun (i : Fin ps.length) z => z (ps.get i)) 1 (fun i => Net.input _)
      rw [mul_one] at this
      exact this.mono (le_of_eq (by rw [hps, wire_length]))
    obtain ⟨T', a1, a2, a3, a4, a5⟩ := exists_precompose (T lam) (hT.1 lam).1 (hT.1 lam).2.1
      F _ hN (nx lam)
    refine ⟨T', a1, a2, a3, a4, fun M hM hlens => ?_⟩
    have hlen : (pack M).length = nx lam := by
      rw [pack_len', hlens, hM]
    rw [a5 _ hlen]
    congr 1
    have : F (inp (pack M)) = ps.map (fun i => (pack M).getD i false) := by
      rw [hF]
      show List.ofFn (fun i : Fin ps.length => (pack M).getD (ps.get i) false) = _
      rw [List.ofFn_eq_map]
      conv_rhs => rw [← List.map_get_finRange ps]
      rw [List.map_map]
      rfl
    rw [this, hps, ← hlens, wire_get]
  choose T' k1 k2 k3 k4 k5 using key
  have hT' : IsQTestFamily T' := by
    refine ⟨fun lam => ⟨k1 lam, k2 lam, (k3 lam).trans (hT.1 lam).2.2⟩, ?_⟩
    refine pbound_le (g := fun lam => 2 * (2 * (msgLens E V lam).sum + V.rounds lam)
      + 10 * (msgLens E V lam).sum + 2 * (T lam).size) ?_ k4
    exact polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2)
      (polyBound_add (polyBound_mul (polyBound_const 2) hb) hr))
      (polyBound_mul (polyBound_const 10) hb)) (polyBound_mul (polyBound_const 2) hT.2)
  have := h T' hT'
  have e : ∀ (msg : ℕ → Bits → ℕ → Bits), (∀ lam r l, (msg lam r l).length = eL E V lam l) →
      ∀ lam, avgCoins (c lam)
          (fun r => (T' lam).accept (pack ((List.range (V.rounds lam)).map (msg lam r))))
        = avgCoins (c lam)
          (fun r => (T lam).accept ((List.range (V.rounds lam)).flatMap (msg lam r))) := by
    intro msg hmsg lam
    unfold avgCoins
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    show (T' lam).accept (pack ((List.range (V.rounds lam)).map (msg lam (toBits r))))
      = (T lam).accept ((List.range (V.rounds lam)).flatMap (msg lam (toBits r)))
    rw [k5 lam ((List.range (V.rounds lam)).map (msg lam (toBits r)))
      (by rw [List.length_map, List.length_range]) (by
        rw [List.map_map]
        exact List.map_congr_left fun l _ => hmsg lam _ l), List.flatMap_def]
  simpa only [e msg0 h0, e msg1 h1] using this

include hE hV in
/-- Claim 5.4.1 for the concatenated sample of round `r lam`. -/
lemma indist_round (hsec : E.IsSemanticallySecure) (r : ℕ → ℕ) (hrm : ∀ lam, r lam < V.rounds lam)
    (q0 q1 prev : ℕ → Bits)
    (hq0 : ∀ lam, (q0 lam).length = V.qLen lam (r lam))
    (hq1 : ∀ lam, (q1 lam).length = V.qLen lam (r lam))
    (hprev : ∀ lam, (prev lam).length = E.skLen lam)
    (hb : PolyBound fun lam => (msgLens E V lam).sum) :
    CompIndist (chainCoins E V) (chainCoins E V) (sampG E V r q0 prev) (sampG E V r q1 prev) := by
  have h := claimG E hE hsec V hV r hrm q0 q1 prev hq0 hq1 hprev
  exact indist_transfer' E V hE hV (chainCoins E V)
    (fun lam c l => gc E V r q0 prev lam c l) (fun lam c l => gc E V r q1 prev lam c l)
    (fun lam c l => gc_length E V hE r q0 prev lam c l (hq0 lam) (hprev lam))
    (fun lam c l => gc_length E V hE r q1 prev lam c l (hq1 lam) (hprev lam))
    hb hV.1 h

end TightPQRepetition.Main.Dev.T51H
end

section
set_option autoImplicit false

/-! The state of the sampler, with uniform coins in all rounds, and the unitary on `R` which takes
`|Enc(·)_r⟩` (with the earlier registers in `|0⟩`) to it. -/

namespace TightPQRepetition.Main.Dev.T51H

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.RedCtx
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L54
  TightPQRepetition.Main.Dev.C541
open scoped ComplexConjugate Classical ComplexOrder

variable (x : RedCtx)

/-! ### The state of the sampler -/

noncomputable def sam (r0 : Fin x.m) (hd prev : Bits) : Bits → Bits :=
  sampG x.E x.V (fun _ => (r0 : ℕ)) (fun _ => hd) (fun _ => prev) x.lam

noncomputable def encAll (r0 : Fin x.m) (hd prev : Bits) : EuclideanSpace ℂ x.RE :=
  WithLp.toLp 2 fun p =>
    if ∀ l : Fin x.m, toBits (p.2 l)
        = gmsg x.E x.V x.lam r0 hd prev (catL (rf x) p.1) x.m l
    then ((((Real.sqrt 2) ^ cc x)⁻¹ : ℝ) : ℂ) else 0

section Std

variable {c0 : ℝ} (h : x.Standing c0) (r0 : Fin x.m) (hd prev : Bits)
  (hhd : hd.length = x.V.qLen x.lam r0) (hprev : prev.length = x.E.skLen x.lam)

include h hhd hprev in
lemma gc_len (c : Bits) (l : ℕ) :
    (gmsg x.E x.V x.lam r0 hd prev c x.m l).length = x.eLen l :=
  gc_length x.E x.V h.scheme (fun _ => (r0 : ℕ)) (fun _ => hd) (fun _ => prev) x.lam c l hhd
    hprev

lemma sam_ofFn (c : Bits) : sam x r0 hd prev c
    = (List.ofFn fun l : Fin x.m => gmsg x.E x.V x.lam r0 hd prev c x.m l).flatten := by
  unfold sam sampG gc
  rw [List.flatMap_def]
  congr 1
  show (List.range x.m).map _ = _
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

include h hhd hprev in
lemma sam_length (c : Bits) : (sam x r0 hd prev c).length = ee x := by
  show _ = ∑ l, ef x l
  rw [sam_ofFn, List.length_flatten, List.map_ofFn, ← List.sum_ofFn]
  congr 1
  exact congrArg List.ofFn (funext fun l => gc_len x h r0 hd prev hhd hprev c l)

include h hhd hprev in
lemma ham_all (r : x.Rr) (e : x.Ee) :
    sampleAmp (cc x) (ee x) (sam x r0 hd prev) (catE (rf x) r) (catE (ef x) e)
      = encAll x r0 hd prev (r, e) := by
  unfold sampleAmp encAll
  refine if_congr ?_ rfl rfl
  rw [toBits_catE, toBits_catE, sam_ofFn]
  unfold catL
  constructor
  · intro heq l
    have := eq_of_flatten_eq _ _ (by
      rw [List.map_ofFn, List.map_ofFn]
      refine congrArg List.ofFn (funext fun l => ?_)
      simp only [Function.comp, gc_len x h r0 hd prev hhd hprev]
      simp [toBits]) heq
    exact congrFun (List.ofFn_injective this) l
  · intro heq
    exact congrArg List.flatten (congrArg List.ofFn (funext heq))

/-! ### Equal marginals on `E` -/

/-- The condition on `R E` of both states, apart from the earlier coins. -/
def Qc (r0 : Fin x.m) (hd prev : Bits) (r : x.Rr) (e : x.Ee) : Prop :=
  (∀ l : Fin x.m, l < r0 → e l = fun _ => false) ∧
    ∀ l : Fin x.m, r0 ≤ l → toBits (e l) = x.msgAt r0 hd prev r l

lemma Qc_congr (r r' : x.Rr) (e : x.Ee) (hr : ∀ l : Fin x.m, ¬ l < r0 → r l = r' l) :
    Qc x r0 hd prev r e ↔ Qc x r0 hd prev r' e := by
  unfold Qc
  refine and_congr_right fun _ => forall_congr' fun l => imp_congr_right fun hl => ?_
  have e1 : x.msgAt r0 hd prev r l = x.msgAt r0 hd prev r' l := by
    unfold RedCtx.msgAt
    rw [hr l (not_lt.2 hl)]
    congr 1
    split_ifs with h1 h2
    · rfl
    · have hlt : (r0 : ℕ) < (l : ℕ) := lt_of_le_of_ne hl (fun e => h1 (Fin.ext e.symm))
      rw [hr ⟨(l : ℕ) - 1, h2⟩ (fun hh => by
        have : (l : ℕ) - 1 < (r0 : ℕ) := hh
        omega)]
    · rfl
  rw [e1]

include h in
lemma all_cond (prev' : Bits) (hp : (r0 : ℕ) = 0 ∨ prev' = prev) (r : x.Rr) (e : x.Ee) :
    (∀ l : Fin x.m, toBits (e l) = gmsg x.E x.V x.lam r0 hd prev (catL (rf x) r) x.m l)
      ↔ Qc x r0 hd prev' r e := by
  have low : ∀ l : Fin x.m, l < r0 →
      (toBits (e l) = gmsg x.E x.V x.lam r0 hd prev (catL (rf x) r) x.m l
        ↔ e l = fun _ => false) := by
    intro l hl
    have hz : gmsg x.E x.V x.lam r0 hd prev (catL (rf x) r) x.m l
        = toBits (fun _ : Fin (x.eLen l) => false) := by
      unfold gmsg
      rw [if_pos (show (l : ℕ) < (r0 : ℕ) from hl)]
      show zeros (x.eLen l) = _
      simp [zeros, toBits, List.ofFn_const]
    rw [hz]
    exact ⟨fun k => Dev.L56.toBits_injective k, fun k => by rw [k]⟩
  have high : ∀ l : Fin x.m, r0 ≤ l →
      gmsg x.E x.V x.lam r0 hd prev (catL (rf x) r) x.m l = x.msgAt r0 hd prev' r l := by
    intro l hl
    have h1 : ¬ (l : ℕ) < (r0 : ℕ) := not_lt.2 (show (r0 : ℕ) ≤ (l : ℕ) from hl)
    unfold gmsg RedCtx.msgAt
    rw [if_neg h1, blockAt_catL x r l]
    by_cases h2 : l = r0
    · have h2' : (l : ℕ) = (r0 : ℕ) := congrArg Fin.val h2
      rw [if_pos h2', if_pos h2, if_pos h2', if_pos h2]
      rcases hp with hp | hp
      · unfold hatMessage
        have h0 : (l : ℕ) = 0 := by omega
        rw [if_pos h0, if_pos h0]
      · rw [hp]
    · have h2' : (l : ℕ) ≠ (r0 : ℕ) := fun e => h2 (Fin.ext e)
      have hlm : (l : ℕ) ≤ x.m := le_of_lt l.2
      have hlt : (l : ℕ) - 1 < x.m := by have := l.2; omega
      rw [if_neg h2', if_neg h2, if_neg h2', if_neg h2, if_pos hlm, dif_pos hlt]
      have := blockAt_catL x r ⟨(l : ℕ) - 1, hlt⟩
      simp only at this
      unfold skAt RedCtx.skOf
      rw [this]
  unfold Qc
  constructor
  · intro k
    refine ⟨fun l hl => (low l hl).1 (k l), fun l hl => ?_⟩
    rw [← high l hl]
    exact k l
  · intro k l
    by_cases hl : l < r0
    · exact (low l hl).2 (k.1 l hl)
    · rw [high l (not_lt.1 hl)]
      exact k.2 l (not_lt.1 hl)

include h in
lemma marginal (prev' : Bits) (hp : (r0 : ℕ) = 0 ∨ prev' = prev) (e : x.Ee) :
    ∑ r : x.Rr, ‖encAll x r0 hd prev (r, e)‖ ^ 2
      = ∑ r : x.Rr, ‖x.encState r0 hd prev' (r, e)‖ ^ 2 := by
  set Lb : ℕ := ∑ l : Fin x.m, if l < r0 then x.rLen l else 0 with hLb
  set La : ℕ := ∑ l : Fin x.m, if r0 ≤ l then x.rLen l else 0 with hLa
  have hsum : cc x = Lb + La := by
    rw [hLb, hLa, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l < r0
    · rw [if_pos hl, if_neg (not_le.2 hl), Nat.add_zero]
    · rw [if_neg hl, if_pos (not_lt.1 hl), Nat.zero_add]
  have nsqc : ∀ L : ℕ, ‖((((Real.sqrt 2) ^ L)⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((2 : ℝ) ^ L)⁻¹ := by
    intro L
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sqrt_inv_sq]
  have l1 : ∀ r : x.Rr, ‖encAll x r0 hd prev (r, e)‖ ^ 2
      = ((2 : ℝ) ^ cc x)⁻¹ * (if Qc x r0 hd prev' r e then 1 else 0) := by
    intro r
    have : encAll x r0 hd prev (r, e)
        = if Qc x r0 hd prev' r e then ((((Real.sqrt 2) ^ cc x)⁻¹ : ℝ) : ℂ) else 0 :=
      if_congr (all_cond x h r0 hd prev prev' hp r e) rfl rfl
    rw [this]
    split_ifs
    · rw [nsqc, mul_one]
    · simp
  have l2 : ∀ r : x.Rr, ‖x.encState r0 hd prev' (r, e)‖ ^ 2
      = ((2 : ℝ) ^ La)⁻¹ *
        (if (∀ l : Fin x.m, l < r0 → r l = fun _ => false) ∧ Qc x r0 hd prev' r e then 1
          else 0) := by
    intro r
    have : x.encState r0 hd prev' (r, e)
        = if (∀ l : Fin x.m, l < r0 → r l = fun _ => false) ∧ Qc x r0 hd prev' r e then
            ((((Real.sqrt 2) ^ La)⁻¹ : ℝ) : ℂ) else 0 := by
      refine if_congr ?_ rfl rfl
      unfold Qc
      constructor
      · rintro ⟨a, b⟩
        exact ⟨fun l hl => (a l hl).1, fun l hl => (a l hl).2, b⟩
      · rintro ⟨a, b, c⟩
        exact ⟨fun l hl => ⟨a l hl, b l hl⟩, c⟩
    rw [this]
    split_ifs
    · rw [nsqc, mul_one]
    · simp
  simp only [l1, l2, ← Finset.mul_sum]
  -- count
  set P : Fin x.m → Prop := fun l => l < r0 with hP
  set Φe := Equiv.piEquivPiSubtypeProd P (fun l : Fin x.m => Qubits (x.rLen l)) with hΦ
  have split : ∀ F : x.Rr → ℝ, ∑ r : x.Rr, F r = ∑ a, ∑ b, F (Φe.symm (a, b)) := by
    intro F
    rw [← Φe.symm.sum_comp, Fintype.sum_prod_type]
  set z : (i : {l : Fin x.m // P l}) → Qubits (x.rLen i.1) := fun _ _ => false with hz
  have hQ : ∀ a b, Qc x r0 hd prev' (Φe.symm (a, b)) e ↔ Qc x r0 hd prev' (Φe.symm (z, b)) e := by
    intro a b
    refine Qc_congr x r0 hd prev' _ _ e fun l hl => ?_
    have hl' : ¬ P l := hl
    simp only [hΦ, Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg hl']
  have hZ : ∀ a b, (∀ l : Fin x.m, l < r0 → Φe.symm (a, b) l = fun _ => false) ↔ a = z := by
    intro a b
    constructor
    · intro k
      funext i
      have := k i.1 i.2
      have hi : P i.1 := i.2
      simp only [hΦ, Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi] at this
      exact this
    · intro k l hl
      have hl' : P l := hl
      simp only [hΦ, Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hl', k, hz]
  rw [split, split]
  have c1 : ∑ a, ∑ b, (if Qc x r0 hd prev' (Φe.symm (a, b)) e then (1 : ℝ) else 0)
      = (Fintype.card ((i : {l : Fin x.m // P l}) → Qubits (x.rLen i.1)) : ℝ) *
        ∑ b, (if Qc x r0 hd prev' (Φe.symm (z, b)) e then (1 : ℝ) else 0) := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => if_congr (hQ a b) rfl rfl,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have c2 : ∑ a, ∑ b, (if (∀ l : Fin x.m, l < r0 → Φe.symm (a, b) l = fun _ => false) ∧
        Qc x r0 hd prev' (Φe.symm (a, b)) e then (1 : ℝ) else 0)
      = ∑ b, (if Qc x r0 hd prev' (Φe.symm (z, b)) e then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single z]
    · exact Finset.sum_congr rfl fun b _ => if_congr (and_iff_right ((hZ z b).2 rfl)) rfl rfl
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => if_neg fun k => ha ((hZ a b).1 k.1)
    · simp
  have card : Fintype.card ((i : {l : Fin x.m // P l}) → Qubits (x.rLen i.1)) = 2 ^ Lb := by
    rw [Fintype.card_pi]
    have : ∀ i : {l : Fin x.m // P l}, Fintype.card (Qubits (x.rLen i.1)) = 2 ^ x.rLen i.1 :=
      fun i => by simp [Qubits]
    simp only [this]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [hLb, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun l => by simp)
      (fun l => x.rLen l)).symm
  rw [c1, c2, card, hsum, pow_add]
  push_cast
  field_simp

end Std

/-! ### The unitary on `R` -/

section House

variable (φ φ' : EuclideanSpace ℂ x.RE)

noncomputable def vv (e : x.Ee) (r : x.Rr) : ℂ := φ (r, e) - φ' (r, e)

noncomputable def kap' (e : x.Ee) : ℝ := 2 / ∑ r : x.Rr, ‖vv x φ φ' e r‖ ^ 2

/-- The reflection on `R E`, controlled on `E`. -/
noncomputable def Wm : Matrix x.RE x.RE ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then
    (if p.1 = q.1 then 1 else 0)
      - (kap' x φ φ' p.2 : ℂ) * vv x φ φ' p.2 p.1 * conj (vv x φ φ' p.2 q.1) else 0

noncomputable def Vm : Matrix x.Sp x.Sp ℂ :=
  Matrix.of fun s s' => if s.1 = s'.1 then Wm x φ φ' s.2 s'.2 else 0

lemma Wm_star : (Wm x φ φ')ᴴ = Wm x φ φ' := by
  ext ⟨r, e⟩ ⟨r', e'⟩
  rw [conjTranspose_apply]
  unfold Wm
  simp only [Matrix.of_apply]
  by_cases h : e = e'
  · subst h
    simp only [if_true, star_sub, star_mul', RCLike.star_def, Complex.conj_conj,
      Complex.conj_ofReal, apply_ite (starRingEnd ℂ), map_one, map_zero]
    have : (r' = r) ↔ (r = r') := eq_comm
    simp only [this]
    ring
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma Wm_apply (f : x.RE → ℂ) (r : x.Rr) (e : x.Ee) :
    (Wm x φ φ' *ᵥ f) (r, e)
      = f (r, e) - (kap' x φ φ' e : ℂ) * vv x φ φ' e r *
          ∑ r' : x.Rr, conj (vv x φ φ' e r') * f (r', e) := by
  show ∑ q, Wm x φ φ' (r, e) q * f q = _
  rw [Fintype.sum_prod_type]
  have h1 : ∀ r' : x.Rr, ∑ e' : x.Ee, Wm x φ φ' (r, e) (r', e') * f (r', e')
      = ((if r = r' then 1 else 0)
          - (kap' x φ φ' e : ℂ) * vv x φ φ' e r * conj (vv x φ φ' e r')) * f (r', e) := by
    intro r'
    rw [Finset.sum_eq_single e]
    · simp [Wm]
    · intro e' _ he'
      simp [Wm, Ne.symm he']
    · simp
  simp only [h1, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun r' _ => by ring

lemma kap_mul (e : x.Ee) (r : x.Rr) :
    (kap' x φ φ' e : ℂ) * (∑ r' : x.Rr, conj (vv x φ φ' e r') * vv x φ φ' e r') * vv x φ φ' e r
      = 2 * vv x φ φ' e r := by
  set S : ℝ := ∑ r : x.Rr, ‖vv x φ φ' e r‖ ^ 2 with hS
  have h1 : ∑ r' : x.Rr, conj (vv x φ φ' e r') * vv x φ φ' e r' = (S : ℂ) := by
    rw [hS]
    push_cast
    exact Finset.sum_congr rfl fun r' _ => Complex.conj_mul' _
  rw [h1]
  by_cases h0 : S = 0
  · have : vv x φ φ' e r = 0 := by
      rw [hS, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h0
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h0 r (Finset.mem_univ _)))
    rw [this]
    simp
  · have : kap' x φ φ' e * S = 2 := by
      unfold kap'
      rw [← hS, div_mul_cancel₀ _ h0]
    rw [← Complex.ofReal_mul, this]
    norm_num

lemma Wm_sq : Wm x φ φ' * Wm x φ φ' = 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun f => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext ⟨r, e⟩
  rw [Wm_apply]
  simp only [Wm_apply]
  set k : ℂ := (kap' x φ φ' e : ℂ) with hk
  set v := vv x φ φ' e with hv
  set T : ℂ := ∑ r' : x.Rr, conj (v r') * f (r', e) with hT
  have h0 : ∑ r' : x.Rr, conj (v r') * (k * v r' * T)
      = (k * T) * ∑ r' : x.Rr, conj (v r') * v r' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r' _ => by ring
  have h1 : ∑ r' : x.Rr, conj (v r') * (f (r', e) - k * v r' * T)
      = T - k * (∑ r' : x.Rr, conj (v r') * v r') * T := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h0, ← hT]
    ring
  rw [h1]
  have h2 := kap_mul x φ φ' e r
  rw [← hk, ← hv] at h2
  linear_combination (k * T) * h2

lemma Vm_star : (Vm x φ φ')ᴴ = Vm x φ φ' := by
  ext ⟨w, re⟩ ⟨w', re'⟩
  rw [conjTranspose_apply]
  unfold Vm
  simp only [Matrix.of_apply]
  by_cases h : w = w'
  · subst h
    simp only [if_true]
    have := congrFun (congrFun (Wm_star x φ φ') re) re'
    rwa [conjTranspose_apply] at this
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma Vm_apply (u : x.Sp → ℂ) (w : x.Wq) (re : x.RE) :
    (Vm x φ φ' *ᵥ u) (w, re) = (Wm x φ φ' *ᵥ fun re' => u (w, re')) re := by
  show ∑ s, Vm x φ φ' (w, re) s * u s = ∑ re', Wm x φ φ' re re' * u (w, re')
  rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
  · simp [Vm]
  · intro w' _ hw
    simp [Vm, Ne.symm hw]
  · simp

lemma Vm_sq : Vm x φ φ' * Vm x φ φ' = 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext ⟨w, re⟩
  rw [Vm_apply]
  simp only [Vm_apply]
  rw [Matrix.mulVec_mulVec, Wm_sq, Matrix.one_mulVec]

lemma Vm_Mblk (K : x.Ee → Matrix x.Wq x.Wq ℂ) : Vm x φ φ' * Mblk x K = Mblk x K * Vm x φ φ' := by
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext ⟨w, r, e⟩
  rw [Vm_apply, Mblk_mulVec, Wm_apply]
  have h1 : (fun w' => (Vm x φ φ' *ᵥ u) (w', (r, e)))
      = fun w' => u (w', (r, e)) - (kap' x φ φ' e : ℂ) * vv x φ φ' e r *
          ∑ r' : x.Rr, conj (vv x φ φ' e r') * u (w', (r', e)) := by
    funext w'
    rw [Vm_apply, Wm_apply]
  simp only [Mblk_mulVec, h1]
  simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun r' _ => by ring

variable (hm : ∀ e : x.Ee, ∑ r : x.Rr, ‖φ (r, e)‖ ^ 2 = ∑ r : x.Rr, ‖φ' (r, e)‖ ^ 2)
  (hre : ∀ p q : x.RE, conj (φ p) * φ' q = φ p * conj (φ' q))

include hm hre in
lemma Wm_phi : Wm x φ φ' *ᵥ φ.ofLp = φ'.ofLp := by
  funext ⟨r, e⟩
  rw [Wm_apply]
  set a : x.Rr → ℂ := fun r => φ (r, e) with ha
  set b : x.Rr → ℂ := fun r => φ' (r, e) with hb
  have hv : ∀ r, vv x φ φ' e r = a r - b r := fun _ => rfl
  set A : ℂ := ∑ r : x.Rr, conj (a r) * a r with hA
  set C : ℂ := ∑ r : x.Rr, conj (a r) * b r with hC
  have hB : ∑ r : x.Rr, conj (b r) * b r = A := by
    have : ∀ f : x.Rr → ℂ, ∑ r : x.Rr, conj (f r) * f r = ((∑ r, ‖f r‖ ^ 2 : ℝ) : ℂ) := by
      intro f
      push_cast
      exact Finset.sum_congr rfl fun r _ => Complex.conj_mul' _
    rw [hA, this, this, ha, hb]
    exact congrArg _ (hm e).symm
  have hC' : ∑ r : x.Rr, conj (b r) * a r = C := by
    rw [hC]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm]
    exact (hre (r, e) (r, e)).symm
  have h1 : ∑ r' : x.Rr, conj (vv x φ φ' e r') * φ.ofLp (r', e) = A - C := by
    simp only [hv, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← hC', hA]
  have h2 : ∑ r' : x.Rr, conj (vv x φ φ' e r') * vv x φ φ' e r' = 2 * (A - C) := by
    simp only [hv, map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hB, hC', ← hA, ← hC]
    ring
  rw [h1]
  have h3 := kap_mul x φ φ' e r
  rw [h2] at h3
  show a r - (kap' x φ φ' e : ℂ) * vv x φ φ' e r * (A - C) = b r
  have h4 : (kap' x φ φ' e : ℂ) * (A - C) * vv x φ φ' e r = vv x φ φ' e r := by
    linear_combination (1 / 2 : ℂ) * h3
  have h5 : (kap' x φ φ' e : ℂ) * vv x φ φ' e r * (A - C) = vv x φ φ' e r := by
    linear_combination h4
  rw [h5, hv]
  ring

include hm hre in
lemma Vm_Phi (v : x.Wq → ℂ) : ap (Vm x φ φ') (Phi x v φ) = Phi x v φ' := by
  ext ⟨w, re⟩
  show (Vm x φ φ' *ᵥ (Phi x v φ).ofLp) (w, re) = v w * φ' re
  rw [Vm_apply]
  have : (fun re' => (Phi x v φ).ofLp (w, re')) = v w • φ.ofLp := rfl
  rw [this, Matrix.mulVec_smul, Wm_phi x φ φ' hm hre]
  rfl

include hm hre in
lemma Vm_proj : Vm x φ φ' * x.projRE φ * Vm x φ φ' = x.projRE φ' := by
  have key : ∀ (u : x.Sp → ℂ) (w : x.Wq) (re : x.RE) (ψ : EuclideanSpace ℂ x.RE),
      (x.projRE ψ *ᵥ u) (w, re) = ψ re * ∑ re' : x.RE, conj (ψ re') * u (w, re') := by
    intro u w re ψ
    show ∑ s, x.projRE ψ (w, re) s * u s = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun re' _ => ?_
      simp only [RedCtx.projRE, Matrix.of_apply, if_true]
      ring
    · intro w' _ hw
      simp [RedCtx.projRE, Ne.symm hw]
    · simp
  have adj : ∀ f : x.RE → ℂ, ∑ re : x.RE, conj (φ re) * (Wm x φ φ' *ᵥ f) re
      = ∑ re : x.RE, conj (φ' re) * f re := by
    intro f
    have h1 : star φ.ofLp ᵥ* Wm x φ φ' = star φ'.ofLp := by
      rw [← Wm_phi x φ φ' hm hre, star_mulVec, Wm_star]
    have := dotProduct_mulVec (star φ.ofLp) (Wm x φ φ') f
    rw [h1] at this
    exact this
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext ⟨w, re⟩
  rw [Vm_apply, key]
  have h1 : (fun re' => (x.projRE φ *ᵥ (Vm x φ φ' *ᵥ u)) (w, re'))
      = (∑ re'' : x.RE, conj (φ' re'') * u (w, re'')) • φ.ofLp := by
    funext re'
    rw [key]
    have : (fun re'' => (Vm x φ φ' *ᵥ u) (w, re'')) = Wm x φ φ' *ᵥ fun re'' => u (w, re'') := by
      funext re''
      rw [Vm_apply]
    have h2 : ∑ re'' : x.RE, conj (φ re'') * (Vm x φ φ' *ᵥ u) (w, re'')
        = ∑ re'' : x.RE, conj (φ' re'') * u (w, re'') := by
      rw [← adj fun re'' => u (w, re'')]
      exact Finset.sum_congr rfl fun re'' _ => by rw [← this]
    rw [h2, mul_comm]
    rfl
  rw [h1, Matrix.mulVec_smul, Wm_phi x φ φ' hm hre, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma discard_Vm (u : EuclideanSpace ℂ x.Tp) :
    x.discardRE (rk (ap (x.lift (Vm x φ φ')) u)) = x.discardRE (rk u) := by
  ext ⟨w, o⟩ ⟨w', o'⟩
  have hl : ∀ (w : x.Wq) (re : x.RE) (o : Fin 2),
      ap (x.lift (Vm x φ φ')) u ((w, re), o)
        = (Wm x φ φ' *ᵥ fun re' => u ((w, re'), o)) re := by
    intro w re o
    show ∑ t, x.lift (Vm x φ φ') ((w, re), o) t * u t = _
    rw [Fintype.sum_prod_type]
    have : ∀ s : x.Sp, ∑ o' : Fin 2, x.lift (Vm x φ φ') ((w, re), o) (s, o') * u (s, o')
        = Vm x φ φ' (w, re) s * u (s, o) := by
      intro s
      rw [Finset.sum_eq_single o]
      · simp [RedCtx.lift]
      · intro o' _ ho
        simp [RedCtx.lift, Ne.symm ho]
      · simp
    simp only [this]
    exact Vm_apply x φ φ' (fun s => u (s, o)) w re
  simp only [RedCtx.discardRE, Matrix.of_apply, rk, vecMulVec_apply, Pi.star_apply]
  show ∑ re, ap (x.lift (Vm x φ φ')) u ((w, re), o)
      * star (ap (x.lift (Vm x φ φ')) u ((w', re), o'))
    = ∑ re, u ((w, re), o) * star (u ((w', re), o'))
  simp only [hl]
  set f : x.RE → ℂ := fun re => u ((w, re), o)
  set g : x.RE → ℂ := fun re => u ((w', re), o')
  show (Wm x φ φ' *ᵥ f) ⬝ᵥ star (Wm x φ φ' *ᵥ g) = f ⬝ᵥ star g
  rw [dotProduct_comm, star_mulVec, ← dotProduct_mulVec, Wm_star, Matrix.mulVec_mulVec, Wm_sq,
    Matrix.one_mulVec, dotProduct_comm]

end House

/-! ### The test and the return of the oracle, for both states -/

lemma piAcc_blk (rv : x.RVer) (r0 : ℕ) : ∃ K : x.Ee → Matrix x.Wq x.Wq ℂ,
    x.piAcc rv r0 = Mblk x K := by
  obtain ⟨K, hK⟩ := uChain_blk x rv r0
  obtain ⟨P, hP⟩ : ∃ P : x.Ee → Matrix x.Wq x.Wq ℂ, x.piVer rv = Mblk x P := by
    refine ⟨fun _ => Matrix.diagonal fun w =>
      if (x.otherAccepts rv w : ℤ) = (x.t' : ℤ) - 1 then 1 else 0, ?_⟩
    ext ⟨w, re⟩ ⟨w', re'⟩
    unfold RedCtx.piVer Mblk
    simp only [Matrix.diagonal_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : re = re' <;> by_cases h2 : w = w' <;> simp [h1, h2]
  refine ⟨fun e => (K e)ᴴ * P e * K e, ?_⟩
  unfold RedCtx.piAcc
  rw [hK, hP, Mblk_star, Mblk_mul, Mblk_mul]

noncomputable def accN (rv : x.RVer) (r : ℕ) (v : x.Wq → ℂ) (φ : EuclideanSpace ℂ x.RE) : ℝ :=
  ‖ap (x.piAcc rv r) (Phi x v φ)‖ ^ 2

noncomputable def chiN (rv : x.RVer) (r : ℕ) (v : x.Wq → ℂ) (φ : EuclideanSpace ℂ x.RE) :
    EuclideanSpace ℂ x.Tp :=
  ap (x.rot (x.projRE φ) (x.piAcc rv r)) (emb x (ap (x.piAcc rv r) (Phi x v φ)))

noncomputable def sigN (rv : x.RVer) (r : ℕ) (v : x.Wq → ℂ) (φ : EuclideanSpace ℂ x.RE) :
    Matrix x.WO x.WO ℂ :=
  x.discardRE (rk (ap (x.lift (x.projRE φ)) (chiN x rv r v φ)))

section Transfer

variable (rv : x.RVer) (r : ℕ) (v : x.Wq → ℂ) (φ φ' : EuclideanSpace ℂ x.RE)
  (hm : ∀ e : x.Ee, ∑ r : x.Rr, ‖φ (r, e)‖ ^ 2 = ∑ r : x.Rr, ‖φ' (r, e)‖ ^ 2)
  (hre : ∀ p q : x.RE, conj (φ p) * φ' q = φ p * conj (φ' q))

lemma Vm_piAcc : Vm x φ φ' * x.piAcc rv r = x.piAcc rv r * Vm x φ φ' := by
  obtain ⟨K, hK⟩ := piAcc_blk x rv r
  rw [hK, Vm_Mblk]

include hm hre in
lemma ap_piAcc_transfer : ap (x.piAcc rv r) (Phi x v φ')
    = ap (Vm x φ φ') (ap (x.piAcc rv r) (Phi x v φ)) := by
  rw [← Vm_Phi x φ φ' hm hre, ap_mul', ap_mul', Vm_piAcc]

include hm hre in
lemma accN_transfer : accN x rv r v φ' = accN x rv r v φ := by
  unfold accN
  rw [ap_piAcc_transfer x rv r v φ φ' hm hre,
    norm_ap_unitary _ (by rw [Vm_star, Vm_sq])]

include hm hre in
lemma sigN_transfer : sigN x rv r v φ' = sigN x rv r v φ := by
  set V := Vm x φ φ' with hV
  have hVV : V * V = 1 := Vm_sq x φ φ'
  let f : Matrix x.Sp x.Sp ℂ →ₐ[ℂ] Matrix x.Sp x.Sp ℂ :=
    AlgHom.ofLinearMap
      { toFun := fun A => V * A * V
        map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
      (by show V * 1 * V = 1; rw [Matrix.mul_one, hVV])
      (fun A B => by
        show V * (A * B) * V = (V * A * V) * (V * B * V)
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V V, hVV, Matrix.one_mul])
  have hf : ∀ A, f A = V * A * V := fun _ => rfl
  have hPA : f (x.piAcc rv r) = x.piAcc rv r := by
    rw [hf, hV, Vm_piAcc, Matrix.mul_assoc, Vm_sq, Matrix.mul_one]
  have hPB : f (x.projRE φ) = x.projRE φ' := Vm_proj x φ φ' hm hre
  have hrot : x.rot (x.projRE φ') (x.piAcc rv r)
      = x.lift V * x.rot (x.projRE φ) (x.piAcc rv r) * x.lift V := by
    ext ⟨s, o⟩ ⟨s', o'⟩
    have h1 : x.rot (x.projRE φ') (x.piAcc rv r) (s, o) (s', o')
        = (V * programOp (x.piAcc rv r) (x.projRE φ) (x.prog x.epsQ x.delta) o o' * V) s s' := by
      show programOp (x.piAcc rv r) (x.projRE φ') (x.prog x.epsQ x.delta) o o' s s' = _
      conv_lhs => rw [← hPA, ← hPB]
      rw [programOp_map f]
      rfl
    have hL : ∀ (M : Matrix x.Tp x.Tp ℂ) (s : x.Sp) (o : Fin 2) (t : x.Tp),
        (x.lift V * M) (s, o) t = ∑ s1, V s s1 * M (s1, o) t := by
      intro M s o t
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Finset.sum_eq_single o]
      · simp [RedCtx.lift]
      · intro o1 _ ho
        simp [RedCtx.lift, Ne.symm ho]
      · simp
    have hR : ∀ (M : Matrix x.Tp x.Tp ℂ) (t : x.Tp) (s' : x.Sp) (o' : Fin 2),
        (M * x.lift V) t (s', o') = ∑ s2, M t (s2, o') * V s2 s' := by
      intro M t s' o'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s2 _ => ?_
      rw [Finset.sum_eq_single o']
      · simp [RedCtx.lift]
      · intro o2 _ ho
        simp [RedCtx.lift, ho]
      · simp
    rw [h1, hR]
    simp only [hL]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [Matrix.mul_apply]
    rfl
  have hll : x.lift V * x.lift V = 1 := by
    rw [← lift_mul, hVV, lift_one]
  have hchi : chiN x rv r v φ' = ap (x.lift V) (chiN x rv r v φ) := by
    unfold chiN
    rw [ap_piAcc_transfer x rv r v φ φ' hm hre, ← hV, ← lift_emb, hrot, ap_mul', ap_mul']
    congr 1
    rw [Matrix.mul_assoc (x.lift V * _), hll, Matrix.mul_one]
  have hlp : x.lift (x.projRE φ') = x.lift V * x.lift (x.projRE φ) * x.lift V := by
    rw [← hPB, hf, lift_mul, lift_mul]
  unfold sigN
  have : ap (x.lift (x.projRE φ')) (chiN x rv r v φ')
      = ap (x.lift V) (ap (x.lift (x.projRE φ)) (chiN x rv r v φ)) := by
    rw [hchi, hlp, ap_mul', ap_mul']
    refine congrArg (fun M => ap M (chiN x rv r v φ)) ?_
    exact (Matrix.mul_assoc _ _ _).trans
      ((congrArg (fun M => x.lift V * x.lift (x.projRE φ) * M) hll).trans (Matrix.mul_one _))
  rw [this, hV, discard_Vm]

end Transfer

end TightPQRepetition.Main.Dev.T51H
end

section
set_option autoImplicit false

/-! The analogue of Lemma 5.4 for an arbitrary round: `H₀` and `H₁,₁` of round `r` are close,
with one negligible function for all rounds. -/

namespace TightPQRepetition.Main.Dev.T51H

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.RedCtx
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L54
  TightPQRepetition.Main.Dev.C541 TightPQRepetition.Main.Dev.Circ
open scoped ComplexConjugate Classical ComplexOrder

variable (x : RedCtx)

/-! ### One node -/

noncomputable def Gn (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x)
    (σ : Matrix x.WO x.WO ℂ) : x.Law :=
  x.tail rq rv x.m r n.acc n.ans
    (RedCtx.conjOp (x.rot (x.projRE (phiQ x rq r n)) (x.piAcc rv r))ᴴ
      (x.appendRE σ (phiQ x rq r n)))

noncomputable def phb (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (n : Node x) (b : Bool) :
    EuclideanSpace ℂ x.RE :=
  phiP x (stg b) rq r n

noncomputable def aft (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x)
    (b : Bool) : x.Law :=
  after x (stg b) r rq rv n (RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x (stg b) rq r n))

lemma Gn_lin (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x) (s t : ℝ)
    (ρ σ : Matrix x.WO x.WO ℂ) :
    Gn x r rq rv n ((s : ℂ) • ρ + (t : ℂ) • σ) = s • Gn x r rq rv n ρ + t • Gn x r rq rv n σ := by
  unfold Gn
  rw [append_lin, conj_lin, tail_lin]

lemma Gn_pos {c : ℝ} (h : x.Standing c) (hl : 1 ≤ x.lam) (r : Fin x.m)
    (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x) (hφ : Unit1 x (phiQ x rq r n))
    (σ : Matrix x.WO x.WO ℂ) (hσ : σ.PosSemidef) :
    (∀ o, 0 ≤ Gn x r rq rv n σ o) ∧ ∑ o, Gn x r rq rv n σ o ≤ RedCtx.weight σ := by
  have hR := rot_unitary x c h hl _ _ (piAcc_proj x h.normal rv r) (projRE_proj x _ hφ)
  have hp : (RedCtx.conjOp (x.rot (x.projRE (phiQ x rq r n)) (x.piAcc rv r))ᴴ
      (x.appendRE σ (phiQ x rq r n))).PosSemidef := conj_psd _ (append_psd x hσ _)
  have hw : RedCtx.weight (RedCtx.conjOp (x.rot (x.projRE (phiQ x rq r n)) (x.piAcc rv r))ᴴ
      (x.appendRE σ (phiQ x rq r n))) = RedCtx.weight σ := by
    rw [weight_unitary, weight_append x _ _ hφ]
    rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.1 hR
  obtain ⟨p1, p2⟩ := tail_pos x c h hl rq rv x.m r n.acc n.ans _ hp
  exact ⟨p1, hw ▸ p2⟩

lemma aft_eq (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x) (b : Bool) :
    aft x r rq rv n b
      = x.abortLaw (RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.projRE (phb x r rq n b)))
          (rk (chiN x rv r n.psi (phb x r rq n b)))))
        + Gn x r rq rv n (sigN x rv r n.psi (phb x r rq n b)) := by
  have hρ : RedCtx.conjOp (x.lift (x.piAcc rv r)) (rho0 x (stg b) rq r n)
      = rk (emb x (ap (x.piAcc rv r) (Phi x n.psi (phb x r rq n b)))) := by
    unfold rho0 phb
    rw [conjOp_rk, lift_emb]
  unfold aft
  rw [hρ]
  have hchi : RedCtx.conjOp (x.rot (x.projRE (phb x r rq n b)) (x.piAcc rv r))
      (rk (emb x (ap (x.piAcc rv r) (Phi x n.psi (phb x r rq n b)))))
      = rk (chiN x rv r n.psi (phb x r rq n b)) := by
    rw [conjOp_rk]; rfl
  have hsig : x.discardRE (RedCtx.conjOp (x.lift (x.projRE (phb x r rq n b)))
      (rk (chiN x rv r n.psi (phb x r rq n b)))) = sigN x rv r n.psi (phb x r rq n b) := by
    rw [conjOp_rk]; rfl
  unfold Gn
  rw [← hsig, ← hchi]
  cases b <;> rfl

/-- The weights of the abort branch and of the returned state add up to the acceptance
probability. -/
lemma sig_weight {c : ℝ} (h : x.Standing c) (hl : 1 ≤ x.lam) (rv : x.RVer) (r : ℕ)
    (v : x.Wq → ℂ) (φ : EuclideanSpace ℂ x.RE) (hφ : Unit1 x φ) :
    RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.projRE φ)) (rk (chiN x rv r v φ)))
      = accN x rv r v φ - RedCtx.weight (sigN x rv r v φ) := by
  have hA := piAcc_proj x h.normal rv r
  have hP := lift_proj x _ (projRE_proj x _ hφ)
  have hR := rot_unitary x c h hl _ _ hA (projRE_proj x _ hφ)
  have h1 := weight_proj _ (rk (chiN x rv r v φ)) hP.1 hP.2
  have h2 : RedCtx.weight (rk (chiN x rv r v φ)) = accN x rv r v φ := by
    rw [weight_rk]
    unfold chiN accN
    rw [norm_ap_unitary _ hR, norm_emb]
  have h3 : RedCtx.weight (sigN x rv r v φ) = RedCtx.weight
      (RedCtx.conjOp (x.lift (x.projRE φ)) (rk (chiN x rv r v φ))) := by
    unfold sigN
    rw [weight_discard, conjOp_rk]
  linarith

lemma sigN_psd (rv : x.RVer) (r : ℕ) (v : x.Wq → ℂ) (φ : EuclideanSpace ℂ x.RE) :
    (sigN x rv r v φ).PosSemidef := discard_psd x (rk_psd _)

lemma aft_pos {c : ℝ} (h : x.Standing c) (hl : 1 ≤ x.lam) (r : Fin x.m)
    (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x)
    (hu : ∀ b, Unit1 x (phb x r rq n b)) (b : Bool) :
    (∀ o, 0 ≤ aft x r rq rv n b o) ∧
      ∑ o, aft x r rq rv n b o ≤ accN x rv r n.psi (phb x r rq n b) := by
  obtain ⟨g1, g2⟩ := Gn_pos x h hl r rq rv n (hu true) _
    (sigN_psd x rv r n.psi (phb x r rq n b))
  have hab : 0 ≤ RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.projRE (phb x r rq n b)))
      (rk (chiN x rv r n.psi (phb x r rq n b)))) := weight_nonneg (conj_psd _ (rk_psd _))
  have hs := sig_weight x h hl rv r n.psi _ (hu b)
  rw [aft_eq]
  refine ⟨fun o => ?_, ?_⟩
  · rw [Pi.add_apply]
    exact add_nonneg (abort_nonneg x _ hab o) (g1 o)
  · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_abort]
    linarith

/-- The bound for one node. -/
lemma node_bound {c : ℝ} (h : x.Standing c) (hl : 1 ≤ x.lam) (r : Fin x.m)
    (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x)
    (hu : ∀ b, Unit1 x (phb x r rq n b)) {β : Type} [Fintype β] [DecidableEq β]
    (F : Bool → Matrix β β ℂ) (e : x.WO → β) (he : Function.Injective e)
    (hF : ∀ b, (F b).IsHermitian)
    (hFs : ∀ b, (F b).submatrix e e = sigN x rv r n.psi (phb x r rq n b)) :
    ∑ o, |aft x r rq rv n false o - aft x r rq rv n true o|
      ≤ |accN x rv r n.psi (phb x r rq n false) - accN x rv r n.psi (phb x r rq n true)|
        + 2 * WildeQIT.traceNorm (F false - F true) := by
  have sub_lin : ∀ (s t : ℝ) (ρ σ : Matrix β β ℂ),
      ((s : ℂ) • ρ + (t : ℂ) • σ).submatrix e e
        = (s : ℂ) • ρ.submatrix e e + (t : ℂ) • σ.submatrix e e := fun _ _ _ _ => rfl
  have c1 : ∑ o, |Gn x r rq rv n (sigN x rv r n.psi (phb x r rq n false)) o
        - Gn x r rq rv n (sigN x rv r n.psi (phb x r rq n true)) o|
      ≤ WildeQIT.traceNorm (F false - F true) := by
    have := contract (fun M : Matrix β β ℂ => Gn x r rq rv n (M.submatrix e e))
      (fun s t ρ σ => by simp only [sub_lin, Gn_lin])
      (fun ρ hρ => by
        obtain ⟨p1, p2⟩ := Gn_pos x h hl r rq rv n (hu true) _ (hρ.submatrix e)
        exact ⟨p1, p2.trans (weight_submatrix_le e he hρ)⟩)
      (F false) (F true) (hF false) (hF true)
    simpa only [hFs] using this
  have c2 : |RedCtx.weight (sigN x rv r n.psi (phb x r rq n false))
        - RedCtx.weight (sigN x rv r n.psi (phb x r rq n true))|
      ≤ WildeQIT.traceNorm (F false - F true) := by
    have := contract (O := Unit) (fun M : Matrix β β ℂ => fun _ => RedCtx.weight (M.submatrix e e))
      (fun s t ρ σ => by
        funext o
        simp only [sub_lin, weight_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul])
      (fun ρ hρ => ⟨fun _ => weight_nonneg (hρ.submatrix e), by
        simpa using weight_submatrix_le e he hρ⟩)
      (F false) (F true) (hF false) (hF true)
    simpa [hFs] using this
  rw [aft_eq, aft_eq, sig_weight x h hl rv r n.psi _ (hu false),
    sig_weight x h hl rv r n.psi _ (hu true)]
  set a0 := accN x rv r n.psi (phb x r rq n false)
  set a1 := accN x rv r n.psi (phb x r rq n true)
  set s0 := RedCtx.weight (sigN x rv r n.psi (phb x r rq n false)) with hs0
  set s1 := RedCtx.weight (sigN x rv r n.psi (phb x r rq n true)) with hs1
  set g0 := Gn x r rq rv n (sigN x rv r n.psi (phb x r rq n false))
  set g1 := Gn x r rq rv n (sigN x rv r n.psi (phb x r rq n true))
  have key : ∑ o, |x.abortLaw (a0 - s0) o - x.abortLaw (a1 - s1) o|
      = |(a0 - s0) - (a1 - s1)| := by
    rw [Fintype.sum_option]
    simp [RedCtx.abortLaw, Pi.single_apply]
  calc ∑ o, |(x.abortLaw (a0 - s0) + g0) o - (x.abortLaw (a1 - s1) + g1) o|
      ≤ ∑ o, (|x.abortLaw (a0 - s0) o - x.abortLaw (a1 - s1) o| + |g0 o - g1 o|) := by
        refine Finset.sum_le_sum fun o _ => ?_
        rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
        exact abs_add_le _ _
    _ = |(a0 - s0) - (a1 - s1)| + ∑ o, |g0 o - g1 o| := by
        rw [Finset.sum_add_distrib, key]
    _ ≤ (|a0 - a1| + |s0 - s1|) + WildeQIT.traceNorm (F false - F true) := by
        refine add_le_add ?_ c1
        rw [show (a0 - s0) - (a1 - s1) = (a0 - a1) - (s0 - s1) by ring]
        exact abs_sub _ _
    _ ≤ _ := by linarith

/-! ### Rescaling the prover's wires -/

noncomputable def setPsi (n : Node x) (v : x.Wq → ℂ) : Node x := ⟨n.acc, n.ans, n.sk, v⟩

lemma Phi_smul (c : ℂ) (v : x.Wq → ℂ) (φ : EuclideanSpace ℂ x.RE) :
    Phi x (c • v) φ = c • Phi x v φ := by
  ext s
  simp only [Phi, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
  ring

lemma aft_scale (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (n : Node x)
    (c : ℂ) (v : x.Wq → ℂ) (hn : n.psi = c • v) (b : Bool) :
    aft x r rq rv n b = (‖c‖ ^ 2) • aft x r rq rv (setPsi x n v) b := by
  have hρ : rho0 x (stg b) rq r n
      = ((‖c‖ ^ 2 : ℝ) : ℂ) • rho0 x (stg b) rq r (setPsi x n v) := by
    unfold rho0
    show rk (emb x (Phi x n.psi (phiP x (stg b) rq r n)))
      = ((‖c‖ ^ 2 : ℝ) : ℂ) • rk (emb x (Phi x v (phiP x (stg b) rq r n)))
    rw [hn, Phi_smul, emb_smul]
    ext i j
    simp only [rk, vecMulVec_apply, Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, star_mul', RCLike.star_def]
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  unfold aft
  rw [hρ, conj_smul, after_smul]
  rfl

lemma accN_scale (rv : x.RVer) (r : ℕ) (c : ℂ) (v : x.Wq → ℂ) (φ : EuclideanSpace ℂ x.RE) :
    accN x rv r (c • v) φ = ‖c‖ ^ 2 * accN x rv r v φ := by
  unfold accN
  rw [Phi_smul, ap_smul', norm_smul, mul_pow]

lemma exists_unit (hB : ‖x.B.init‖ = 1) (v : x.Wq → ℂ) :
    ∃ q : EuclideanSpace ℂ x.Wq × ℂ, ‖q.1‖ = 1 ∧ v = q.2 • q.1.ofLp ∧ nsq x v = ‖q.2‖ ^ 2 := by
  have hn := nsq_eq x v
  by_cases h0 : ‖WithLp.toLp 2 v‖ = 0
  · refine ⟨(x.B.init, 0), hB, ?_, ?_⟩
    · have : WithLp.toLp 2 v = 0 := norm_eq_zero.1 h0
      have : v = 0 := by simpa using congrArg WithLp.ofLp this
      rw [this, zero_smul]
    · rw [hn, h0, norm_zero]
  · refine ⟨(((‖WithLp.toLp 2 v‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 v,
      ((‖WithLp.toLp 2 v‖ : ℝ) : ℂ)), ?_, ?_, ?_⟩
    · show ‖_ • _‖ = 1
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    · show v = _ • (_ • WithLp.toLp 2 v).ofLp
      rw [WithLp.ofLp_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0,
        Complex.ofReal_one, one_smul]
    · rw [hn]
      show _ = ‖((‖WithLp.toLp 2 v‖ : ℝ) : ℂ)‖ ^ 2
      rw [Complex.norm_real, norm_norm]

/-! ### All attempts of one round -/

lemma Sn_apply (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (r : ℕ) (h : r ≤ x.m)
    (F : Node x → x.Law) (o : (Option x.Out)) :
    Sn x rq rv r h F o = Sn x rq rv r h (fun n => F n o) := by
  unfold Sn
  rw [Pi.smul_apply, Finset.sum_apply]

lemma att_succ (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (s : ℕ) (b : Bool) :
    att x (stg b) r rq (s + 1) = x.avgVer fun rv =>
      Sn x rq rv r r.2.le (fun n => RedCtx.weight
          (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x (stg b) rq r n)))
        • att x (stg b) r rq s
      + Sn x rq rv r r.2.le (fun n => aft x r rq rv n b) := rfl

lemma path_unit {c : ℝ} (h : x.Standing c) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (p : Path x r) (b : Bool) :
    Unit1 x (phb x r rq (node x rq rv r r.2.le p) b) := by
  cases b
  · exact phi0_unit x h rq rv r p
  · exact phiQ_unit x h rq rv r p

lemma reject_eq {c : ℝ} (h : x.Standing c) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (b : Bool) :
    Sn x rq rv r r.2.le (fun n => RedCtx.weight
          (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x (stg b) rq r n)))
        = 1 - Sn x rq rv r r.2.le (fun n => accN x rv r n.psi (phb x r rq n b)) ∧
      0 ≤ Sn x rq rv r r.2.le (fun n => RedCtx.weight
          (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x (stg b) rq r n))) ∧
      0 ≤ Sn x rq rv r r.2.le (fun n => accN x rv r n.psi (phb x r rq n b)) := by
  have e : ∀ p : Path x r, RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv r))
        (rho0 x (stg b) rq r (node x rq rv r r.2.le p)))
      = nsq x (node x rq rv r r.2.le p).psi - accN x rv r (node x rq rv r r.2.le p).psi
          (phb x r rq (node x rq rv r r.2.le p) b) := fun p =>
    weight_reject x h.normal rv r _ (path_unit x h rq rv r p b)
  refine ⟨?_, ?_, ?_⟩
  · rw [Sn_congr x rq rv r r.2.le _
      (fun n => nsq x n.psi - accN x rv r n.psi (phb x r rq n b)) e, Sn_sub,
      Sn_nsq x h.normal h.valid.1]
  · refine Sn_nonneg x rq rv r r.2.le _ fun p => ?_
    rw [e p]
    exact sub_nonneg.2 (pass_bounds x h.normal rv r _ (path_unit x h rq rv r p b)).2
  · refine Sn_nonneg x rq rv r r.2.le _ fun p => ?_
    unfold accN
    positivity

lemma att_pos {c : ℝ} (h : x.Standing c) (hl : 1 ≤ x.lam) (r : Fin x.m)
    (rq : Qubits (x.V.coins x.lam)) (b : Bool) (s : ℕ) :
    (∀ o, 0 ≤ att x (stg b) r rq s o) ∧ ∑ o, att x (stg b) r rq s o ≤ 1 := by
  induction s with
  | zero =>
    exact ⟨fun o => abort_nonneg x 1 zero_le_one o, le_of_eq (sum_abort x 1)⟩
  | succ s ih =>
    have step : ∀ rv : x.RVer,
        let v : x.Law := Sn x rq rv r r.2.le (fun n => RedCtx.weight
            (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x (stg b) rq r n)))
          • att x (stg b) r rq s
          + Sn x rq rv r r.2.le (fun n => aft x r rq rv n b)
        (∀ o, 0 ≤ v o) ∧ ∑ o, v o ≤ 1 := by
      intro rv v
      obtain ⟨r1, r2, r3⟩ := reject_eq x h rq rv r b
      have A0 : ∀ o, 0 ≤ Sn x rq rv r r.2.le (fun n => aft x r rq rv n b) o := by
        intro o
        rw [Sn_apply]
        exact Sn_nonneg x rq rv r r.2.le _ fun p =>
          (aft_pos x h hl r rq rv _ (path_unit x h rq rv r p) b).1 o
      have A1 : ∑ o, Sn x rq rv r r.2.le (fun n => aft x r rq rv n b) o
          ≤ Sn x rq rv r r.2.le (fun n => accN x rv r n.psi (phb x r rq n b)) := by
        have e : ∑ o, Sn x rq rv r r.2.le (fun n => aft x r rq rv n b) o
            = Sn x rq rv r r.2.le (fun n => ∑ o, aft x r rq rv n b o) := by
          simp only [Sn_apply]
          unfold Sn
          rw [← Finset.smul_sum, Finset.sum_comm]
        rw [e]
        exact Sn_mono x rq rv r r.2.le _ _ fun p =>
          (aft_pos x h hl r rq rv _ (path_unit x h rq rv r p) b).2
      refine ⟨fun o => ?_, ?_⟩
      · simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg r2 (ih.1 o)) (A0 o)
      · simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left ih.2 r2
        linarith
    have hcard : (0 : ℝ) < (Fintype.card x.RVer : ℝ) := by
      have : Nonempty x.RVer := ⟨fun _ _ => false⟩
      exact_mod_cast Fintype.card_pos
    rw [att_succ]
    unfold RedCtx.avgVer
    refine ⟨fun o => ?_, ?_⟩
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun rv _ => (step rv).1 o)
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have := Finset.sum_le_sum (s := Finset.univ) fun rv (_ : rv ∈ Finset.univ) => (step rv).2
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
      exact inv_mul_cancel₀ hcard.ne'

lemma att_diff {c : ℝ} (h : x.Standing c) (hl : 1 ≤ x.lam) (r : Fin x.m)
    (rq : Qubits (x.V.coins x.lam)) (β : ℝ)
    (H : ∀ (rv : x.RVer) (p : Path x r),
      let n := node x rq rv r r.2.le p
      |accN x rv r n.psi (phb x r rq n false) - accN x rv r n.psi (phb x r rq n true)|
        + ∑ o, |aft x r rq rv n false o - aft x r rq rv n true o| ≤ nsq x n.psi * β)
    (s : ℕ) :
    ∑ o, |att x (stg false) r rq s o - att x (stg true) r rq s o| ≤ s * β := by
  induction s with
  | zero => simp [att]
  | succ s ih =>
    have hcard : (0 : ℝ) < (Fintype.card x.RVer : ℝ) := by
      have : Nonempty x.RVer := ⟨fun _ _ => false⟩
      exact_mod_cast Fintype.card_pos
    rw [att_succ, att_succ]
    unfold RedCtx.avgVer
    refine (avg_bound _ _ ((s : ℝ) * β + β) hcard.ne' fun rv => ?_).trans (le_of_eq (by
      push_cast; ring))
    obtain ⟨r1, r2, r3⟩ := reject_eq x h rq rv r false
    obtain ⟨q1, q2, q3⟩ := reject_eq x h rq rv r true
    set W0 := Sn x rq rv r r.2.le (fun n => RedCtx.weight
      (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x (stg false) rq r n))) with hW0
    set W1 := Sn x rq rv r r.2.le (fun n => RedCtx.weight
      (RedCtx.conjOp (1 - x.lift (x.piAcc rv r)) (rho0 x (stg true) rq r n))) with hW1
    set g0 := Sn x rq rv r r.2.le (fun n => aft x r rq rv n false) with hg0
    set g1 := Sn x rq rv r r.2.le (fun n => aft x r rq rv n true) with hg1
    set A0 := att x (stg false) r rq s
    set A1 := att x (stg true) r rq s
    have hA1 := att_pos x h hl r rq true s
    have key : |W0 - W1| + ∑ o, |g0 o - g1 o| ≤ β := by
      have k1 : |W0 - W1| ≤ Sn x rq rv r r.2.le (fun n =>
          |accN x rv r n.psi (phb x r rq n false) - accN x rv r n.psi (phb x r rq n true)|) := by
        have : W0 - W1 = Sn x rq rv r r.2.le (fun n => accN x rv r n.psi (phb x r rq n true)
            - accN x rv r n.psi (phb x r rq n false)) := by
          rw [r1, q1, Sn_sub]
          ring
        rw [this]
        unfold Sn
        rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg (wt_nonneg x _)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun p _ => ?_)) (wt_nonneg x _)
        rw [abs_sub_comm]
      have k2 : ∑ o, |g0 o - g1 o| ≤ Sn x rq rv r r.2.le (fun n =>
          ∑ o, |aft x r rq rv n false o - aft x r rq rv n true o|) := by
        have e : ∀ o, |g0 o - g1 o| ≤ Sn x rq rv r r.2.le (fun n =>
            |aft x r rq rv n false o - aft x r rq rv n true o|) := by
          intro o
          rw [hg0, hg1, Sn_apply, Sn_apply, ← Sn_sub]
          unfold Sn
          rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg (wt_nonneg x _)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (wt_nonneg x _)
        refine (Finset.sum_le_sum fun o _ => e o).trans (le_of_eq ?_)
        unfold Sn
        rw [← Finset.smul_sum, Finset.sum_comm]
      have k3 : Sn x rq rv r r.2.le (fun n =>
            |accN x rv r n.psi (phb x r rq n false) - accN x rv r n.psi (phb x r rq n true)|
            + ∑ o, |aft x r rq rv n false o - aft x r rq rv n true o|)
          ≤ Sn x rq rv r r.2.le (fun n => nsq x n.psi * β) :=
        Sn_mono x rq rv r r.2.le _ _ fun p => H rv p
      rw [Sn_add, Sn_mul_const, Sn_nsq x h.normal h.valid.1, one_mul] at k3
      exact (add_le_add k1 k2).trans k3
    have : ∑ o, |(W0 • A0 + g0) o - (W1 • A1 + g1) o|
        ≤ W0 * ∑ o, |A0 o - A1 o| + |W0 - W1| * ∑ o, A1 o + ∑ o, |g0 o - g1 o| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun o _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e : W0 * A0 o + g0 o - (W1 * A1 o + g1 o)
          = W0 * (A0 o - A1 o) + (W0 - W1) * A1 o + (g0 o - g1 o) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
      · rw [abs_mul, abs_of_nonneg r2]
      · rw [abs_mul, abs_of_nonneg (hA1.1 o)]
    refine this.trans ?_
    have h1 : W0 * ∑ o, |A0 o - A1 o| ≤ s * β :=
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)).trans ih
    have h2 : |W0 - W1| * ∑ o, A1 o ≤ |W0 - W1| :=
      mul_le_of_le_one_right (abs_nonneg _) hA1.2
    linarith

/-- The two hybrids of round `r` are close if every single node is. -/
lemma hyb_diff {c : ℝ} (h : x.Standing c) (hl : 1 ≤ x.lam) (r : Fin x.m) (β : ℝ)
    (H : ∀ (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (p : Path x r),
      let n := node x rq rv r r.2.le p
      |accN x rv r n.psi (phb x r rq n false) - accN x rv r n.psi (phb x r rq n true)|
        + ∑ o, |aft x r rq rv n false o - aft x r rq rv n true o| ≤ nsq x n.psi * β) :
    ∑ o, |hyb x .h0 r o - hyb x .h11 r o| ≤ x.N * β := by
  have hcard : Fintype.card (Qubits (x.V.coins x.lam)) = 2 ^ x.V.coins x.lam := by
    simp [Qubits]
  unfold hyb
  have e : ((2 : ℝ) ^ x.V.coins x.lam) = (Fintype.card (Qubits (x.V.coins x.lam)) : ℝ) := by
    rw [hcard]; push_cast; rfl
  rw [e]
  have hne : ((Fintype.card (Qubits (x.V.coins x.lam)) : ℝ)) ≠ 0 := by
    rw [← e]; positivity
  exact avg_bound _ _ _ hne fun rq => att_diff x h hl r rq β (H rq) x.N

end TightPQRepetition.Main.Dev.T51H
end

section
set_option autoImplicit false

/-! The assembly of the analogue of Lemma 5.4 for all rounds: one negligible function for every
round, through the worst choice of round, coins and node at each security parameter. -/

namespace TightPQRepetition.Main.Dev.T51H

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.RedCtx
  TightPQRepetition.Main.Dev.Circ TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L54
  TightPQRepetition.Main.Dev.C541
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Changing the initial state of the prover -/

noncomputable def withInit (x : RedCtx) (ψ : EuclideanSpace ℂ x.Wq) : RedCtx :=
  ⟨x.E, x.V, { x.B with init := ψ }, x.lam, x.k, x.k', x.t', x.ν, x.prog⟩

lemma withInit_standing (x : RedCtx) (ψ : EuclideanSpace ℂ x.Wq) (hψ : ‖ψ‖ = 1) {c : ℝ}
    (h : x.Standing c) : (withInit x ψ).Standing c :=
  ⟨h.scheme, h.verifier, h.rounds, ⟨hψ, h.valid.2⟩, h.normal, h.one_le, h.le_k, h.threshold,
    h.nu_pos, h.nu_le, h.rotation⟩

/-! ### The two encrypted states of a node -/

variable (x : RedCtx)

noncomputable def hdn (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (n : Node x) (b : Bool) :
    Bits :=
  if b then qr x rq r n else zeros (x.V.qLen x.lam r)

noncomputable def pvn (r : Fin x.m) (n : Node x) : Bits :=
  if (r : ℕ) = 0 then zeros (x.E.skLen x.lam) else n.sk

lemma phb_eq (r : Fin x.m) (rq : Qubits (x.V.coins x.lam)) (n : Node x) (b : Bool) :
    phb x r rq n b = x.encState r (hdn x r rq n b) n.sk := by
  cases b <;> rfl

lemma hdn_length {c : ℝ} (h : x.Standing c) (r : Fin x.m) (rq : Qubits (x.V.coins x.lam))
    (n : Node x) (b : Bool) : (hdn x r rq n b).length = x.V.qLen x.lam r := by
  cases b
  · exact Dev.L56.zeros_length _
  · exact h.verifier.2.2.2.1 _ _ _ _

lemma pvn_length {c : ℝ} (h : x.Standing c) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
    (r : Fin x.m) (p : Path x r) :
    (pvn x r (node x rq rv r r.2.le p)).length = x.E.skLen x.lam := by
  unfold pvn
  split_ifs with h0
  · exact Dev.L56.zeros_length _
  · exact node_sk x h.scheme rq rv r _ p h0

lemma encState_real (r : Fin x.m) (a b : Bits) (p : x.RE) :
    conj (x.encState r a b p) = x.encState r a b p := by
  unfold RedCtx.encState
  show conj (ite _ _ _) = ite _ _ _
  split_ifs
  · exact Complex.conj_ofReal _
  · exact map_zero _

lemma encAll_real (r : Fin x.m) (a b : Bits) (p : x.RE) :
    conj (encAll x r a b p) = encAll x r a b p := by
  unfold encAll
  show conj (ite _ _ _) = ite _ _ _
  split_ifs
  · exact Complex.conj_ofReal _
  · exact map_zero _

lemma unit_of_norm (φ : EuclideanSpace ℂ x.RE) (h : ∑ y, ‖φ y‖ ^ 2 = 1) : Unit1 x φ := by
  have : ∀ y, φ y * conj (φ y) = ((‖φ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold Unit1
  simp only [this]
  exact_mod_cast h

section Trans

variable {c : ℝ} (h : x.Standing c) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer)
  (r : Fin x.m) (p : Path x r) (b : Bool)

noncomputable def phs : EuclideanSpace ℂ x.RE :=
  encAll x r (hdn x r rq (node x rq rv r r.2.le p) b) (pvn x r (node x rq rv r r.2.le p))

include h in
lemma phs_marg (e : x.Ee) :
    ∑ rr : x.Rr, ‖phb x r rq (node x rq rv r r.2.le p) b (rr, e)‖ ^ 2
      = ∑ rr : x.Rr, ‖phs x rq rv r p b (rr, e)‖ ^ 2 := by
  set n := node x rq rv r r.2.le p with hn
  rw [phb_eq]
  refine (marginal x h r (hdn x r rq n b) (pvn x r n) n.sk ?_ e).symm
  by_cases h0 : (r : ℕ) = 0
  · exact Or.inl h0
  · exact Or.inr (by unfold pvn; rw [if_neg h0])

include h in
lemma phs_unit : Unit1 x (phs x rq rv r p b) := by
  refine unit_of_norm x _ ?_
  have := unit_norm x (path_unit x h rq rv r p b)
  rw [← this, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => (phs_marg x h rq rv r p b e).symm

lemma phs_re (a d : x.RE) :
    conj (phb x r rq (node x rq rv r r.2.le p) b a) * phs x rq rv r p b d
      = phb x r rq (node x rq rv r r.2.le p) b a * conj (phs x rq rv r p b d) := by
  rw [phb_eq]
  unfold phs
  rw [encState_real, encAll_real]

include h in
lemma phs_acc (v : x.Wq → ℂ) : accN x rv r v (phs x rq rv r p b)
    = accN x rv r v (phb x r rq (node x rq rv r r.2.le p) b) :=
  accN_transfer x rv r v _ _ (phs_marg x h rq rv r p b) (phs_re x rq rv r p b)

include h in
lemma phs_sig (v : x.Wq → ℂ) : sigN x rv r v (phs x rq rv r p b)
    = sigN x rv r v (phb x r rq (node x rq rv r r.2.le p) b) :=
  sigN_transfer x rv r v _ _ (phs_marg x h rq rv r p b) (phs_re x rq rv r p b)

end Trans

theorem later54 (E : EncScheme) (hsec : E.IsSemanticallySecure) (V : Verifier)
    (B : ℕ → Strategy) (k k' t' : ℕ → ℕ) (ν : ℕ → ℝ) (prog : ℝ → ℝ → RotationProgram) (c : ℝ)
    (hBsize : PolyBound fun lam => (B lam).size) (hk : PolyBound k) (hk' : PolyBound k')
    (ht' : PolyBound t') (hν : InversePoly ν)
    (hS : ∀ lam, (redCtx E V B k k' t' ν prog lam).Standing c) :
    ∃ η : ℕ → ℝ, Negligible η ∧ ∀ lam, ∀ r : Fin (redCtx E V B k k' t' ν prog lam).m,
      ∑ o, |hyb (redCtx E V B k k' t' ν prog lam) .h0 r o
        - hyb (redCtx E V B k k' t' ν prog lam) .h11 r o| ≤ η lam := by
  set X : ℕ → RedCtx := fun lam => redCtx E V B k k' t' ν prog lam with hX
  have hE : E.IsEfficient := (hS 0).scheme
  have hV : V.IsEfficient := (hS 0).verifier
  obtain ⟨Tq, hTq, hq⟩ := Dev.L54.query_net E V hE hV B k' hBsize hk'
  obtain ⟨Ta, hTa, ha⟩ := Dev.L54.acc_net E V hE hV B k' t' hBsize hk'
  set S : ℕ → ℕ := fun lam => Tq lam + ee (X lam) + (B lam).n + Ta lam with hSdef
  -- netlists
  have nets : ∀ (lam : ℕ) (rv : (X lam).RVer),
      ∃ N : Nets (X lam) (S lam) rv, N.tq = Tq lam ∧ N.ta = Ta lam := by
    intro lam rv
    have h1 := fun l : Fin (X lam).m => hq lam rv l
    choose G hG hval using h1
    obtain ⟨Ga, hGa, haval⟩ := ha lam rv
    refine ⟨⟨Tq lam, G, hG, fun l e w => ?_, fun l => ?_, Ta lam, Ga, hGa, fun w => ?_, ?_⟩,
      rfl, rfl⟩
    · have hle : (toBits e).length = eL E V lam l := by
        show _ = (X lam).eLen l
        simp [toBits]
      have hw : (toBits w).length = (B lam).n := by
        show _ = (X lam).B.n
        simp [toBits]
      have := hval l (toBits e ++ toBits w) (by rw [List.length_append, hle, hw])
      rw [this, List.take_left' hle, List.drop_left' hle]
      have e2 : queryF E V B k' lam rv l (toBits e) (toBits w)
          = (X lam).fullQuery rv (toBits e) l w :=
        queryF_eq (X lam) rv l (toBits e) w
      rw [e2]
      rfl
    · have : (X lam).eLen l ≤ ee (X lam) :=
        Finset.single_le_sum (f := ef (X lam)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      show Tq lam + (X lam).eLen l + (B lam).n ≤ S lam
      simp only [hSdef]
      omega
    · have hw : (toBits w).length = (B lam).n := by
        show _ = (X lam).B.n
        simp [toBits]
      rw [haval (toBits w) hw]
      have : countF E V B k' lam rv (toBits w) = (X lam).otherAccepts rv w := by
        unfold countF RedCtx.otherAccepts
        refine List.countP_congr fun i _ => ?_
        have e3 : (X lam).internalTranscript rv i w
            = (List.range (V.rounds lam)).map fun l =>
              (imF E V B lam (toBits (rv i)) i l (toBits w),
                coordMsg (i.val + 1) (zz (B lam) (toBits w) l)) := by
          unfold RedCtx.internalTranscript
          refine List.map_congr_left fun l _ => ?_
          unfold imF RedCtx.internalMsg
          simp only [zAt_eq]
          rfl
        rw [e3]
        rfl
      unfold accF
      rw [this]
      rfl
    · simp only [hSdef]
      omega
  -- the oracle circuits
  set M : ℕ → ℕ := fun lam => 18 * S lam + (B lam).size with hM
  set Bnd : ℕ → ℕ := fun lam => 2 * ((X lam).m * M lam) + (18 * Ta lam + 1) with hBnd
  set P : ℕ → RotationProgram := fun lam => prog (X lam).epsQ (X lam).delta with hP
  have hMstep : ∀ (lam : ℕ) (rv : (X lam).RVer) (N : Nets (X lam) (S lam) rv), N.tq = Tq lam →
      ∀ l : Fin (X lam).m, 18 * (N.tq + (X lam).eLen l + (X lam).B.n)
        + ((X lam).B.stepAt l).inW.length + ((X lam).B.stepAt l).circ.length ≤ M lam := by
    intro lam rv N hN l
    have h1 := N.bq l
    have h2 : ((X lam).B.stepAt l).inW.length + ((X lam).B.stepAt l).circ.length
        ≤ (B lam).size := le_trans (Nat.le_add_right _ _) (step_sizes (B lam) l)
    simp only [hM]
    omega
  have hunit : ∀ lam, 1 ≤ lam →
      (∀ g, RotationInstr.gate g ∈ P lam → g ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        (P lam).length ≤ 3 * (P lam).callsA ∧
        ((P lam).callsA : ℝ) ≤ c * (Real.log (1 / (X lam).epsQ) / (X lam).delta) := by
    intro lam hl
    have e := epsQ_pos (X lam) hl
    have d := delta_pos (X lam) c (hS lam) hl
    obtain ⟨a1, a2, a3, a4, _⟩ := (hS lam).rotation _ _ e.1 e.2 d.1 d.2
    refine ⟨a1, ?_, a4⟩
    have := prog_length (P lam)
    have b2 : (P lam).callsA = (P lam).callsB := a2
    have b3 : (P lam).gates = (P lam).callsA := a3
    omega
  have hinit : ∀ lam, ‖(X lam).B.init‖ = 1 := fun lam => (hS lam).valid.1
  -- the choices of a round, the coins and a node
  set Idx : ℕ → Type := fun lam => (r : Fin (X lam).m) ×
    (Qubits ((X lam).V.coins (X lam).lam) × (X lam).RVer × Path (X lam) r) with hIdx
  set nd : (lam : ℕ) → Idx lam → Node (X lam) := fun lam q =>
    node (X lam) q.2.1 q.2.2.1 q.1 q.1.2.le q.2.2.2 with hnd
  have un := fun (lam : ℕ) (q : Idx lam) => exists_unit (X lam) (hinit lam) (nd lam q).psi
  choose un hun using un
  set xq : (lam : ℕ) → Idx lam → RedCtx := fun lam q => withInit (X lam) (un lam q).1 with hxq
  have hSq : ∀ lam q, (xq lam q).Standing c := fun lam q =>
    withInit_standing (X lam) _ (hun lam q).1 (hS lam)
  have netq : ∀ lam (q : Idx lam),
      ∃ N : Nets (xq lam q) (S lam) q.2.2.1, N.tq = Tq lam ∧ N.ta = Ta lam := by
    intro lam q
    obtain ⟨N, n1, n2⟩ := nets lam q.2.2.1
    exact ⟨⟨N.tq, N.Gq, N.netq, N.valq, N.bq, N.ta, N.Ga, N.neta, N.vala, N.ba⟩, n1, n2⟩
  -- the oracle circuits
  set M : ℕ → ℕ := fun lam => 18 * S lam + (B lam).size with hM
  set Bnd : ℕ → ℕ := fun lam => 2 * ((X lam).m * M lam) + (18 * Ta lam + 1) with hBnd
  set P : ℕ → RotationProgram := fun lam => prog (X lam).epsQ (X lam).delta with hP
  have hMstep : ∀ (lam : ℕ) (q : Idx lam) (N : Nets (xq lam q) (S lam) q.2.2.1),
      N.tq = Tq lam →
      ∀ l : Fin (xq lam q).m, 18 * (N.tq + (xq lam q).eLen l + (xq lam q).B.n)
        + ((xq lam q).B.stepAt l).inW.length + ((xq lam q).B.stepAt l).circ.length ≤ M lam := by
    intro lam q N hN l
    have h1 := N.bq l
    have h2 : ((X lam).B.stepAt l).inW.length + ((X lam).B.stepAt l).circ.length
        ≤ (B lam).size := le_trans (Nat.le_add_right _ _) (step_sizes (B lam) l)
    have h3 : ((xq lam q).B.stepAt l).inW.length + ((xq lam q).B.stepAt l).circ.length
        ≤ (B lam).size := h2
    simp only [hM]
    omega
  have hunit : ∀ lam, 1 ≤ lam →
      (∀ g, RotationInstr.gate g ∈ P lam → g ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        (P lam).length ≤ 3 * (P lam).callsA ∧
        ((P lam).callsA : ℝ) ≤ c * (Real.log (1 / (X lam).epsQ) / (X lam).delta) := by
    intro lam hl
    have e := epsQ_pos (X lam) hl
    have d := delta_pos (X lam) c (hS lam) hl
    obtain ⟨a1, a2, a3, a4, _⟩ := (hS lam).rotation _ _ e.1 e.2 d.1 d.2
    refine ⟨a1, ?_, a4⟩
    have := prog_length (P lam)
    have b2 : (P lam).callsA = (P lam).callsB := a2
    have b3 : (P lam).gates = (P lam).callsA := a3
    omega
  have circ : ∀ (lam : ℕ) (q : Idx lam), ∃ C : OC (X lam) (S lam), IsRespectful C ∧
      C.length ≤ Bnd lam + (if lam = 0 then 0 else (P lam).length) * (Bnd lam + 1) ∧
      (1 ≤ lam → ∀ (D : Bits → Bits) (φ : EuclideanSpace ℂ (X lam).RE),
        (∀ (r : (X lam).Rr) (e : (X lam).Ee), sampleAmp (cc (X lam)) (ee (X lam)) D
          (catE (rf (X lam)) r) (catE (ef (X lam)) e) = φ (r, e)) →
        ∃ g : (X lam).Tp × Bool → ℂ,
          WithLp.ofLp (oracleOutput (cc (X lam)) (ee (X lam)) (ii (X lam) (S lam)) D C
            (phiI (xq lam q) (S lam))) = Vv (X lam) (S lam) g ∧
          ∀ t : (X lam).Tp, g (t, true)
            = ∑ t' : (X lam).Tp, flatten (programOp ((X lam).piAcc q.2.2.1 q.1)
                  ((X lam).projRE φ) (P lam)) t t' *
                (if t'.2 = 0 then
                  ((X lam).piAcc q.2.2.1 q.1 *ᵥ fun s => (un lam q).1 s.1 * φ s.2) t'.1
                 else 0)) := by
    intro lam q
    by_cases hl : lam = 0
    · refine ⟨[], fun _ h => by simp at h, by simp, fun h1 => ?_⟩
      omega
    have hl1 : 1 ≤ lam := Nat.one_le_iff_ne_zero.2 hl
    obtain ⟨N, n1, n2⟩ := netq lam q
    obtain ⟨C, c1, c2, c3⟩ := circ_exists' (xq lam q) (S lam) q.2.2.1 N (hSq lam q) (M lam)
      (hMstep lam q N n1) q.1 (P lam) (hunit lam hl1).1
    refine ⟨C, c1, ?_, fun _ => c3⟩
    rw [if_neg hl]
    rw [n2] at c2
    exact c2
  choose C hCresp hClen hCrun using circ
  -- the samplers
  set Dl : (lam : ℕ) → Idx lam → Bool → Bits → Bits := fun lam q b =>
    sam (X lam) q.1 (hdn (X lam) q.1 q.2.1 (nd lam q) b) (pvn (X lam) q.1 (nd lam q)) with hDl
  have hdlen : ∀ lam (q : Idx lam) (b : Bool),
      (hdn (X lam) q.1 q.2.1 (nd lam q) b).length = V.qLen lam q.1 :=
    fun lam q b => hdn_length (X lam) (hS lam) q.1 q.2.1 (nd lam q) b
  have pvlen : ∀ lam (q : Idx lam),
      (pvn (X lam) q.1 (nd lam q)).length = E.skLen lam :=
    fun lam q => pvn_length (X lam) (hS lam) q.2.1 q.2.2.1 q.1 q.2.2.2
  have hDlen : ∀ lam q b (r : Bits), (Dl lam q b r).length = ee (X lam) := fun lam q b r =>
    sam_length (X lam) (hS lam) q.1 _ _ (hdlen lam q b) (pvlen lam q) r
  set φs : (lam : ℕ) → Idx lam → Bool → EuclideanSpace ℂ (X lam).RE := fun lam q b =>
    phs (X lam) q.2.1 q.2.2.1 q.1 q.2.2.2 b with hφs
  have hampD : ∀ (lam : ℕ) (q : Idx lam) (b : Bool) (r : (X lam).Rr)
      (e : (X lam).Ee), sampleAmp (cc (X lam)) (ee (X lam)) (Dl lam q b)
        (catE (rf (X lam)) r) (catE (ef (X lam)) e) = φs lam q b (r, e) :=
    fun lam q b r e => ham_all (X lam) (hS lam) q.1 _ _ (hdlen lam q b) (pvlen lam q) r e
  -- the two quantities and the worst choice
  set Fo : (lam : ℕ) → Idx lam → Bool →
      Matrix (Option (Qubits 1 × Qubits (ii (X lam) (S lam))))
        (Option (Qubits 1 × Qubits (ii (X lam) (S lam)))) ℂ := fun lam q b =>
    flaggedReturn (cc (X lam)) (ee (X lam)) (ii (X lam) (S lam)) (Dl lam q b)
      (oracleOutput (cc (X lam)) (ee (X lam)) (ii (X lam) (S lam)) (Dl lam q b) (C lam q)
        (phiI (xq lam q) (S lam))) with hFo
  set av : (lam : ℕ) → Idx lam → Bool → ℝ := fun lam q b =>
    accN (X lam) q.2.2.1 q.1 (un lam q).1 (φs lam q b) with hav
  set val : (lam : ℕ) → Idx lam → ℝ := fun lam q =>
    |av lam q false - av lam q true|
      + WildeQIT.traceNorm (Fo lam q false - Fo lam q true) with hval
  have hmax : ∀ lam, ∃ q, ∀ q', val lam q' ≤ val lam q := by
    intro lam
    have hm : 0 < (X lam).m := (hS lam).rounds
    haveI : Nonempty (Idx lam) := by
      refine ⟨⟨⟨0, hm⟩, (fun _ => false, fun _ _ => false, fun _ => (fun _ => false, fun _ => false))⟩⟩
    haveI : Finite (Idx lam) := by
      simp only [hIdx]
      infer_instance
    exact Finite.exists_max (val lam)
  choose qs hqs using hmax
  -- the families
  set D : Bool → ℕ → Bits → Bits := fun b => sampG E V (fun lam => ((qs lam).1 : ℕ))
    (fun lam => hdn (X lam) (qs lam).1 (qs lam).2.1 (nd lam (qs lam)) b)
    (fun lam => pvn (X lam) (qs lam).1 (nd lam (qs lam))) with hD
  have hDD : ∀ b lam, D b lam = Dl lam (qs lam) b := fun _ _ => rfl
  have hrm : ∀ lam, ((qs lam).1 : ℕ) < V.rounds lam := fun lam => (qs lam).1.2
  have hcc : (fun lam => cc (X lam)) = chainCoins E V :=
    funext fun lam => (chain_eq (X lam)).symm
  have hPBcc : PolyBound fun lam => cc (X lam) := by
    obtain ⟨Cb, hCb, _, hle⟩ := Dev.L37.chain_bound (E := E) (V := V) hE hV
    rw [hcc]
    exact pbound_le hCb hle
  have hrounds : PolyBound fun lam => V.rounds lam := hV.1
  have hPBee : PolyBound fun lam => ee (X lam) := by
    obtain ⟨Q, hQ⟩ := Dev.L37.hatQuery_len E V hE hV
    obtain ⟨R, hR⟩ := hrounds
    refine ⟨R * Q.comp (Polynomial.X + R), fun lam => ?_⟩
    have h1 : ∀ l : Fin (X lam).m, ef (X lam) l ≤ Q.eval (lam + R.eval lam) := by
      intro l
      show eL E V lam l ≤ _
      rw [← query_length E V hE hV lam l [] []]
      refine (hQ _ _ _ _).trans (eval_mono Q ?_)
      have h2 : (l : ℕ) < V.rounds lam := l.2
      have : V.rounds lam ≤ R.eval lam := hR lam
      omega
    have h3 := Finset.sum_le_card_nsmul Finset.univ (ef (X lam)) _ (fun l _ => h1 l)
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    exact le_trans h3 (Nat.mul_le_mul_right _ (hR lam))
  have hpair : IsSamplerPair (fun lam => cc (X lam)) (fun lam => ee (X lam)) D := by
    refine ⟨hPBcc, hPBee, fun b => ⟨?_, fun lam r _ => ?_⟩⟩
    · exact sampG_efficient E V hE hV _ _ _ hrm (fun lam => hdlen lam _ b) (fun lam => pvlen lam _)
    · exact hDlen lam _ b r
  have hind : CompIndist (fun lam => cc (X lam)) (fun lam => cc (X lam)) (D false) (D true) := by
    have hmsg : PolyBound fun lam => (msgLens E V lam).sum := by
      refine pbound_le hPBee fun lam => le_of_eq ?_
      show _ = ∑ l : Fin (V.rounds lam), eL E V lam l
      unfold msgLens
      rw [← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    rw [hcc]
    exact indist_round E V hE hV hsec _ hrm _ _ _ (fun lam => hdlen lam _ false)
      (fun lam => hdlen lam _ true) (fun lam => pvlen lam _) hmsg
  have hPBS : PolyBound S := by
    refine polyBound_add (polyBound_add (polyBound_add hTq hPBee) ?_) hTa
    exact pbound_le hBsize fun lam => n_le_size (B lam)
  have hPBii : PolyBound fun lam => ii (X lam) (S lam) := by
    refine polyBound_add (polyBound_add ?_ (polyBound_const 1)) hPBS
    exact pbound_le hBsize fun lam => n_le_size (B lam)
  have hPBM : PolyBound M := polyBound_add (polyBound_mul (polyBound_const 18) hPBS) hBsize
  have hPBBnd : PolyBound Bnd :=
    polyBound_add (polyBound_mul (polyBound_const 2) (polyBound_mul hrounds hPBM))
      (polyBound_add (polyBound_mul (polyBound_const 18) hTa) (polyBound_const 1))
  -- the number of attempts and the length of the rotation programs
  obtain ⟨hνpos, qν, ⟨Q, hQ⟩, hqpos, hqν⟩ := hν
  obtain ⟨K, hK⟩ := hk
  set Np : Polynomial ℕ := 20 * K * Polynomial.X * Q + 1 with hNp
  have hN : ∀ lam, (X lam).N ≤ Np.eval lam := by
    intro lam
    show ⌈20 * (k lam : ℝ) * lam / ν lam⌉₊ ≤ Np.eval lam
    refine Nat.ceil_le.2 ?_
    have h1 : 20 * (k lam : ℝ) * lam / ν lam ≤ 20 * (k lam : ℝ) * lam * qν lam := by
      have hq0 : (0 : ℝ) < qν lam := by exact_mod_cast hqpos lam
      have h2 := hqν lam
      rw [div_le_iff₀ hq0] at h2
      rw [div_le_iff₀ (hνpos lam)]
      have h3 : 0 ≤ 20 * (k lam : ℝ) * lam := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    refine h1.trans ?_
    have h4 : 20 * k lam * lam * qν lam ≤ Np.eval lam := by
      simp only [hNp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
      refine le_trans ?_ (Nat.le_succ _)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hK lam)) le_rfl) (hQ lam)
    exact_mod_cast h4
  have hPBlen : PolyBound fun lam => if lam = 0 then 0 else (P lam).length := by
    obtain ⟨R, hR⟩ := hrounds
    set c' : ℕ := ⌈c⌉₊ with hc'
    refine ⟨Polynomial.C (3 * c') * (Polynomial.X * (2 * Np ^ 2 * (10 * K * R * Q) ^ 2)),
      fun lam => ?_⟩
    show (if lam = 0 then 0 else (P lam).length) ≤ _
    split_ifs with hl
    · exact Nat.zero_le _
    have hl1 : 1 ≤ lam := Nat.one_le_iff_ne_zero.2 hl
    obtain ⟨_, a2, a3⟩ := hunit lam hl1
    refine a2.trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_ofNat]
    rw [mul_assoc 3 c']
    refine Nat.mul_le_mul_left 3 ?_
    have d := delta_pos (X lam) c (hS lam) hl1
    have e := epsQ_pos (X lam) hl1
    set Y : ℕ := lam * (2 * Np.eval lam ^ 2
      * (10 * K.eval lam * R.eval lam * Q.eval lam) ^ 2) with hY
    have hlog0 : 0 ≤ Real.log (1 / (X lam).epsQ) :=
      Real.log_nonneg (by rw [le_div_iff₀ e.1]; linarith [e.2])
    have hlog : Real.log (1 / (X lam).epsQ) ≤ lam := by
      have : 1 / (X lam).epsQ = (2 : ℝ) ^ lam := by
        show 1 / ((1 / 2 : ℝ) ^ lam) = 2 ^ lam
        rw [div_pow, one_pow, one_div_one_div]
      rw [this, Real.log_pow]
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      calc (lam : ℝ) * Real.log 2 ≤ lam * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = lam := mul_one _
    have hdel : 1 / (X lam).delta
        ≤ 2 * ((Np.eval lam : ℕ) : ℝ) ^ 2
          * (10 * ((K.eval lam : ℕ) : ℝ) * ((R.eval lam : ℕ) : ℝ) * ((Q.eval lam : ℕ) : ℝ)) ^ 2 := by
      have hν0 := hνpos lam
      have hk1 : (1 : ℝ) ≤ k lam := by
        exact_mod_cast (show 1 ≤ k lam from (hS lam).one_le.trans (hS lam).le_k)
      have hm1 : (1 : ℝ) ≤ (X lam).m := by exact_mod_cast (hS lam).rounds
      have hq0 : (0 : ℝ) < qν lam := by exact_mod_cast hqpos lam
      have hmu : (X lam).mu = ν lam / (10 * k lam * (X lam).m) := rfl
      have hmu0 : 0 < (X lam).mu := by
        rw [hmu]
        have : (0 : ℝ) < 10 * k lam * (X lam).m := by
          have h1 : (0 : ℝ) < k lam := by linarith
          have h2 : (0 : ℝ) < (X lam).m := by linarith
          positivity
        exact div_pos hν0 this
      have hinv : 1 / (X lam).mu ≤ 10 * ((K.eval lam : ℕ) : ℝ) * ((R.eval lam : ℕ) : ℝ)
          * ((Q.eval lam : ℕ) : ℝ) := by
        have h1 : 1 / ν lam ≤ qν lam := by
          have h2 := hqν lam
          rw [div_le_iff₀ hq0] at h2
          rw [div_le_iff₀ hν0]
          linarith
        have h3 : 1 / (X lam).mu = 10 * k lam * (X lam).m * (1 / ν lam) := by
          rw [hmu, one_div_div]
          ring
        rw [h3]
        have a1 : (k lam : ℝ) ≤ ((K.eval lam : ℕ) : ℝ) := by exact_mod_cast hK lam
        have a2' : ((X lam).m : ℝ) ≤ ((R.eval lam : ℕ) : ℝ) := by exact_mod_cast hR lam
        have a4 : (qν lam : ℝ) ≤ ((Q.eval lam : ℕ) : ℝ) := by exact_mod_cast hQ lam
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) a2'
          (by positivity) (by positivity)) (h1.trans a4) ?_ (by positivity)
        exact (div_pos one_pos hν0).le
      have h4 : 1 / (X lam).delta = 2 * ((X lam).N : ℝ) ^ 2 * (1 / (X lam).mu) ^ 2 := by
        show 1 / ((X lam).mu ^ 2 / (2 * ((X lam).N : ℝ) ^ 2)) = _
        rw [one_div_div, div_pow, one_pow, mul_one_div]
      rw [h4]
      have a5 : ((X lam).N : ℝ) ≤ ((Np.eval lam : ℕ) : ℝ) := by exact_mod_cast hN lam
      refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a5 2)
        (by norm_num)) (pow_le_pow_left₀ ?_ hinv 2) (by positivity) (by positivity)
      exact (div_pos one_pos hmu0).le
    have hfin : ((P lam).callsA : ℝ) ≤ (c' : ℝ) * Y := by
      refine a3.trans ?_
      have h1 : Real.log (1 / (X lam).epsQ) / (X lam).delta ≤ (Y : ℝ) := by
        rw [div_eq_mul_one_div, hY]
        push_cast
        refine mul_le_mul hlog ?_ (div_pos one_pos d.1).le (by positivity)
        exact hdel
      have h0 : 0 ≤ Real.log (1 / (X lam).epsQ) / (X lam).delta := div_nonneg hlog0 d.1.le
      exact mul_le_mul (Nat.le_ceil c) h1 h0 (by positivity)
    exact_mod_cast hfin
  -- Lemma 4.3 for the oracle circuits
  have hfam : IsOracleFamily (fun lam => cc (X lam)) (fun lam => ee (X lam))
      (fun lam => ii (X lam) (S lam)) (fun lam => C lam (qs lam)) := by
    refine ⟨hPBii, ?_, fun lam => hCresp lam _⟩
    refine pbound_le (g := fun lam => Bnd lam
      + (if lam = 0 then 0 else (P lam).length) * (Bnd lam + 1)) ?_ (fun lam => hClen lam _)
    exact polyBound_add hPBBnd (polyBound_mul hPBlen (polyBound_add hPBBnd (polyBound_const 1)))
  obtain ⟨μ1, hμ1, hTD⟩ := lemma_4_3 _ _ _ D hpair hind (fun lam => C lam (qs lam)) hfam
    (fun lam => phiI (xq lam (qs lam)) (S lam))
    (fun lam => phiI_state (xq lam (qs lam)) (S lam) (hun lam (qs lam)).1)
  -- the first test
  have tests : ∀ lam, ∃ T : QTest, IsState T.advice ∧ T.inW.Nodup ∧ T.out.length = 1 ∧
      T.size ≤ NN (X lam) (S lam) + ee (X lam) + Bnd lam ∧
      ∀ b : Bool, avgCoins (cc (X lam)) (fun r => T.accept (D b lam r))
        = av lam (qs lam) b := by
    intro lam
    obtain ⟨N, n1, n2⟩ := netq lam (qs lam)
    obtain ⟨T, t1, t2, t3, t4, t5⟩ := accept_exists' (xq lam (qs lam)) (S lam) (qs lam).2.2.1
      (hSq lam _) N (M lam) (hMstep lam _ N n1) (qs lam).1
    refine ⟨T, t1, t2, t3, t4.trans ?_, fun b => ?_⟩
    · rw [n2]
      refine Nat.add_le_add_left ?_ _
      show (X lam).m * M lam + (18 * Ta lam + 1) ≤ Bnd lam
      simp only [hBnd]
      omega
    · exact t5 (Dl lam (qs lam) b) (fun r _ => hDlen lam _ b r) _ (hampD lam _ b)
  choose T t1 t2 t3 t4 t5 using tests
  have hTfam : IsQTestFamily T := by
    refine ⟨fun lam => ⟨t1 lam, t2 lam, t3 lam⟩, ?_⟩
    refine pbound_le (g := fun lam => (1 + cc (X lam) + ee (X lam) + ii (X lam) (S lam))
      + ee (X lam) + Bnd lam) ?_ t4
    exact polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add
      (polyBound_const 1) hPBcc) hPBee) hPBii) hPBee) hPBBnd
  have hacc := hind T hTfam
  simp only [t5] at hacc
  set η : ℕ → ℝ := fun lam =>
    |av lam (qs lam) false - av lam (qs lam) true| + (μ1 lam + μ1 lam) with hη
  have hηn : Negligible η := negl_add hacc (negl_add hμ1 hμ1)
  have hvalη : ∀ lam, val lam (qs lam) ≤ η lam := by
    intro lam
    have h1 := hTD lam
    unfold TD at h1
    have h2 : WildeQIT.traceNorm (Fo lam (qs lam) false - Fo lam (qs lam) true)
        ≤ μ1 lam + μ1 lam := by
      have h3 : (1 / 2 : ℝ) * WildeQIT.traceNorm (Fo lam (qs lam) false - Fo lam (qs lam) true)
          ≤ μ1 lam := by
        convert h1 <;> rfl
      linarith
    show |av lam (qs lam) false - av lam (qs lam) true|
      + WildeQIT.traceNorm (Fo lam (qs lam) false - Fo lam (qs lam) true) ≤ η lam
    simp only [hη]
    linarith
  have hval0 : ∀ lam, 0 ≤ val lam (qs lam) := fun lam =>
    add_nonneg (abs_nonneg _) (Dev.L43.traceNorm_nonneg _)
  -- conclusion
  set g : ℕ → ℝ := fun lam => ((X lam).N : ℝ) * (val lam (qs lam) + val lam (qs lam)) with hg
  have hgn : Negligible g := by
    refine Dev.C541.negligible_mul (fun lam => η lam + η lam) (fun lam => ((X lam).N : ℝ))
      (negl_add hηn hηn) (fun _ => by positivity) Np g
      (fun lam => mul_nonneg (by positivity) (add_nonneg (hval0 lam) (hval0 lam)))
      (fun lam => mul_le_mul_of_nonneg_left (add_le_add (hvalη lam) (hvalη lam)) (by positivity))
      (fun lam => by exact_mod_cast hN lam)
  refine ⟨g, hgn, fun lam r => ?_⟩
  show _ ≤ ((X lam).N : ℝ) * (val lam (qs lam) + val lam (qs lam))
  by_cases hl0 : lam = 0
  · have hN0 : (X lam).N = 0 := by
      show ⌈20 * (k lam : ℝ) * lam / ν lam⌉₊ = 0
      rw [hl0]
      simp
    have e : hyb (X lam) .h0 r = hyb (X lam) .h11 r := by
      unfold hyb
      rw [hN0]
      rfl
    show ∑ o, |hyb (X lam) .h0 r o - hyb (X lam) .h11 r o| ≤ _
    rw [e, hN0]
    simp
  have hl : 1 ≤ lam := Nat.one_le_iff_ne_zero.2 hl0
  refine hyb_diff (X lam) (hS lam) hl r _ (fun rq rv p => ?_)
  intro n
  set q : Idx lam := ⟨r, (rq, rv, p)⟩ with hq
  have hn : nd lam q = n := rfl
  obtain ⟨hψ, hpsi, hnsq⟩ := hun lam q
  rw [hn] at hpsi hnsq
  set cq := (un lam q).2 with hcq
  set ψ := (un lam q).1 with hψdef
  have hsub : ∀ b, (Fo lam q b).submatrix (fun a => some (kap (X lam) (S lam) a))
      (fun a => some (kap (X lam) (S lam) a))
        = sigN (X lam) rv r ψ (phb (X lam) r rq n b) := by
    intro b
    obtain ⟨g', g1, g2⟩ := hCrun lam q hl (Dl lam q b) (φs lam q b) (hampD lam q b)
    have hφ : ∑ y, φs lam q b y * conj (φs lam q b y) = 1 :=
      phs_unit (X lam) (hS lam) rq rv r p b
    have := returned_sub (xq lam q) (S lam) (Dl lam q b) (fun r _ => hDlen lam _ b r)
      (φs lam q b) hφ (hampD lam q b)
      (oracleOutput (cc (X lam)) (ee (X lam)) (ii (X lam) (S lam)) (Dl lam q b) (C lam q)
        (phiI (xq lam q) (S lam))) g' g1 (chiN (xq lam q) rv r ψ (φs lam q b)) (fun t => (g2 t).trans (by rfl))
    refine Eq.trans ?_ (phs_sig (X lam) (hS lam) rq rv r p b ψ)
    exact this
  have hacc' : ∀ b, accN (X lam) rv r ψ (phb (X lam) r rq n b) = av lam q b := fun b =>
    (phs_acc (X lam) (hS lam) rq rv r p b ψ).symm
  have hb := node_bound (X lam) (hS lam) hl r rq rv (setPsi (X lam) n ψ)
    (fun b => path_unit (X lam) (hS lam) rq rv r p b) (Fo lam q)
    (fun a => some (kap (X lam) (S lam) a))
    (fun a b e => kap_inj (X lam) (S lam) (Option.some.inj e))
    (fun b => flagged_herm (X lam) (S lam) (Dl lam q b) (fun r _ => hDlen lam _ b r) _)
    hsub
  have hb2 : ∑ o, |aft (X lam) r rq rv (setPsi (X lam) n ψ) false o
        - aft (X lam) r rq rv (setPsi (X lam) n ψ) true o|
      ≤ |av lam q false - av lam q true|
        + 2 * WildeQIT.traceNorm (Fo lam q false - Fo lam q true) := by
    refine hb.trans (le_of_eq ?_)
    show |accN (X lam) rv r ψ (phb (X lam) r rq n false)
        - accN (X lam) rv r ψ (phb (X lam) r rq n true)| + _ = _
    rw [hacc', hacc']
  have hq' : |av lam q false - av lam q true|
      + WildeQIT.traceNorm (Fo lam q false - Fo lam q true) ≤ val lam (qs lam) := hqs lam q
  have hsc : ∀ b, accN (X lam) rv r n.psi (phb (X lam) r rq n b)
      = ‖cq‖ ^ 2 * av lam q b := by
    intro b
    rw [← hacc' b]
    conv_lhs => arg 4; rw [hpsi]
    exact accN_scale (X lam) rv r cq ψ.ofLp _
  have haf : ∀ b o, aft (X lam) r rq rv n b o
      = ‖cq‖ ^ 2 * aft (X lam) r rq rv (setPsi (X lam) n ψ) b o := by
    intro b o
    rw [aft_scale (X lam) r rq rv n cq ψ.ofLp hpsi b]
    rfl
  rw [hsc, hsc, hnsq]
  simp only [haf, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖cq‖), ← Finset.mul_sum]
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have := abs_nonneg (av lam q false - av lam q true)
  linarith

end TightPQRepetition.Main.Dev.T51H
end

section
set_option autoImplicit false

/-! Rounds `2, …, m` of the hybrid argument of Theorem 5.1. -/

open QAlgorithms TightPQRepetition.Main

namespace TightPQRepetition.Main.Dev.T51H

/-- The number of attempts is polynomially bounded. -/
lemma N_poly (E : EncScheme) (V : Verifier) (B : ℕ → Strategy) (k k' t' : ℕ → ℕ) (ν : ℕ → ℝ)
    (prog : ℝ → ℝ → RotationProgram) (hk : PolyBound k) (hν : InversePoly ν) :
    ∃ Np : Polynomial ℕ, ∀ lam, (redCtx E V B k k' t' ν prog lam).N ≤ Np.eval lam := by
  set X : ℕ → RedCtx := fun lam => redCtx E V B k k' t' ν prog lam with hX
  show ∃ Np : Polynomial ℕ, ∀ lam, (X lam).N ≤ Np.eval lam
  obtain ⟨hνpos, qν, ⟨Q, hQ⟩, hqpos, hqν⟩ := hν
  obtain ⟨K, hK⟩ := hk
  set Np : Polynomial ℕ := 20 * K * Polynomial.X * Q + 1 with hNp
  have hN : ∀ lam, (X lam).N ≤ Np.eval lam := by
    intro lam
    show ⌈20 * (k lam : ℝ) * lam / ν lam⌉₊ ≤ Np.eval lam
    refine Nat.ceil_le.2 ?_
    have h1 : 20 * (k lam : ℝ) * lam / ν lam ≤ 20 * (k lam : ℝ) * lam * qν lam := by
      have hq0 : (0 : ℝ) < qν lam := by exact_mod_cast hqpos lam
      have h2 := hqν lam
      rw [div_le_iff₀ hq0] at h2
      rw [div_le_iff₀ (hνpos lam)]
      have h3 : 0 ≤ 20 * (k lam : ℝ) * lam := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    refine h1.trans ?_
    have h4 : 20 * k lam * lam * qν lam ≤ Np.eval lam := by
      simp only [hNp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
      refine le_trans ?_ (Nat.le_succ _)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hK lam)) le_rfl) (hQ lam)
    exact_mod_cast h4
  exact ⟨Np, hN⟩

end TightPQRepetition.Main.Dev.T51H

theorem TightPQRepetition.Main.chk_later_rounds_hybrid (E : EncScheme) (hE : E.IsEfficient) (hsec : E.IsSemanticallySecure)
    (V : Verifier) (hV : V.IsEfficient)
    (B : ℕ → Strategy) (hBval : ∀ lam, (B lam).Valid) (hBsize : PolyBound fun lam => (B lam).size)
    (k k' t' : ℕ → ℕ) (hk : PolyBound k) (hk' : PolyBound k') (ht' : PolyBound t')
    (ν : ℕ → ℝ) (hν : InversePoly ν) (prog : ℝ → ℝ → RotationProgram) (c : ℝ)
    (hS : ∀ lam, (redCtx E V B k k' t' ν prog lam).Standing c)
    (r0 : (lam : ℕ) → Fin (redCtx E V B k k' t' ν prog lam).m)
    (hr0 : ∀ lam, ((r0 lam : Fin _) : ℕ) = 0) :
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
      let x := redCtx E V B k k' t' ν prog lam
      x.hmAccept ≤
        (∑ o : x.Out, x.hybrid .h14 (r0 lam) (some o) *
          (if x.V.verdict x.lam (toBits o.1)
              ((List.range x.m).map fun i =>
                let ans := List.ofFn fun ℓ : Fin x.m =>
                  x.E.dec x.lam (x.skOf (toBits (o.2.2.1 ℓ))) (coordMsg 0 (toBits (o.2.2.2.2 ℓ)))
                (x.V.query x.lam (toBits o.1) i (ans.take i), ans.getD i [])) = true
            then 1 else 0))
          + ((x.m : ℝ) - 1) * x.mu + μ lam := by
  obtain ⟨η, hη, hη'⟩ := Dev.T51H.later54 E hsec V B k k' t' ν prog c hBsize hk hk' ht' hν hS
  obtain ⟨Np, hNp⟩ := Dev.T51H.N_poly E V B k k' t' ν prog hk hν
  obtain ⟨R, hR⟩ : PolyBound fun lam => V.rounds lam := hV.1
  set X : ℕ → RedCtx := fun lam => redCtx E V B k k' t' ν prog lam with hX
  set a : ℕ → ℝ := fun lam => ((X lam).m : ℝ) * η lam with ha
  set b : ℕ → ℝ := fun lam =>
    ((X lam).m : ℝ) * (9 / 2 * ((X lam).N : ℝ) * Real.sqrt (X lam).epsQ) with hb
  have han : Negligible a :=
    Dev.C541.negligible_mul η (fun lam => ((X lam).m : ℝ)) hη (fun _ => by positivity) R a
      (fun lam => mul_nonneg (by positivity) (hη.1 lam)) (fun _ => le_rfl)
      (fun lam => by exact_mod_cast hR lam)
  have hbn : Negligible b := by
    refine Dev.L56.negl_of_poly b (2 * R * Np) fun lam => ⟨by positivity, ?_⟩
    have hs : Real.sqrt (X lam).epsQ = Real.sqrt (1 / 2) ^ lam := by
      show Real.sqrt ((1 / 2 : ℝ) ^ lam) = _
      refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have h1 : ((X lam).m : ℝ) ≤ ((R.eval lam : ℕ) : ℝ) := by exact_mod_cast hR lam
    have h2 : ((X lam).N : ℝ) ≤ ((Np.eval lam : ℕ) : ℝ) := by exact_mod_cast hNp lam
    have h3 : ((X lam).m : ℝ) * ((X lam).N : ℝ)
        ≤ ((R.eval lam : ℕ) : ℝ) * ((Np.eval lam : ℕ) : ℝ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (((2 * R * Np).eval lam : ℕ) : ℝ)
        = 2 * ((R.eval lam : ℕ) : ℝ) * ((Np.eval lam : ℕ) : ℝ) := by
      simp
    simp only [hb]
    rw [hs, h4]
    have h5 : 0 ≤ Real.sqrt (1 / 2) ^ lam := by positivity
    have h6 : 0 ≤ ((R.eval lam : ℕ) : ℝ) * ((Np.eval lam : ℕ) : ℝ) := by positivity
    calc ((X lam).m : ℝ) * (9 / 2 * ((X lam).N : ℝ) * Real.sqrt (1 / 2) ^ lam)
        = 9 / 2 * (((X lam).m : ℝ) * ((X lam).N : ℝ)) * Real.sqrt (1 / 2) ^ lam := by ring
      _ ≤ 6 * (((R.eval lam : ℕ) : ℝ) * ((Np.eval lam : ℕ) : ℝ)) * Real.sqrt (1 / 2) ^ lam := by
          refine mul_le_mul_of_nonneg_right ?_ h5
          linarith
      _ = _ := by ring
  refine ⟨fun lam => a lam + b lam, Dev.L54.negl_add han hbn, fun lam => ?_⟩
  intro x
  have h1 := Dev.T51H.rounds_chain x (hS lam) (η lam) (hη.1 lam) (hη' lam) (r0 lam) (hr0 lam)
  have h2 : a lam + b lam = (x.m : ℝ) * (η lam + 9 / 2 * (x.N : ℝ) * Real.sqrt x.epsQ) := by
    show (x.m : ℝ) * η lam + (x.m : ℝ) * (9 / 2 * (x.N : ℝ) * Real.sqrt x.epsQ) = _
    ring
  have h3 := h2 ▸ h1
  exact h3
end

theorem solution : type_of% @TightPQRepetition.Main.chk_later_rounds_hybrid := @TightPQRepetition.Main.chk_later_rounds_hybrid
