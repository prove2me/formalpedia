-- Prove2me | solution 1 for DiagLinesLDT.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:36:13.896049+00:00
-- url     : https://prove2.me/submissions/0043d417-105f-46ab-b423-d56809746ed6

import Mathlib
import Definitions.hex_d7.hex_a1.Def_DiagLinesLDT_labelMap

set_option autoImplicit false
set_option linter.style.haveILetI false

open Matrix

namespace DiagLinesLDT

section chiLemmas
variable {F : Type*} [Field F] [Fintype F]

lemma fieldTrace_add (a b : F) : fieldTrace F (a + b) = fieldTrace F a + fieldTrace F b := by
  unfold fieldTrace; exact map_add _ _ _

lemma fieldTrace_neg (a : F) : fieldTrace F (-a) = - fieldTrace F a := by
  unfold fieldTrace; exact map_neg _ _

lemma fieldTrace_zero : fieldTrace F (0 : F) = 0 := by
  unfold fieldTrace; exact map_zero _

lemma chi_eq (t : F) :
    letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    chi F t = ((ZMod.toCircle (fieldTrace F t) : Circle) : ℂ) := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [ZMod.toCircle_apply]; unfold chi; ring_nf

lemma chi_add (a b : F) : chi F (a + b) = chi F a * chi F b := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [chi_eq, chi_eq, chi_eq, fieldTrace_add, AddChar.map_add_eq_mul]; push_cast; rfl

lemma chi_zero : chi F (0 : F) = 1 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [chi_eq, fieldTrace_zero, AddChar.map_zero_eq_one]; rfl

lemma chi_neg (a : F) : chi F (-a) = star (chi F a) := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [chi_eq, chi_eq, fieldTrace_neg, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]; rfl

variable [DecidableEq F]

lemma chi_ne_one {a : F} (h : fieldTrace F a ≠ 0) : chi F a ≠ 1 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  intro h1
  apply h
  rw [chi_eq] at h1
  have h2 : ZMod.toCircle (fieldTrace F a) = ZMod.toCircle (0 : ZMod (ringChar F)) := by
    rw [AddChar.map_zero_eq_one]; ext; simpa using h1
  exact ZMod.injective_toCircle h2

lemma sum_chi_mul (c : F) : ∑ t : F, chi F (t * c) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc, chi_zero]
  · letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F hc
    have hb' : fieldTrace F (b * c) ≠ 0 := by
      unfold fieldTrace; rwa [mul_comm]
    have hshift : ∑ t : F, chi F (t * c) = chi F (b * c) * ∑ t : F, chi F (t * c) := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun t => by
        simp [add_mul, chi_add])).symm
    have hne := chi_ne_one hb'
    have : (1 - chi F (b * c)) * ∑ t : F, chi F (t * c) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h

end chiLemmas

section weylGen
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma ZX_apply (p r : Fin 3 → F) (i j : Fin 3 → F) :
    (Zop p * Xop r) i j = if i = j + r then chi F (p ⬝ᵥ i) else 0 := by
  rw [Zop, Xop, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs <;> simp

lemma ZX_mul (p r p' r' : Fin 3 → F) :
    (Zop p * Xop r) * (Zop p' * Xop r') = chi F (-(p' ⬝ᵥ r)) • (Zop (p + p') * Xop (r + r')) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, ZX_apply, smul_eq_mul]
  simp_rw [ZX_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  have hk : ∀ k : Fin 3 → F, (i = k + r) ↔ (k = i - r) := fun k => by
    constructor <;> intro h <;> subst h <;> abel
  simp_rw [hk]
  rw [Finset.sum_ite_eq' Finset.univ (i - r)]
  simp only [Finset.mem_univ, if_true]
  by_cases h : i = j + (r + r')
  · have h' : i - r = j + r' := by rw [h]; abel
    rw [if_pos h', if_pos h, ← chi_add, ← chi_add]
    congr 1
    rw [dotProduct_sub, add_dotProduct, dotProduct_comm p' r]
    ring
  · have h' : ¬ (i - r = j + r') := fun h' => h (by rw [sub_eq_iff_eq_add] at h'; rw [h']; abel)
    rw [if_neg h', if_neg h]

lemma ZX_conj (p r : Fin 3 → F) :
    (Zop p * Xop r)ᴴ = chi F (-(p ⬝ᵥ r)) • (Zop (-p) * Xop (-r)) := by
  ext i j
  rw [conjTranspose_apply, ZX_apply, Matrix.smul_apply, ZX_apply, smul_eq_mul]
  have he : (j = i + r) ↔ (i = j + -r) := by
    constructor <;> intro h <;> rw [h] <;> abel
  by_cases h : i = j + -r
  · have hj := he.2 h
    rw [if_pos hj, if_pos h, ← chi_neg, ← chi_add, hj]
    congr 1
    rw [dotProduct_add, neg_dotProduct]
    ring
  · rw [if_neg (fun h' => h (he.1 h')), if_neg h, star_zero, mul_zero]

lemma sum_chi_dot (p : Fin 3 → F) :
    ∑ i : Fin 3 → F, chi F (p ⬝ᵥ i) = if p = 0 then (Fintype.card F : ℂ) ^ 3 else 0 := by
  have h1 : ∀ i : Fin 3 → F, chi F (p ⬝ᵥ i) = ∏ k : Fin 3, chi F (i k * p k) := by
    intro i
    rw [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, chi_add, chi_add,
      mul_comm (p 0), mul_comm (p 1), mul_comm (p 2)]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun k x => chi F (x * p k))]
  simp_rw [sum_chi_mul]
  by_cases hp : p = 0
  · subst hp; simp
  · rw [if_neg hp]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma W_trace (u : PS F) : (Wop u).trace = if u = 0 then (Fintype.card F : ℂ) ^ 3 else 0 := by
  rw [Wop, trace_smul, Matrix.trace]
  simp only [Matrix.diag, ZX_apply]
  by_cases h2 : u.2 = 0
  · simp only [h2, add_zero, if_true, dotProduct_zero, mul_zero, neg_zero, chi_zero, one_smul]
    rw [sum_chi_dot]
    by_cases h1 : u.1 = 0
    · rw [if_pos h1, if_pos (Prod.ext h1 h2)]
    · rw [if_neg h1, if_neg (fun h => h1 (by rw [h]; rfl))]
  · have : ∀ i : Fin 3 → F, ¬ (i = i + u.2) := fun i h => h2 (by
      have := congrArg (fun x => x - i) h; simpa using this.symm)
    simp only [this, if_false, Finset.sum_const_zero, smul_zero]
    rw [if_neg (fun h => h2 (by rw [h]; rfl))]

end weylGen

section symplectic
variable {F : Type*} [Field F]

lemma symp_add_left (a b c : PS F) : symp (a + b) c = symp a c + symp b c := by
  simp only [symp, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
lemma symp_add_right (a b c : PS F) : symp a (b + c) = symp a b + symp a c := by
  simp only [symp, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
lemma symp_smul_left (t : F) (a c : PS F) : symp (t • a) c = t * symp a c := by
  simp only [symp, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring
lemma symp_smul_right (t : F) (a c : PS F) : symp a (t • c) = t * symp a c := by
  simp only [symp, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring
lemma symp_zero_left (c : PS F) : symp 0 c = 0 := by simp [symp]
lemma symp_zero_right (c : PS F) : symp c 0 = 0 := by simp [symp]

end symplectic

theorem eq_7_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (v v' : PS F) :
    Wop v * Wop v' = chi F ((2 : F)⁻¹ * symp v v') • Wop (v + v') ∧
      (Wop v).conjTranspose = Wop (-v) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hi : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  constructor
  · rw [Wop, Wop, Wop, smul_mul_smul_comm, ZX_mul, smul_smul, smul_smul]
    congr 1
    rw [← chi_add, ← chi_add, ← chi_add]
    congr 1
    simp only [symp, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
    rw [dotProduct_comm v.2 v'.1]
    first
      | linear_combination (v'.1 ⬝ᵥ v.2) * hi
      | linear_combination (-(v'.1 ⬝ᵥ v.2)) * hi
  · rw [Wop, Wop, conjTranspose_smul, ZX_conj, smul_smul]
    congr 1
    rw [← chi_neg, ← chi_add]
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    first
      | linear_combination (v.1 ⬝ᵥ v.2) * hi
      | linear_combination (-(v.1 ⬝ᵥ v.2)) * hi

theorem eq_7_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (v v' : PS F) :
    ((Fintype.card F : ℂ) ^ 3)⁻¹ * ((Wop v').conjTranspose * Wop v).trace =
      if v = v' then 1 else 0 := by
  rw [(eq_7_2 hF v' v).2, (eq_7_2 hF (-v') v).1, trace_smul, W_trace, smul_eq_mul]
  have hq : (Fintype.card F : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  by_cases h : v = v'
  · subst h
    have hs : symp (-v) v = 0 := by
      simp only [symp, Prod.fst_neg, Prod.snd_neg, neg_dotProduct, dotProduct_comm v.2 v.1]; ring
    rw [if_pos (neg_add_cancel v), if_pos rfl, hs, mul_zero, chi_zero, one_mul, inv_mul_cancel₀ hq]
  · rw [if_neg (fun h' => h (neg_add_eq_zero.1 h').symm), if_neg h, mul_zero, mul_zero]

theorem eq_7_4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F = 2)
    (v v' : PS F) :
    Vop v * Vop v' = chi F (v'.1 ⬝ᵥ v.2) • Vop (v + v') ∧
      (Vop v).conjTranspose = chi F (v.1 ⬝ᵥ v.2) • Vop v := by
  haveI : CharP F 2 := ringChar.of_eq hF
  constructor
  · unfold Vop; rw [ZX_mul, CharTwo.neg_eq]; rfl
  · unfold Vop; rw [ZX_conj]
    simp only [CharTwo.neg_eq]

theorem lemma_4_8 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (ℓ : AxisLine F 2) :
    (∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, symp v v' = 0) ∧
      (∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, Wop v * Wop v' = Wop (v + v')) := by
  have hS : ∀ x ∈ ℓ.1, ∀ y ∈ ℓ.1, symp (w x) (w y) = 0 := by
    obtain ⟨u, i, hℓ⟩ := ℓ.2
    intro x hx y hy
    rw [hℓ] at hx hy
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    fin_cases i <;>
      simp [symp, w, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;> ring
  have h1 : ∀ a ∈ w '' ℓ.1, ∀ v' ∈ lineSpan ℓ, symp a v' = 0 := by
    rintro a ⟨x, hx, rfl⟩ v' hv'
    induction hv' using Submodule.span_induction with
    | mem b hb => obtain ⟨y, hy, rfl⟩ := hb; exact hS x hx y hy
    | zero => exact symp_zero_right _
    | add b c _ _ hb hc => rw [symp_add_right, hb, hc, add_zero]
    | smul t b _ hb => rw [symp_smul_right, hb, mul_zero]
  have hsymp : ∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, symp v v' = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha => exact h1 a ha
    | zero => intro v' _; exact symp_zero_left _
    | add b c _ _ hb hc => intro v' hv'; rw [symp_add_left, hb v' hv', hc v' hv', add_zero]
    | smul t b _ hb => intro v' hv'; rw [symp_smul_left, hb v' hv', mul_zero]
  refine ⟨hsymp, fun v hv v' hv' => ?_⟩
  rw [(eq_7_2 hF v v').1, hsymp v hv v' hv', mul_zero, chi_zero, one_smul]

end DiagLinesLDT

open DiagLinesLDT in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (ℓ : AxisLine F 2) :
    (∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, symp v v' = 0) ∧
      (∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, Wop v * Wop v' = Wop (v + v')) :=
  DiagLinesLDT.lemma_4_8 hF ℓ

#print axioms solution
