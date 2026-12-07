-- Prove2me | solution 1 for DiagLinesLDT.section_7_2_representation
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:49:55.945158+00:00
-- url     : https://prove2.me/submissions/c2d1423e-75ba-4624-99fa-8616e862ccd3

import Mathlib
import Definitions.hex_c7.hex_57.Def_DiagLinesLDT_charTwoStrategy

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


section charTwo
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma chi_of_trace_zero {x : F} (h : fieldTrace F x = 0) : chi F x = 1 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [chi_eq, h, AddChar.map_zero_eq_one]; rfl

lemma fieldTrace_sq (x : F) : fieldTrace F (x ^ ringChar F) = fieldTrace F x := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  unfold fieldTrace
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod (ringChar F)) F) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at h
  exact h

lemma chi_sq_add_self (hF : ringChar F = 2) (z : F) : chi F (z ^ 2 + z) = 1 := by
  apply chi_of_trace_zero
  rw [fieldTrace_add]
  have h1 : z ^ 2 = z ^ ringChar F := by rw [hF]
  rw [h1, fieldTrace_sq, ← two_mul]
  have h2 : ((2 : ℕ) : ZMod (ringChar F)) = 0 := by
    rw [← hF]; exact ZMod.natCast_self _
  rw [show (2 : ZMod (ringChar F)) = ((2 : ℕ) : ZMod (ringChar F)) by norm_num, h2, zero_mul]

lemma sqrtTwo_sq (hF : ringChar F = 2) (x : F) : sqrtTwo x ^ 2 = x := by
  haveI : CharP F 2 := ringChar.of_eq hF
  have hdvd : 2 ∣ Fintype.card F := by
    obtain ⟨n, hp, hn⟩ := FiniteField.card F 2
    rw [hn]; exact dvd_pow_self 2 (ne_of_gt n.pos)
  rw [sqrtTwo, ← pow_mul, Nat.div_mul_cancel hdvd, FiniteField.pow_card]

lemma V_zero : Vop (0 : PS F) = 1 := by
  ext i j
  simp [Vop, ZX_apply, Matrix.one_apply, chi_zero]

end charTwo

theorem section_7_2_representation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F = 2) (ℓ : AxisLine F 2) :
    (∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, Uop ℓ v * Uop ℓ v' = Uop ℓ (v + v')) ∧
      (∀ v ∈ lineSpan ℓ, (Uop ℓ v).conjTranspose = Uop ℓ v) ∧
      (∀ v ∈ lineSpan ℓ, Uop ℓ v * (Uop ℓ v).conjTranspose = 1) ∧
      (∀ u ∈ ℓ.1, ∀ t : F, Uop ℓ (t • w u) = Vop (t • w u)) := by
  haveI : CharP F 2 := ringChar.of_eq hF
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have Vmul : ∀ v v' : PS F, Vop v * Vop v' = chi F (v'.1 ⬝ᵥ v.2) • Vop (v + v') :=
    fun v v' => (eq_7_4 hF v v').1
  have Vconj : ∀ v : PS F, (Vop v)ᴴ = chi F (v.1 ⬝ᵥ v.2) • Vop v := fun v => (eq_7_4 hF v v).2
  have star_chi : ∀ x : F, star (chi F x) = chi F x := by
    intro x; rw [← chi_neg, CharTwo.neg_eq]
  -- generic assembly from a multiplicative, self-adjoint family with U 0 = 1
  have assemble : ∀ U : PS F → Matrix (Fin 3 → F) (Fin 3 → F) ℂ,
      (∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, U v * U v' = U (v + v')) →
      (∀ v ∈ lineSpan ℓ, (U v)ᴴ = U v) → U 0 = 1 →
      ∀ v ∈ lineSpan ℓ, U v * (U v)ᴴ = 1 := by
    intro U hm hh h0 v hv
    rw [hh v hv, hm v hv v hv, CharTwo.add_self_eq_zero, h0]
  by_cases hvert : ∃ x₀ : F, ℓ.1 = {u | u 0 = x₀}
  · set x0 := hvert.choose with hx0def
    have hx0 : ℓ.1 = {u | u 0 = x0} := hvert.choose_spec
    have hU : ∀ v, Uop ℓ v = sigma x0 v • Vop v := by
      intro v; rw [Uop, dif_pos hvert]
    have hstruct : ∀ v ∈ lineSpan ℓ,
        v.2 0 = x0 * v.1 2 ∧ v.2 1 = 0 ∧ v.2 2 = x0 * v.1 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨x, hx, rfl⟩ := ha
        rw [hx0] at hx
        simp only [Set.mem_setOf_eq] at hx
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hx, h2]
        refine ⟨?_, ?_, ?_⟩ <;> (try simp) <;> ring
      | zero => simp
      | add a b _ _ ha hb =>
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1,
          hb.2.2]
        refine ⟨?_, ?_, ?_⟩ <;> (try simp) <;> ring
      | smul t a _ ha =>
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ha.1, ha.2.1, ha.2.2]
        refine ⟨?_, ?_, ?_⟩ <;> (try simp) <;> ring
    have hdot : ∀ v ∈ lineSpan ℓ, ∀ v' : PS F,
        v'.1 ⬝ᵥ v.2 = x0 * (v'.1 0 * v.1 2 + v'.1 2 * v.1 0) := by
      intro v hv v'
      obtain ⟨e0, e1, e2⟩ := hstruct v hv
      rw [dotProduct, Fin.sum_univ_three, e0, e1, e2]; ring
    have hrep : ∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, Uop ℓ v * Uop ℓ v' = Uop ℓ (v + v') := by
      intro v hv v' hv'
      rw [hU, hU, hU, smul_mul_smul_comm, Vmul, smul_smul, sigma, sigma, sigma, ← chi_add,
        ← chi_add, hdot v hv]
      congr 2
      simp only [Prod.fst_add, Pi.add_apply]
      ring
    have hherm : ∀ v ∈ lineSpan ℓ, (Uop ℓ v)ᴴ = Uop ℓ v := by
      intro v hv
      have hz : v.1 ⬝ᵥ v.2 = 0 := by
        rw [hdot v hv, show v.1 0 * v.1 2 + v.1 2 * v.1 0 = 2 * (v.1 0 * v.1 2) by ring, h2,
          zero_mul, mul_zero]
      rw [hU, conjTranspose_smul, Vconj, smul_smul, hz, chi_zero, mul_one, sigma, star_chi]
    have hU0 : Uop ℓ 0 = 1 := by
      rw [hU, V_zero]
      simp [sigma, chi_zero]
    refine ⟨hrep, hherm, assemble _ hrep hherm hU0, fun u hu t => ?_⟩
    rw [hx0] at hu
    simp only [Set.mem_setOf_eq] at hu
    rw [hU]
    have hs : sigma x0 (t • w u) = 1 := by
      rw [sigma]
      have : x0 * (t • w u).1 0 * (t • w u).1 2 + sqrtTwo x0 * (t • w u).1 1
          = (sqrtTwo x0 * t * u 1) ^ 2 + sqrtTwo x0 * t * u 1 := by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [mul_pow, mul_pow, sqrtTwo_sq hF]; ring
      rw [this, chi_sq_add_self hF]
    rw [hs, one_smul]
  · have hU : ∀ v, Uop ℓ v = Vop v := by
      intro v; rw [Uop, dif_neg hvert]
    obtain ⟨u0, i, hℓ⟩ := ℓ.2
    have hi : i = 0 := by
      fin_cases i
      · rfl
      · exfalso; apply hvert
        refine ⟨u0 0, ?_⟩
        rw [hℓ]
        ext x
        simp only [lineThrough, Set.mem_range, Set.mem_setOf_eq]
        constructor
        · rintro ⟨t, rfl⟩; simp [Pi.single_apply]
        · intro hx
          refine ⟨x 1 - u0 1, funext fun k => ?_⟩
          fin_cases k <;> simp [Pi.single_apply, hx]
    subst hi
    have hpt : ∀ x ∈ ℓ.1, x 1 = u0 1 := by
      intro x hx
      rw [hℓ] at hx
      obtain ⟨t, rfl⟩ := hx
      simp [Pi.single_apply]
    set y0 := u0 1
    have hstruct : ∀ v ∈ lineSpan ℓ,
        v.1 1 = y0 * v.1 0 ∧ v.1 2 = y0 ^ 2 * v.1 0 ∧ v.2 0 = y0 ^ 2 * v.2 2 ∧ v.2 1 = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨x, hx, rfl⟩ := ha
        have hx1 := hpt x hx
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hx1, h2]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp) <;> ring
      | zero => simp
      | add a b _ _ ha hb =>
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
          hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp) <;> ring
      | smul t a _ ha =>
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ha.1, ha.2.1,
          ha.2.2.1, ha.2.2.2]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp) <;> ring
    have hdot : ∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, v'.1 ⬝ᵥ v.2 = 0 := by
      intro v hv v' hv'
      obtain ⟨a1, a2, b0, b1⟩ := hstruct v hv
      obtain ⟨c1, c2, _, _⟩ := hstruct v' hv'
      rw [dotProduct, Fin.sum_univ_three, c1, c2, b0, b1,
        show v'.1 0 * (y0 ^ 2 * v.2 2) + y0 * v'.1 0 * 0 + y0 ^ 2 * v'.1 0 * v.2 2
          = 2 * (y0 ^ 2 * v'.1 0 * v.2 2) by ring, h2, zero_mul]
    have hrep : ∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, Uop ℓ v * Uop ℓ v' = Uop ℓ (v + v') := by
      intro v hv v' hv'
      rw [hU, hU, hU, Vmul, hdot v hv v' hv', chi_zero, one_smul]
    have hherm : ∀ v ∈ lineSpan ℓ, (Uop ℓ v)ᴴ = Uop ℓ v := by
      intro v hv
      rw [hU, Vconj, hdot v hv v hv, chi_zero, one_smul]
    refine ⟨hrep, hherm, assemble _ hrep hherm (by rw [hU, V_zero]), fun u _ t => hU _⟩

end DiagLinesLDT

open DiagLinesLDT in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F = 2) (ℓ : AxisLine F 2) :
    (∀ v ∈ lineSpan ℓ, ∀ v' ∈ lineSpan ℓ, Uop ℓ v * Uop ℓ v' = Uop ℓ (v + v')) ∧
      (∀ v ∈ lineSpan ℓ, (Uop ℓ v).conjTranspose = Uop ℓ v) ∧
      (∀ v ∈ lineSpan ℓ, Uop ℓ v * (Uop ℓ v).conjTranspose = 1) ∧
      (∀ u ∈ ℓ.1, ∀ t : F, Uop ℓ (t • w u) = Vop (t • w u)) :=
  DiagLinesLDT.section_7_2_representation hF ℓ

#print axioms solution
