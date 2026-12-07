-- Prove2me | solution 1 for DiagLinesLDT.proposition_7_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:02:46.761477+00:00
-- url     : https://prove2.me/submissions/d435533e-f67b-4674-8e7f-5233bdb17350

import Mathlib
import Definitions.hex_a9.hex_a7.Def_DiagLinesLDT_oddStrategy
import Definitions.hex_12.hex_ea.Def_DiagLinesLDT_reducedAcc
import Definitions.hex_c7.hex_57.Def_DiagLinesLDT_charTwoStrategy

set_option autoImplicit false
set_option linter.style.haveILetI false

open Matrix
open scoped Kronecker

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
lemma symp_self (a : PS F) : symp a a = 0 := by
  simp only [symp, dotProduct_comm a.1 a.2, sub_self]
lemma symp_comm (a b : PS F) : symp b a = - symp a b := by
  simp only [symp, dotProduct_comm b.1 a.2, dotProduct_comm b.2 a.1]; ring
lemma symp_neg_left (a b : PS F) : symp (-a) b = - symp a b := by
  simp only [symp, Prod.fst_neg, Prod.snd_neg, neg_dotProduct]; ring
lemma symp_neg_right (a b : PS F) : symp a (-b) = - symp a b := by
  simp only [symp, Prod.fst_neg, Prod.snd_neg, dotProduct_neg]; ring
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


section projSec
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma sum_chi_hom {G : Type*} [AddCommGroup G] [Fintype G] (φ : G →+ F) (g : G)
    (hg : fieldTrace F (φ g) ≠ 0) : ∑ x, chi F (φ x) = 0 := by
  have hne := chi_ne_one hg
  have hshift : ∑ x, chi F (φ x) = chi F (φ g) * ∑ x, chi F (φ x) := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun x => by simp [map_add, chi_add])).symm
  have : (1 - chi F (φ g)) * ∑ x, chi F (φ x) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h

lemma exists_tr_ne {a : F} (ha : a ≠ 0) : ∃ b : F, fieldTrace F (b * a) ≠ 0 := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F ha
  exact ⟨b, by unfold fieldTrace; rwa [mul_comm]⟩

lemma W_zero' : Wop (0 : PS F) = 1 := by
  ext i j
  simp [Wop, ZX_apply, Matrix.one_apply, chi_zero]

lemma legal_induced (ℓ : AxisLine F 2) (lam : Module.Dual F (lineSpan ℓ)) :
    IsLegalAnswer 2 ℓ (inducedAnswer ℓ lam) := by
  obtain ⟨u, i, hℓ⟩ := ℓ.2
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend lam
  have hval : ∀ x : ℓ.1, inducedAnswer ℓ lam x = Λ (w x.1) := by
    intro x; rw [inducedAnswer, ← hΛ]; rfl
  obtain ⟨A, B, C, hABC⟩ : ∃ A B C : PS F, ∀ t : F,
      w (u + t • Pi.single i (1 : F)) = A + t • B + (t ^ 2) • C := by
    fin_cases i
    · refine ⟨w u, (0, ![u 1 ^ 2, -2 * u 1, 1]), 0, fun t => ?_⟩
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;>
        simp [w, Pi.single_apply] <;> ring
    · refine ⟨w u, (![0, 1, 2 * u 1], ![2 * u 0 * u 1, -2 * u 0, 0]),
        (![0, 0, 1], ![u 0, 0, 0]), fun t => ?_⟩
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;>
        simp [w, Pi.single_apply] <;> ring
  refine ⟨u, i, hℓ, Polynomial.C (Λ C) * Polynomial.X ^ 2 + Polynomial.C (Λ B) * Polynomial.X +
    Polynomial.C (Λ A), Polynomial.natDegree_quadratic_le, ?_⟩
  intro t x hx
  rw [hval, hx, hABC]
  simp only [map_add, map_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

end projSec

open scoped Classical in
theorem proposition_4_10 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (ℓ : AxisLine F 2) :
    (∀ lam, (projOdd F ℓ lam).conjTranspose = projOdd F ℓ lam) ∧
      (∀ lam mu, projOdd F ℓ lam * projOdd F ℓ mu = if lam = mu then projOdd F ℓ lam else 0) ∧
      (∑ lam, projOdd F ℓ lam = 1) ∧
      MIPRE.IsPVM (lineOdd F ℓ) := by
  have hmul : ∀ v v' : lineSpan ℓ, Wop (v : PS F) * Wop (v' : PS F) = Wop ((v + v' : lineSpan ℓ) : PS F) :=
    fun v v' => by rw [Submodule.coe_add]; exact (lemma_4_8 hF ℓ).2 v v.2 v' v'.2
  have hconj : ∀ v : lineSpan ℓ, (Wop (v : PS F))ᴴ = Wop ((-v : lineSpan ℓ) : PS F) :=
    fun v => by rw [Submodule.coe_neg]; exact (eq_7_2 hF v v).2
  have hL : (Fintype.card (lineSpan ℓ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have orthA : ∀ μ : Module.Dual F (lineSpan ℓ),
      ∑ v : lineSpan ℓ, chi F (μ v) = if μ = 0 then (Fintype.card (lineSpan ℓ) : ℂ) else 0 := by
    intro μ
    split_ifs with h
    · simp [h, chi_zero]
    · obtain ⟨v0, hv0⟩ : ∃ v0, μ v0 ≠ 0 := by
        by_contra hc; push Not at hc; exact h (LinearMap.ext hc)
      obtain ⟨b, hb⟩ := exists_tr_ne hv0
      exact sum_chi_hom μ.toAddMonoidHom (b • v0) (by simpa [map_smul] using hb)
  have orthB : ∀ v : lineSpan ℓ, ∑ lam : Module.Dual F (lineSpan ℓ), chi F (-(lam v)) =
      if v = 0 then (Fintype.card (Module.Dual F (lineSpan ℓ)) : ℂ) else 0 := by
    intro v
    split_ifs with h
    · simp [h, chi_zero]
    · obtain ⟨l0, hl0⟩ : ∃ l0 : Module.Dual F (lineSpan ℓ), l0 v ≠ 0 := by
        by_contra hc; push Not at hc; exact h ((Module.forall_dual_apply_eq_zero_iff F v).1 hc)
      obtain ⟨b, hb⟩ := exists_tr_ne hl0
      let φ : Module.Dual F (lineSpan ℓ) →+ F :=
        { toFun := fun lam => -(lam v), map_zero' := by simp,
          map_add' := fun x y => by simp only [LinearMap.add_apply]; ring }
      exact sum_chi_hom φ (-(b • l0)) (by simpa [φ] using hb)
  have hcard : Fintype.card (Module.Dual F (lineSpan ℓ)) = Fintype.card (lineSpan ℓ) := by
    rw [Module.card_eq_pow_finrank (K := F), Module.card_eq_pow_finrank (K := F) (V := lineSpan ℓ),
      Subspace.dual_finrank_eq]
  have herm : ∀ lam, (projOdd F ℓ lam)ᴴ = projOdd F ℓ lam := by
    intro lam
    rw [projOdd, conjTranspose_smul, conjTranspose_sum]
    simp only [conjTranspose_smul, hconj, star_inv₀, Complex.star_def, Complex.conj_natCast]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun v => ?_)
    simp only [Equiv.neg_apply]
    congr 1
    rw [← Complex.star_def, ← chi_neg, map_neg]
  have prod : ∀ lam mu, projOdd F ℓ lam * projOdd F ℓ mu = if lam = mu then projOdd F ℓ lam else 0 := by
    intro lam mu
    have key : ∀ r : lineSpan ℓ, ∑ s : lineSpan ℓ, chi F (-(lam s)) * chi F (-(mu (r - s)))
        = (if lam = mu then (Fintype.card (lineSpan ℓ) : ℂ) else 0) * chi F (-(mu r)) := by
      intro r
      have h1 : ∀ s : lineSpan ℓ, chi F (-(lam s)) * chi F (-(mu (r - s)))
          = chi F (-(mu r)) * chi F ((mu - lam) s) := by
        intro s; rw [← chi_add, ← chi_add]; congr 1
        simp only [map_sub, LinearMap.sub_apply]; ring
      simp_rw [h1]
      rw [← Finset.mul_sum, orthA]
      by_cases h : lam = mu
      · subst h; simp [mul_comm]
      · rw [if_neg (sub_ne_zero.2 (fun h' => h h'.symm)), if_neg h]; ring
    have step : projOdd F ℓ lam * projOdd F ℓ mu
        = ((Fintype.card (lineSpan ℓ) : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹) •
          ∑ r : lineSpan ℓ, (∑ s : lineSpan ℓ, chi F (-(lam s)) * chi F (-(mu (r - s)))) •
            Wop (r : PS F) := by
      rw [projOdd, projOdd, smul_mul_smul_comm, Finset.sum_mul_sum]
      congr 1
      simp_rw [smul_mul_smul_comm, hmul]
      have h2 : ∀ s : lineSpan ℓ, ∑ t : lineSpan ℓ,
          (chi F (-(lam s)) * chi F (-(mu t))) • Wop ((s + t : lineSpan ℓ) : PS F)
          = ∑ r : lineSpan ℓ, (chi F (-(lam s)) * chi F (-(mu (r - s)))) • Wop (r : PS F) :=
        fun s => Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun t => by simp)
      rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_comm]
      simp_rw [Finset.sum_smul]
    rw [step]
    simp_rw [key]
    by_cases h : lam = mu
    · subst h
      rw [projOdd]
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, if_pos trivial, if_pos trivial, smul_smul]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hL, mul_one]
    · simp [h]
  have sum1 : ∑ lam, projOdd F ℓ lam = 1 := by
    simp only [projOdd, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, orthB, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ (0 : lineSpan ℓ)]
    simp only [Finset.mem_univ, if_true, smul_smul, hcard, inv_mul_cancel₀ hL, one_smul,
      Submodule.coe_zero]
    exact W_zero'
  refine ⟨herm, prod, sum1, ⟨fun g => ?_, fun g => ?_, ?_⟩⟩
  · rw [lineOdd, conjTranspose_sum]
    exact Finset.sum_congr rfl (fun lam _ => herm lam)
  · rw [lineOdd, Finset.sum_mul_sum]
    simp_rw [prod]
    refine Finset.sum_congr rfl (fun lam hlam => ?_)
    rw [Finset.sum_ite_eq _ lam (fun _ => projOdd F ℓ lam), if_pos hlam]
  · let f : Module.Dual F (lineSpan ℓ) → LegalAnswer 2 ℓ :=
      fun lam => ⟨inducedAnswer ℓ lam, legal_induced ℓ lam⟩
    rw [← sum1]
    have hfil : ∀ g : LegalAnswer 2 ℓ,
        (Finset.univ.filter fun lam : Module.Dual F (lineSpan ℓ) => inducedAnswer ℓ lam = g.1)
          = Finset.univ.filter fun lam => f lam = g := by
      intro g; ext lam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [lineOdd]
    simp_rw [hfil]
    exact Finset.sum_fiberwise Finset.univ f (fun lam => projOdd F ℓ lam)


lemma orthB_lem {F : Type*} [Field F] [Fintype F] [DecidableEq F] (ℓ : AxisLine F 2)
    (v : lineSpan ℓ) : ∑ lam : Module.Dual F (lineSpan ℓ), chi F (-(lam v)) =
      if v = 0 then (Fintype.card (lineSpan ℓ) : ℂ) else 0 := by
  have hcard : Fintype.card (Module.Dual F (lineSpan ℓ)) = Fintype.card (lineSpan ℓ) := by
    rw [Module.card_eq_pow_finrank (K := F), Module.card_eq_pow_finrank (K := F) (V := lineSpan ℓ),
      Subspace.dual_finrank_eq]
  split_ifs with h
  · simp [h, chi_zero, hcard]
  · obtain ⟨l0, hl0⟩ : ∃ l0 : Module.Dual F (lineSpan ℓ), l0 v ≠ 0 := by
      by_contra hc; push Not at hc; exact h ((Module.forall_dual_apply_eq_zero_iff F v).1 hc)
    obtain ⟨b, hb⟩ := exists_tr_ne hl0
    let φ : Module.Dual F (lineSpan ℓ) →+ F :=
      { toFun := fun lam => -(lam v), map_zero' := by simp,
        map_add' := fun x y => by simp only [LinearMap.add_apply]; ring }
    exact sum_chi_hom φ (-(b • l0)) (by simpa [φ] using hb)

theorem lemma_5_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (ℓ : AxisLine F 2) (u : ℓ.1) (a : F) :
    pointOdd F u.1 a = ∑ g : LegalAnswer 2 ℓ with g.1 u = a, lineOdd F ℓ g := by
  classical
  set x : lineSpan ℓ := labelIn ℓ u with hxdef
  have hx : (x : PS F) = w u.1 := rfl
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hL : (Fintype.card (lineSpan ℓ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let f : Module.Dual F (lineSpan ℓ) → LegalAnswer 2 ℓ :=
    fun lam => ⟨inducedAnswer ℓ lam, legal_induced ℓ lam⟩
  have hfu : ∀ lam, (f lam).1 u = lam x := fun lam => rfl
  -- step 1: regroup the line answers by functional
  have e1 : ∑ g : LegalAnswer 2 ℓ with g.1 u = a, lineOdd F ℓ g
      = ∑ lam ∈ Finset.univ.filter (fun lam : Module.Dual F (lineSpan ℓ) => lam x = a),
          projOdd F ℓ lam := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f)
      (t := Finset.univ.filter (fun g : LegalAnswer 2 ℓ => g.1 u = a))
      (fun lam hlam => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        rw [hfu]; exact hlam)]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [lineOdd]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hf : f lam = g := Subtype.ext h
      refine ⟨?_, hf⟩
      rw [← hfu, hf, hg]
    · intro h; exact congrArg Subtype.val h.2
  rw [e1, Finset.sum_filter]
  -- step 2: indicator via characters
  have ind : ∀ lam : Module.Dual F (lineSpan ℓ),
      (if lam x = a then projOdd F ℓ lam else 0)
        = ∑ t : F, ∑ v : lineSpan ℓ, ((Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ *
            (chi F (t * (lam x - a)) * chi F (-(lam v)))) • Wop (v : PS F) := by
    intro lam
    have hi : (if lam x = a then (1 : ℂ) else 0)
        = (Fintype.card F : ℂ)⁻¹ * ∑ t : F, chi F (t * (lam x - a)) := by
      rw [sum_chi_mul]
      by_cases h : lam x = a
      · rw [if_pos h, if_pos (sub_eq_zero.2 h), inv_mul_cancel₀ hq]
      · rw [if_neg h, if_neg (fun h' => h (sub_eq_zero.1 h')), mul_zero]
    have : (if lam x = a then projOdd F ℓ lam else 0)
        = (if lam x = a then (1 : ℂ) else 0) • projOdd F ℓ lam := by
      split_ifs <;> simp
    rw [this, hi, projOdd, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [smul_smul, smul_smul]
    congr 1
    ring
  simp_rw [ind]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun t _ => Finset.sum_comm)).symm
  -- now: pointOdd = Σ_t Σ_v Σ_lam c • W v
  have inner : ∀ (t : F) (v : lineSpan ℓ), ∑ lam : Module.Dual F (lineSpan ℓ),
      ((Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ *
        (chi F (t * (lam x - a)) * chi F (-(lam v)))) • Wop (v : PS F)
      = (if v = t • x then (Fintype.card F : ℂ)⁻¹ * chi F (-(t * a)) else 0) • Wop (v : PS F) := by
    intro t v
    rw [← Finset.sum_smul]
    congr 1
    have h1 : ∀ lam : Module.Dual F (lineSpan ℓ),
        (Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ *
          (chi F (t * (lam x - a)) * chi F (-(lam v)))
        = ((Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ * chi F (-(t * a))) *
            chi F (-(lam (v - t • x))) := by
      intro lam
      have hc : chi F (t * (lam x - a)) * chi F (-(lam v))
          = chi F (-(t * a)) * chi F (-(lam (v - t • x))) := by
        rw [← chi_add, ← chi_add]
        congr 1
        simp only [map_sub, map_smul, smul_eq_mul]
        ring
      rw [hc]; ring
    rw [Finset.sum_congr rfl (fun lam _ => h1 lam), ← Finset.mul_sum, orthB_lem]
    by_cases h : v = t • x
    · rw [if_pos (sub_eq_zero.2 h), if_pos h]; field_simp
    · rw [if_neg (fun h' => h (sub_eq_zero.1 h')), if_neg h, mul_zero]
  simp_rw [inner, ite_smul, zero_smul]
  rw [pointOdd, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_ite_eq' Finset.univ (t • x), if_pos (Finset.mem_univ _), smul_smul,
    Submodule.coe_smul, hx]


section gammaSec

lemma kron_maxEnt {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (i k : ι) :
    ((M ⊗ₖ (1 : Matrix ι ι ℂ)).mulVec (maxEnt ι)) (i, k)
      = M i k * ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, maxEnt]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [hl, Ne.symm hl]
    · simp
  · intro j _ hj
    refine Finset.sum_eq_zero (fun l _ => ?_)
    by_cases hkl : k = l
    · subst hkl; simp [hj]
    · simp [hkl]
  · simp

lemma gamma_term {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    ((∑ x : ι × ι, ‖((M ⊗ₖ (1 : Matrix ι ι ℂ)).mulVec (maxEnt ι)) x‖ ^ 2 : ℝ) : ℂ)
      = (Fintype.card ι : ℂ)⁻¹ * (Mᴴ * M).trace := by
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h1 : ∀ x : ι × ι, ‖((M ⊗ₖ (1 : Matrix ι ι ℂ)).mulVec (maxEnt ι)) x‖ ^ 2
      = ‖M x.1 x.2‖ ^ 2 / (Fintype.card ι : ℝ) := by
    rintro ⟨i, k⟩
    rw [kron_maxEnt, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hn, div_eq_mul_inv]
  simp_rw [h1]
  rw [Fintype.sum_prod_type, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  ring

lemma comm_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hP2 : P * P = P) (hQ2 : Q * Q = Q) :
    ((P * Q - Q * P)ᴴ * (P * Q - Q * P)).trace = 2 * (P * Q).trace - 2 * (P * Q * P * Q).trace := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hP, hQ]
  have e1 : (Q * P * (P * Q)).trace = (P * Q).trace := by
    rw [show Q * P * (P * Q) = Q * (P * P) * Q by simp only [Matrix.mul_assoc], hP2,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ2, Matrix.trace_mul_comm]
  have e2 : (Q * P * (Q * P)).trace = (P * Q * P * Q).trace := by
    rw [show Q * P * (Q * P) = Q * (P * Q * P) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have e3 : (P * Q * (Q * P)).trace = (P * Q).trace := by
    rw [show P * Q * (Q * P) = P * (Q * Q) * P by simp only [Matrix.mul_assoc], hQ2,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP2]
  have e4 : (P * Q * (P * Q)).trace = (P * Q * P * Q).trace := by
    simp only [Matrix.mul_assoc]
  rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, e1, e2, e3, e4]
  ring

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma twirl (A : F → Matrix (Fin 3 → F) (Fin 3 → F) ℂ) (X : Matrix (Fin 3 → F) (Fin 3 → F) ℂ) :
    ∑ a : F, ((Fintype.card F : ℂ)⁻¹ • ∑ s : F, chi F (-(s * a)) • A s) * X *
        ((Fintype.card F : ℂ)⁻¹ • ∑ s : F, chi F (-(s * a)) • A s)
      = (Fintype.card F : ℂ)⁻¹ • ∑ s : F, A s * X * A (-s) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ a : F, ((Fintype.card F : ℂ)⁻¹ • ∑ s : F, chi F (-(s * a)) • A s) * X *
        ((Fintype.card F : ℂ)⁻¹ • ∑ s : F, chi F (-(s * a)) • A s)
      = ((Fintype.card F : ℂ)⁻¹ * (Fintype.card F : ℂ)⁻¹) •
          ∑ s : F, ∑ s' : F, (chi F (-(s * a)) * chi F (-(s' * a))) • (A s * X * A s') := by
    intro a
    simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun s' _ => ?_))
    congr 1; ring
  simp_rw [h1]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have h2 : ∀ s : F, ∑ a : F, ∑ s' : F, (chi F (-(s * a)) * chi F (-(s' * a))) • (A s * X * A s')
      = (Fintype.card F : ℂ) • (A s * X * A (-s)) := by
    intro s
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have h3 : ∀ s' : F, ∑ a : F, chi F (-(s * a)) * chi F (-(s' * a))
        = if s' = -s then (Fintype.card F : ℂ) else 0 := by
      intro s'
      have : ∀ a : F, chi F (-(s * a)) * chi F (-(s' * a)) = chi F (a * (-(s + s'))) := by
        intro a; rw [← chi_add]; congr 1; ring
      simp_rw [this]
      rw [sum_chi_mul]
      by_cases h : s' = -s
      · rw [if_pos h, if_pos (by rw [h]; ring)]
      · rw [if_neg h, if_neg (fun h' => h (by linear_combination -h'))]
    simp_rw [h3, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ (-s), if_pos (Finset.mem_univ _)]
  simp_rw [h2, ← Finset.smul_sum, smul_smul]
  congr 1
  field_simp

end gammaSec

section p46
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma W_apply (v : PS F) (hv : v.1 ⬝ᵥ v.2 = 0) (t : F) (i j : Fin 3 → F) :
    Wop (t • v) i j = if i = j + t • v.2 then chi F (t * (v.1 ⬝ᵥ i)) else 0 := by
  have h0 : (t • v).1 ⬝ᵥ (t • v).2 = 0 := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, hv, smul_zero]
  rw [Wop, h0, mul_zero, neg_zero, chi_zero, one_smul, ZX_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]

lemma W_mul (v : PS F) (hv : v.1 ⬝ᵥ v.2 = 0) (s t : F) :
    Wop (s • v) * Wop (t • v) = Wop ((s + t) • v) := by
  ext i j
  rw [Matrix.mul_apply, W_apply v hv, Finset.sum_congr rfl (fun k _ => by
    rw [W_apply v hv, W_apply v hv, ite_mul, zero_mul])]
  have hk : ∀ k : Fin 3 → F, (i = k + s • v.2) ↔ (k = i - s • v.2) := fun k => by
    constructor <;> intro h <;> subst h <;> abel
  simp_rw [hk]
  rw [Finset.sum_ite_eq' Finset.univ (i - s • v.2)]
  simp only [Finset.mem_univ, if_true]
  have hd : v.1 ⬝ᵥ (i - s • v.2) = v.1 ⬝ᵥ i := by
    rw [dotProduct_sub, dotProduct_smul, hv, smul_zero, sub_zero]
  have he : (i - s • v.2 = j + t • v.2) ↔ (i = j + (s + t) • v.2) := by
    rw [sub_eq_iff_eq_add, add_smul]; constructor <;> intro h <;> rw [h] <;> abel
  by_cases h : i = j + (s + t) • v.2
  · rw [if_pos (he.2 h), if_pos h, hd, mul_comm, ← chi_add, add_mul, add_comm]
  · rw [if_neg (fun h' => h (he.1 h')), if_neg h, mul_zero]

lemma W_zero (v : PS F) (hv : v.1 ⬝ᵥ v.2 = 0) : Wop ((0 : F) • v) = 1 := by
  ext i j
  rw [W_apply v hv, Matrix.one_apply]
  simp [zero_mul, chi_zero]

lemma W_conj (v : PS F) (hv : v.1 ⬝ᵥ v.2 = 0) (t : F) :
    (Wop (t • v))ᴴ = Wop ((-t) • v) := by
  ext i j
  rw [Matrix.conjTranspose_apply, W_apply v hv, W_apply v hv]
  have he : (j = i + t • v.2) ↔ (i = j + (-t) • v.2) := by
    rw [neg_smul]; constructor <;> intro h <;> rw [h] <;> abel
  by_cases h : i = j + (-t) • v.2
  · rw [if_pos (he.2 h), if_pos h, ← chi_neg]
    have hd : v.1 ⬝ᵥ j = v.1 ⬝ᵥ i := by
      rw [he.2 h, dotProduct_add, dotProduct_smul, hv, smul_zero, add_zero]
    rw [hd, neg_mul]
  · rw [if_neg (fun h' => h (he.1 h')), if_neg h, star_zero]

end p46

lemma w_iso {F : Type*} [Field F] (u : Fin 2 → F) : (w u).1 ⬝ᵥ (w u).2 = 0 := by
  simp only [w, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem proposition_4_6 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (u : Fin 2 → F) :
    (∀ a, (pointOdd F u a)ᴴ = pointOdd F u a) ∧
    (∀ a b, pointOdd F u a * pointOdd F u b = if a = b then pointOdd F u a else 0) ∧
    ∑ a, pointOdd F u a = 1 := by
  have hv := w_iso u
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun a => ?_, fun a b => ?_, ?_⟩
  · -- Hermitian
    rw [pointOdd, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul, W_conj _ hv, star_inv₀, Complex.star_def,
      Complex.conj_natCast]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg F) _ _ (fun t => ?_)
    simp only [Equiv.neg_apply]
    congr 1
    rw [← Complex.star_def, ← chi_neg, neg_mul, neg_neg]
  · -- products
    have key : ∀ r : F, ∑ s : F, chi F (-(s * a)) * chi F (-((r - s) * b))
        = (if a = b then (Fintype.card F : ℂ) else 0) * chi F (-(r * b)) := by
      intro r
      have h1 : ∀ s : F, chi F (-(s * a)) * chi F (-((r - s) * b))
          = chi F (-(r * b)) * chi F (s * (b - a)) := by
        intro s; rw [← chi_add, ← chi_add]; congr 1; ring
      simp_rw [h1]
      rw [← Finset.mul_sum, sum_chi_mul]
      by_cases h : a = b
      · subst h; simp [mul_comm]
      · rw [if_neg (sub_ne_zero.2 (fun h' => h h'.symm)), if_neg h]; ring
    have step : pointOdd F u a * pointOdd F u b
        = ((Fintype.card F : ℂ)⁻¹ * (Fintype.card F : ℂ)⁻¹) •
          ∑ r : F, (∑ s : F, chi F (-(s * a)) * chi F (-((r - s) * b))) • Wop (r • w u) := by
      rw [pointOdd, pointOdd, smul_mul_smul_comm, Finset.sum_mul_sum]
      congr 1
      simp_rw [smul_mul_smul_comm, W_mul _ hv]
      have h2 : ∀ s : F, ∑ t : F, (chi F (-(s * a)) * chi F (-(t * b))) • Wop ((s + t) • w u)
          = ∑ r : F, (chi F (-(s * a)) * chi F (-((r - s) * b))) • Wop (r • w u) :=
        fun s => Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun t => by simp)
      rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_comm]
      simp_rw [Finset.sum_smul]
    rw [step]
    simp_rw [key]
    by_cases h : a = b
    · subst h
      rw [pointOdd]
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, if_pos trivial, if_pos trivial, smul_smul]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    · simp [h]
  · -- sum
    simp only [pointOdd, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hs : ∀ t : F, ∑ a : F, chi F (-(t * a)) = if t = 0 then (Fintype.card F : ℂ) else 0 := by
      intro t
      have := sum_chi_mul (-t)
      simp only [neg_eq_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun a _ => by congr 1; ring)
    simp_rw [← Finset.sum_smul, hs, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ (0 : F)]
    simp only [Finset.mem_univ, if_true, smul_smul, inv_mul_cancel₀ hq, one_smul]
    exact W_zero _ hv

theorem p46_core {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u : Fin 2 → F) :
    (∀ a, (pointOdd F u a)ᴴ = pointOdd F u a) ∧
    (∀ a b, pointOdd F u a * pointOdd F u b = if a = b then pointOdd F u a else 0) ∧
    ∑ a, pointOdd F u a = 1 := by
  have hv := w_iso u
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun a => ?_, fun a b => ?_, ?_⟩
  · -- Hermitian
    rw [pointOdd, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul, W_conj _ hv, star_inv₀, Complex.star_def,
      Complex.conj_natCast]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg F) _ _ (fun t => ?_)
    simp only [Equiv.neg_apply]
    congr 1
    rw [← Complex.star_def, ← chi_neg, neg_mul, neg_neg]
  · -- products
    have key : ∀ r : F, ∑ s : F, chi F (-(s * a)) * chi F (-((r - s) * b))
        = (if a = b then (Fintype.card F : ℂ) else 0) * chi F (-(r * b)) := by
      intro r
      have h1 : ∀ s : F, chi F (-(s * a)) * chi F (-((r - s) * b))
          = chi F (-(r * b)) * chi F (s * (b - a)) := by
        intro s; rw [← chi_add, ← chi_add]; congr 1; ring
      simp_rw [h1]
      rw [← Finset.mul_sum, sum_chi_mul]
      by_cases h : a = b
      · subst h; simp [mul_comm]
      · rw [if_neg (sub_ne_zero.2 (fun h' => h h'.symm)), if_neg h]; ring
    have step : pointOdd F u a * pointOdd F u b
        = ((Fintype.card F : ℂ)⁻¹ * (Fintype.card F : ℂ)⁻¹) •
          ∑ r : F, (∑ s : F, chi F (-(s * a)) * chi F (-((r - s) * b))) • Wop (r • w u) := by
      rw [pointOdd, pointOdd, smul_mul_smul_comm, Finset.sum_mul_sum]
      congr 1
      simp_rw [smul_mul_smul_comm, W_mul _ hv]
      have h2 : ∀ s : F, ∑ t : F, (chi F (-(s * a)) * chi F (-(t * b))) • Wop ((s + t) • w u)
          = ∑ r : F, (chi F (-(s * a)) * chi F (-((r - s) * b))) • Wop (r • w u) :=
        fun s => Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun t => by simp)
      rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_comm]
      simp_rw [Finset.sum_smul]
    rw [step]
    simp_rw [key]
    by_cases h : a = b
    · subst h
      rw [pointOdd]
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, if_pos trivial, if_pos trivial, smul_smul]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    · simp [h]
  · -- sum
    simp only [pointOdd, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hs : ∀ t : F, ∑ a : F, chi F (-(t * a)) = if t = 0 then (Fintype.card F : ℂ) else 0 := by
      intro t
      have := sum_chi_mul (-t)
      simp only [neg_eq_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun a _ => by congr 1; ring)
    simp_rw [← Finset.sum_smul, hs, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ (0 : F)]
    simp only [Finset.mem_univ, if_true, smul_smul, inv_mul_cancel₀ hq, one_smul]
    exact W_zero _ hv

lemma hphase_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
  (u v : Fin 2 → F) : ∀ s t : F, (Wop (t • w v) * Wop ((-s) • w u) * Wop ((-t) • w v) * Wop (s • w u))
    = chi F (s * t * symp (w u) (w v)) • (1 : Matrix (Fin 3 → F) (Fin 3 → F) ℂ) := by
  intro s t
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [(eq_7_2 hF _ _).1, Matrix.smul_mul, (eq_7_2 hF _ _).1, smul_smul, Matrix.smul_mul,
    (eq_7_2 hF _ _).1, smul_smul]
  have hz : t • w v + (-s) • w u + (-t) • w v + s • w u = 0 := by
    rw [neg_smul, neg_smul]; abel
  rw [hz, W_zero']
  congr 1
  rw [← chi_add, ← chi_add]
  congr 1
  simp only [symp_add_left, symp_smul_left, symp_smul_right, neg_smul, symp_neg_left,
    symp_neg_right]
  have hvv : symp (w v) (w v) = 0 := symp_self _
  have huu : symp (w u) (w u) = 0 := symp_self _
  have hvu : symp (w v) (w u) = -symp (w u) (w v) := symp_comm _ _
  rw [hvv, huu, hvu]
  have hi : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  linear_combination (s * t * symp (w u) (w v)) * hi

theorem theorem_6_2_core {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : Fin 2 → F)
    (hphase : ∀ s t : F, (Wop (t • w v) * Wop ((-s) • w u) * Wop ((-t) • w v) * Wop (s • w u))
      = chi F (s * t * symp (w u) (w v)) • (1 : Matrix (Fin 3 → F) (Fin 3 → F) ℂ)) :
    Gamma (pointOdd F) u v =
      if symp (w u) (w v) = 0 then 0
      else 2 * ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) := by
  set q : ℂ := (Fintype.card F : ℂ) with hqdef
  have hq : q ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hd : (Fintype.card (Fin 3 → F) : ℂ) = q ^ 3 := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hd0 : (Fintype.card (Fin 3 → F) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨hPh, hPm, hPs⟩ := p46_core u
  obtain ⟨hQh, hQm, hQs⟩ := p46_core v
  have hP2 : ∀ a, pointOdd F u a * pointOdd F u a = pointOdd F u a := fun a => by
    rw [hPm, if_pos rfl]
  have hQ2 : ∀ b, pointOdd F v b * pointOdd F v b = pointOdd F v b := fun b => by
    rw [hQm, if_pos rfl]
  set c := symp (w u) (w v) with hc
  -- the double sum of phases
  have hS : ∑ s : F, ∑ t : F, chi F (s * t * c) = if c = 0 then q ^ 2 else q := by
    have : ∀ s : F, ∑ t : F, chi F (s * t * c) = if s * c = 0 then q else 0 := by
      intro s
      rw [← sum_chi_mul (s * c)]
      exact Finset.sum_congr rfl (fun t _ => by congr 1; ring)
    simp_rw [this]
    by_cases h0 : c = 0
    · simp [h0, sq, hqdef]
    · rw [if_neg h0]
      simp_rw [mul_eq_zero, h0, or_false]
      rw [Finset.sum_ite_eq' Finset.univ (0 : F), if_pos (Finset.mem_univ _)]
  -- sum of traces of P Q
  have hPQ : ∑ a : F, ∑ b : F, (pointOdd F u a * pointOdd F v b).trace = q ^ 3 := by
    simp_rw [← Matrix.trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, hPs, hQs, Matrix.one_mul,
      Matrix.trace_one]
    exact hd
  -- sum of traces of P Q P Q
  have twP : ∀ (x : Fin 2 → F) (X : Matrix (Fin 3 → F) (Fin 3 → F) ℂ),
      ∑ a : F, pointOdd F x a * X * pointOdd F x a = q⁻¹ • ∑ s : F, Wop (s • w x) * X * Wop ((-s) • w x) := by
    intro x X; unfold pointOdd; exact twirl (fun s => Wop (s • w x)) X
  have hPQPQ : ∑ a : F, ∑ b : F, (pointOdd F u a * pointOdd F v b * pointOdd F u a *
      pointOdd F v b).trace = q * ∑ s : F, ∑ t : F, chi F (s * t * c) := by
    rw [Finset.sum_comm]
    have step1 : ∀ b : F, ∑ a : F, (pointOdd F u a * pointOdd F v b * pointOdd F u a *
        pointOdd F v b).trace
        = q⁻¹ * ∑ s : F, (pointOdd F v b * Wop ((-s) • w u) * pointOdd F v b * Wop (s • w u)).trace := by
      intro b
      rw [← Matrix.trace_sum, ← Finset.sum_mul, twP, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Finset.sum_mul, Matrix.trace_sum]
      refine congrArg (fun z => q⁻¹ * z) (Finset.sum_congr rfl (fun s _ => ?_))
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp_rw [step1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have step2 : ∀ s : F, ∑ b : F, (pointOdd F v b * Wop ((-s) • w u) * pointOdd F v b *
        Wop (s • w u)).trace = q⁻¹ * ∑ t : F, (q ^ 3 * chi F (s * t * c)) := by
      intro s
      rw [← Matrix.trace_sum, ← Finset.sum_mul, twP, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Finset.sum_mul, Matrix.trace_sum]
      refine congrArg (fun z => q⁻¹ * z) (Finset.sum_congr rfl (fun t _ => ?_))
      rw [hphase, Matrix.trace_smul, Matrix.trace_one, hd, smul_eq_mul, mul_comm]
    have h3 : ∀ s : F, q⁻¹ * ∑ t : F, (q ^ 3 * chi F (s * t * c)) = q ^ 2 * ∑ t : F, chi F (s * t * c) := by
      intro s
      rw [← Finset.mul_sum, ← mul_assoc, show q⁻¹ * q ^ 3 = q ^ 2 by field_simp]
    simp_rw [step2, h3]
    rw [← Finset.mul_sum, ← mul_assoc, show q⁻¹ * q ^ 2 = q by field_simp]
  -- assemble
  have hG : ∀ a b : F, ∑ x : (Fin 3 → F) × (Fin 3 → F),
      (((‖((((pointOdd F u a * pointOdd F v b - pointOdd F v b * pointOdd F u a) ⊗ₖ
        (1 : Matrix (Fin 3 → F) (Fin 3 → F) ℂ)).mulVec (maxEnt (Fin 3 → F))) x)‖ ^ 2 : ℝ)) : ℂ)
      = (Fintype.card (Fin 3 → F) : ℂ)⁻¹ *
        (2 * (pointOdd F u a * pointOdd F v b).trace -
          2 * (pointOdd F u a * pointOdd F v b * pointOdd F u a * pointOdd F v b).trace) := by
    intro a b
    rw [← Complex.ofReal_sum, gamma_term, comm_trace _ _ (hPh a) (hQh b) (hP2 a) (hQ2 b)]
  have hsum : ∑ a : F, ∑ b : F, (Fintype.card (Fin 3 → F) : ℂ)⁻¹ *
      (2 * (pointOdd F u a * pointOdd F v b).trace -
        2 * (pointOdd F u a * pointOdd F v b * pointOdd F u a * pointOdd F v b).trace)
      = (Fintype.card (Fin 3 → F) : ℂ)⁻¹ * (2 * q ^ 3 - 2 * (q * ∑ s : F, ∑ t : F, chi F (s * t * c))) := by
    rw [← hPQ, ← hPQPQ, mul_sub]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  apply Complex.ofReal_injective
  simp only [Gamma, Complex.ofReal_sum]
  simp_rw [hG]
  rw [hsum, hS, hd]
  by_cases h0 : c = 0
  · rw [if_pos h0, if_pos h0]; push_cast; field_simp; ring
  · rw [if_neg h0, if_neg h0]; push_cast; field_simp; ring


theorem theorem_6_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (u v : Fin 2 → F) :
    Gamma (pointOdd F) u v =
      if symp (w u) (w v) = 0 then 0
      else 2 * ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) :=
  theorem_6_2_core u v (hphase_odd hF u v)

theorem corollary_core {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h62 : ∀ u v : Fin 2 → F, Gamma (pointOdd F) u v =
      if symp (w u) (w v) = 0 then 0 else 2 * ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :
    uniformAvg (fun u : Fin 2 → F => uniformAvg fun v : Fin 2 → F => Gamma (pointOdd F) u v) =
      2 * (1 - 1 / (Fintype.card F : ℝ)) ^ 3 := by
  set K : ℝ := 2 * ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) with hK
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsymp : ∀ u v : Fin 2 → F, symp (w u) (w v) = (v 0 - u 0) * (u 1 - v 1) ^ 2 := by
    intro u v
    simp only [symp, w, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hG : ∀ u v : Fin 2 → F, Gamma (pointOdd F) u v =
      K * ∏ k : Fin 2, (if v k = u k then (0 : ℝ) else 1) := by
    intro u v
    rw [h62, hsymp, Fin.prod_univ_two]
    by_cases h1 : v 0 = u 0
    · rw [if_pos (by rw [h1, sub_self, zero_mul]), if_pos h1, zero_mul, mul_zero]
    · by_cases h2 : v 1 = u 1
      · rw [if_pos (by rw [h2, sub_self]; ring), if_pos h2, mul_zero, mul_zero]
      · have hne : (v 0 - u 0) * (u 1 - v 1) ^ 2 ≠ 0 :=
          mul_ne_zero (sub_ne_zero.2 h1) (pow_ne_zero _ (sub_ne_zero.2 (Ne.symm h2)))
        rw [if_neg hne, if_neg h1, if_neg h2, mul_one, mul_one]
  have hcount : ∀ u : Fin 2 → F, ∑ v : Fin 2 → F, ∏ k : Fin 2, (if v k = u k then (0 : ℝ) else 1)
      = ((Fintype.card F : ℝ) - 1) ^ 2 := by
    intro u
    rw [← Fintype.prod_sum (fun k x => if x = u k then (0 : ℝ) else 1)]
    have : ∀ k : Fin 2, ∑ x : F, (if x = u k then (0 : ℝ) else 1) = (Fintype.card F : ℝ) - 1 := by
      intro k
      have h := Finset.sum_ite_eq' Finset.univ (u k) (fun _ => (1 : ℝ))
      have hsplit : ∑ x : F, (if x = u k then (0 : ℝ) else 1)
          = ∑ x : F, (1 : ℝ) - ∑ x : F, (if x = u k then (1 : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
      rw [hsplit, Finset.sum_ite_eq' Finset.univ (u k), if_pos (Finset.mem_univ _),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : (Fintype.card (Fin 2 → F) : ℝ) = (Fintype.card F : ℝ) ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  unfold uniformAvg
  simp_rw [hG, ← Finset.mul_sum, hcount, hcard]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hK]
  field_simp


theorem corollary_6_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    uniformAvg (fun u : Fin 2 → F => uniformAvg fun v : Fin 2 → F => Gamma (pointOdd F) u v) =
      2 * (1 - 1 / (Fintype.card F : ℝ)) ^ 3 :=
  corollary_core (theorem_6_2 hF)

section froSec
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Frobenius norm. -/
noncomputable def fro (X : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

lemma fro_nonneg (X : Matrix ι ι ℂ) : 0 ≤ fro X :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

lemma fro_eq (X : Matrix ι ι ℂ) : (fro X : ℂ) = (Xᴴ * X).trace := by
  rw [fro, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [Complex.star_def, Complex.conj_mul']

lemma fro_eq_zero {X : Matrix ι ι ℂ} (h : fro X = 0) : X = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => sq_nonneg ‖X i j‖))).1 h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖X i j‖)).1 h1 j
    (Finset.mem_univ _)
  simpa using h2

lemma fro_real_ext {x y : ℝ} (h : (x : ℂ) = (y : ℂ)) : x = y := Complex.ofReal_injective h

variable {β : Type*} [Fintype β]

lemma fro_mul_right_sum (X : Matrix ι ι ℂ) (P : β → Matrix ι ι ℂ) (hP : ∀ b, (P b)ᴴ = P b)
    (hP2 : ∀ b, P b * P b = P b) (hs : ∑ b, P b = 1) :
    ∑ b, fro (X * P b) = fro X := by
  apply fro_real_ext
  push_cast
  simp_rw [fro_eq, conjTranspose_mul, hP]
  have : ∀ b, (P b * Xᴴ * (X * P b)).trace = (Xᴴ * X * P b).trace := by
    intro b
    rw [show P b * Xᴴ * (X * P b) = P b * (Xᴴ * X * P b) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc, hP2]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, hs, Matrix.mul_one]

lemma fro_mul_left_sum (X : Matrix ι ι ℂ) (P : β → Matrix ι ι ℂ) (hP : ∀ b, (P b)ᴴ = P b)
    (hP2 : ∀ b, P b * P b = P b) (hs : ∑ b, P b = 1) :
    ∑ b, fro (P b * X) = fro X := by
  apply fro_real_ext
  push_cast
  simp_rw [fro_eq, conjTranspose_mul, hP]
  have : ∀ b, (Xᴴ * P b * (P b * X)).trace = (Xᴴ * P b * X).trace := by
    intro b
    rw [show Xᴴ * P b * (P b * X) = Xᴴ * (P b * P b) * X by simp only [Matrix.mul_assoc], hP2]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hs, Matrix.mul_one]

lemma fro_sub_proj (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) (hA2 : A * A = A)
    (hB2 : B * B = B) : (fro (A - B) : ℂ) = A.trace + B.trace - 2 * (A * B).trace := by
  rw [fro_eq, conjTranspose_sub, hA, hB, sub_mul, mul_sub, mul_sub, hA2, hB2,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
  ring

lemma fro_four (T1 T2 T3 T4 : Matrix ι ι ℂ) :
    fro (T1 + T2 - T3 - T4) ≤ 4 * (fro T1 + fro T2 + fro T3 + fro T4) := by
  unfold fro
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  simp only [Matrix.sub_apply, Matrix.add_apply]
  have h : ‖T1 i j + T2 i j - T3 i j - T4 i j‖ ≤
      ‖T1 i j‖ + ‖T2 i j‖ + ‖T3 i j‖ + ‖T4 i j‖ := by
    calc ‖T1 i j + T2 i j - T3 i j - T4 i j‖
        ≤ ‖T1 i j + T2 i j - T3 i j‖ + ‖T4 i j‖ := norm_sub_le _ _
      _ ≤ ‖T1 i j + T2 i j‖ + ‖T3 i j‖ + ‖T4 i j‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖T1 i j‖ + ‖T2 i j‖ + ‖T3 i j‖ + ‖T4 i j‖ := by gcongr; exact norm_add_le _ _
  have h0 : 0 ≤ ‖T1 i j + T2 i j - T3 i j - T4 i j‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖T1 i j‖ - ‖T2 i j‖), sq_nonneg (‖T1 i j‖ - ‖T3 i j‖),
    sq_nonneg (‖T1 i j‖ - ‖T4 i j‖), sq_nonneg (‖T2 i j‖ - ‖T3 i j‖),
    sq_nonneg (‖T2 i j‖ - ‖T4 i j‖), sq_nonneg (‖T3 i j‖ - ‖T4 i j‖),
    norm_nonneg (T1 i j), norm_nonneg (T2 i j), norm_nonneg (T3 i j), norm_nonneg (T4 i j)]

/-- Projections of a PVM are mutually orthogonal. -/
lemma pvm_orth {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {G : Λ → Matrix ι ι ℂ}
    (hG : MIPRE.IsPVM G) {g h : Λ} (hgh : g ≠ h) : G g * G h = 0 := by
  have hs := fro_mul_left_sum (G g) G hG.isSelfAdjoint hG.idem hG.sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), hG.idem g, add_eq_left] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => fro_nonneg (G k * G g))).1 hs h
    (Finset.mem_erase.2 ⟨Ne.symm hgh, Finset.mem_univ _⟩)
  have h0 := fro_eq_zero hz
  have : (G h * G g)ᴴ = G g * G h := by
    rw [conjTranspose_mul, hG.isSelfAdjoint, hG.isSelfAdjoint]
  rw [← this, h0, conjTranspose_zero]

end froSec

lemma expect_maxEnt {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) :
    expect (maxEnt ι) M N = ((M * Nᵀ).trace / (Fintype.card ι : ℂ)).re := by
  have hs : ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹
      = (Fintype.card ι : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  have hv : ∀ i k, ((M ⊗ₖ N).mulVec (maxEnt ι)) (i, k)
      = ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ∑ j, M i j * N k j := by
    intro i k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, maxEnt]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  unfold expect
  congr 1
  simp only [dotProduct, Fintype.sum_prod_type, hv, Pi.star_apply, maxEnt]
  rw [Matrix.trace, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · simp only [if_true, star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [← mul_assoc, hs, mul_comm]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

lemma gamma_fro {U Ans ι : Type*} [Fintype Ans] [Fintype ι] [DecidableEq ι]
    (A : U → Ans → Matrix ι ι ℂ) (u v : U) :
    Gamma A u v = ∑ a, ∑ b, fro (A u a * A v b - A v b * A u a) / (Fintype.card ι : ℝ) := by
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold Gamma
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  set M := A u a * A v b - A v b * A u a
  have hv : ∀ i k, ((M ⊗ₖ (1 : Matrix ι ι ℂ)).mulVec (maxEnt ι)) (i, k)
      = M i k * ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ := by
    intro i k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, maxEnt]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [hl, Ne.symm hl]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero (fun l _ => ?_)
      by_cases hkl : k = l
      · subst hkl; simp [hj]
      · simp [hkl]
    · simp
  rw [Fintype.sum_prod_type, fro, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hn, div_eq_mul_inv]

theorem theorem_6_4 {U Ans ι Ω : Type*} [Fintype U] [Fintype Ans] [DecidableEq Ans]
    [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (A : U → Ans → Matrix ι ι ℂ) (hA : ∀ u, MIPRE.IsPVM (A u))
    (ev : Ω → U → Ans) (G : Ω → Matrix ι ι ℂ) (hG : MIPRE.IsPVM G) :
    uniformAvg (fun u => ∑ a, ∑ g with ev g u = a, expect (maxEnt ι) (A u a) (G g)) ≤
      1 - (1 / 32) * uniformAvg (fun u => uniformAvg fun v => Gamma A u v) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hΓ : ∀ u v, Gamma A u v = 0 := by intro u v; simp [Gamma]
    have he : ∀ M N : Matrix ι ι ℂ, expect (maxEnt ι) M N = 0 := by
      intro M N; simp [expect, dotProduct]
    simp [uniformAvg, hΓ, he]
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [uniformAvg]
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  set n : ℝ := (Fintype.card U : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  -- coarse-grained global measurement
  set N : U → Ans → Matrix ι ι ℂ := fun u a => ∑ g ∈ Finset.univ.filter (fun g => ev g u = a), G g
    with hNdef
  have hGG : ∀ g h, G g * G h = if g = h then G g else 0 := by
    intro g h
    by_cases hgh : g = h
    · subst hgh; rw [if_pos rfl, hG.idem]
    · rw [if_neg hgh, pvm_orth hG hgh]
  have hNN : ∀ u a v b, N u a * N v b =
      ∑ g ∈ Finset.univ.filter (fun g => ev g u = a ∧ ev g v = b), G g := by
    intro u a v b
    simp only [hNdef]
    rw [Finset.sum_mul_sum]
    simp_rw [hGG]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : ev g u = a <;> by_cases h2 : ev g v = b <;> simp [h1, h2]
  have hNcomm : ∀ u a v b, N u a * N v b = N v b * N u a := by
    intro u a v b
    rw [hNN, hNN]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g; simp [and_comm]
  have hNh : ∀ u a, (N u a)ᴴ = N u a := by
    intro u a
    simp only [hNdef]
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl (fun g _ => hG.isSelfAdjoint g)
  have hN2 : ∀ u a, N u a * N u a = N u a := by
    intro u a
    rw [hNN]
    simp only [hNdef, and_self]
  have hNs : ∀ u, ∑ a, N u a = 1 := by
    intro u
    simp only [hNdef]
    rw [Finset.sum_fiberwise Finset.univ (fun g => ev g u) G]
    exact hG.sum_eq_one
  set B : U → Ans → Matrix ι ι ℂ := fun u a => (N u a)ᵀ with hBdef
  have hBh : ∀ u a, (B u a)ᴴ = B u a := by
    intro u a
    simp only [hBdef]
    rw [show (N u a)ᵀᴴ = ((N u a)ᴴ)ᵀ by ext i j; simp, hNh]
  have hB2 : ∀ u a, B u a * B u a = B u a := by
    intro u a
    simp only [hBdef]
    rw [← transpose_mul, hN2]
  have hBs : ∀ u, ∑ a, B u a = 1 := by
    intro u
    simp only [hBdef]
    rw [← transpose_sum, hNs, transpose_one]
  have hBcomm : ∀ u a v b, B u a * B v b = B v b * B u a := by
    intro u a v b
    simp only [hBdef]
    rw [← transpose_mul, ← transpose_mul, hNcomm]
  -- consistency in trace form
  set cR : U → ℝ := fun u => (∑ a, (A u a * B u a).trace).re with hcR
  have hc : ∀ u, ∑ a, ∑ g with ev g u = a, expect (maxEnt ι) (A u a) (G g) = cR u / d := by
    intro u
    simp only [hcR, expect_maxEnt, ← Complex.re_sum, ← Finset.sum_div]
    rw [show ((Fintype.card ι : ℂ)) = ((d : ℝ) : ℂ) by rw [hd]; push_cast; rfl,
      Complex.div_ofReal_re]
    congr 2
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hBdef, hNdef]
    rw [transpose_sum, Finset.mul_sum, trace_sum]
  have hX : ∀ u, ∑ a, fro (A u a - B u a) = 2 * d - 2 * cR u := by
    intro u
    have h1 : ((∑ a, fro (A u a - B u a) : ℝ) : ℂ)
        = 2 * (d : ℂ) - 2 * ∑ a, (A u a * B u a).trace := by
      push_cast
      simp_rw [fro_sub_proj _ _ ((hA u).isSelfAdjoint _) (hBh u _) ((hA u).idem _) (hB2 u _)]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Matrix.trace_sum, ← Matrix.trace_sum,
        (hA u).sum_eq_one, hBs, Matrix.trace_one, ← Finset.mul_sum, hd]
      push_cast; ring
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h2
    rw [h2, hcR]
    simp
  have hΓ : ∀ u v, Gamma A u v ≤ 32 - 16 * (cR u / d) - 16 * (cR v / d) := by
    intro u v
    have hC : ∀ a b, A u a * A v b - A v b * A u a =
        (A u a - B u a) * A v b + B u a * (A v b - B v b) - A v b * (A u a - B u a) -
          (A v b - B v b) * B u a := by
      intro a b
      simp only [sub_mul, mul_sub]
      rw [hBcomm u a v b]
      abel
    have hsum : ∑ a, ∑ b, fro (A u a * A v b - A v b * A u a) ≤
        8 * ((2 * d - 2 * cR u) + (2 * d - 2 * cR v)) := by
      have e1 : ∑ a, ∑ b, fro ((A u a - B u a) * A v b) = ∑ a, fro (A u a - B u a) :=
        Finset.sum_congr rfl (fun a _ =>
          fro_mul_right_sum _ (A v) (hA v).isSelfAdjoint (hA v).idem (hA v).sum_eq_one)
      have e2 : ∑ a, ∑ b, fro (B u a * (A v b - B v b)) = ∑ b, fro (A v b - B v b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun b _ =>
          fro_mul_left_sum _ (B u) (hBh u) (hB2 u) (hBs u))
      have e3 : ∑ a, ∑ b, fro (A v b * (A u a - B u a)) = ∑ a, fro (A u a - B u a) :=
        Finset.sum_congr rfl (fun a _ =>
          fro_mul_left_sum _ (A v) (hA v).isSelfAdjoint (hA v).idem (hA v).sum_eq_one)
      have e4 : ∑ a, ∑ b, fro ((A v b - B v b) * B u a) = ∑ b, fro (A v b - B v b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun b _ =>
          fro_mul_right_sum _ (B u) (hBh u) (hB2 u) (hBs u))
      simp_rw [hC]
      calc ∑ a, ∑ b, fro ((A u a - B u a) * A v b + B u a * (A v b - B v b) -
              A v b * (A u a - B u a) - (A v b - B v b) * B u a)
          ≤ ∑ a, ∑ b, 4 * (fro ((A u a - B u a) * A v b) + fro (B u a * (A v b - B v b)) +
              fro (A v b * (A u a - B u a)) + fro ((A v b - B v b) * B u a)) :=
            Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => fro_four _ _ _ _))
        _ = 4 * (∑ a, ∑ b, fro ((A u a - B u a) * A v b) + ∑ a, ∑ b, fro (B u a * (A v b - B v b)) +
              ∑ a, ∑ b, fro (A v b * (A u a - B u a)) + ∑ a, ∑ b, fro ((A v b - B v b) * B u a)) := by
            simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        _ = 8 * ((2 * d - 2 * cR u) + (2 * d - 2 * cR v)) := by
            rw [e1, e2, e3, e4, hX, hX]; ring
    rw [gamma_fro, ← hd]
    simp_rw [← Finset.sum_div]
    rw [div_le_iff₀ hd0]
    have : (32 - 16 * (cR u / d) - 16 * (cR v / d)) * d = 8 * ((2 * d - 2 * cR u) + (2 * d - 2 * cR v)) := by
      field_simp; ring
    rw [this]; exact hsum
  -- average
  unfold uniformAvg
  simp_rw [hc]
  rw [← hn]
  have hsum : ∑ u, (∑ v, Gamma A u v) / n ≤ ∑ u, (∑ v, (32 - 16 * (cR u / d) - 16 * (cR v / d))) / n := by
    refine Finset.sum_le_sum (fun u _ => ?_)
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ => hΓ u v)) hn0.le
  have hval : ∑ u, (∑ v, (32 - 16 * (cR u / d) - 16 * (cR v / d))) / n
      = 32 * n - 32 * ∑ u, cR u / d := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn,
      ← Finset.mul_sum, ← Finset.sum_div]
    field_simp
    ring
  rw [hval] at hsum
  rw [div_le_iff₀ hn0]
  have : (1 - 1 / 32 * ((∑ u, (∑ v, Gamma A u v) / n) / n)) * n
      = n - (1 / 32) * ∑ u, (∑ v, Gamma A u v) / n := by
    field_simp
  rw [this]
  linarith


lemma pvm_transpose {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    {P : Λ → Matrix ι ι ℂ} (hP : MIPRE.IsPVM P) : MIPRE.IsPVM (fun a => (P a)ᵀ) := by
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · show (P a)ᵀᴴ = (P a)ᵀ
    rw [show (P a)ᵀᴴ = ((P a)ᴴ)ᵀ by ext i j; simp, hP.isSelfAdjoint]
  · show (P a)ᵀ * (P a)ᵀ = (P a)ᵀ
    rw [← transpose_mul, hP.idem]
  · show ∑ a, (P a)ᵀ = 1
    rw [← transpose_sum, hP.sum_eq_one, transpose_one]

lemma maxEnt_norm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∑ x : ι × ι, ‖maxEnt ι x‖ ^ 2 = 1 := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [Fintype.sum_prod_type]
  have : ∀ i : ι, ∑ k : ι, ‖maxEnt ι (i, k)‖ ^ 2 = 1 / (Fintype.card ι : ℝ) := by
    intro i
    simp only [maxEnt]
    rw [Finset.sum_eq_single i]
    · simp only [if_true, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hd.le, one_div]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem proposition_7_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    (oddStrategy F).IsProjective ∧
      selfAcc (oddStrategy F) = 1 ∧
      axisAcc (oddStrategy F) = 1 ∧
      ∀ G : ((Fin 2 → F) → F) → Matrix (Fin 3 → F) (Fin 3 → F) ℂ, MIPRE.IsPVM G →
        consistency (oddStrategy F) G ≤
          1 - (1 / 16) * (1 - 1 / (Fintype.card F : ℝ)) ^ 3 := by
  classical
  have hd0 : (Fintype.card (Fin 3 → F) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hPpvm : ∀ u, MIPRE.IsPVM (pointOdd F u) := fun u =>
    ⟨(proposition_4_6 hF u).1, fun a => by rw [(proposition_4_6 hF u).2.1, if_pos rfl],
      (proposition_4_6 hF u).2.2⟩
  have hLpvm : ∀ ℓ, MIPRE.IsPVM (lineOdd F ℓ) := fun ℓ =>
    ⟨(proposition_4_10 hF ℓ).2.2.2.isSelfAdjoint, (proposition_4_10 hF ℓ).2.2.2.idem,
      (proposition_4_10 hF ℓ).2.2.2.sum_eq_one⟩
  -- the trace of the identity, normalized
  have hone : ((1 : Matrix (Fin 3 → F) (Fin 3 → F) ℂ).trace /
      (Fintype.card (Fin 3 → F) : ℂ)).re = 1 := by
    rw [Matrix.trace_one, div_self hd0, Complex.one_re]
  -- line answers times the matching point projection
  have hLP : ∀ (u : Fin 2 → F) (i : Fin 2),
      ∑ f : LegalAnswer 2 (lineOf u i), lineOdd F (lineOf u i) f *
        pointOdd F u (f.1 ⟨u, self_mem_lineThrough u i⟩) = 1 := by
    intro u i
    set ℓ := lineOf u i
    set x : ℓ.1 := ⟨u, self_mem_lineThrough u i⟩
    have h1 : ∀ f : LegalAnswer 2 ℓ, lineOdd F ℓ f * pointOdd F u (f.1 x) = lineOdd F ℓ f := by
      intro f
      rw [show pointOdd F u (f.1 x) = pointOdd F x.1 (f.1 x) from rfl, lemma_5_2 hF ℓ x (f.1 x),
        Finset.mul_sum]
      rw [Finset.sum_eq_single f]
      · exact (hLpvm ℓ).idem f
      · intro g _ hg; exact pvm_orth (hLpvm ℓ) (Ne.symm hg)
      · intro hf; exfalso; exact hf (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    rw [Finset.sum_congr rfl (fun f _ => h1 f)]
    exact (hLpvm ℓ).sum_eq_one
  refine ⟨⟨maxEnt_norm, hPpvm, hLpvm, fun u => pvm_transpose (hPpvm u),
    fun ℓ => pvm_transpose (hLpvm ℓ)⟩, ?_, ?_, ?_⟩
  · -- self-consistency
    unfold selfAcc uniformAvg
    have : ∀ u : Fin 2 → F, ∑ a : F, ∑ b : F,
        (if a = b then expect (oddStrategy F).state ((oddStrategy F).pointA u a)
          ((oddStrategy F).pointB u b) else 0) = 1 := by
      intro u
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      show ∑ a, expect (maxEnt (Fin 3 → F)) (pointOdd F u a) (pointOdd F u a)ᵀ = 1
      simp_rw [expect_maxEnt, transpose_transpose, (hPpvm u).idem]
      rw [← Complex.re_sum, ← Finset.sum_div, ← Matrix.trace_sum, (hPpvm u).sum_eq_one, hone]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · -- axis-parallel lines test
    unfold axisAcc uniformAvg
    have hA : ∀ (u : Fin 2 → F) (i : Fin 2),
        ∑ f : LegalAnswer 2 (lineOf u i), ∑ a : F,
          (if f.1 ⟨u, self_mem_lineThrough u i⟩ = a then
            expect (oddStrategy F).state ((oddStrategy F).lineA (lineOf u i) f)
              ((oddStrategy F).pointB u a) else 0) = 1 := by
      intro u i
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      show ∑ f, expect (maxEnt (Fin 3 → F)) (lineOdd F (lineOf u i) f)
        (pointOdd F u (f.1 ⟨u, self_mem_lineThrough u i⟩))ᵀ = 1
      simp_rw [expect_maxEnt, transpose_transpose]
      rw [← Complex.re_sum, ← Finset.sum_div, ← Matrix.trace_sum, hLP, hone]
    have hB : ∀ (u : Fin 2 → F) (i : Fin 2),
        ∑ f : LegalAnswer 2 (lineOf u i), ∑ a : F,
          (if f.1 ⟨u, self_mem_lineThrough u i⟩ = a then
            expect (oddStrategy F).state ((oddStrategy F).pointA u a)
              ((oddStrategy F).lineB (lineOf u i) f) else 0) = 1 := by
      intro u i
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      show ∑ f, expect (maxEnt (Fin 3 → F))
        (pointOdd F u (f.1 ⟨u, self_mem_lineThrough u i⟩)) (lineOdd F (lineOf u i) f)ᵀ = 1
      simp_rw [expect_maxEnt, transpose_transpose, Matrix.trace_mul_comm (pointOdd F u _)]
      rw [← Complex.re_sum, ← Finset.sum_div, ← Matrix.trace_sum, hLP, hone]
    simp_rw [hA, hB]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h2 : (Fintype.card (Fin 2) : ℝ) ≠ 0 := by simp
    have h3 : (Fintype.card (Fin 2 → F) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
    ring
  · -- consistency bound via Theorem 6.4 and Corollary 6.3
    intro G hG
    have h := theorem_6_4 (pointOdd F) hPpvm (fun (g : (Fin 2 → F) → F) u => g u) G
      ⟨hG.1, hG.2, hG.3⟩
    rw [corollary_6_3 hF] at h
    calc consistency (oddStrategy F) G
        = uniformAvg (fun u : Fin 2 → F => ∑ a, ∑ g with g u = a,
            expect (maxEnt (Fin 3 → F)) (pointOdd F u a) (G g)) := rfl
      _ ≤ 1 - 1 / 32 * (2 * (1 - 1 / (Fintype.card F : ℝ)) ^ 3) := h
      _ = 1 - (1 / 16) * (1 - 1 / (Fintype.card F : ℝ)) ^ 3 := by ring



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


section twoHelpers
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma neg_char_two (hF : ringChar F = 2) (v : PS F) : -v = v := by
  haveI : CharP F 2 := ringChar.of_eq hF
  rw [neg_eq_iff_add_eq_zero, ← two_smul F, CharTwo.two_eq_zero, zero_smul]

lemma W_eq_V (hF : ringChar F = 2) (v : PS F) : Wop v = Vop v := by
  haveI : CharP F 2 := ringChar.of_eq hF
  have h : (2 : F)⁻¹ = 0 := by rw [CharTwo.two_eq_zero, _root_.inv_zero]
  rw [Wop, Vop, h, zero_mul, neg_zero, chi_zero, one_smul]

lemma chi_neg_two (hF : ringChar F = 2) (x : F) : chi F (-x) = chi F x := by
  haveI : CharP F 2 := ringChar.of_eq hF
  rw [CharTwo.neg_eq]

lemma pointTwo_eq (hF : ringChar F = 2) (u : Fin 2 → F) (a : F) :
    pointTwo F u a = pointOdd F u a := by
  unfold pointTwo pointOdd
  congr 1
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [W_eq_V hF, chi_neg_two hF]

lemma projTwo_eq (hF : ringChar F = 2) (ℓ : AxisLine F 2) (lam : Module.Dual F (lineSpan ℓ)) :
    projTwo F ℓ lam = ((Fintype.card (lineSpan ℓ) : ℂ))⁻¹ •
      ∑ v : lineSpan ℓ, chi F (-(lam v)) • Uop ℓ (v : PS F) := by
  unfold projTwo
  congr 1
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [chi_neg_two hF]

lemma U_zero (hF : ringChar F = 2) (ℓ : AxisLine F 2) : Uop ℓ (0 : PS F) = 1 := by
  unfold Uop
  split_ifs
  · rw [V_zero]; simp [sigma, chi_zero]
  · exact V_zero

lemma U_agree (hF : ringChar F = 2) (ℓ : AxisLine F 2) (u : ℓ.1) (t : F) :
    Uop ℓ (t • w u.1) = Wop (t • w u.1) := by
  rw [(section_7_2_representation hF ℓ).2.2.2 u.1 u.2 t, W_eq_V hF]

lemma hphase_two (hF : ringChar F = 2) (u v : Fin 2 → F) : ∀ s t : F,
    (Wop (t • w v) * Wop ((-s) • w u) * Wop ((-t) • w v) * Wop (s • w u))
      = chi F (s * t * symp (w u) (w v)) • (1 : Matrix (Fin 3 → F) (Fin 3 → F) ℂ) := by
  intro s t
  haveI : CharP F 2 := ringChar.of_eq hF
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [W_eq_V hF]
  rw [(eq_7_4 hF _ _).1, Matrix.smul_mul, (eq_7_4 hF _ _).1, smul_smul, Matrix.smul_mul,
    (eq_7_4 hF _ _).1, smul_smul]
  have hz : t • w v + (-s) • w u + (-t) • w v + s • w u = 0 := by
    rw [neg_smul, neg_smul]; abel
  rw [hz, V_zero]
  congr 1
  rw [← chi_add, ← chi_add]
  congr 1
  have hu := w_iso u
  have hv := w_iso v
  simp only [symp, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_dotProduct,
    dotProduct_smul, dotProduct_add, smul_eq_mul]
  rw [dotProduct_comm (w v).1 (w u).2] at *
  linear_combination (-(s * t * ((w u).1 ⬝ᵥ (w v).2 - (w u).2 ⬝ᵥ (w v).1))) * h2 + (-t ^ 2) * hv + (-s ^ 2) * hu

theorem theorem_6_2_two (hF : ringChar F = 2) (u v : Fin 2 → F) :
    Gamma (pointOdd F) u v =
      if symp (w u) (w v) = 0 then 0
      else 2 * ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) :=
  theorem_6_2_core u v (hphase_two hF u v)

end twoHelpers

open scoped Classical in
theorem proposition_4_10_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F = 2)
    (ℓ : AxisLine F 2) :
    (∀ lam, (projTwo F ℓ lam).conjTranspose = projTwo F ℓ lam) ∧
      (∀ lam mu, projTwo F ℓ lam * projTwo F ℓ mu = if lam = mu then projTwo F ℓ lam else 0) ∧
      (∑ lam, projTwo F ℓ lam = 1) ∧
      MIPRE.IsPVM (lineTwo F ℓ) := by
  have hmul : ∀ v v' : lineSpan ℓ, Uop ℓ (v : PS F) * Uop ℓ (v' : PS F) = Uop ℓ ((v + v' : lineSpan ℓ) : PS F) :=
    fun v v' => by rw [Submodule.coe_add]; exact (section_7_2_representation hF ℓ).1 v v.2 v' v'.2
  have hconj : ∀ v : lineSpan ℓ, (Uop ℓ (v : PS F))ᴴ = Uop ℓ ((-v : lineSpan ℓ) : PS F) :=
    fun v => by rw [(section_7_2_representation hF ℓ).2.1 v v.2, Submodule.coe_neg, neg_char_two hF]
  have hL : (Fintype.card (lineSpan ℓ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have orthA : ∀ μ : Module.Dual F (lineSpan ℓ),
      ∑ v : lineSpan ℓ, chi F (μ v) = if μ = 0 then (Fintype.card (lineSpan ℓ) : ℂ) else 0 := by
    intro μ
    split_ifs with h
    · simp [h, chi_zero]
    · obtain ⟨v0, hv0⟩ : ∃ v0, μ v0 ≠ 0 := by
        by_contra hc; push Not at hc; exact h (LinearMap.ext hc)
      obtain ⟨b, hb⟩ := exists_tr_ne hv0
      exact sum_chi_hom μ.toAddMonoidHom (b • v0) (by simpa [map_smul] using hb)
  have orthB : ∀ v : lineSpan ℓ, ∑ lam : Module.Dual F (lineSpan ℓ), chi F (-(lam v)) =
      if v = 0 then (Fintype.card (Module.Dual F (lineSpan ℓ)) : ℂ) else 0 := by
    intro v
    split_ifs with h
    · simp [h, chi_zero]
    · obtain ⟨l0, hl0⟩ : ∃ l0 : Module.Dual F (lineSpan ℓ), l0 v ≠ 0 := by
        by_contra hc; push Not at hc; exact h ((Module.forall_dual_apply_eq_zero_iff F v).1 hc)
      obtain ⟨b, hb⟩ := exists_tr_ne hl0
      let φ : Module.Dual F (lineSpan ℓ) →+ F :=
        { toFun := fun lam => -(lam v), map_zero' := by simp,
          map_add' := fun x y => by simp only [LinearMap.add_apply]; ring }
      exact sum_chi_hom φ (-(b • l0)) (by simpa [φ] using hb)
  have hcard : Fintype.card (Module.Dual F (lineSpan ℓ)) = Fintype.card (lineSpan ℓ) := by
    rw [Module.card_eq_pow_finrank (K := F), Module.card_eq_pow_finrank (K := F) (V := lineSpan ℓ),
      Subspace.dual_finrank_eq]
  have herm : ∀ lam, (projTwo F ℓ lam)ᴴ = projTwo F ℓ lam := by
    intro lam
    rw [projTwo_eq hF, conjTranspose_smul, conjTranspose_sum]
    simp only [conjTranspose_smul, hconj, star_inv₀, Complex.star_def, Complex.conj_natCast]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun v => ?_)
    simp only [Equiv.neg_apply]
    congr 1
    rw [← Complex.star_def, ← chi_neg, map_neg]
  have prod : ∀ lam mu, projTwo F ℓ lam * projTwo F ℓ mu = if lam = mu then projTwo F ℓ lam else 0 := by
    intro lam mu
    have key : ∀ r : lineSpan ℓ, ∑ s : lineSpan ℓ, chi F (-(lam s)) * chi F (-(mu (r - s)))
        = (if lam = mu then (Fintype.card (lineSpan ℓ) : ℂ) else 0) * chi F (-(mu r)) := by
      intro r
      have h1 : ∀ s : lineSpan ℓ, chi F (-(lam s)) * chi F (-(mu (r - s)))
          = chi F (-(mu r)) * chi F ((mu - lam) s) := by
        intro s; rw [← chi_add, ← chi_add]; congr 1
        simp only [map_sub, LinearMap.sub_apply]; ring
      simp_rw [h1]
      rw [← Finset.mul_sum, orthA]
      by_cases h : lam = mu
      · subst h; simp [mul_comm]
      · rw [if_neg (sub_ne_zero.2 (fun h' => h h'.symm)), if_neg h]; ring
    have step : projTwo F ℓ lam * projTwo F ℓ mu
        = ((Fintype.card (lineSpan ℓ) : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹) •
          ∑ r : lineSpan ℓ, (∑ s : lineSpan ℓ, chi F (-(lam s)) * chi F (-(mu (r - s)))) •
            Uop ℓ (r : PS F) := by
      rw [projTwo_eq hF, projTwo_eq hF, smul_mul_smul_comm, Finset.sum_mul_sum]
      congr 1
      simp_rw [smul_mul_smul_comm, hmul]
      have h2 : ∀ s : lineSpan ℓ, ∑ t : lineSpan ℓ,
          (chi F (-(lam s)) * chi F (-(mu t))) • Uop ℓ ((s + t : lineSpan ℓ) : PS F)
          = ∑ r : lineSpan ℓ, (chi F (-(lam s)) * chi F (-(mu (r - s)))) • Uop ℓ (r : PS F) :=
        fun s => Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun t => by simp)
      rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_comm]
      simp_rw [Finset.sum_smul]
    rw [step]
    simp_rw [key]
    by_cases h : lam = mu
    · subst h
      rw [projTwo_eq hF]
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, if_pos trivial, if_pos trivial, smul_smul]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hL, mul_one]
    · simp [h]
  have sum1 : ∑ lam, projTwo F ℓ lam = 1 := by
    simp only [projTwo_eq hF, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, orthB, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ (0 : lineSpan ℓ)]
    simp only [Finset.mem_univ, if_true, smul_smul, hcard, inv_mul_cancel₀ hL, one_smul,
      Submodule.coe_zero]
    exact U_zero hF ℓ
  refine ⟨herm, prod, sum1, ⟨fun g => ?_, fun g => ?_, ?_⟩⟩
  · rw [lineTwo, conjTranspose_sum]
    exact Finset.sum_congr rfl (fun lam _ => herm lam)
  · rw [lineTwo, Finset.sum_mul_sum]
    simp_rw [prod]
    refine Finset.sum_congr rfl (fun lam hlam => ?_)
    rw [Finset.sum_ite_eq _ lam (fun _ => projTwo F ℓ lam), if_pos hlam]
  · let f : Module.Dual F (lineSpan ℓ) → LegalAnswer 2 ℓ :=
      fun lam => ⟨inducedAnswer ℓ lam, legal_induced ℓ lam⟩
    rw [← sum1]
    have hfil : ∀ g : LegalAnswer 2 ℓ,
        (Finset.univ.filter fun lam : Module.Dual F (lineSpan ℓ) => inducedAnswer ℓ lam = g.1)
          = Finset.univ.filter fun lam => f lam = g := by
      intro g; ext lam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [lineTwo]
    simp_rw [hfil]
    exact Finset.sum_fiberwise Finset.univ f (fun lam => projTwo F ℓ lam)


theorem lemma_5_2_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F = 2)
    (ℓ : AxisLine F 2) (u : ℓ.1) (a : F) :
    pointTwo F u.1 a = ∑ g : LegalAnswer 2 ℓ with g.1 u = a, lineTwo F ℓ g := by
  classical
  rw [pointTwo_eq hF]
  set x : lineSpan ℓ := labelIn ℓ u with hxdef
  have hx : (x : PS F) = w u.1 := rfl
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hL : (Fintype.card (lineSpan ℓ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let f : Module.Dual F (lineSpan ℓ) → LegalAnswer 2 ℓ :=
    fun lam => ⟨inducedAnswer ℓ lam, legal_induced ℓ lam⟩
  have hfu : ∀ lam, (f lam).1 u = lam x := fun lam => rfl
  -- step 1: regroup the line answers by functional
  have e1 : ∑ g : LegalAnswer 2 ℓ with g.1 u = a, lineTwo F ℓ g
      = ∑ lam ∈ Finset.univ.filter (fun lam : Module.Dual F (lineSpan ℓ) => lam x = a),
          projTwo F ℓ lam := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f)
      (t := Finset.univ.filter (fun g : LegalAnswer 2 ℓ => g.1 u = a))
      (fun lam hlam => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        rw [hfu]; exact hlam)]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [lineTwo]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hf : f lam = g := Subtype.ext h
      refine ⟨?_, hf⟩
      rw [← hfu, hf, hg]
    · intro h; exact congrArg Subtype.val h.2
  rw [e1, Finset.sum_filter]
  -- step 2: indicator via characters
  have ind : ∀ lam : Module.Dual F (lineSpan ℓ),
      (if lam x = a then projTwo F ℓ lam else 0)
        = ∑ t : F, ∑ v : lineSpan ℓ, ((Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ *
            (chi F (t * (lam x - a)) * chi F (-(lam v)))) • Uop ℓ (v : PS F) := by
    intro lam
    have hi : (if lam x = a then (1 : ℂ) else 0)
        = (Fintype.card F : ℂ)⁻¹ * ∑ t : F, chi F (t * (lam x - a)) := by
      rw [sum_chi_mul]
      by_cases h : lam x = a
      · rw [if_pos h, if_pos (sub_eq_zero.2 h), inv_mul_cancel₀ hq]
      · rw [if_neg h, if_neg (fun h' => h (sub_eq_zero.1 h')), mul_zero]
    have : (if lam x = a then projTwo F ℓ lam else 0)
        = (if lam x = a then (1 : ℂ) else 0) • projTwo F ℓ lam := by
      split_ifs <;> simp
    rw [this, hi, projTwo_eq hF, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [smul_smul, smul_smul]
    congr 1
    ring
  simp_rw [ind]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun t _ => Finset.sum_comm)).symm
  -- now: pointOdd = Σ_t Σ_v Σ_lam c • W v
  have inner : ∀ (t : F) (v : lineSpan ℓ), ∑ lam : Module.Dual F (lineSpan ℓ),
      ((Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ *
        (chi F (t * (lam x - a)) * chi F (-(lam v)))) • Uop ℓ (v : PS F)
      = (if v = t • x then (Fintype.card F : ℂ)⁻¹ * chi F (-(t * a)) else 0) • Uop ℓ (v : PS F) := by
    intro t v
    rw [← Finset.sum_smul]
    congr 1
    have h1 : ∀ lam : Module.Dual F (lineSpan ℓ),
        (Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ *
          (chi F (t * (lam x - a)) * chi F (-(lam v)))
        = ((Fintype.card F : ℂ)⁻¹ * (Fintype.card (lineSpan ℓ) : ℂ)⁻¹ * chi F (-(t * a))) *
            chi F (-(lam (v - t • x))) := by
      intro lam
      have hc : chi F (t * (lam x - a)) * chi F (-(lam v))
          = chi F (-(t * a)) * chi F (-(lam (v - t • x))) := by
        rw [← chi_add, ← chi_add]
        congr 1
        simp only [map_sub, map_smul, smul_eq_mul]
        ring
      rw [hc]; ring
    rw [Finset.sum_congr rfl (fun lam _ => h1 lam), ← Finset.mul_sum, orthB_lem]
    by_cases h : v = t • x
    · rw [if_pos (sub_eq_zero.2 h), if_pos h]; field_simp
    · rw [if_neg (fun h' => h (sub_eq_zero.1 h')), if_neg h, mul_zero]
  simp_rw [inner, ite_smul, zero_smul]
  rw [pointOdd, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_ite_eq' Finset.univ (t • x), if_pos (Finset.mem_univ _), smul_smul,
    Submodule.coe_smul, hx, U_agree hF ℓ u t]



theorem proposition_7_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F = 2) :
    (charTwoStrategy F).IsProjective ∧
      (∀ (ℓ : AxisLine F 2) (u : ℓ.1) (a : F),
        pointTwo F u.1 a = ∑ g : LegalAnswer 2 ℓ with g.1 u = a, lineTwo F ℓ g) ∧
      selfAcc (charTwoStrategy F) = 1 ∧
      axisAcc (charTwoStrategy F) = 1 ∧
      ∀ G : ((Fin 2 → F) → F) → Matrix (Fin 3 → F) (Fin 3 → F) ℂ, MIPRE.IsPVM G →
        consistency (charTwoStrategy F) G ≤
          1 - (1 / 16) * (1 - 1 / (Fintype.card F : ℝ)) ^ 3 := by
  classical
  have hd0 : (Fintype.card (Fin 3 → F) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hPT : pointTwo F = pointOdd F := funext fun u => funext fun a => pointTwo_eq hF u a
  have hPpvm : ∀ u, MIPRE.IsPVM (pointTwo F u) := fun u => by
    rw [hPT]
    exact ⟨(p46_core u).1, fun a => by rw [(p46_core u).2.1, if_pos rfl], (p46_core u).2.2⟩
  have hLpvm : ∀ ℓ, MIPRE.IsPVM (lineTwo F ℓ) := fun ℓ =>
    ⟨(proposition_4_10_two hF ℓ).2.2.2.isSelfAdjoint, (proposition_4_10_two hF ℓ).2.2.2.idem,
      (proposition_4_10_two hF ℓ).2.2.2.sum_eq_one⟩
  -- the trace of the identity, normalized
  have hone : ((1 : Matrix (Fin 3 → F) (Fin 3 → F) ℂ).trace /
      (Fintype.card (Fin 3 → F) : ℂ)).re = 1 := by
    rw [Matrix.trace_one, div_self hd0, Complex.one_re]
  -- line answers times the matching point projection
  have hLP : ∀ (u : Fin 2 → F) (i : Fin 2),
      ∑ f : LegalAnswer 2 (lineOf u i), lineTwo F (lineOf u i) f *
        pointTwo F u (f.1 ⟨u, self_mem_lineThrough u i⟩) = 1 := by
    intro u i
    set ℓ := lineOf u i
    set x : ℓ.1 := ⟨u, self_mem_lineThrough u i⟩
    have h1 : ∀ f : LegalAnswer 2 ℓ, lineTwo F ℓ f * pointTwo F u (f.1 x) = lineTwo F ℓ f := by
      intro f
      rw [show pointTwo F u (f.1 x) = pointTwo F x.1 (f.1 x) from rfl, lemma_5_2_two hF ℓ x (f.1 x),
        Finset.mul_sum]
      rw [Finset.sum_eq_single f]
      · exact (hLpvm ℓ).idem f
      · intro g _ hg; exact pvm_orth (hLpvm ℓ) (Ne.symm hg)
      · intro hf; exfalso; exact hf (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    rw [Finset.sum_congr rfl (fun f _ => h1 f)]
    exact (hLpvm ℓ).sum_eq_one
  refine ⟨⟨maxEnt_norm, hPpvm, hLpvm, fun u => pvm_transpose (hPpvm u),
    fun ℓ => pvm_transpose (hLpvm ℓ)⟩, fun ℓ u a => lemma_5_2_two hF ℓ u a, ?_, ?_, ?_⟩
  · -- self-consistency
    unfold selfAcc uniformAvg
    have : ∀ u : Fin 2 → F, ∑ a : F, ∑ b : F,
        (if a = b then expect (charTwoStrategy F).state ((charTwoStrategy F).pointA u a)
          ((charTwoStrategy F).pointB u b) else 0) = 1 := by
      intro u
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      show ∑ a, expect (maxEnt (Fin 3 → F)) (pointTwo F u a) (pointTwo F u a)ᵀ = 1
      simp_rw [expect_maxEnt, transpose_transpose, (hPpvm u).idem]
      rw [← Complex.re_sum, ← Finset.sum_div, ← Matrix.trace_sum, (hPpvm u).sum_eq_one, hone]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · -- axis-parallel lines test
    unfold axisAcc uniformAvg
    have hA : ∀ (u : Fin 2 → F) (i : Fin 2),
        ∑ f : LegalAnswer 2 (lineOf u i), ∑ a : F,
          (if f.1 ⟨u, self_mem_lineThrough u i⟩ = a then
            expect (charTwoStrategy F).state ((charTwoStrategy F).lineA (lineOf u i) f)
              ((charTwoStrategy F).pointB u a) else 0) = 1 := by
      intro u i
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      show ∑ f, expect (maxEnt (Fin 3 → F)) (lineTwo F (lineOf u i) f)
        (pointTwo F u (f.1 ⟨u, self_mem_lineThrough u i⟩))ᵀ = 1
      simp_rw [expect_maxEnt, transpose_transpose]
      rw [← Complex.re_sum, ← Finset.sum_div, ← Matrix.trace_sum, hLP, hone]
    have hB : ∀ (u : Fin 2 → F) (i : Fin 2),
        ∑ f : LegalAnswer 2 (lineOf u i), ∑ a : F,
          (if f.1 ⟨u, self_mem_lineThrough u i⟩ = a then
            expect (charTwoStrategy F).state ((charTwoStrategy F).pointA u a)
              ((charTwoStrategy F).lineB (lineOf u i) f) else 0) = 1 := by
      intro u i
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      show ∑ f, expect (maxEnt (Fin 3 → F))
        (pointTwo F u (f.1 ⟨u, self_mem_lineThrough u i⟩)) (lineTwo F (lineOf u i) f)ᵀ = 1
      simp_rw [expect_maxEnt, transpose_transpose, Matrix.trace_mul_comm (pointTwo F u _)]
      rw [← Complex.re_sum, ← Finset.sum_div, ← Matrix.trace_sum, hLP, hone]
    simp_rw [hA, hB]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h2 : (Fintype.card (Fin 2) : ℝ) ≠ 0 := by simp
    have h3 : (Fintype.card (Fin 2 → F) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
    ring
  · -- consistency bound via Theorem 6.4 and Corollary 6.3
    intro G hG
    have h := theorem_6_4 (pointTwo F) hPpvm (fun (g : (Fin 2 → F) → F) u => g u) G
      ⟨hG.1, hG.2, hG.3⟩
    have hav : uniformAvg (fun u : Fin 2 → F => uniformAvg fun v : Fin 2 → F => Gamma (pointTwo F) u v)
        = 2 * (1 - 1 / (Fintype.card F : ℝ)) ^ 3 := by
      rw [hPT]; exact corollary_core (theorem_6_2_two hF)
    rw [hav] at h
    calc consistency (charTwoStrategy F) G
        = uniformAvg (fun u : Fin 2 → F => ∑ a, ∑ g with g u = a,
            expect (maxEnt (Fin 3 → F)) (pointTwo F u a) (G g)) := rfl
      _ ≤ 1 - 1 / 32 * (2 * (1 - 1 / (Fintype.card F : ℝ)) ^ 3) := h
      _ = 1 - (1 / 16) * (1 - 1 / (Fintype.card F : ℝ)) ^ 3 := by ring



end DiagLinesLDT

open DiagLinesLDT in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F = 2) :
    (charTwoStrategy F).IsProjective ∧
      (∀ (ℓ : AxisLine F 2) (u : ℓ.1) (a : F),
        pointTwo F u.1 a = ∑ g : LegalAnswer 2 ℓ with g.1 u = a, lineTwo F ℓ g) ∧
      selfAcc (charTwoStrategy F) = 1 ∧
      axisAcc (charTwoStrategy F) = 1 ∧
      ∀ G : ((Fin 2 → F) → F) → Matrix (Fin 3 → F) (Fin 3 → F) ℂ, MIPRE.IsPVM G →
        consistency (charTwoStrategy F) G ≤
          1 - (1 / 16) * (1 - 1 / (Fintype.card F : ℝ)) ^ 3 :=
  DiagLinesLDT.proposition_7_2 hF

#print axioms solution
