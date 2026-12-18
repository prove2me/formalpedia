-- Prove2me | solution 1 for OneBitRenyi.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:03:07.985386+00:00
-- url     : https://prove2.me/submissions/d3a54614-1a3d-44a0-931f-2f0b0c808448

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_48.hex_ec.Def_OneBitRenyi_Quotient

open Matrix
open scoped ENNReal ComplexOrder Kronecker

open OneBitRenyi

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace P43

section fib

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ)

lemma sumSS {M : Type*} [AddCommMonoid M] (F : Γ × Γ → M) :
    ∑ st : S × S, F ((st.1 : Γ), (st.2 : Γ)) = ∑ p ∈ S ×ˢ S, F p := by
  rw [Fintype.sum_prod_type, Finset.sum_product]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Finset.sum_coe_sort S (fun b => F ((a : Γ), b))

lemma nfib_pos (g : Tset S) : 0 < nfib S g := by
  have hg := g.2
  unfold Tset at hg
  rw [Finset.mem_image] at hg
  obtain ⟨p, hp, hpg⟩ := hg
  unfold nfib fibre
  apply Finset.card_pos.mpr
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpg⟩⟩

lemma qv_pos (hS : S.Nonempty) (g : Tset S) : 0 < qv S g := by
  unfold qv
  have h1 : (0 : ℝ) < nfib S g := by exact_mod_cast nfib_pos S g
  have h2 : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  positivity

lemma sum_nfib : ∑ g : Tset S, (nfib S g : ℝ) = (S.card : ℝ) ^ 2 := by
  rw [Finset.sum_coe_sort (Tset S) (fun g => (nfib S g : ℝ))]
  have h := Finset.card_eq_sum_card_fiberwise (s := S ×ˢ S) (t := Tset S) (f := mu)
    (fun p hp => Finset.mem_image_of_mem mu hp)
  have h2 : ((S ×ˢ S).card : ℝ) = ∑ g ∈ Tset S, (nfib S g : ℝ) := by
    rw [h]
    push_cast
    rfl
  rw [← h2, Finset.card_product]
  push_cast
  ring

lemma sum_qv (hS : S.Nonempty) : ∑ g : Tset S, qv S g = 1 := by
  unfold qv
  rw [← Finset.sum_div, sum_nfib]
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  field_simp

lemma one_mem_T (hS : S.Nonempty) : (1 : Γ) ∈ Tset S := by
  obtain ⟨s, hs⟩ := hS
  unfold Tset
  rw [Finset.mem_image]
  exact ⟨(s, s), Finset.mem_product.mpr ⟨hs, hs⟩, by simp [mu]⟩

lemma nfib_one_ge : S.card ≤ nfib S 1 := by
  unfold nfib fibre
  have : S.image (fun s => (s, s)) ⊆ (S ×ˢ S).filter (fun p => mu p = 1) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs⟩, by simp [mu]⟩
  calc S.card = (S.image (fun s => (s, s))).card := by
        rw [Finset.card_image_of_injective]
        intro a b h
        simpa using h
    _ ≤ _ := Finset.card_le_card this

end fib

section iso

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ)

lemma U_iso : (Umat S)ᴴ * Umat S = 1 := by
  ext g h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Umat, Matrix.of_apply, Matrix.one_apply]
  set cg : ℂ := (((Real.sqrt (nfib S g) : ℝ) : ℂ))⁻¹
  set ch : ℂ := (((Real.sqrt (nfib S h) : ℝ) : ℂ))⁻¹
  have hF := sumSS S (fun p : Γ × Γ => star (if mu p = (g : Γ) then cg else 0) *
      (if mu p = (h : Γ) then ch else 0))
  rw [hF]
  by_cases hgh : g = h
  · subst hgh
    simp only [if_true]
    have e : ∀ p : Γ × Γ, star (if mu p = (g : Γ) then cg else 0) * (if mu p = (g : Γ) then ch else 0) =
        if mu p = (g : Γ) then star cg * ch else 0 := by
      intro p
      by_cases h1 : mu p = (g : Γ) <;> simp [h1]
    simp_rw [e]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : ((S ×ˢ S).filter (fun p => mu p = (g : Γ))).card = nfib S g := rfl
    rw [hc]
    have hpos : (0 : ℝ) < nfib S g := by exact_mod_cast nfib_pos S g
    simp only [cg, ch, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    have : ((nfib S g : ℕ) : ℂ) = (((nfib S g : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, mul_inv_cancel₀]
    exact_mod_cast hpos.ne'
  · rw [if_neg hgh]
    apply Finset.sum_eq_zero
    intro p _
    by_cases h1 : mu p = (g : Γ)
    · have h2 : ¬ mu p = (h : Γ) := fun e => hgh (Subtype.ext (h1.symm.trans e))
      simp [h2]
    · simp [h1]

lemma PS_mul (hinv : ∀ s ∈ S, s⁻¹ ∈ S) : PS S * PS S = 1 := by
  ext a c
  simp only [Matrix.mul_apply, PS, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨(c : Γ)⁻¹, hinv _ c.2⟩]
  · by_cases h : a = c
    · subst h; simp
    · have h' : ¬ (a : Γ) = ((c : Γ)⁻¹)⁻¹ := by
        rw [inv_inv]; exact fun e => h (Subtype.ext e)
      simp [h, h']
  · intro b _ hb
    have : ¬ (b : Γ) = (c : Γ)⁻¹ := fun e => hb (Subtype.ext e)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma PS_conj : (PS S)ᴴ = PS S := by
  ext a b
  simp only [Matrix.conjTranspose_apply, PS, Matrix.of_apply]
  by_cases h : (b : Γ) = (a : Γ)⁻¹
  · have h' : (a : Γ) = (b : Γ)⁻¹ := by rw [h, inv_inv]
    rw [if_pos h, if_pos h', star_one]
  · have h' : ¬ (a : Γ) = (b : Γ)⁻¹ := by
      intro e; apply h; rw [e, inv_inv]
    rw [if_neg h, if_neg h', star_zero]

lemma A_mul (hinv : ∀ s ∈ S, s⁻¹ ∈ S) : (PS S ⊗ₖ PS S) * (PS S ⊗ₖ PS S)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, PS_conj, ← Matrix.mul_kronecker_mul, PS_mul S hinv,
    Matrix.one_kronecker_one]

lemma A_mul' (hinv : ∀ s ∈ S, s⁻¹ ∈ S) : (PS S ⊗ₖ PS S)ᴴ * (PS S ⊗ₖ PS S) = 1 := by
  rw [Matrix.conjTranspose_kronecker, PS_conj, ← Matrix.mul_kronecker_mul, PS_mul S hinv,
    Matrix.one_kronecker_one]

end iso

section zcomp

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) {m : ℕ}
  (π : Γ →* Matrix.orthogonalGroup (Fin m) ℝ)

lemma W_mul (g h : Γ) : (π (g * h)).1 = (π g).1 * (π h).1 := by
  rw [map_mul]
  rfl

lemma W_inv (g : Γ) : (π g⁻¹).1 = ((π g).1)ᵀ := by
  rw [map_inv]
  have : ((π g)⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ).1 = star (π g).1 := rfl
  rw [this, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma chan_single (s t : S) (a b : Fin m) :
    chanRep S (fun g => (π g).1) (Matrix.single a b 1) s t =
      (S.card : ℂ)⁻¹ * (((((π s).1)ᵀ * (π t).1) a b : ℝ) : ℂ) := by
  unfold chanRep phiW cplx
  rw [Matrix.smul_apply, Matrix.of_apply, Fintype.card_coe, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply]
  push_cast
  simp only [Complex.conj_ofReal, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, mul_ite, mul_zero, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm, Complex.conj_ofReal]

lemma Z_entry (s s' t t' : S) :
    Zmat (chanRep S (fun g => (π g).1)) (s, s') (t, t') =
      ((m : ℂ)⁻¹ * ((S.card : ℂ)⁻¹) ^ 2) *
        ∑ a, ∑ b, (((((π s).1)ᵀ * (π t).1) a b * (((π s').1)ᵀ * (π t').1) a b : ℝ) : ℂ) := by
  unfold Zmat tensorMap pureState bellVec
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, chan_single]
  set c : ℂ := (((Real.sqrt (Fintype.card (Fin m)) : ℝ) : ℂ))⁻¹ with hcdef
  have hc : c * star c = (m : ℂ)⁻¹ := by
    rw [hcdef, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Fintype.card_fin]
    push_cast
    rfl
  set A : Matrix (Fin m) (Fin m) ℝ := ((π s).1)ᵀ * (π t).1 with hA
  set B : Matrix (Fin m) (Fin m) ℝ := ((π s').1)ᵀ * (π t').1 with hB
  set k : ℂ := ((S.card : ℂ))⁻¹ with hk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  have inner : ∀ x2 : Fin m, ∑ x3 : Fin m, (if x = x2 then c else 0) * star (if x1 = x3 then c else 0) *
      (k * ((A x x1 : ℝ) : ℂ) * (k * ((B x2 x3 : ℝ) : ℂ))) =
      if x = x2 then c * star c * (k * ((A x x1 : ℝ) : ℂ) * (k * ((B x2 x1 : ℝ) : ℂ))) else 0 := by
    intro x2
    by_cases hx : x = x2
    · rw [if_pos hx, Finset.sum_eq_single x1]
      · simp only [if_pos hx, if_true]
      · intro b _ hb
        rw [if_neg (fun h => hb h.symm)]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hx]
  rw [Finset.sum_congr rfl (fun x2 _ => inner x2), Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hc]
  push_cast
  ring

lemma perm_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ι) (A : Matrix ι ι ℂ)
    (hA : ∀ i u, A i u = if u = σ i then 1 else 0) (Z : Matrix ι ι ℂ) (i j : ι) :
    (A * Z * Aᴴ) i j = Z (σ i) (σ j) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [hA, Matrix.conjTranspose_apply]
    · intro b _ hb; simp [hA, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp [Matrix.conjTranspose_apply, hA, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `s ↦ s⁻¹` on `S`. -/
def sinv (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (x : S) : S := ⟨(x : Γ)⁻¹, hinv _ x.2⟩

lemma A_entry (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (i u : S × S) :
    (Matrix.kronecker (PS S) (PS S)) i u = if u = (sinv S hinv i.1, sinv S hinv i.2) then 1 else 0 := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨u1, u2⟩ := u
  show PS S i1 u1 * PS S i2 u2 = _
  simp only [PS, Matrix.of_apply]
  have e : ∀ a b : S, ((a : Γ) = (b : Γ)⁻¹) ↔ b = sinv S hinv a := by
    intro a b
    constructor
    · intro h; apply Subtype.ext; simp [sinv, h]
    · intro h; rw [h]; simp [sinv]
  by_cases hu : (u1, u2) = (sinv S hinv i1, sinv S hinv i2)
  · rw [if_pos hu, if_pos ((e _ _).mpr (Prod.ext_iff.mp hu).1),
      if_pos ((e _ _).mpr (Prod.ext_iff.mp hu).2), mul_one]
  · rw [if_neg hu]
    by_cases h1 : (i1 : Γ) = (u1 : Γ)⁻¹
    · have h2 : ¬ (i2 : Γ) = (u2 : Γ)⁻¹ := by
        intro h2
        exact hu (Prod.ext ((e _ _).mp h1) ((e _ _).mp h2))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma sum_entry_trace (M N : Matrix (Fin m) (Fin m) ℝ) :
    ∑ a, ∑ b, M a b * N a b = (Mᵀ * N).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma Ztilde_entry (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (x x' y y' : S) :
    Ztilde S (fun g => (π g).1) (x, x') (y, y') =
      ((m : ℂ)⁻¹ * ((S.card : ℂ)⁻¹) ^ 2) *
        ((((π ((y' : Γ)⁻¹ * (y : Γ) * (x : Γ)⁻¹ * (x' : Γ))).1.trace : ℝ) : ℂ)) := by
  unfold Ztilde
  rw [perm_conj _ _ (A_entry S hinv), Z_entry]
  congr 2
  simp only [← Complex.ofReal_sum]
  congr 1
  rw [sum_entry_trace]
  simp only [sinv]
  rw [W_inv, W_inv, W_inv, W_inv, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  have e1 : (π ((y' : Γ)⁻¹ * (y : Γ) * (x : Γ)⁻¹ * (x' : Γ))).1 =
      ((π y').1)ᵀ * ((π y).1 * (((π x).1)ᵀ * (π x').1)) := by
    rw [W_mul, W_mul, W_mul, W_inv, W_inv]
    simp only [Matrix.mul_assoc]
  rw [e1]
  have : (π y).1 * ((π x).1)ᵀ * ((π x').1 * ((π y').1)ᵀ) =
      ((π y).1 * (((π x).1)ᵀ * (π x').1)) * ((π y').1)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm]

lemma Bmat_apply (g h : Tset S) :
    Bmat S (fun g => (π g).1) g h =
      Real.sqrt (qv S g) * Rmat S (fun g => (π g).1) g h * Real.sqrt (qv S h) := by
  unfold Bmat
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma sqrt_qv (g : Tset S) : Real.sqrt (qv S g) = Real.sqrt (nfib S g) / S.card := by
  unfold qv
  rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

lemma mem_T (x x' : S) : mu ((x : Γ), (x' : Γ)) ∈ Tset S := by
  unfold Tset
  exact Finset.mem_image_of_mem mu (Finset.mem_product.mpr ⟨x.2, x'.2⟩)

lemma UBU_entry (x x' y y' : S) :
    (Umat S * cplx (Bmat S (fun g => (π g).1)) * (Umat S)ᴴ) (x, x') (y, y') =
      ((m : ℂ)⁻¹ * ((S.card : ℂ)⁻¹) ^ 2) *
        ((((π ((y' : Γ)⁻¹ * (y : Γ) * (x : Γ)⁻¹ * (x' : Γ))).1.trace : ℝ) : ℂ)) := by
  set g0 : Tset S := ⟨mu ((x : Γ), (x' : Γ)), mem_T S x x'⟩
  set h0 : Tset S := ⟨mu ((y : Γ), (y' : Γ)), mem_T S y y'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single h0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single g0]
    · simp only [Umat, Matrix.of_apply, Matrix.conjTranspose_apply, cplx, Matrix.map_apply, g0, h0,
        if_true]
      rw [Bmat_apply, sqrt_qv, sqrt_qv]
      have hg : (0 : ℝ) < nfib S g0 := by exact_mod_cast nfib_pos S g0
      have hh : (0 : ℝ) < nfib S h0 := by exact_mod_cast nfib_pos S h0
      have hg' : Real.sqrt (nfib S g0) ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
      have hh' : Real.sqrt (nfib S h0) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
      simp only [Rmat, Matrix.of_apply, g0, h0, mu] at hg' hh' ⊢
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have e : ((y : Γ)⁻¹ * (y' : Γ))⁻¹ * ((x : Γ)⁻¹ * (x' : Γ)) =
          (y' : Γ)⁻¹ * (y : Γ) * (x : Γ)⁻¹ * (x' : Γ) := by group
      rw [e]
      push_cast
      field_simp
    · intro b _ hb
      simp only [Umat, Matrix.of_apply]
      rw [if_neg]
      · simp
      · intro h; apply hb; apply Subtype.ext; rw [← h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp only [Matrix.conjTranspose_apply, Umat, Matrix.of_apply]
    rw [if_neg]
    · simp
    · intro h; apply hb; apply Subtype.ext; rw [← h]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Ztilde_eq (hinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    Ztilde S (fun g => (π g).1) = Umat S * cplx (Bmat S (fun g => (π g).1)) * (Umat S)ᴴ := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  rw [Ztilde_entry S π hinv, UBU_entry]

end zcomp

section corr

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) {m : ℕ}
  (π : Γ →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- The Gram factor `V_g = vec π(g)`. -/
def Vmat : Matrix (Tset S) (Fin m × Fin m) ℝ := Matrix.of fun g ab => (π g).1 ab.1 ab.2

lemma R_eq : Rmat S (fun g => (π g).1) = (m : ℝ)⁻¹ • (Vmat S π * (Vmat S π)ᴴ) := by
  ext g h
  simp only [Rmat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Vmat,
    Matrix.conjTranspose_apply, star_trivial]
  congr 1
  rw [Fintype.sum_prod_type, W_mul, W_inv]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma R_psd : (Rmat S (fun g => (π g).1)).PosSemidef := by
  rw [R_eq]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity)

lemma R_diag (hm : 0 < m) (g : Tset S) : Rmat S (fun g => (π g).1) g g = 1 := by
  simp only [Rmat, Matrix.of_apply, inv_mul_cancel, map_one]
  have : ((1 : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = 1 := rfl
  rw [this, Matrix.trace_one, Fintype.card_fin]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

lemma corr (hm : 0 < m) : IsCorrelation (Rmat S (fun g => (π g).1)) :=
  ⟨R_psd S π, R_diag S π hm⟩

lemma B_diag (hm : 0 < m) (g : Tset S) : Bmat S (fun g => (π g).1) g g = qv S g := by
  rw [Bmat_apply, R_diag S π hm, mul_one, Real.mul_self_sqrt]
  unfold qv
  positivity

/-- `cplx B = (1/m) (D V)(D V)^*` with `D = diag(√q)`. -/
lemma cB_eq : cplx (Bmat S (fun g => (π g).1)) =
    ((m : ℂ)⁻¹) • ((Matrix.diagonal (fun g => ((Real.sqrt (qv S g) : ℝ) : ℂ)) *
      (Vmat S π).map (fun x => (x : ℂ))) *
      (Matrix.diagonal (fun g => ((Real.sqrt (qv S g) : ℝ) : ℂ)) *
      (Vmat S π).map (fun x => (x : ℂ)))ᴴ) := by
  ext g h
  rw [cplx, Matrix.map_apply, Bmat_apply, R_eq]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_mul,
    Matrix.map_apply, smul_eq_mul, star_trivial, Matrix.conjTranspose_apply, star_mul',
    Matrix.diagonal_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ab _ => ?_)
  simp [Complex.conj_ofReal]
  ring

lemma cB_psd : (cplx (Bmat S (fun g => (π g).1))).PosSemidef := by
  rw [cB_eq]
  apply (Matrix.posSemidef_self_mul_conjTranspose _).smul
  have : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  have h2 : ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2]
  exact Complex.zero_le_real.mpr this

lemma cB_trace (hS : S.Nonempty) (hm : 0 < m) : (cplx (Bmat S (fun g => (π g).1))).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, cplx, Matrix.map_apply, B_diag S π hm]
  rw [← Complex.ofReal_sum, sum_qv S hS]
  simp

lemma cB_density (hS : S.Nonempty) (hm : 0 < m) : IsDensity (cplx (Bmat S (fun g => (π g).1))) :=
  ⟨cB_psd S π, cB_trace S π hS hm⟩

end corr

section rank

lemma rank_cplx {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    (cplx M).rank = M.rank := by
  have hC : (cplx M).IsHermitian := by
    unfold cplx
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg (fun x : ℝ => (x : ℂ)) (congrFun (congrFun hM i) j)
  rw [hC.rank_eq_card_non_zero_eigs, hM.rank_eq_card_non_zero_eigs]
  have h1 := hC.roots_charpoly_eq_eigenvalues
  have h2 := hM.roots_charpoly_eq_eigenvalues
  have hmap : (cplx M).charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [← Matrix.charpoly_map]
    rfl
  have hcard : Multiset.card M.charpoly.roots = M.charpoly.natDegree := by
    rw [h2, Multiset.card_map, Matrix.charpoly_natDegree_eq_dim]
    rfl
  have h3 := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (f := Complex.ofRealHom) Complex.ofReal_injective hcard
  rw [← hmap, h1, h2, Multiset.map_map] at h3
  have h4 : Finset.univ.val.map (fun i => hM.eigenvalues i) =
      Finset.univ.val.map (fun i => hC.eigenvalues i) := by
    apply Multiset.map_injective Complex.ofReal_injective
    rw [Multiset.map_map, Multiset.map_map]
    exact h3
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h5 := congrArg (fun s : Multiset ℝ => (s.map (fun x => if x ≠ 0 then 1 else 0)).sum) h4
  simp only [Multiset.map_map, Function.comp_def] at h5
  exact h5.symm

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) {m : ℕ}
  (π : Γ →* Matrix.orthogonalGroup (Fin m) ℝ)

lemma D_unit (hS : S.Nonempty) :
    IsUnit (Matrix.diagonal (fun g : Tset S => Real.sqrt (qv S g))).det := by
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro g _
  exact (Real.sqrt_pos.mpr (qv_pos S hS g)).ne'

lemma B_psd : (Bmat S (fun g => (π g).1)).PosSemidef := by
  have h := (R_psd S π).conjTranspose_mul_mul_same (Matrix.diagonal (fun g : Tset S => Real.sqrt (qv S g)))
  rw [Matrix.diagonal_conjTranspose] at h
  have e : star (fun g : Tset S => Real.sqrt (qv S g)) = (fun g : Tset S => Real.sqrt (qv S g)) := by
    funext g; simp
  rw [e] at h
  exact h

lemma rank_B (hS : S.Nonempty) :
    (Bmat S (fun g => (π g).1)).rank = (Rmat S (fun g => (π g).1)).rank := by
  unfold Bmat
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (D_unit S hS),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (D_unit S hS)]

lemma rank_UXU {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    (U : Matrix k l ℂ) (hU : Uᴴ * U = 1) (X : Matrix l l ℂ) :
    (U * X * Uᴴ).rank = X.rank := by
  apply le_antisymm
  · exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  · have : X = Uᴴ * (U * X * Uᴴ) * U := by
      simp only [← Matrix.mul_assoc]
      rw [hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    conv_lhs => rw [this]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

lemma rank_Z (hS : S.Nonempty) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    (Zmat (chanRep S (fun g => (π g).1))).rank = (Rmat S (fun g => (π g).1)).rank := by
  have h1 : (Ztilde S (fun g => (π g).1)).rank = (Zmat (chanRep S (fun g => (π g).1))).rank := by
    unfold Ztilde
    change ((PS S ⊗ₖ PS S) * Zmat (chanRep S (fun g => (π g).1)) * (PS S ⊗ₖ PS S)ᴴ).rank = _
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      (Matrix.isUnit_det_of_right_inverse (A_mul' S hinv)),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse (A_mul S hinv))]
  rw [← h1, Ztilde_eq S π hinv, rank_UXU _ (U_iso S), rank_cplx _ (B_psd S π).1, rank_B S π hS]

lemma ker_prop (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (v : S × S → ℂ) (hv : (Umat S)ᴴ *ᵥ v = 0) :
    Ztilde S (fun g => (π g).1) *ᵥ v = 0 := by
  rw [Ztilde_eq S π hinv, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

lemma finrank_ker :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Umat S)ᴴ)) = S.card ^ 2 - (Tset S).card := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Umat S)ᴴ)
  have hr : LinearMap.range (Matrix.toLin' (Umat S)ᴴ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨Umat S *ᵥ y, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, U_iso, Matrix.one_mulVec]
  rw [hr, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at h
  have : S.card ^ 2 = S.card * S.card := sq _
  omega

end rank

section specZ

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) {m : ℕ}
  (π : Γ →* Matrix.orthogonalGroup (Fin m) ℝ)

lemma card_T_le : (Tset S).card ≤ S.card ^ 2 := by
  unfold Tset
  calc ((S ×ˢ S).image mu).card ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card ^ 2 := by rw [Finset.card_product, sq]

lemma charpoly_Z (hinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    (Zmat (chanRep S (fun g => (π g).1))).charpoly =
      Polynomial.X ^ (S.card ^ 2 - (Tset S).card) * (cplx (Bmat S (fun g => (π g).1))).charpoly := by
  have h1 : (Ztilde S (fun g => (π g).1)).charpoly = (Zmat (chanRep S (fun g => (π g).1))).charpoly := by
    unfold Ztilde
    change ((PS S ⊗ₖ PS S) * Zmat (chanRep S (fun g => (π g).1)) * (PS S ⊗ₖ PS S)ᴴ).charpoly = _
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, A_mul' S hinv, Matrix.mul_one]
  rw [← h1, Ztilde_eq S π hinv]
  rw [Matrix.charpoly_mul_comm_of_le]
  · rw [← Matrix.mul_assoc, U_iso, Matrix.one_mul]
    congr 2
    simp only [Fintype.card_prod, Fintype.card_coe, sq]
  · simp only [Fintype.card_prod, Fintype.card_coe]
    rw [← sq]
    exact card_T_le S

lemma spec_Z (hinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    spec (Zmat (chanRep S (fun g => (π g).1))) =
      spec (cplx (Bmat S (fun g => (π g).1))) + Multiset.replicate (S.card ^ 2 - (Tset S).card) 0 := by
  unfold spec
  rw [charpoly_Z S π hinv, Polynomial.roots_mul, Polynomial.roots_X_pow, Multiset.map_add,
    add_comm]
  · congr 1
    rw [Multiset.map_nsmul, Multiset.map_singleton, Complex.zero_re, Multiset.nsmul_singleton]
  · apply mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    exact (Matrix.charpoly_monic _).ne_zero

end specZ

section deph

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma spec_eq (ρ : Matrix n n ℂ) (hH : ρ.IsHermitian) :
    spec ρ = Finset.univ.val.map hH.eigenvalues := by
  unfold spec
  rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  congr 1

lemma spec_diag (q : n → ℝ) :
    spec (Matrix.diagonal fun i => (q i : ℂ)) = Finset.univ.val.map q := by
  unfold spec
  rw [Matrix.charpoly_diagonal]
  have : (∏ i, (Polynomial.X - Polynomial.C ((q i : ℂ)))) =
      ((Finset.univ.val.map (fun i => (q i : ℂ))).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [Multiset.map_map]
    rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  congr 1

variable (ρ : Matrix n n ℂ) (hρ : IsDensity ρ)

/-- The doubly stochastic weights `w_ij = |U_ij|²` of the eigenvector unitary. -/
noncomputable def wt (i j : n) : ℝ := ‖(hρ.1.1.eigenvectorUnitary : Matrix n n ℂ) i j‖ ^ 2

lemma wt_nonneg (i j : n) : 0 ≤ wt ρ hρ i j := sq_nonneg _

lemma norm_sq_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma diag_eq (i : n) : ρ i i = ((∑ j, wt ρ hρ i j * hρ.1.1.eigenvalues j : ℝ) : ℂ) := by
  have hs := hρ.1.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have := congrFun (congrFun hs i) i
  rw [this, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply, wt]
  rw [show (hρ.1.1.eigenvectorUnitary : Matrix n n ℂ) i j * (RCLike.ofReal (hρ.1.1.eigenvalues j) : ℂ) *
      star ((hρ.1.1.eigenvectorUnitary : Matrix n n ℂ) i j) =
      ((hρ.1.1.eigenvectorUnitary : Matrix n n ℂ) i j * star ((hρ.1.1.eigenvectorUnitary : Matrix n n ℂ) i j)) *
      (hρ.1.1.eigenvalues j : ℂ) by simp; ring]
  rw [norm_sq_eq]

lemma row_sum (i : n) : ∑ j, wt ρ hρ i j = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff.mp (hρ.1.1.eigenvectorUnitary).2
  have := congrFun (congrFun hU i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have h2 : (((∑ j, wt ρ hρ i j : ℝ)) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    rw [← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.star_apply, wt, norm_sq_eq]
  exact_mod_cast h2

lemma col_sum (j : n) : ∑ i, wt ρ hρ i j = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp (hρ.1.1.eigenvectorUnitary).2
  have := congrFun (congrFun hU j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have h2 : (((∑ i, wt ρ hρ i j : ℝ)) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.star_apply, wt, mul_comm, norm_sq_eq]
  exact_mod_cast h2

lemma deph_convex (q : n → ℝ) (hq : ∀ i, ρ i i = (q i : ℂ)) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ (Set.Ici 0) φ) : ∑ i, φ (q i) ≤ ∑ j, φ (hρ.1.1.eigenvalues j) := by
  have hqi : ∀ i, q i = ∑ j, wt ρ hρ i j * hρ.1.1.eigenvalues j := by
    intro i
    have := (hq i).symm.trans (diag_eq ρ hρ i)
    exact_mod_cast this
  calc ∑ i, φ (q i) ≤ ∑ i, ∑ j, wt ρ hρ i j * φ (hρ.1.1.eigenvalues j) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hqi i]
        have := hφ.map_sum_le (t := Finset.univ) (w := fun j => wt ρ hρ i j)
          (p := fun j => hρ.1.1.eigenvalues j) (fun j _ => wt_nonneg ρ hρ i j) (row_sum ρ hρ i)
          (fun j _ => Set.mem_Ici.mpr (hρ.1.eigenvalues_nonneg j))
        simpa [smul_eq_mul] using this
    _ = ∑ j, φ (hρ.1.1.eigenvalues j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_mul, col_sum, one_mul]

lemma deph_concave (q : n → ℝ) (hq : ∀ i, ρ i i = (q i : ℂ)) (φ : ℝ → ℝ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) : ∑ j, φ (hρ.1.1.eigenvalues j) ≤ ∑ i, φ (q i) := by
  have := deph_convex ρ hρ q hq (fun x => - φ x) hφ.neg
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at this
  exact this

end deph

section norms

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma opNorm_nonneg' (M : Matrix n n ℂ) : 0 ≤ opNorm M := norm_nonneg _

lemma quad_le (M : Matrix n n ℂ) (u : n → ℂ) (hu : star u ⬝ᵥ u = 1) :
    ‖star u ⬝ᵥ (M *ᵥ u)‖ ≤ opNorm M := by
  set v : EuclideanSpace ℂ n := WithLp.toLp 2 u
  have hv : ‖v‖ = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    have h2 : (v.ofLp ⬝ᵥ star v.ofLp) = 1 := by
      rw [dotProduct_comm]; exact hu
    rw [h2] at h
    have h3 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; exact h.symm
    have h4 : ‖v‖ ^ 2 = 1 := by exact_mod_cast h3
    have := norm_nonneg v
    nlinarith
  have e : star u ⬝ᵥ (M *ᵥ u) = inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_toLp, dotProduct_comm]
  rw [e]
  calc ‖inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M v)‖
      ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = opNorm M := by rw [hv]; unfold opNorm; ring

lemma opNorm_diag_le (d : n → ℝ) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ i, |d i| ≤ L) :
    opNorm (Matrix.diagonal fun i => (d i : ℂ)) ≤ L := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hL0 (fun x => ?_)
  have h1 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (Matrix.diagonal fun i => (d i : ℂ)) x‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, norm_mul]
    have : ‖((d i : ℝ) : ℂ)‖ = |d i| := by simp
    rw [this, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) (hL i) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _)) two_ne_zero).mp h1

lemma diag_quad (d : n → ℝ) (i : n) : d i ≤ opNorm (Matrix.diagonal fun i => (d i : ℂ)) := by
  have hu : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Pi.single i (1 : ℂ)) = 1 := by
    simp [dotProduct, Pi.single_apply]
  have h := quad_le (Matrix.diagonal fun i => (d i : ℂ)) (Pi.single i 1) hu
  have e : star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Matrix.diagonal fun i => (d i : ℂ)) *ᵥ Pi.single i 1) =
      (d i : ℂ) := by
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  exact le_trans (le_abs_self _) h

end norms

section opZ

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) {m : ℕ}
  (π : Γ →* Matrix.orthogonalGroup (Fin m) ℝ)

lemma opNorm_mul' {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

lemma opNorm_le_one_of {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) : opNorm U ≤ 1 := by
  rcases isEmpty_or_nonempty n with h | h
  · unfold opNorm
    have : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U = 0 := by
      ext v i
      exact h.elim i
    rw [this, norm_zero]
    exact zero_le_one
  · have hT : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U ∈
        unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
      rw [Unitary.mem_iff]
      rw [← map_star, ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose, h1, h2, map_one]
      exact ⟨rfl, rfl⟩
    unfold opNorm
    rw [CStarRing.norm_of_mem_unitary hT]

lemma opNorm_Ztilde_le (hinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    opNorm (Ztilde S (fun g => (π g).1)) ≤ opNorm (Zmat (chanRep S (fun g => (π g).1))) := by
  unfold Ztilde
  change opNorm ((PS S ⊗ₖ PS S) * Zmat (chanRep S (fun g => (π g).1)) * (PS S ⊗ₖ PS S)ᴴ) ≤ _
  have hA := opNorm_le_one_of (PS S ⊗ₖ PS S) (A_mul S hinv) (A_mul' S hinv)
  have hA' := opNorm_le_one_of (PS S ⊗ₖ PS S)ᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact A_mul' S hinv)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact A_mul S hinv)
  calc opNorm ((PS S ⊗ₖ PS S) * Zmat (chanRep S (fun g => (π g).1)) * (PS S ⊗ₖ PS S)ᴴ)
      ≤ opNorm ((PS S ⊗ₖ PS S) * Zmat (chanRep S (fun g => (π g).1))) * opNorm (PS S ⊗ₖ PS S)ᴴ :=
        opNorm_mul' _ _
    _ ≤ (opNorm (PS S ⊗ₖ PS S) * opNorm (Zmat (chanRep S (fun g => (π g).1)))) * 1 := by
        apply mul_le_mul (opNorm_mul' _ _) hA' (opNorm_nonneg' _)
        exact mul_nonneg (opNorm_nonneg' _) (opNorm_nonneg' _)
    _ ≤ (1 * opNorm (Zmat (chanRep S (fun g => (π g).1)))) * 1 := by
        apply mul_le_mul_of_nonneg_right _ zero_le_one
        exact mul_le_mul_of_nonneg_right hA (opNorm_nonneg' _)
    _ = _ := by ring

lemma qv_le_opNorm (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hm : 0 < m) (g : Tset S) :
    qv S g ≤ opNorm (Zmat (chanRep S (fun g => (π g).1))) := by
  refine le_trans ?_ (opNorm_Ztilde_le S π hinv)
  set u : S × S → ℂ := fun st => Umat S st g
  have hu : star u ⬝ᵥ u = 1 := by
    have := congrFun (congrFun (U_iso S) g) g
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    simp [dotProduct, u, Matrix.conjTranspose_apply]
  have h := quad_le (Ztilde S (fun g => (π g).1)) u hu
  have e : star u ⬝ᵥ (Ztilde S (fun g => (π g).1) *ᵥ u) = ((qv S g : ℝ) : ℂ) := by
    have e1 : star u ⬝ᵥ (Ztilde S (fun g => (π g).1) *ᵥ u) =
        ((Umat S)ᴴ * Ztilde S (fun g => (π g).1) * Umat S) g g := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, u, Pi.star_apply,
        Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    rw [e1, Ztilde_eq S π hinv]
    have : (Umat S)ᴴ * (Umat S * cplx (Bmat S (fun g => (π g).1)) * (Umat S)ᴴ) * Umat S =
        cplx (Bmat S (fun g => (π g).1)) := by
      simp only [← Matrix.mul_assoc]
      rw [U_iso, Matrix.one_mul, Matrix.mul_assoc, U_iso, Matrix.mul_one]
    rw [this, cplx, Matrix.map_apply, B_diag S π hm]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  exact le_trans (le_abs_self _) h

end opZ

section renyiZ

lemma eig_sum {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) :
    ∑ i, hρ.1.1.eigenvalues i = 1 := by
  have h := hρ.1.1.trace_eq_sum_eigenvalues
  have h3 : (∑ i, ((hρ.1.1.eigenvalues i : ℝ) : ℂ)) = 1 := h.symm.trans hρ.2
  have h2 : ((∑ i, hρ.1.1.eigenvalues i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    exact h3
  exact Complex.ofReal_injective h2

lemma filter_sum_eig {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : IsDensity ρ)
    (x : ℝ) (hx : 0 < x) :
    (((Finset.univ.val.map hρ.1.1.eigenvalues).filter (fun y => 0 < y)).map (fun y => y ^ x)).sum =
      ∑ j, hρ.1.1.eigenvalues j ^ x := by
  rw [Multiset.filter_map, Multiset.map_map]
  have : (Multiset.map ((fun y : ℝ => y ^ x) ∘ hρ.1.1.eigenvalues)
      (Multiset.filter ((fun y : ℝ => 0 < y) ∘ hρ.1.1.eigenvalues) Finset.univ.val)).sum =
      ∑ j ∈ Finset.univ.filter (fun j => 0 < hρ.1.1.eigenvalues j), hρ.1.1.eigenvalues j ^ x := rfl
  rw [this, Finset.sum_filter_of_ne]
  intro j _ hj
  rcases (hρ.1.eigenvalues_nonneg j).eq_or_lt with h | h
  · exfalso; apply hj; rw [← h, Real.zero_rpow hx.ne']
  · exact h

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) {m : ℕ}
  (π : Γ →* Matrix.orthogonalGroup (Fin m) ℝ)

lemma renyi_le (hS : S.Nonempty) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hm : 0 < m) (p : ℝ≥0∞) :
    renyi p (Zmat (chanRep S (fun g => (π g).1))) ≤ renyiProb p (qv S) := by
  set ρ := cplx (Bmat S (fun g => (π g).1)) with hρdef
  have hρ : IsDensity ρ := cB_density S π hS hm
  have hq : ∀ g, ρ g g = ((qv S g : ℝ) : ℂ) := by
    intro g
    rw [hρdef, cplx, Matrix.map_apply, B_diag S π hm]
  have hspec := spec_Z S π hinv
  have hρspec := spec_eq ρ hρ.1.1
  have hDspec := spec_diag (qv S)
  have hTne : Nonempty (Tset S) := ⟨⟨1, one_mem_T S hS⟩⟩
  unfold renyiProb renyi
  split_ifs with h0 h1 htop
  · -- p = 0
    have hr1 : (Zmat (chanRep S (fun g => (π g).1))).rank ≤ Fintype.card (Tset S) := by
      rw [rank_Z S π hS hinv]
      exact Matrix.rank_le_card_width _
    have hr2 : (Matrix.diagonal fun g : Tset S => ((qv S g : ℝ) : ℂ)).rank = Fintype.card (Tset S) := by
      rw [Matrix.rank_diagonal]
      apply Fintype.card_congr
      exact Equiv.subtypeUnivEquiv (fun g => by
        have := qv_pos S hS g
        exact_mod_cast this.ne')
    rw [hr2]
    rcases Nat.eq_zero_or_pos (Zmat (chanRep S (fun g => (π g).1))).rank with hz | hz
    · rw [hz, Nat.cast_zero, Real.log_zero]
      apply Real.log_nonneg
      have : 1 ≤ Fintype.card (Tset S) := Fintype.card_pos
      exact_mod_cast this
    · apply Real.log_le_log (by exact_mod_cast hz)
      exact_mod_cast hr1
  · -- p = 1
    rw [hspec, hρspec, hDspec, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Real.negMulLog_zero, Multiset.sum_replicate, smul_zero, add_zero, Multiset.map_map,
      Multiset.map_map]
    have := deph_concave ρ hρ (qv S) hq Real.negMulLog Real.concaveOn_negMulLog
    exact this
  · -- p = ⊤
    apply neg_le_neg
    obtain ⟨g0⟩ := hTne
    have hpos : 0 < opNorm (Matrix.diagonal fun g : Tset S => ((qv S g : ℝ) : ℂ)) :=
      lt_of_lt_of_le (qv_pos S hS g0) (diag_quad (qv S) g0)
    apply Real.log_le_log hpos
    apply opNorm_diag_le _ _ (opNorm_nonneg' _)
    intro g
    rw [abs_of_pos (qv_pos S hS g)]
    exact qv_le_opNorm S π hinv hm g
  · -- generic p
    set x := p.toReal with hxdef
    have hx0 : 0 < x := ENNReal.toReal_pos h0 htop
    have hx1 : x ≠ 1 := by
      intro h
      apply h1
      rw [← ENNReal.ofReal_toReal htop, ← hxdef, h, ENNReal.ofReal_one]
    rw [hspec, Multiset.filter_add, Multiset.map_add, Multiset.sum_add]
    have hz : (Multiset.replicate (S.card ^ 2 - (Tset S).card) (0 : ℝ)).filter (fun y => 0 < y) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro a ha
      rw [Multiset.eq_of_mem_replicate ha]
      exact lt_irrefl 0
    rw [hz, Multiset.map_zero, Multiset.sum_zero, add_zero, hρspec, filter_sum_eig ρ hρ x hx0, hDspec]
    have hall : (Finset.univ.val.map (qv S)).filter (fun y => 0 < y) = Finset.univ.val.map (qv S) := by
      rw [Multiset.filter_eq_self]
      intro a ha
      rw [Multiset.mem_map] at ha
      obtain ⟨g, -, rfl⟩ := ha
      exact qv_pos S hS g
    rw [hall, Multiset.map_map]
    have hB : 0 < ∑ g : Tset S, qv S g ^ x := by
      obtain ⟨g0⟩ := hTne
      apply Finset.sum_pos (fun g _ => Real.rpow_pos_of_pos (qv_pos S hS g) _)
      exact ⟨g0, Finset.mem_univ _⟩
    have hA : 0 < ∑ j, hρ.1.1.eigenvalues j ^ x := by
      have hsum := eig_sum ρ hρ
      obtain ⟨j, hj⟩ : ∃ j, 0 < hρ.1.1.eigenvalues j := by
        by_contra hc
        push_neg at hc
        have : ∑ j, hρ.1.1.eigenvalues j ≤ 0 := Finset.sum_nonpos (fun j _ => hc j)
        linarith
      apply Finset.sum_pos' (fun j _ => Real.rpow_nonneg (hρ.1.eigenvalues_nonneg j) _)
      exact ⟨j, Finset.mem_univ _, Real.rpow_pos_of_pos hj _⟩
    have e2 : (Finset.univ.val.map ((fun y : ℝ => y ^ x) ∘ qv S)).sum = ∑ g : Tset S, qv S g ^ x := rfl
    rw [e2]
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · have hle := deph_concave ρ hρ (qv S) hq (fun y => y ^ x) (Real.concaveOn_rpow hx0.le hlt.le)
      apply mul_le_mul_of_nonneg_left (Real.log_le_log hA hle)
      have : 0 < 1 - x := by linarith
      positivity
    · have hle := deph_convex ρ hρ (qv S) hq (fun y => y ^ x) (convexOn_rpow hgt.le)
      apply mul_le_mul_of_nonpos_left (Real.log_le_log hB hle)
      have : 1 - x < 0 := by linarith
      exact (inv_lt_zero.mpr this).le

end renyiZ

section major

lemma topSum_pad (x : Multiset ℝ) (hx : ∀ a ∈ x, 0 ≤ a) (z k : ℕ) :
    topSum k (x + Multiset.replicate z 0) = topSum k x := by
  unfold topSum
  have hs : (x + Multiset.replicate z 0).sort = List.replicate z 0 ++ x.sort := by
    apply List.Perm.eq_of_pairwise' (r := fun a b : ℝ => a ≤ b) (Multiset.pairwise_sort _ _)
    · rw [List.pairwise_append]
      refine ⟨?_, Multiset.pairwise_sort _ _, ?_⟩
      · rw [List.pairwise_replicate]
        right; exact le_refl _
      · intro a ha b hb
        rw [List.eq_of_mem_replicate ha]
        exact hx b ((Multiset.mem_sort _).mp hb)
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq,
        Multiset.coe_replicate, add_comm]
  rw [hs, List.reverse_append, List.reverse_replicate, List.take_append,
    List.sum_append, List.take_replicate, List.sum_replicate, smul_zero, add_zero]

lemma le_map_exists {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (s : Multiset α) :
    ∀ t : Multiset β, t ≤ s.map f → ∃ u ≤ s, u.map f = t := by
  induction s using Multiset.induction_on with
  | empty =>
    intro t ht
    refine ⟨0, le_refl _, ?_⟩
    rw [Multiset.map_zero] at ht
    rw [Multiset.le_zero.mp ht, Multiset.map_zero]
  | cons a s ih =>
    intro t ht
    rw [Multiset.map_cons] at ht
    by_cases hm : f a ∈ t
    · have h1 : t.erase (f a) ≤ s.map f := by
        have := Multiset.erase_le_erase (f a) ht
        rwa [Multiset.erase_cons_head] at this
      obtain ⟨u, hu, hmap⟩ := ih _ h1
      refine ⟨a ::ₘ u, Multiset.cons_le_cons a hu, ?_⟩
      rw [Multiset.map_cons, hmap, Multiset.cons_erase hm]
    · have h1 : t ≤ s.map f := (Multiset.le_cons_of_notMem hm).mp ht
      obtain ⟨u, hu, hmap⟩ := ih t h1
      exact ⟨u, le_trans hu (Multiset.le_cons_self _ _), hmap⟩

lemma topSum_attained {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (k : ℕ) :
    ∃ I : Finset ι, I.card ≤ k ∧ topSum k (Finset.univ.val.map f) = ∑ i ∈ I, f i := by
  unfold topSum
  set l := ((Finset.univ.val.map f).sort).reverse.take k with hl
  have hle : (l : Multiset ℝ) ≤ Finset.univ.val.map f := by
    have h1 : l.Sublist ((Finset.univ.val.map f).sort).reverse := List.take_sublist _ _
    have h2 := Multiset.coe_le.mpr h1.subperm
    rwa [Multiset.coe_reverse, Multiset.sort_eq] at h2
  obtain ⟨u, hu, hmap⟩ := le_map_exists f Finset.univ.val l hle
  have hnd : u.Nodup := Multiset.nodup_of_le hu Finset.univ.nodup
  refine ⟨⟨u, hnd⟩, ?_, ?_⟩
  · show Multiset.card u ≤ k
    have := congrArg Multiset.card hmap
    rw [Multiset.card_map, Multiset.coe_card] at this
    rw [this]
    exact List.length_take_le _ _
  · show l.sum = (u.map f).sum
    rw [hmap, Multiset.sum_coe]

lemma sum_sub_const (L : List ℝ) (τ : ℝ) :
    (L.map (fun y => y - τ)).sum = L.sum - L.length * τ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

lemma topSum_ge {ι : Type*} [Fintype ι] (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j) (c : ι → ℝ)
    (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1) (k : ℕ) (hck : ∑ j, c j ≤ k) :
    ∑ j, c j * lam j ≤ topSum k (Finset.univ.val.map lam) := by
  unfold topSum
  set L := ((Finset.univ.val.map lam).sort).reverse with hL
  have hpw : L.Pairwise (fun a b : ℝ => b ≤ a) := by
    rw [hL, List.pairwise_reverse]
    exact Multiset.pairwise_sort _ _
  have hperm : (L : Multiset ℝ) = Finset.univ.val.map lam := by
    rw [hL, Multiset.coe_reverse, Multiset.sort_eq]
  have hsumf : ∀ φ : ℝ → ℝ, ∑ j, φ (lam j) = (L.map φ).sum := by
    intro φ
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hperm, Multiset.map_map]
    rfl
  by_cases hk : L.length ≤ k
  · rw [List.take_of_length_le hk]
    have := hsumf id
    rw [List.map_id] at this
    rw [← this]
    apply Finset.sum_le_sum
    intro j _
    simp only [id]
    have := hc1 j
    have := hlam j
    nlinarith
  · push Not at hk
    have hdrop := List.drop_eq_getElem_cons hk
    set τ := L[k] with hτ
    have hsplit : L = L.take k ++ (τ :: L.drop (k + 1)) := by
      rw [← hdrop, List.take_append_drop]
    have hpw2 := hpw
    rw [hsplit, List.pairwise_append] at hpw2
    obtain ⟨-, hpwd, hcross⟩ := hpw2
    have htake : ∀ a ∈ L.take k, τ ≤ a := fun a ha => hcross a ha τ List.mem_cons_self
    have hrest : ∀ b ∈ L.drop (k + 1), b ≤ τ := by
      rw [List.pairwise_cons] at hpwd
      exact hpwd.1
    have hτ0 : 0 ≤ τ := by
      have hmem : τ ∈ L := by rw [hτ]; exact List.getElem_mem hk
      have : τ ∈ (L : Multiset ℝ) := Multiset.mem_coe.mpr hmem
      rw [hperm, Multiset.mem_map] at this
      obtain ⟨j, -, hj⟩ := this
      rw [← hj]; exact hlam j
    set φ : ℝ → ℝ := fun y => max (y - τ) 0
    have hterm : ∀ j, c j * lam j ≤ c j * τ + φ (lam j) := by
      intro j
      have h1 := hc0 j
      have h2 := hc1 j
      simp only [φ]
      rcases le_or_gt τ (lam j) with h | h
      · rw [max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith)]
        nlinarith
    have hφsum : ∑ j, φ (lam j) = (L.take k).sum - k * τ := by
      rw [hsumf φ]
      conv_lhs => rw [hsplit]
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have h1 : ((L.take k).map φ).sum = ((L.take k).map (fun y => y - τ)).sum := by
        congr 1
        apply List.map_congr_left
        intro a ha
        simp only [φ]
        rw [max_eq_left (by linarith [htake a ha])]
      have h2 : ((L.drop (k + 1)).map φ).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨b, hb, rfl⟩ := hy
        simp only [φ]
        rw [max_eq_right (by linarith [hrest b hb])]
      have h3 : φ τ = 0 := by simp [φ]
      rw [h1, h2, h3, sum_sub_const, List.length_take, min_eq_left hk.le]
      ring
    calc ∑ j, c j * lam j ≤ ∑ j, (c j * τ + φ (lam j)) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = (∑ j, c j) * τ + ∑ j, φ (lam j) := by rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ k * τ + ∑ j, φ (lam j) := by
          have := mul_le_mul_of_nonneg_right hck hτ0
          linarith
      _ = (L.take k).sum := by rw [hφsum]; ring

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma schur (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) (q : n → ℝ) (hq : ∀ i, ρ i i = (q i : ℂ))
    (k : ℕ) : topSum k (Finset.univ.val.map q) ≤ topSum k (Finset.univ.val.map hρ.1.1.eigenvalues) := by
  obtain ⟨I, hIk, hI⟩ := topSum_attained q k
  rw [hI]
  have hqi : ∀ i, q i = ∑ j, wt ρ hρ i j * hρ.1.1.eigenvalues j := by
    intro i
    have := (hq i).symm.trans (diag_eq ρ hρ i)
    exact_mod_cast this
  have e : ∑ i ∈ I, q i = ∑ j, (∑ i ∈ I, wt ρ hρ i j) * hρ.1.1.eigenvalues j := by
    simp_rw [hqi, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e]
  apply topSum_ge _ (fun j => hρ.1.eigenvalues_nonneg j)
  · intro j; exact Finset.sum_nonneg (fun i _ => wt_nonneg ρ hρ i j)
  · intro j
    rw [← col_sum ρ hρ j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => wt_nonneg ρ hρ i j)
  · rw [Finset.sum_comm]
    simp_rw [row_sum ρ hρ]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hIk

end major

section final

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) {m : ℕ}
  (π : Γ →* Matrix.orthogonalGroup (Fin m) ℝ)

lemma major (hS : S.Nonempty) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hm : 0 < m) :
    Majorized (Finset.univ.val.map (qv S) + Multiset.replicate (S.card ^ 2 - (Tset S).card) 0)
      (spec (Zmat (chanRep S (fun g => (π g).1)))) := by
  set ρ := cplx (Bmat S (fun g => (π g).1)) with hρdef
  have hρ : IsDensity ρ := cB_density S π hS hm
  have hq : ∀ g, ρ g g = ((qv S g : ℝ) : ℂ) := by
    intro g
    rw [hρdef, cplx, Matrix.map_apply, B_diag S π hm]
  rw [spec_Z S π hinv, spec_eq ρ hρ.1.1]
  refine ⟨?_, fun k => ?_, ?_⟩
  · simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
  · have hq0 : ∀ a ∈ Finset.univ.val.map (qv S), 0 ≤ a := by
      intro a ha
      rw [Multiset.mem_map] at ha
      obtain ⟨g, -, rfl⟩ := ha
      exact (qv_pos S hS g).le
    have hl0 : ∀ a ∈ Finset.univ.val.map hρ.1.1.eigenvalues, 0 ≤ a := by
      intro a ha
      rw [Multiset.mem_map] at ha
      obtain ⟨j, -, rfl⟩ := ha
      exact hρ.1.eigenvalues_nonneg j
    rw [topSum_pad _ hq0, topSum_pad _ hl0]
    exact schur ρ hρ (qv S) hq k
  · rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero, add_zero]
    have h1 : (Finset.univ.val.map (qv S)).sum = ∑ g : Tset S, qv S g := rfl
    have h2 : (Finset.univ.val.map hρ.1.1.eigenvalues).sum = ∑ j, hρ.1.1.eigenvalues j := rfl
    rw [h1, h2, sum_qv S hS, eig_sum ρ hρ]

lemma norm_bound (hS : S.Nonempty) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hm : 0 < m) :
    1 / (S.card : ℝ) ≤ opNorm (Zmat (chanRep S (fun g => (π g).1))) := by
  refine le_trans ?_ (qv_le_opNorm S π hinv hm ⟨1, one_mem_T S hS⟩)
  unfold qv
  have hK : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hn : (S.card : ℝ) ≤ nfib S 1 := by exact_mod_cast nfib_one_ge S
  rw [div_le_div_iff₀ hK (by positivity)]
  nlinarith

end final

end P43

open P43 in
/-- **Proposition 4.3** (Bell quotient and exact rank), arXiv:2609.18747v1, p. 12. Let `G` be a
discrete group, `S = S⁻¹ ⊂ G` a set of `K` distinct elements, `π : G → O(m)` a real orthogonal
representation, `Φ_π(X) = (1/K)[Tr(π(s) X π(t)*)]_{s,t ∈ S}` and `Z = Z_{Φ_π}`. With
`D_q = diag(q)`, `(R_π)_{g,h} = (1/m) Tr π(h⁻¹g)`, `B_π = D_q^{1/2} R_π D_q^{1/2}`, `P_S|s⟩ = |s⁻¹⟩`:
`R_π` is a real correlation matrix, `diag(B_π) = q`,
`Z̃_π = (P_S ⊗ P_S) Z (P_S ⊗ P_S)* = U B_π U*` (29);
`rank Z = rank R_π ≤ |T|`, `ker U* ⊆ ker Z̃_π`, `dim ker U* = K² − |T|` (30); `q` padded with
`K² − |T|` zeros is majorized by the eigenvalue vector of `Z`; `H_p(Z) ≤ H_p(q)` for every
`p ∈ [0, ∞]` and `‖Z‖ ≥ 1/K` (31). -/
theorem solution {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) (hS : S.Nonempty)
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) {m : ℕ} (hm : 0 < m) (π : Γ →* Matrix.orthogonalGroup (Fin m) ℝ) :
    let W : Γ → Matrix (Fin m) (Fin m) ℝ := fun g => (π g).1
    let Z := Zmat (chanRep S W)
    IsCorrelation (Rmat S W) ∧
    (∀ g, Bmat S W g g = qv S g) ∧
    Ztilde S W = Umat S * cplx (Bmat S W) * (Umat S)ᴴ ∧
    Z.rank = (Rmat S W).rank ∧
    (Rmat S W).rank ≤ (Tset S).card ∧
    (∀ v : S × S → ℂ, (Umat S)ᴴ *ᵥ v = 0 → Ztilde S W *ᵥ v = 0) ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Umat S)ᴴ)) = S.card ^ 2 - (Tset S).card ∧
    Majorized (Finset.univ.val.map (qv S) + Multiset.replicate (S.card ^ 2 - (Tset S).card) 0)
      (spec Z) ∧
    (∀ p : ℝ≥0∞, renyi p Z ≤ renyiProb p (qv S)) ∧
    1 / (S.card : ℝ) ≤ opNorm Z := by
  intro W Z
  refine ⟨corr S π hm, B_diag S π hm, Ztilde_eq S π hinv, rank_Z S π hS hinv, ?_,
    ker_prop S π hinv, finrank_ker S, major S π hS hinv hm, renyi_le S π hS hinv hm,
    norm_bound S π hS hinv hm⟩
  calc (Rmat S W).rank ≤ Fintype.card (Tset S) := Matrix.rank_le_card_width _
    _ = (Tset S).card := Fintype.card_coe _
