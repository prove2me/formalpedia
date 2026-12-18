-- Prove2me | solution 1 for QMA2QuantumSep.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:10:34.119439+00:00
-- url     : https://prove2.me/submissions/6f8f61b4-816e-4ac3-a7a7-130990ff9cf3

import Mathlib
import Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel
import Definitions.hex_48.hex_b0.Def_QMA2QuantumSep_Disentangler

set_option autoImplicit false

open QMA2QuantumSep Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace L61

/-! ### Projector facts for the instances of `AES_D` -/

section Perm

lemma permOp_mul (d k : ℕ) (π σ : Equiv.Perm (Fin k)) :
    permOp d k π * permOp d k σ = permOp d k (π * σ) := by
  ext x y
  simp only [Matrix.mul_apply, permOp]
  rw [Finset.sum_eq_single (x ∘ π)]
  · simp only [if_true, one_mul, Equiv.Perm.coe_mul]
    rfl
  · intro z _ hz
    rw [if_neg (fun h => hz h.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma permOp_conj (d k : ℕ) (π : Equiv.Perm (Fin k)) :
    (permOp d k π)ᴴ = permOp d k π⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp]
  have h : (y ∘ π = x) ↔ (x ∘ ⇑π⁻¹ = y) := by
    constructor
    · rintro rfl
      funext i
      simp
    · rintro rfl
      funext i
      simp
  by_cases hxy : y ∘ π = x
  · rw [if_pos hxy, if_pos (h.mp hxy), star_one]
  · rw [if_neg hxy, if_neg (fun h' => hxy (h.mpr h')), star_zero]

noncomputable def sg {k : ℕ} (π : Equiv.Perm (Fin k)) : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)

lemma sg_mul {k : ℕ} (π σ : Equiv.Perm (Fin k)) : sg (π * σ) = sg π * sg σ := by
  unfold sg
  rw [Equiv.Perm.sign_mul]
  push_cast
  ring

lemma sg_inv {k : ℕ} (π : Equiv.Perm (Fin k)) : sg π⁻¹ = sg π := by
  unfold sg
  rw [Equiv.Perm.sign_inv]

lemma star_sg {k : ℕ} (π : Equiv.Perm (Fin k)) : star (sg π) = sg π := by
  unfold sg
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

lemma antiProj_eq (d k : ℕ) :
    antiProj d k = (1 / (k.factorial : ℂ)) • ∑ π : Equiv.Perm (Fin k), sg π • permOp d k π := rfl

lemma antiProj_sq (d k : ℕ) : antiProj d k * antiProj d k = antiProj d k := by
  rw [antiProj_eq]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
  have h : ∀ π : Equiv.Perm (Fin k),
      (sg π • permOp d k π) * ∑ σ : Equiv.Perm (Fin k), sg σ • permOp d k σ =
        ∑ τ : Equiv.Perm (Fin k), sg τ • permOp d k τ := by
    intro π
    rw [Matrix.mul_sum]
    have e : ∀ σ : Equiv.Perm (Fin k), (sg π • permOp d k π) * (sg σ • permOp d k σ) =
        sg (π * σ) • permOp d k (π * σ) := by
      intro σ
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, permOp_mul, sg_mul]
    simp_rw [e]
    exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ => sg τ • permOp d k τ)
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  congr 1
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

lemma antiProj_herm (d k : ℕ) : (antiProj d k)ᴴ = antiProj d k := by
  rw [antiProj_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp [Complex.star_def, map_div₀]
  · simp_rw [Matrix.conjTranspose_smul, star_sg, permOp_conj]
    have := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k))) (fun τ => sg τ • permOp d k τ)
    simp only [Equiv.inv_apply, sg_inv] at this
    exact this

end Perm

variable {N : ℕ}

abbrev Ix (N : ℕ) := (Fin N × Fin N) × (Fin N × Fin N)

def sp (p : Ix N) : Fin 4 → Fin N := ![p.1.1, p.1.2, p.2.1, p.2.2]

def un (x : Fin 4 → Fin N) : Ix N := ((x 0, x 1), (x 2, x 3))

lemma sp_un (x : Fin 4 → Fin N) : sp (un x) = x := by
  funext k; fin_cases k <;> rfl

lemma un_sp (p : Ix N) : un (sp p) = p := rfl

def spE (N : ℕ) : Ix N ≃ (Fin 4 → Fin N) where
  toFun := sp
  invFun := un
  left_inv := un_sp
  right_inv := sp_un


lemma piMinus_apply (d : ℕ) (p p' : Ix d) : piMinus d p p' = antiProj d 4 (sp p) (sp p') := rfl

lemma piMinus_sq (d : ℕ) : piMinus d * piMinus d = piMinus d := by
  ext p p'
  rw [Matrix.mul_apply]
  simp only [piMinus_apply]
  rw [show (∑ q : Ix d, antiProj d 4 (sp p) (sp q) * antiProj d 4 (sp q) (sp p')) =
      ∑ z : Fin 4 → Fin d, antiProj d 4 (sp p) z * antiProj d 4 z (sp p') from
    Equiv.sum_comp (spE d) (fun z => antiProj d 4 (sp p) z * antiProj d 4 z (sp p'))]
  rw [← Matrix.mul_apply, antiProj_sq]

lemma piMinus_herm (d : ℕ) : (piMinus d)ᴴ = piMinus d := by
  ext p p'
  rw [Matrix.conjTranspose_apply]
  simp only [piMinus_apply]
  rw [← Matrix.conjTranspose_apply, antiProj_herm]

variable {D : ℕ}

def enc {d : ℕ} (h : d * d ≤ D) (a : Fin d × Fin d) : Fin D :=
  ⟨a.1.val * d + a.2.val, by
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    have : a.1.val * d + a.2.val < (a.1.val + 1) * d := by nlinarith
    have : (a.1.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d h1
    omega⟩

lemma embedIdx_enc {d : ℕ} (h : d * d ≤ D) (a : Fin d × Fin d) :
    embedIdx d D (enc h a) = some a := by
  have h1 := a.1.isLt
  have h2 := a.2.isLt
  have hd : 0 < d := by omega
  unfold embedIdx
  have hlt : (enc h a : ℕ) < d * d := by
    show a.1.val * d + a.2.val < d * d
    have : a.1.val * d + a.2.val < (a.1.val + 1) * d := by nlinarith
    have : (a.1.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d h1
    omega
  rw [dif_pos hlt]
  congr 1
  ext
  · show (a.1.val * d + a.2.val) / d = a.1.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h2, zero_add]
  · show (a.1.val * d + a.2.val) % d = a.2.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

lemma embedIdx_some {d : ℕ} (h : d * d ≤ D) (i : Fin D) (a : Fin d × Fin d)
    (hi : embedIdx d D i = some a) : i = enc h a := by
  unfold embedIdx at hi
  split_ifs at hi with hlt
  simp only [Option.some.injEq] at hi
  subst hi
  ext
  show (i : ℕ) = (i : ℕ) / d * d + (i : ℕ) % d
  rw [Nat.div_add_mod']

lemma enc_inj {d : ℕ} (h : d * d ≤ D) : Function.Injective (enc (D := D) h) := by
  intro a b hab
  have := embedIdx_enc h a
  rw [hab, embedIdx_enc h b] at this
  exact (Option.some.inj this).symm

lemma sum_embed {M : Type*} [AddCommMonoid M] {d : ℕ} (h : d * d ≤ D) (F : Fin D → M)
    (hF : ∀ i, embedIdx d D i = none → F i = 0) :
    ∑ i, F i = ∑ a, F (enc h a) := by
  rw [← Finset.sum_image (fun a _ b _ hab => enc_inj h hab)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hF
  cases he : embedIdx d D i with
  | none => rfl
  | some a =>
    exfalso; apply hi
    rw [embedIdx_some h i a he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)


lemma padOp_enc {d : ℕ} (h : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (a1 a2 b1 b2 : Fin d × Fin d) :
    padOp d D X (enc h a1, enc h a2) (enc h b1, enc h b2) = X (a1, a2) (b1, b2) := by
  simp [padOp, embedIdx_enc]

lemma padOp_none_right {d : ℕ}
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (x y : Fin D × Fin D) (hy : embedIdx d D y.1 = none ∨ embedIdx d D y.2 = none) :
    padOp d D X x y = 0 := by
  unfold padOp
  rcases hy with hy | hy
  · rw [hy]
    split <;> simp_all
  · rw [hy]
    split <;> simp_all

lemma padOp_none_left {d : ℕ}
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (x y : Fin D × Fin D) (hx : embedIdx d D x.1 = none ∨ embedIdx d D x.2 = none) :
    padOp d D X x y = 0 := by
  unfold padOp
  rcases hx with hx | hx
  · rw [hx]
  · rw [hx]
    split <;> simp_all


lemma enc_cases {d : ℕ} (h : d * d ≤ D) (x : Fin D × Fin D) :
    (∃ a1 a2 : Fin d × Fin d, x = (enc h a1, enc h a2)) ∨
      (embedIdx d D x.1 = none ∨ embedIdx d D x.2 = none) := by
  cases h1 : embedIdx d D x.1 with
  | none => exact Or.inr (Or.inl rfl)
  | some a1 =>
    cases h2 : embedIdx d D x.2 with
    | none => exact Or.inr (Or.inr rfl)
    | some a2 =>
      left
      refine ⟨a1, a2, ?_⟩
      rw [← embedIdx_some h x.1 a1 h1, ← embedIdx_some h x.2 a2 h2]

lemma padOp_mul {d : ℕ} (h : d * d ≤ D) (X Y : Matrix (Ix d) (Ix d) ℂ) :
    padOp d D X * padOp d D Y = padOp d D (X * Y) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hz : ∀ i : Fin D, embedIdx d D i = none →
      ∑ j : Fin D, padOp d D X x (i, j) * padOp d D Y (i, j) y = 0 := by
    intro i hi
    apply Finset.sum_eq_zero
    intro j _
    rw [padOp_none_right X x _ (Or.inl hi), zero_mul]
  rw [sum_embed h _ hz]
  have hz2 : ∀ b1 : Fin d × Fin d, ∀ j : Fin D, embedIdx d D j = none →
      padOp d D X x (enc h b1, j) * padOp d D Y (enc h b1, j) y = 0 := by
    intro b1 j hj
    rw [padOp_none_right X x _ (Or.inr hj), zero_mul]
  simp_rw [fun b1 => sum_embed h _ (hz2 b1)]
  rcases enc_cases h x with ⟨a1, a2, rfl⟩ | hx
  · rcases enc_cases h y with ⟨b1, b2, rfl⟩ | hy
    · simp only [padOp_enc]
      rw [Matrix.mul_apply]
      exact (Fintype.sum_prod_type (fun q : Ix d => X (a1, a2) q * Y q (b1, b2))).symm
    · rw [padOp_none_right _ _ _ hy]
      apply Finset.sum_eq_zero; intro c1 _
      apply Finset.sum_eq_zero; intro c2 _
      rw [padOp_none_right Y _ _ hy, mul_zero]
  · rw [padOp_none_left _ _ _ hx]
    apply Finset.sum_eq_zero; intro c1 _
    apply Finset.sum_eq_zero; intro c2 _
    rw [padOp_none_left X _ _ hx, zero_mul]

lemma padOp_conj {d : ℕ} (h : d * d ≤ D) (X : Matrix (Ix d) (Ix d) ℂ) :
    (padOp d D X)ᴴ = padOp d D Xᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  rcases enc_cases h x with ⟨a1, a2, rfl⟩ | hx
  · rcases enc_cases h y with ⟨b1, b2, rfl⟩ | hy
    · simp only [padOp_enc, Matrix.conjTranspose_apply]
    · rw [padOp_none_left _ _ _ hy, padOp_none_right _ _ _ hy, star_zero]
  · rw [padOp_none_right _ _ _ hx, padOp_none_left _ _ _ hx, star_zero]

/-- A Hermitian idempotent. -/
def IsProj {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : Prop := Pᴴ = P ∧ P * P = P

lemma isProj_padOp_piMinus {d : ℕ} (h : d * d ≤ D) : IsProj (padOp d D (piMinus d)) :=
  ⟨by rw [padOp_conj h, piMinus_herm], by rw [padOp_mul h, piMinus_sq]⟩

lemma isProj_luConj (U V : Matrix (Fin D) (Fin D) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hX : IsProj X) : IsProj (luConj U V X) := by
  have hK : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    have hU' : Uᴴ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.1 hU
      rwa [Matrix.star_eq_conjTranspose] at this
    have hV' : Vᴴ * V = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.1 hV
      rwa [Matrix.star_eq_conjTranspose] at this
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU', hV',
      Matrix.one_kronecker_one]
  unfold luConj
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.1, Matrix.mul_assoc]
  · calc (U ⊗ₖ V) * X * (U ⊗ₖ V)ᴴ * ((U ⊗ₖ V) * X * (U ⊗ₖ V)ᴴ)
        = (U ⊗ₖ V) * X * ((U ⊗ₖ V)ᴴ * (U ⊗ₖ V)) * X * (U ⊗ₖ V)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U ⊗ₖ V) * X * (U ⊗ₖ V)ᴴ := by
          rw [hK, Matrix.mul_one, Matrix.mul_assoc _ X X, hX.2]

lemma isProj_prodProj (ψ ϕ : Fin D → ℂ) (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ) :
    IsProj (prodProj ψ ϕ) := by
  constructor
  · ext x y
    simp only [Matrix.conjTranspose_apply, prodProj, star_mul', star_star]
    ring
  · ext x y
    simp only [Matrix.mul_apply, prodProj]
    have hs : ∑ z : Fin D × Fin D, star (ψ z.1) * ψ z.1 * (star (ϕ z.2) * ϕ z.2) = 1 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i : Fin D, star (ψ i) * ψ i = ((Complex.normSq (ψ i) : ℝ) : ℂ) := by
        intro i
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
      have h2 : ∀ i : Fin D, star (ϕ i) * ϕ i = ((Complex.normSq (ϕ i) : ℝ) : ℂ) := by
        intro i
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
      simp_rw [h1, h2, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_sum]
      unfold IsUnitVec at hψ hϕ
      rw [hψ, hϕ]
      simp
    calc ∑ z : Fin D × Fin D, ψ x.1 * star (ψ z.1) * (ϕ x.2 * star (ϕ z.2)) *
          (ψ z.1 * star (ψ y.1) * (ϕ z.2 * star (ϕ y.2)))
        = (ψ x.1 * star (ψ y.1) * (ϕ x.2 * star (ϕ y.2))) *
            ∑ z : Fin D × Fin D, star (ψ z.1) * ψ z.1 * (star (ϕ z.2) * ϕ z.2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
      _ = ψ x.1 * star (ψ y.1) * (ϕ x.2 * star (ϕ y.2)) := by rw [hs, mul_one]

lemma oracleU_unitary (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (hP : IsProj P) :
    (oracleU P)ᴴ * oracleU P = 1 := by
  have hQ : (1 - (2 : ℂ) • P)ᴴ = 1 - (2 : ℂ) • P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hP.1]
    norm_num
  have hQ2 : (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, hP.2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h00 : (Matrix.single false false (1 : ℂ))ᴴ = Matrix.single false false (1 : ℂ) := by
    rw [Matrix.conjTranspose_single, star_one]
  have h11 : (Matrix.single true true (1 : ℂ))ᴴ = Matrix.single true true (1 : ℂ) := by
    rw [Matrix.conjTranspose_single, star_one]
  have hsum : Matrix.single false false (1 : ℂ) + Matrix.single true true (1 : ℂ) = 1 := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.single_apply, Matrix.one_apply]
  unfold oracleU
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, h00,
    h11, hQ, Matrix.conjTranspose_one]
  have e1 : Matrix.single false false (1 : ℂ) * Matrix.single true true (1 : ℂ) = 0 := by
    ext a b; simp [Matrix.mul_apply, Matrix.single_apply]
  have e2 : Matrix.single true true (1 : ℂ) * Matrix.single false false (1 : ℂ) = 0 := by
    ext a b; simp [Matrix.mul_apply, Matrix.single_apply]
  have e3 : Matrix.single false false (1 : ℂ) * Matrix.single false false (1 : ℂ) =
      Matrix.single false false (1 : ℂ) := by rw [Matrix.single_mul_single_same, mul_one]
  have e4 : Matrix.single true true (1 : ℂ) * Matrix.single true true (1 : ℂ) =
      Matrix.single true true (1 : ℂ) := by rw [Matrix.single_mul_single_same, mul_one]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    e1, e2, e3, e4, Matrix.zero_kronecker, Matrix.zero_kronecker, hQ2, Matrix.one_mul]
  rw [add_zero, zero_add, ← Matrix.add_kronecker, hsum, Matrix.one_kronecker_one]


section TD
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Re tr(A B) ≥ 0` for positive semidefinite `A`, `B`. -/
lemma trace_mul_psd_nonneg (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have hB0 : 0 ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  set S := CFC.sqrt B with hS
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg B
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp hS0).1
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB0
  have h : (A * B).trace = (Sᴴ * A * S).trace := by
    rw [← hSS, hSh, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h]
  have := (hA.conjTranspose_mul_mul_same S).trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

lemma traceNorm_herm (Δ : Matrix ι ι ℂ) (hΔ : Δ.IsHermitian) :
    WildeQIT.traceNorm Δ = (cfc (fun x : ℝ => |x|) Δ).trace.re := by
  unfold WildeQIT.traceNorm
  have hsa : IsSelfAdjoint Δ := hΔ
  have h0 : 0 ≤ cfc (fun x : ℝ => |x|) Δ := cfc_nonneg (fun x _ => abs_nonneg x)
  have hsq : cfc (fun x : ℝ => |x|) Δ * cfc (fun x : ℝ => |x|) Δ = Δᴴ * Δ := by
    rw [← cfc_mul (fun x : ℝ => |x|) (fun x : ℝ => |x|) Δ]
    have e : (fun x : ℝ => |x| * |x|) = fun x => x * x := by
      funext x
      exact abs_mul_abs_self x
    rw [e, cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) Δ, cfc_id' ℝ Δ, hΔ.eq]
  rw [← hsq, CFC.sqrt_mul_self _ h0]

/-- `Re tr(M Δ) ≤ ½‖Δ‖₁` for `0 ≤ M ≤ 𝟙` and a traceless Hermitian `Δ`. -/
lemma re_trace_le_half (M Δ : Matrix ι ι ℂ) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hΔ : Δ.IsHermitian) (htr : Δ.trace = 0) :
    (M * Δ).trace.re ≤ WildeQIT.traceNorm Δ / 2 := by
  have hsa : IsSelfAdjoint Δ := hΔ
  set Pp := cfc (fun x : ℝ => (|x| + x) / 2) Δ with hPp_def
  set Pm := cfc (fun x : ℝ => (|x| - x) / 2) Δ with hPm_def
  have hPp : Pp.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (cfc_nonneg (fun x _ => by have := neg_abs_le x; linarith))
  have hPm : Pm.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (cfc_nonneg (fun x _ => by have := le_abs_self x; linarith))
  have hdecomp : Δ = Pp - Pm := by
    rw [hPp_def, hPm_def, ← cfc_sub (a := Δ) (f := fun x : ℝ => (|x| + x) / 2) (g := fun x : ℝ => (|x| - x) / 2)]
    have e : (fun x : ℝ => (|x| + x) / 2 - (|x| - x) / 2) = fun x => x := by
      funext x
      ring
    rw [e, cfc_id' ℝ Δ]
  have habs : cfc (fun x : ℝ => |x|) Δ = Pp + Pm := by
    rw [hPp_def, hPm_def, ← cfc_add (a := Δ) (fun x : ℝ => (|x| + x) / 2) (fun x : ℝ => (|x| - x) / 2)
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))]
    congr 1
    funext x
    ring
  have htrP : Pp.trace = Pm.trace := by
    have h := congrArg Matrix.trace hdecomp
    rw [Matrix.trace_sub, htr] at h
    exact (sub_eq_zero.mp h.symm)
  rw [traceNorm_herm Δ hΔ, habs, Matrix.trace_add, ← htrP]
  have h1 : 0 ≤ (M * Pm).trace.re := trace_mul_psd_nonneg M Pm hM hPm
  have h2 : 0 ≤ ((1 - M) * Pp).trace.re := trace_mul_psd_nonneg (1 - M) Pp hM1 hPp
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h2
  rw [hdecomp, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [Complex.add_re]
  linarith

lemma traceNorm_neg (Δ : Matrix ι ι ℂ) : WildeQIT.traceNorm (-Δ) = WildeQIT.traceNorm Δ := by
  unfold WildeQIT.traceNorm
  rw [Matrix.conjTranspose_neg, neg_mul_neg]

/-- Acceptance probabilities of states at trace distance `τ` differ by at most `τ`. -/
lemma accept_diff_le (M X Y : Matrix ι ι ℂ) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (htr : X.trace = Y.trace) :
    (M * X).trace.re - (M * Y).trace.re ≤ QMA2QuantumSep.traceDist X Y ∧
      (M * Y).trace.re - (M * X).trace.re ≤ QMA2QuantumSep.traceDist X Y := by
  unfold QMA2QuantumSep.traceDist
  have hXY : (X - Y).IsHermitian := hX.sub hY
  have htr0 : (X - Y).trace = 0 := by rw [Matrix.trace_sub, htr, sub_self]
  have h1 := re_trace_le_half M (X - Y) hM hM1 hXY htr0
  have hYX : (Y - X).IsHermitian := hY.sub hX
  have htr1 : (Y - X).trace = 0 := by rw [Matrix.trace_sub, htr, sub_self]
  have h2 := re_trace_le_half M (Y - X) hM hM1 hYX htr1
  rw [show Y - X = -(X - Y) by abel, traceNorm_neg] at h2
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h1
  rw [show -(X - Y) = Y - X by abel, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h2
  constructor <;> linarith


end TD

/-! ### Verifier facts -/

section Verifier

variable {Wit : Type} [Fintype Wit] [DecidableEq Wit] {q : ℕ}

lemma oracleExt_unitary (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hP : IsProj P) : (A.oracleExt P)ᴴ * A.oracleExt P = 1 := by
  unfold QVerifier.oracleExt
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    oracleU_unitary P hP, Matrix.one_mul, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one]

lemma V_unitary' (A : QVerifier Wit D q) (i : ℕ) : (A.V i)ᴴ * A.V i = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.1 (A.V_unitary i)
  rwa [Matrix.star_eq_conjTranspose] at this

lemma evolTo_unitary (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hP : IsProj P) (k : ℕ) : (A.evolTo P k)ᴴ * A.evolTo P k = 1 := by
  induction k with
  | zero => exact V_unitary' A 0
  | succ k ih =>
    show (A.V (k + 1) * A.oracleExt P * A.evolTo P k)ᴴ * (A.V (k + 1) * A.oracleExt P * A.evolTo P k) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (A.evolTo P k)ᴴ * ((A.oracleExt P)ᴴ * (A.V (k + 1))ᴴ) * (A.V (k + 1) * A.oracleExt P * A.evolTo P k)
        = (A.evolTo P k)ᴴ * ((A.oracleExt P)ᴴ * ((A.V (k + 1))ᴴ * A.V (k + 1)) * A.oracleExt P) *
            A.evolTo P k := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [V_unitary', Matrix.mul_one, oracleExt_unitary A P hP, Matrix.mul_one, ih]

/-- The trace against `ρ ⊗ |w₀⟩⟨w₀|` only sees the `w₀`-block. -/
lemma trace_mul_kron_single {W' : Type} [Fintype W'] [DecidableEq W']
    (Z : Matrix (Wit × W') (Wit × W') ℂ) (ρ : Matrix Wit Wit ℂ) (w₀ : W') :
    (Z * (ρ ⊗ₖ Matrix.single w₀ w₀ (1 : ℂ))).trace =
      ((Matrix.of fun a b => Z (a, w₀) (b, w₀)) * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single w₀]
  · apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single w₀]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro w' _
    simp [Ne.symm hw]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma acceptProb_eq (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (ρ : Matrix Wit Wit ℂ) : A.acceptProb P ρ = (A.acceptOp P * ρ).trace.re := by
  unfold QVerifier.acceptProb
  have h : (A.acc * A.evol P * (ρ ⊗ₖ Matrix.single A.init A.init (1 : ℂ)) * (A.evol P)ᴴ).trace =
      ((A.evol P)ᴴ * A.acc * A.evol P * (ρ ⊗ₖ Matrix.single A.init A.init (1 : ℂ))).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h, trace_mul_kron_single]
  rfl

lemma acceptOp_bounds (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hP : IsProj P) : (A.acceptOp P).PosSemidef ∧ (1 - A.acceptOp P).PosSemidef := by
  have hU := evolTo_unitary A P hP q
  have hacc := A.acc_proj
  set E := A.evol P with hE
  have hEu : Eᴴ * E = 1 := hU
  set f : Wit → Wit × Work D A.W := fun a => (a, A.init) with hf
  have hfi : Function.Injective f := fun a b h => (Prod.mk.inj h).1
  have hop : A.acceptOp P = (Eᴴ * A.acc * E).submatrix f f := rfl
  have hZ : (Eᴴ * A.acc * E).PosSemidef := by
    have e : Eᴴ * A.acc * E = (A.acc * E)ᴴ * (A.acc * E) := by
      rw [Matrix.conjTranspose_mul, hacc.1.eq]
      calc Eᴴ * A.acc * E = Eᴴ * (A.acc * A.acc) * E := by rw [hacc.2]
        _ = Eᴴ * A.acc * (A.acc * E) := by simp only [Matrix.mul_assoc]
    rw [e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hZ1 : (1 - Eᴴ * A.acc * E).PosSemidef := by
    have e : 1 - Eᴴ * A.acc * E = ((1 - A.acc) * E)ᴴ * ((1 - A.acc) * E) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hacc.1.eq]
      have hpp : (1 - A.acc) * (1 - A.acc) = 1 - A.acc := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hacc.2]
        abel
      calc 1 - Eᴴ * A.acc * E = Eᴴ * (1 - A.acc) * E := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hEu]
        _ = Eᴴ * ((1 - A.acc) * (1 - A.acc)) * E := by rw [hpp]
        _ = Eᴴ * (1 - A.acc) * ((1 - A.acc) * E) := by simp only [Matrix.mul_assoc]
    rw [e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  refine ⟨?_, ?_⟩
  · rw [hop]
    exact hZ.submatrix f
  · have e : 1 - A.acceptOp P = (1 - Eᴴ * A.acc * E).submatrix f f := by
      rw [hop]
      ext a b
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, hf, Prod.mk.injEq,
        and_true]
    rw [e]
    exact hZ1.submatrix f

end Verifier


/-! ### The Stinespring dilation of the disentangler -/

section Dilation

variable {D' m t : ℕ}

abbrev Kp (D' m : ℕ) := (Fin D' × Fin D') × (Fin m → Bool)
abbrev Rg (D' m W₂ : ℕ) := Kp D' m × ((Fin D' × Fin D') × Fin (W₂ + 1))
abbrev Et (D D' m W₂ : ℕ) := ((Fin m → Bool) × Kp D' m) × ((Fin D' × Fin D') × Work D W₂)

noncomputable def Wd (D' m W₂ : ℕ) : ℕ := Fintype.card (Rg D' m W₂) - 1

instance instDecEqKp : DecidableEq (Kp D' m) :=
  @instDecidableEqProd _ _ inferInstance inferInstance

instance instDecEqLeft : DecidableEq ((Fin m → Bool) × Kp D' m) :=
  @instDecidableEqProd _ _ inferInstance instDecEqKp

instance instDecEqRight {W₂ : ℕ} : DecidableEq ((Fin D' × Fin D') × Work D W₂) :=
  @instDecidableEqProd _ _ inferInstance inferInstance

instance instDecEqEt {W₂ : ℕ} : DecidableEq (Et D D' m W₂) :=
  @instDecidableEqProd _ _ instDecEqLeft instDecEqRight

variable {W₂ : ℕ}

lemma card_Rg (hD' : 0 < D') : Wd D' m W₂ + 1 = Fintype.card (Rg D' m W₂) := by
  have : 0 < Fintype.card (Rg D' m W₂) :=
    Fintype.card_pos_iff.mpr ⟨(((⟨0, hD'⟩, ⟨0, hD'⟩), fun _ => false), ((⟨0, hD'⟩, ⟨0, hD'⟩), 0))⟩
  unfold Wd
  omega

noncomputable def eF (hD' : 0 < D') : Fin (Wd D' m W₂ + 1) ≃ Rg D' m W₂ :=
  (finCongr (card_Rg hD')).trans (Fintype.equivFin _).symm

noncomputable def eE (hD' : 0 < D') :
    ((Fin m → Bool) × Work D (Wd D' m W₂)) ≃ Et D D' m W₂ where
  toFun p := ((p.1, (eF hD' p.2.2).1), ((eF hD' p.2.2).2.1, (p.2.1, (eF hD' p.2.2).2.2)))
  invFun q := (q.1.1, (q.2.2.1, (eF hD').symm (q.1.2, (q.2.1, q.2.2.2))))
  left_inv p := by simp
  right_inv q := by simp

noncomputable def lift (hD' : 0 < D')
    (X : Matrix ((Fin D' × Fin D') × Work D W₂) ((Fin D' × Fin D') × Work D W₂) ℂ) :
    Matrix ((Fin m → Bool) × Work D (Wd D' m W₂)) ((Fin m → Bool) × Work D (Wd D' m W₂)) ℂ :=
  ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) ⊗ₖ X).submatrix
    (eE hD') (eE hD')

lemma lift_mul (hD' : 0 < D')
    (X Y : Matrix ((Fin D' × Fin D') × Work D W₂) ((Fin D' × Fin D') × Work D W₂) ℂ) :
    lift (m := m) hD' (X * Y) = lift hD' X * lift hD' Y := by
  unfold lift
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

lemma lift_conj (hD' : 0 < D')
    (X : Matrix ((Fin D' × Fin D') × Work D W₂) ((Fin D' × Fin D') × Work D W₂) ℂ) :
    (lift (m := m) hD' X)ᴴ = lift hD' Xᴴ := by
  unfold lift
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma lift_one (hD' : 0 < D') :
    lift (m := m) (D := D) (W₂ := W₂) hD' 1 = 1 := by
  unfold lift
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma lift_unitary (hD' : 0 < D')
    (X : Matrix ((Fin D' × Fin D') × Work D W₂) ((Fin D' × Fin D') × Work D W₂) ℂ)
    (hX : X ∈ Matrix.unitaryGroup _ ℂ) : lift (m := m) hD' X ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, lift_conj, ← lift_mul]
  have := Matrix.mem_unitaryGroup_iff'.1 hX
  rw [Matrix.star_eq_conjTranspose] at this
  rw [this, lift_one]

variable (K : Kp D' m → Matrix (Fin D' × Fin D') (Fin m → Bool) ℂ)

/-- The columns of the dilation: `ṽ_x = Σ_k |x₀, k⟩ ⊗ K_k|x⟩ ⊗ |w₂⟩`. -/
noncomputable def vt (x₀ : Fin m → Bool) (w₂ : Work D W₂) (x : Fin m → Bool) :
    Et D D' m W₂ → ℂ :=
  fun j => if j.1.1 = x₀ ∧ j.2.2 = w₂ then K j.1.2 j.2.1 x else 0

lemma sum_slice (x₀ : Fin m → Bool) (w₂ : Work D W₂) (F : Kp D' m → (Fin D' × Fin D') → ℂ) :
    ∑ j : Et D D' m W₂, (if j.1.1 = x₀ ∧ j.2.2 = w₂ then F j.1.2 j.2.1 else 0) =
      ∑ k : Kp D' m, ∑ y : Fin D' × Fin D', F k y := by
  rw [← Fintype.sum_prod_type' (fun k y => F k y)]
  symm
  refine Fintype.sum_of_injective
    (fun p : Kp D' m × (Fin D' × Fin D') => (((x₀, p.1), (p.2, w₂)) : Et D D' m W₂)) ?_ _ _ ?_ ?_
  · intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2.1
  · intro j hj
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hj ⟨(j.1.2, j.2.1), Prod.ext (Prod.ext h1.symm rfl) (Prod.ext rfl h2.symm)⟩
  · intro p
    simp

lemma vt_inner (hTP : ∀ a b, ∑ k, ∑ y, star (K k y a) * K k y b = if a = b then 1 else 0)
    (x₀ : Fin m → Bool) (w₂ : Work D W₂) (x x' : Fin m → Bool) :
    ∑ j : Et D D' m W₂, star (vt K x₀ w₂ x j) * vt K x₀ w₂ x' j = if x = x' then 1 else 0 := by
  have h : ∀ j : Et D D' m W₂, star (vt K x₀ w₂ x j) * vt K x₀ w₂ x' j =
      if j.1.1 = x₀ ∧ j.2.2 = w₂ then star (K j.1.2 j.2.1 x) * K j.1.2 j.2.1 x' else 0 := by
    intro j
    unfold vt
    split_ifs <;> simp
  simp_rw [h]
  exact (sum_slice x₀ w₂ (fun k y => star (K k y x) * K k y x')).trans (hTP x x')

lemma exists_dilation (hTP : ∀ a b, ∑ k, ∑ y, star (K k y a) * K k y b = if a = b then 1 else 0)
    (x₀ : Fin m → Bool) (k₀ : Kp D' m) (y₀ : Fin D' × Fin D') (w₂ : Work D W₂) :
    ∃ U : Matrix (Et D D' m W₂) (Et D D' m W₂) ℂ, U ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ x j, U j ((x, k₀), (y₀, w₂)) = vt K x₀ w₂ x j := by
  let v : Et D D' m W₂ → EuclideanSpace ℂ (Et D D' m W₂) :=
    fun i => WithLp.toLp 2 (vt K x₀ w₂ i.1.1)
  let s : Set (Et D D' m W₂) :=
    Set.range (fun x : Fin m → Bool => (((x, k₀), (y₀, w₂)) : Et D D' m W₂))
  have hon : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, x, rfl⟩ ⟨j, x', rfl⟩
    have e2 := vt_inner K hTP x₀ w₂ x x'
    simp only [Set.domRestrict, v, EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply,
      Subtype.mk.injEq, Prod.mk.injEq, and_true]
    by_cases hxx : x = x'
    · subst hxx
      rw [if_pos rfl]
      rw [if_pos rfl] at e2
      rw [← e2]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [if_neg]
      · rw [if_neg hxx] at e2
        rw [← e2]
        apply Finset.sum_congr rfl
        intro j _
        ring
      · intro h
        apply hxx
        have := congrArg Subtype.val h
        simpa using this
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by rw [finrank_euclideanSpace])
  refine ⟨Matrix.of fun j i => WithLp.ofLp (b i) j, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have h := (orthonormal_iff_ite.mp b.orthonormal) i i'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [dotProduct, Pi.star_apply] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro x j
    simp only [Matrix.of_apply]
    rw [hb _ (Set.mem_range_self x)]

/-- The single-witness verifier: apply the dilation, then run `A₂` on its registers. -/
noncomputable def mkA (hD' : 0 < D') (A₂ : QVerifier (Fin D' × Fin D') D t)
    (U : Matrix (Et D D' m A₂.W) (Et D D' m A₂.W) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (k₀ : Kp D' m) (y₀ : Fin D' × Fin D') : QVerifier (Fin m → Bool) D t where
  W := Wd D' m A₂.W
  init := (A₂.init.1, (eF hD').symm (k₀, (y₀, A₂.init.2)))
  V := fun i => if i = 0 then lift hD' (A₂.V 0) * U.submatrix (eE hD') (eE hD')
    else lift hD' (A₂.V i)
  V_unitary := by
    intro i
    by_cases hi : i = 0
    · simp only [hi, if_true]
      refine Submonoid.mul_mem _ (lift_unitary hD' _ (A₂.V_unitary 0)) ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv]
      have := Matrix.mem_unitaryGroup_iff'.1 hU
      rw [Matrix.star_eq_conjTranspose] at this
      rw [this, Matrix.submatrix_one_equiv]
    · simp only [hi, if_false]
      exact lift_unitary hD' _ (A₂.V_unitary i)
  acc := lift hD' A₂.acc
  acc_proj := by
    refine ⟨?_, ?_⟩
    · show (lift hD' A₂.acc)ᴴ = lift hD' A₂.acc
      rw [lift_conj, A₂.acc_proj.1.eq]
    · rw [← lift_mul, A₂.acc_proj.2]

variable (hD' : 0 < D') (A₂ : QVerifier (Fin D' × Fin D') D t)
  (U : Matrix (Et D D' m A₂.W) (Et D D' m A₂.W) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
  (k₀ : Kp D' m) (y₀ : Fin D' × Fin D')

lemma lift_oracle {W₂ : ℕ} (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    lift (m := m) hD' ((1 : Matrix (Fin D' × Fin D') (Fin D' × Fin D') ℂ) ⊗ₖ
      (oracleU P ⊗ₖ (1 : Matrix (Fin (W₂ + 1)) (Fin (W₂ + 1)) ℂ))) =
      (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ
        (oracleU P ⊗ₖ (1 : Matrix (Fin (Wd D' m W₂ + 1)) (Fin (Wd D' m W₂ + 1)) ℂ)) := by
  ext ⟨x, o, f⟩ ⟨x', o', f'⟩
  have hk : f = f' ↔ ((eF hD' f).1 = (eF hD' f').1 ∧
      (eF hD' f).2.1 = (eF hD' f').2.1 ∧ (eF hD' f).2.2 = (eF hD' f').2.2) := by
    rw [← (eF hD').injective.eq_iff]
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      exact Prod.ext h1 (Prod.ext h2 h3)
  simp only [lift, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, eE, Equiv.coe_fn_mk,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hf : f = f'
  · subst hf
    simp
  · have hn : ¬((eF hD' f).1 = (eF hD' f').1 ∧ (eF hD' f).2.1 = (eF hD' f').2.1 ∧
        (eF hD' f).2.2 = (eF hD' f').2.2) := fun h => hf (hk.mpr h)
    rw [if_neg hf, mul_zero, mul_zero]
    by_cases h1 : (eF hD' f).1 = (eF hD' f').1
    · by_cases h2 : (eF hD' f).2.1 = (eF hD' f').2.1
      · have h3 : ¬ (eF hD' f).2.2 = (eF hD' f').2.2 := fun h3 => hn ⟨h1, h2, h3⟩
        simp [h3]
      · simp [h2]
    · simp [h1]

lemma mkA_oracleExt (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (mkA hD' A₂ U hU k₀ y₀).oracleExt P = lift hD' (A₂.oracleExt P) := by
  unfold QVerifier.oracleExt
  exact (lift_oracle hD' P).symm

lemma mkA_evolTo (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (k : ℕ) :
    (mkA hD' A₂ U hU k₀ y₀).evolTo P k =
      lift hD' (A₂.evolTo P k) * U.submatrix (eE hD') (eE hD') := by
  induction k with
  | zero =>
    show (mkA hD' A₂ U hU k₀ y₀).V 0 = _
    simp only [mkA, if_true]
    rfl
  | succ k ih =>
    show (mkA hD' A₂ U hU k₀ y₀).V (k + 1) * (mkA hD' A₂ U hU k₀ y₀).oracleExt P *
      (mkA hD' A₂ U hU k₀ y₀).evolTo P k = _
    rw [ih, mkA_oracleExt]
    have hV : (mkA hD' A₂ U hU k₀ y₀).V (k + 1) = lift hD' (A₂.V (k + 1)) := by
      simp only [mkA]
      rfl
    rw [hV]
    show _ = lift hD' (A₂.V (k + 1) * A₂.oracleExt P * A₂.evolTo P k) * _
    rw [lift_mul, lift_mul]
    simp only [Matrix.mul_assoc]
    exact Matrix.mul_assoc _ _ _

lemma eE_init (x : Fin m → Bool) :
    eE hD' (x, (mkA hD' A₂ U hU k₀ y₀).init) = ((x, k₀), (y₀, A₂.init)) := by
  simp [eE, mkA]


lemma slice_quad (x₀ : Fin m → Bool) {W₂ : ℕ} (w₂ : Work D W₂)
    (Z : Matrix ((Fin D' × Fin D') × Work D W₂) ((Fin D' × Fin D') × Work D W₂) ℂ)
    (a b : Fin m → Bool) :
    ∑ j : Et D D' m W₂, (∑ i : Et D D' m W₂, star (vt K x₀ w₂ a i) *
        ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) ⊗ₖ Z) i j) *
        vt K x₀ w₂ b j =
      ∑ k, ∑ y', (∑ y, star (K k y a) * Z (y, w₂) (y', w₂)) * K k y' b := by
  have h1 : ∀ j : Et D D' m W₂, ∑ i : Et D D' m W₂, star (vt K x₀ w₂ a i) *
      ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) ⊗ₖ Z) i j =
      ∑ k, ∑ y, star (K k y a) *
        ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) (x₀, k) j.1 *
          Z (y, w₂) j.2) := by
    intro j
    have e : ∀ i : Et D D' m W₂, star (vt K x₀ w₂ a i) *
        ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) ⊗ₖ Z) i j =
        if i.1.1 = x₀ ∧ i.2.2 = w₂ then star (K i.1.2 i.2.1 a) *
          ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) (x₀, i.1.2) j.1 *
            Z (i.2.1, w₂) j.2) else 0 := by
      rintro ⟨⟨a1, k⟩, ⟨y, w⟩⟩
      unfold vt
      dsimp only
      by_cases h : a1 = x₀ ∧ w = w₂
      · obtain ⟨rfl, rfl⟩ := h
        simp [Matrix.kroneckerMap_apply]
      · rw [if_neg h, if_neg h, star_zero, zero_mul]
    simp_rw [e]
    exact sum_slice x₀ w₂ (fun k y => star (K k y a) *
      ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) (x₀, k) j.1 *
        Z (y, w₂) j.2))
  simp_rw [h1]
  have e2 : ∀ j : Et D D' m W₂, (∑ k, ∑ y, star (K k y a) *
      ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) (x₀, k) j.1 *
        Z (y, w₂) j.2)) * vt K x₀ w₂ b j =
      if j.1.1 = x₀ ∧ j.2.2 = w₂ then
        (∑ y, star (K j.1.2 y a) * Z (y, w₂) (j.2.1, w₂)) * K j.1.2 j.2.1 b else 0 := by
    rintro ⟨⟨a1, k'⟩, ⟨y', w'⟩⟩
    unfold vt
    dsimp only
    by_cases h : a1 = x₀ ∧ w' = w₂
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
      congr 1
      rw [Finset.sum_eq_single k']
      · simp [Matrix.one_apply]
      · intro k _ hk
        apply Finset.sum_eq_zero
        intro y _
        simp [Matrix.one_apply, hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg h, if_neg h, mul_zero]
  simp_rw [e2]
  exact sum_slice x₀ w₂ (fun k y' => (∑ y, star (K k y a) * Z (y, w₂) (y', w₂)) * K k y' b)

lemma mkA_acceptOp (x₀ : Fin m → Bool)
    (hcol : ∀ x j, U j ((x, k₀), (y₀, A₂.init)) = vt K x₀ A₂.init x j)
    (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (mkA hD' A₂ U hU k₀ y₀).acceptOp P =
      ∑ k, ((K k)ᴴ * A₂.acceptOp P * K k : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
  have hev : (mkA hD' A₂ U hU k₀ y₀).evol P =
      lift hD' (A₂.evol P) * U.submatrix (eE hD') (eE hD') := mkA_evolTo hD' A₂ U hU k₀ y₀ P t
  have hmat : ((mkA hD' A₂ U hU k₀ y₀).evol P)ᴴ * (mkA hD' A₂ U hU k₀ y₀).acc *
      (mkA hD' A₂ U hU k₀ y₀).evol P =
      (Uᴴ * ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) ⊗ₖ
        ((A₂.evol P)ᴴ * A₂.acc * A₂.evol P)) * U).submatrix (eE hD') (eE hD') := by
    rw [hev]
    have key : (lift (m := m) hD' (A₂.evol P) * U.submatrix (eE hD') (eE hD'))ᴴ * lift hD' A₂.acc *
        (lift hD' (A₂.evol P) * U.submatrix (eE hD') (eE hD')) =
        (Uᴴ * ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) ⊗ₖ
          ((A₂.evol P)ᴴ * A₂.acc * A₂.evol P)) * U).submatrix (eE hD') (eE hD') := by
      calc (lift (m := m) hD' (A₂.evol P) * U.submatrix (eE hD') (eE hD'))ᴴ * lift hD' A₂.acc *
            (lift hD' (A₂.evol P) * U.submatrix (eE hD') (eE hD'))
          = (U.submatrix (eE hD') (eE hD'))ᴴ * (lift hD' (A₂.evol P)ᴴ * lift hD' A₂.acc *
              lift hD' (A₂.evol P)) * U.submatrix (eE hD') (eE hD') := by
            rw [Matrix.conjTranspose_mul, lift_conj]
            simp only [Matrix.mul_assoc]
        _ = (U.submatrix (eE hD') (eE hD'))ᴴ * lift hD' ((A₂.evol P)ᴴ * A₂.acc * A₂.evol P) *
              U.submatrix (eE hD') (eE hD') := by
            rw [lift_mul, lift_mul]
        _ = _ := by
            unfold lift
            rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
              Matrix.submatrix_mul_equiv]
    exact key
  ext a b
  have hL : (mkA hD' A₂ U hU k₀ y₀).acceptOp P a b =
      (Uᴴ * ((1 : Matrix ((Fin m → Bool) × Kp D' m) ((Fin m → Bool) × Kp D' m) ℂ) ⊗ₖ
        ((A₂.evol P)ᴴ * A₂.acc * A₂.evol P)) * U) ((a, k₀), (y₀, A₂.init))
          ((b, k₀), (y₀, A₂.init)) := by
    rw [← eE_init hD' A₂ U hU k₀ y₀ a, ← eE_init hD' A₂ U hU k₀ y₀ b]
    show (((mkA hD' A₂ U hU k₀ y₀).evol P)ᴴ * (mkA hD' A₂ U hU k₀ y₀).acc *
      (mkA hD' A₂ U hU k₀ y₀).evol P) (a, (mkA hD' A₂ U hU k₀ y₀).init)
        (b, (mkA hD' A₂ U hU k₀ y₀).init) = _
    rw [hmat]
    rfl
  rw [hL]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hcol, Matrix.sum_apply]
  exact slice_quad K x₀ A₂.init _ a b

lemma of_kraus_apply' (Λ : MatrixMap (Fin m → Bool) (Fin D' × Fin D') ℂ)
    (hK : Λ = MatrixMap.of_kraus K K) (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Λ ρ = ∑ k, (K k * ρ * (K k)ᴴ : Matrix (Fin D' × Fin D') (Fin D' × Fin D') ℂ) := by
  rw [hK]
  simp [MatrixMap.of_kraus]

lemma mkA_acceptProb (x₀ : Fin m → Bool)
    (hcol : ∀ x j, U j ((x, k₀), (y₀, A₂.init)) = vt K x₀ A₂.init x j)
    (Λ : MatrixMap (Fin m → Bool) (Fin D' × Fin D') ℂ) (hK : Λ = MatrixMap.of_kraus K K)
    (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (mkA hD' A₂ U hU k₀ y₀).acceptProb P ρ = A₂.acceptProb P (Λ ρ) := by
  rw [acceptProb_eq, acceptProb_eq, mkA_acceptOp K hD' A₂ U hU k₀ y₀ x₀ hcol, of_kraus_apply' K Λ hK]
  congr 1
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Dilation

end L61

open L61 in
/-- Lemma 6.1 (arXiv:2609.02865v1, p. 17). Assume there is a QMA(2) verifier taking a pair of
witnesses of dimension `D′`, with completeness `c` and soundness `s`, for the `AES_D` problem, making
`t` queries to the oracle. If there is an `(ε, δ)`-disentangler `Λ` with output dimension `D′` and
`m` input qubits, then there is a QMA algorithm for `AES_D` making `t` queries, taking an `m`-qubit
witness, with completeness `c − δ` and soundness `s + ε`. -/
theorem solution {D D' m t : ℕ} (c s ε δ : ℝ) (ψ ϕ : Fin D → ℂ)
    (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ)
    (A₂ : QMA2QueryVerifier D D' D' t) (hA₂ : DecidesAES2 A₂ ψ ϕ c s)
    (Λ : MatrixMap (Fin m → Bool) (Fin D' × Fin D') ℂ) (hΛ : IsDisentangler Λ ε δ) :
    ∃ A : QMAQueryVerifier D m t, DecidesAES A ψ ϕ (c - δ) (s + ε) := by
  obtain ⟨hCP, hTP, hsep1, hsep2⟩ := hΛ
  obtain ⟨K, hK⟩ := MatrixMap.IsCompletelyPositive.exists_kraus Λ hCP
  have hΛρ : ∀ ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      Λ ρ = ∑ k, (K k * ρ * (K k)ᴴ : Matrix (Fin D' × Fin D') (Fin D' × Fin D') ℂ) :=
    of_kraus_apply' K Λ hK
  -- trace preservation in Kraus form: `Σ_k K_k† K_k = 𝟙`
  have hTPK : ∀ a b, ∑ k, ∑ y, star (K k y a) * K k y b = if a = b then (1 : ℂ) else 0 := by
    intro a b
    have h := hTP (Matrix.single b a (1 : ℂ))
    rw [hΛρ, Matrix.trace_sum] at h
    have e : ∀ k, (K k * Matrix.single b a (1 : ℂ) * (K k)ᴴ :
        Matrix (Fin D' × Fin D') (Fin D' × Fin D') ℂ).trace =
        ∑ y, star (K k y a) * K k y b := by
      intro k
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply,
        Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp only [and_self, if_true, mul_one]
        · intro x _ hx
          simp [Ne.symm hx]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro z _
        simp [Ne.symm hx]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [e] at h
    rw [h]
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · rw [if_neg hab]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hab rfl
  have hD' : 0 < D' := by
    rcases Nat.eq_zero_or_pos D' with h0 | h0
    · exfalso
      subst h0
      have h := hTPK (fun _ => false) (fun _ => false)
      simp at h
    · exact h0
  set x₀ : Fin m → Bool := fun _ => false
  set y₀ : Fin D' × Fin D' := (⟨0, hD'⟩, ⟨0, hD'⟩)
  set k₀ : Kp D' m := (y₀, x₀)
  obtain ⟨U, hU, hcol⟩ := exists_dilation K hTPK x₀ k₀ y₀ A₂.init
  have hacc : ∀ P ρ, (mkA hD' A₂ U hU k₀ y₀).acceptProb P ρ = A₂.acceptProb P (Λ ρ) :=
    fun P ρ => mkA_acceptProb K hD' A₂ U hU k₀ y₀ x₀ hcol Λ hK P ρ
  -- the instances are projectors
  have hyesP : ∀ P ∈ yesAES ψ ϕ, IsProj P := by
    rintro P ⟨U', hU', V', hV', rfl⟩
    exact isProj_luConj U' V' hU' hV' _ (isProj_prodProj ψ ϕ hψ hϕ)
  have hnoP : ∀ P ∈ noAES D, IsProj P := by
    rintro P ⟨j, hj1, hjN, U', hU', V', hV', rfl⟩
    have hd : dAES j * dAES j ≤ D := by
      have hne : NAES D ≠ 0 := by omega
      have hN : (5 * NAES D - 1) ^ 2 ≤ D :=
        Nat.findGreatest_of_ne_zero (P := fun j => (5 * j - 1) ^ 2 ≤ D) (n := D) (m := NAES D)
          rfl hne
      have : dAES j ≤ 5 * NAES D - 1 := by
        unfold dAES
        omega
      calc dAES j * dAES j ≤ (5 * NAES D - 1) * (5 * NAES D - 1) := Nat.mul_le_mul this this
        _ = (5 * NAES D - 1) ^ 2 := (sq _).symm
        _ ≤ D := hN
    exact isProj_luConj U' V' hU' hV' _ (isProj_padOp_piMinus hd)
  -- Hermiticity and trace of the relevant states
  have hΛherm : ∀ ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ, ρ.IsHermitian →
      (Λ ρ).IsHermitian := by
    intro ρ hρ
    rw [hΛρ]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.eq, Matrix.mul_assoc]
  have hprod : ∀ ρ₁ ρ₂ : Matrix (Fin D') (Fin D') ℂ, WildeQIT.IsDensityOperator ρ₁ →
      WildeQIT.IsDensityOperator ρ₂ →
      (Matrix.kroneckerMap (· * ·) ρ₁ ρ₂).IsHermitian ∧
        (Matrix.kroneckerMap (· * ·) ρ₁ ρ₂).trace = 1 := by
    intro ρ₁ ρ₂ h1 h2
    refine ⟨?_, ?_⟩
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_kronecker, h1.1.1.eq, h2.1.1.eq]
    · rw [Matrix.trace_kronecker, h1.2, h2.2, mul_one]
  refine ⟨mkA hD' A₂ U hU k₀ y₀, ?_, ?_⟩
  · -- completeness
    intro P hP
    obtain ⟨ρ₁, ρ₂, h1, h2, hc⟩ := hA₂.1 P hP
    have hσ : IsSeparable (Matrix.kroneckerMap (· * ·) ρ₁ ρ₂) :=
      subset_convexHull ℝ _ ⟨ρ₁, ρ₂, h1, h2, rfl⟩
    obtain ⟨ρ, hρ, hd⟩ := hsep2 _ hσ
    refine ⟨ρ, hρ, ?_⟩
    rw [hacc, acceptProb_eq]
    rw [acceptProb_eq] at hc
    obtain ⟨hM, hM1⟩ := acceptOp_bounds A₂ P (hyesP P hP)
    obtain ⟨hσh, hσt⟩ := hprod ρ₁ ρ₂ h1 h2
    have htr : (Λ ρ).trace = (Matrix.kroneckerMap (· * ·) ρ₁ ρ₂).trace := by
      rw [hTP ρ, hρ.2, hσt]
    have := (accept_diff_le (A₂.acceptOp P) (Λ ρ) _ hM hM1 (hΛherm ρ hρ.1.1) hσh htr).2
    linarith
  · -- soundness
    intro P hP ρ hρ
    obtain ⟨σ, hσ, hd⟩ := hsep1 ρ hρ
    obtain ⟨hM, hM1⟩ := acceptOp_bounds A₂ P (hnoP P hP)
    let T : Set (Matrix (Fin D' × Fin D') (Fin D' × Fin D') ℂ) :=
      {X | X.IsHermitian ∧ X.trace = 1 ∧ (A₂.acceptOp P * X).trace.re ≤ s}
    have hT : Convex ℝ T := by
      intro X hX Y hY a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          hX.1.eq, hY.1.eq]
        simp
      · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.2.1, hY.2.1]
        rw [← add_smul, hab, one_smul]
      · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul]
        have h1 := hX.2.2
        have h2 := hY.2.2
        have h3 := mul_le_mul_of_nonneg_left h1 ha
        have h4 := mul_le_mul_of_nonneg_left h2 hb
        have h5 : a * s + b * s = s := by rw [← add_mul, hab, one_mul]
        linarith
    have hsub : {τ : Matrix (Fin D' × Fin D') (Fin D' × Fin D') ℂ | ∃ (ρA : Matrix (Fin D') (Fin D') ℂ)
        (ρB : Matrix (Fin D') (Fin D') ℂ), WildeQIT.IsDensityOperator ρA ∧
        WildeQIT.IsDensityOperator ρB ∧ τ = Matrix.kroneckerMap (· * ·) ρA ρB} ⊆ T := by
      rintro τ ⟨ρA, ρB, hA, hB, rfl⟩
      obtain ⟨hh, ht⟩ := hprod ρA ρB hA hB
      refine ⟨hh, ht, ?_⟩
      rw [← acceptProb_eq]
      exact hA₂.2 P hP ρA ρB hA hB
    have hσT : σ ∈ T := convexHull_min hsub hT hσ
    rw [hacc, acceptProb_eq]
    have htr : (Λ ρ).trace = σ.trace := by
      rw [hTP ρ, hρ.2, hσT.2.1]
    have := (accept_diff_le (A₂.acceptOp P) (Λ ρ) σ hM hM1 (hΛherm ρ hρ.1.1) hσT.1 htr).1
    have := hσT.2.2
    linarith
