-- Prove2me | solution 1 for MayersQKD.trace_formulas
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:49:54.21125+00:00
-- url     : https://prove2.me/submissions/0b6fda5f-6b73-4c5d-885a-f7a11f05caac

import Mathlib
import Definitions.hex_fb.hex_b1.Def_MayersBC_bb84State
import Definitions.hex_74.hex_32.Def_MayersQKD_T0
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_1e.hex_5d.Def_MayersQKD_Lsub
import Definitions.hex_b5.hex_02.Def_MayersQKD_testEffect

open MayersQKD MayersBC Classical
open scoped ComplexConjugate
variable {n r m : ℕ}
private lemma orthoBit (t : Bool) (a b : ZMod 2) :
    ∑ x, bb84Amp t b x * conj (bb84Amp t a x) = if a = b then (1:ℂ) else 0 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  have z : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have o : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [z,o]
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have bit (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> cases t <;>
    simp [bb84Amp] <;> field_simp <;> ring_nf <;> norm_num [sq, show (1 : ZMod 2).val = 1 by rfl]

variable {N : ℕ}

private lemma orthoState (θ : Bases N) (a b : Bits N) :
    inner ℂ (bb84State θ a) (bb84State θ b) = if a = b then (1:ℂ) else 0 := by
  rw [PiLp.inner_apply]
  change ∑ x : Bits N, (∏ i, bb84Amp (θ i) (b i) (x i)) *
    conj (∏ i, bb84Amp (θ i) (a i) (x i)) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bb84Amp (θ i) (b i) x * conj (bb84Amp (θ i) (a i) x))]
  simp_rw [orthoBit]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

private lemma basisExists (θ : Bases n) :
    ∃ b : OrthonormalBasis (Bits n) ℂ (Photons n), ⇑b = bb84State θ := by
  have ho : Orthonormal ℂ (bb84State θ) := orthonormal_iff_ite.mpr (orthoState θ)
  have ht := ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    simp [finrank_euclideanSpace])
  exact ⟨OrthonormalBasis.mk ho ht.ge, OrthonormalBasis.coe_mk _ _⟩

private lemma diagonal (φ : Bases n) (a w : Bits n) (E : Finset (Fin n)) (τ : ℝ) (j : Bool) :
    proj j φ w E τ (bb84State φ a) =
      if ((posDist E a w : ℝ) ≤ τ ↔ j = true) then bb84State φ a else 0 := by
  let K := Lsub j φ w E τ
  change K.starProjection _ = _
  have iff : ((posDist E a w : ℝ) ≤ τ ↔ j = true) ↔
      (if j then (posDist E a w : ℝ) ≤ τ else τ < (posDist E a w : ℝ)) := by
    cases j <;> simp
  split
  · next h =>
      have hm : bb84State φ a ∈ K := Submodule.subset_span ⟨a,rfl,iff.mp h⟩
      exact Submodule.starProjection_eq_self_iff.mpr hm
  next h =>
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K.zero_mem)
    intro x hx
    rw [sub_zero]
    unfold K Lsub at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,rfl,hb⟩ := hx
      rw [orthoState,if_neg (show a ≠ b from fun he => h (iff.mpr (he.symm ▸ hb)))]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
    | smul c x _ hx => rw [inner_smul_right,hx,mul_zero]

private lemma overlap (θ φ : Bases n) (a b : Bits n)
    (h : inner ℂ (bb84State φ b) (bb84State θ a) ≠ 0)
    (i : Fin n) (hi : θ i = φ i) : a i = b i := by
  by_contra hn
  apply h
  rw [PiLp.inner_apply]
  change ∑ x : Bits n, (∏ j, bb84Amp (θ j) (a j) (x j)) *
    conj (∏ j, bb84Amp (φ j) (b j) (x j)) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j x => bb84Amp (θ j) (a j) x * conj (bb84Amp (φ j) (b j) x))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi, orthoBit, if_neg (Ne.symm hn)]

private lemma testOnAlice (θ φ : Bases n) (a w : Bits n) (R : Finset (Fin n)) (δ : ℝ) (j : Bool) :
    proj j φ w (T0 θ φ ∩ R) (δ*n) (bb84State θ a) =
      if (TestAccepted δ θ φ a w R ↔ j = true) then bb84State θ a else 0 := by
  obtain ⟨b,hb⟩ := basisExists φ
  have ex := b.sum_repr' (bb84State θ a)
  rw [hb] at ex
  conv_lhs => rw [← ex]
  rw [map_sum]
  have step (x : Bits n) :
      proj j φ w (T0 θ φ ∩ R) (δ*n) (inner ℂ (bb84State φ x) (bb84State θ a) • bb84State φ x) =
      if (TestAccepted δ θ φ a w R ↔ j = true) then
        inner ℂ (bb84State φ x) (bb84State θ a) • bb84State φ x else 0 := by
    by_cases hz : inner ℂ (bb84State φ x) (bb84State θ a) = 0
    · simp [hz]
    have he : posDist (T0 θ φ ∩ R) x w = testErrors θ φ a w R := by
      unfold posDist testErrors
      congr 1
      ext i
      by_cases hi : θ i = φ i
      · simp [T0,hi,overlap θ φ a x hz i hi]
      · simp [T0,hi]
    rw [map_smul, diagonal, he]
    unfold TestAccepted
    split <;> simp
  simp_rw [step]
  rw [Finset.sum_ite_irrel, ex, Finset.sum_const_zero]

private lemma switchBasis {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (θ φ : Bases n) (T : Photons n →ₗ[ℂ] H) :
    ∑ a, ‖T (bb84State θ a)‖^2 = ∑ b, ‖T (bb84State φ b)‖^2 := by
  have eq (ψ : Bases n) :
      (LinearMap.trace ℂ (Photons n) (LinearMap.adjoint T ∘ₗ T)).re =
        ∑ a, ‖T (bb84State ψ a)‖^2 := by
    obtain ⟨b,hb⟩ := basisExists ψ
    rw [LinearMap.trace_eq_sum_inner _ b, hb, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact (eq θ).symm.trans (eq φ)

private lemma sandwich (A : Attack n r m) (δ : ℝ) (s : A.Seed) (pass : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (what : Bits n) (Q : Photons n →ₗ[ℂ] Photons n)
    (hs : ∀ x y, inner ℂ (Q x) y = inner ℂ x (Q y)) :
    prepTrace (fun w θ' => Q ∘ₗ testEffect A δ s pass θ R what w θ' ∘ₗ Q) =
      (((1/8:ℝ)^n * ∑ w ∈ Finset.univ.filter
        (fun w => TestAccepted δ θ (A.commit s) w what R ↔ pass = true),
        ‖A.M s what (Q (bb84State θ w))‖^2 : ℝ) : ℂ) := by
  unfold prepTrace
  have hc : ((1/8:ℝ) : ℂ)^n = (1/4:ℂ)^n * (1/2:ℂ)^n := by
    rw [← mul_pow]; norm_num
  rw [Complex.ofReal_mul, Complex.ofReal_pow, hc, mul_assoc, Finset.sum_filter,
    Complex.ofReal_sum]
  apply congrArg (fun z : ℂ => (1/4:ℂ)^n * z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_eq_single θ]
  · by_cases h : TestAccepted δ θ (A.commit s) w what R ↔ pass = true
    · simp only [LinearMap.comp_apply, testEffect, h, and_self, if_true, LinearMap.smul_apply]
      rw [← hs, inner_smul_right, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]
      rfl
    · simp [testEffect,h]
  · intro θ' h
    simp [testEffect,h]

private lemma transform (A : Attack n r m) (δ : ℝ) (s : A.Seed) (pass : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (what : Bits n) (Q : Photons n →ₗ[ℂ] Photons n) :
    ∑ w ∈ Finset.univ.filter (fun w => TestAccepted δ θ (A.commit s) w what R ↔ pass = true),
        ‖A.M s what (Q (bb84State θ w))‖^2 =
    ∑ a, ‖A.M s what (Q (proj pass (A.commit s) what (T0 θ (A.commit s) ∩ R) (δ*n)
      (bb84State (A.commit s) a)))‖^2 := by
  let P := proj pass (A.commit s) what (T0 θ (A.commit s) ∩ R) (δ*n)
  refine Eq.trans ?_ (switchBasis θ (A.commit s) (A.M s what ∘ₗ Q ∘ₗ P))
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  simp only [LinearMap.comp_apply,P,testOnAlice]
  split <;> simp

theorem solution {n r m : ℕ} (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (c pass : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (what : Bits n) :
    prepTrace (testEffect A δ s pass θ R what) = (outcomeProb A δ s pass θ R what : ℂ) ∧
    outcomeProb A δ s pass θ R what =
      (1 / 8 : ℝ) ^ n * ∑ α : Bits n,
        ‖A.M s what (proj pass (A.commit s) what (T0 θ (A.commit s) ∩ R) (δ * n)
          (bb84State (A.commit s) α))‖ ^ 2 ∧
    prepTrace (fun w θ' => P0 A ε s what R θ c ∘ₗ testEffect A δ s pass θ R what w θ' ∘ₗ
        P0 A ε s what R θ c) =
      (((1 / 8 : ℝ) ^ n * ∑ α : Bits n,
        ‖A.M s what (proj pass (A.commit s) what (T0 θ (A.commit s) ∩ R) (δ * n)
          (P0 A ε s what R θ c (bb84State (A.commit s) α)))‖ ^ 2 : ℝ) : ℂ) := by
  refine ⟨?_,?_,?_⟩
  · exact sandwich A δ s pass θ R what LinearMap.id (fun _ _ => rfl)
  · unfold outcomeProb
    exact congrArg (fun z : ℝ => (1/8:ℝ)^n * z) (transform A δ s pass θ R what LinearMap.id)
  · let Q := P0 A ε s what R θ c
    have hs : ∀ x y, inner ℂ (Q x) y = inner ℂ x (Q y) :=
      Submodule.inner_starProjection_left_eq_right
        (Lsub false (A.commit s) what (EcOf A s what R θ c) (ε*n))
    refine (sandwich A δ s pass θ R what Q hs).trans ?_
    rw [transform]
    apply congrArg Complex.ofReal
    apply congrArg (fun z : ℝ => (1/8:ℝ)^n * z)
    apply Finset.sum_congr rfl
    intro a _
    unfold Q P0
    rw [diagonal,diagonal]
    split <;> split <;> simp_all only [diagonal, if_true, if_false, map_zero]
