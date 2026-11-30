-- Prove2me | solution 1 for BindingEntChannels.isSeparable_filterLeft
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:16:07.124598+00:00
-- url     : https://prove2.me/submissions/99e3fcd6-7483-4845-8c63-f8d3d6c1375b

import Definitions.hex_6f.hex_cb.Def_BindingEntChannels_filterLeft
import Definitions.hex_b1.hex_e7.Def_HorodeckiBoundKey_IsSeparable
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open scoped Matrix
namespace BindingEntChannels

/-- Horodecki, Horodecki, Horodecki, *Binding entanglement channels*, arXiv:quant-ph/9904092v1,
§II, p. 2 (proof of the Theorem, necessity): "LQCC action cannot make BE state from separable
one", for the action `Γ ⊗ I` used there.

For a separable state `τ` on `I × J` and a CP map `Γ` (finite Kraus family `G`, not
necessarily trace preserving) such that `(Γ ⊗ I)τ` has positive trace (the filter succeeds with
positive probability), the normalized state `(Γ ⊗ I)τ / Tr((Γ ⊗ I)τ)` is separable.

**Formalization Note.** The conclusion "separable" excludes "BE" and is the stronger form. The
positive-trace hypothesis excludes the junk value `0⁻¹ = 0` of the normalization. -/
theorem _root_.solution {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype K] {r : ℕ} (G : Fin r → Matrix K I ℂ) (τ : Matrix (I × J) (I × J) ℂ)
    (hτ : HorodeckiBoundKey.IsSeparable τ) (hpos : 0 < (filterLeft G τ).trace.re) :
    HorodeckiBoundKey.IsSeparable (((filterLeft G τ).trace)⁻¹ • filterLeft G τ)  := by
  classical
  open scoped ComplexOrder in
  obtain ⟨q, w, A, B, w0, ws, dens, hτe⟩ := hτ
  set A' : Fin q → Matrix K K ℂ := fun j => ∑ k, G k * A j * (G k).conjTranspose with hA'
  have eq : BindingEntChannels.filterLeft G τ = ∑ j, (w j : ℂ) • Matrix.kronecker (A' j) (B j) := by
    unfold BindingEntChannels.filterLeft
    have term : ∀ k, Matrix.kronecker (G k) (1 : Matrix J J ℂ) * τ * (Matrix.kronecker (G k) (1 : Matrix J J ℂ)).conjTranspose
        = ∑ j, (w j : ℂ) • Matrix.kronecker (G k * A j * (G k).conjTranspose) (B j) := by
      intro k
      rw [hτe, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have ct : (Matrix.kronecker (G k) (1 : Matrix J J ℂ)).conjTranspose = Matrix.kronecker (G k).conjTranspose (1 : Matrix J J ℂ) := by
        refine (Matrix.conjTranspose_kronecker _ _).trans ?_
        rw [Matrix.conjTranspose_one]
        rfl
      rw [ct]
      have m1 := Matrix.mul_kronecker_mul (G k) (A j) (1 : Matrix J J ℂ) (B j)
      have m2 := Matrix.mul_kronecker_mul (G k * A j) (G k).conjTranspose (1 * B j) (1 : Matrix J J ℂ)
      refine (congrArg (· * _) m1.symm).trans (m2.symm.trans ?_)
      rw [Matrix.one_mul, Matrix.mul_one]
      rfl
    rw [Finset.sum_congr rfl (fun k _ => term k), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.smul_sum]
    congr 1
    ext ⟨a, c⟩ ⟨b, d⟩
    rw [Matrix.sum_apply]
    show ∑ k, (G k * A j * (G k).conjTranspose) a b * B j c d = (∑ k, G k * A j * (G k).conjTranspose) a b * B j c d
    rw [Matrix.sum_apply, Finset.sum_mul]
  open scoped ComplexOrder in
  have psd : ∀ j, (A' j).PosSemidef := fun j =>
    Matrix.posSemidef_sum _ (fun k _ => (dens j).1.1.mul_mul_conjTranspose_same (G k))
  set t : Fin q → ℝ := fun j => (A' j).trace.re with ht
  have trr : ∀ j, (A' j).trace = ((t j : ℝ) : ℂ) := by
    intro j
    open scoped ComplexOrder in
    have h := (Complex.le_def.1 (psd j).trace_nonneg).2
    exact Complex.ext (by simp [ht]) (by simpa using h.symm)
  have t0 : ∀ j, 0 ≤ t j := by
    intro j
    open scoped ComplexOrder in
    have h := (Complex.le_def.1 (psd j).trace_nonneg).1
    simpa [ht] using h
  set Z : ℝ := ∑ j, w j * t j with hZ
  have trZ : (BindingEntChannels.filterLeft G τ).trace = (Z : ℂ) := by
    rw [eq, Matrix.trace_sum, hZ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul]
    congr 1
    refine (Matrix.trace_kronecker _ _).trans ?_
    rw [trr, (dens j).2.2, mul_one]
  have Zpos : 0 < Z := by
    rw [trZ, Complex.ofReal_re] at hpos
    exact hpos
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < t j := by
    by_contra h
    push Not at h
    have : Z ≤ 0 := by
      refine Finset.sum_nonpos (fun j _ => ?_)
      exact mul_nonpos_of_nonneg_of_nonpos (w0 j) (h j)
    linarith
  have densA : ∀ j, 0 < t j → (((t j)⁻¹ : ℝ) • A' j).PosSemidef ∧ (((t j)⁻¹ : ℝ) • A' j).trace = 1 := by
    intro j hj
    constructor
    · open scoped ComplexOrder in
      have h := (psd j).smul (show (0:ℂ) ≤ (((t j)⁻¹ : ℝ) : ℂ) by exact_mod_cast inv_nonneg.2 hj.le)
      exact h
    · rw [Matrix.trace_smul, trr, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hj.ne', Complex.ofReal_one]
  set C : Fin q → Matrix K K ℂ := fun j => if 0 < t j then ((t j)⁻¹ : ℝ) • A' j else ((t j0)⁻¹ : ℝ) • A' j0 with hC
  refine ⟨q, fun j => w j * t j / Z, C, B, fun j => div_nonneg (mul_nonneg (w0 j) (t0 j)) Zpos.le, ?_, fun j => ⟨?_, (dens j).2⟩, ?_⟩
  · rw [← Finset.sum_div, ← hZ, div_self Zpos.ne']
  · simp only [hC]
    split_ifs with h
    · exact densA j h
    · exact densA j0 hj0
  rw [trZ, eq, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp only
  by_cases h : 0 < t j
  · have e : C j = ((t j)⁻¹ : ℝ) • A' j := if_pos h
    rw [e, smul_smul]
    ext ⟨a, c⟩ ⟨b, d⟩
    show (((Z:ℂ))⁻¹ * (w j : ℂ)) * (A' j a b * B j c d) = ((w j * t j / Z : ℝ) : ℂ) * ((((t j)⁻¹ : ℝ) • A' j a b) * B j c d)
    have tc : (t j : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
  · have tz : t j = 0 := le_antisymm (not_lt.1 h) (t0 j)
    have Az : A' j = 0 := by
      open scoped ComplexOrder in
      exact (psd j).trace_eq_zero_iff.1 (by rw [trr, tz, Complex.ofReal_zero])
    rw [tz, mul_zero, zero_div, Complex.ofReal_zero, zero_smul, Az]
    have : Matrix.kronecker (0 : Matrix K K ℂ) (B j) = 0 := Matrix.zero_kronecker _
    rw [this, smul_zero, smul_zero]


end BindingEntChannels

