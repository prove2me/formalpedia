-- Prove2me | solution 1 for EisertEntQIT.ClassicalInfo.proposition_5_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:16:27.389605+00:00
-- url     : https://prove2.me/submissions/9cef599e-1376-49aa-8a47-c988e552ac0c

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_21.hex_7d.Def_EisertEntQIT_ClassicalInfo_Basic

open ShadowTomography.QuantumLB EisertEntQIT.ClassicalInfo Matrix
open scoped ComplexOrder

lemma p58_trace_mul_cfc {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f A).trace.re = ∑ i, hA.eigenvalues i * f (hA.eigenvalues i) := by
  rw [hA.cfc_eq f, IsHermitian.cfc]
  have e := hA.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at e ⊢
  have hU : star (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  generalize (hA.eigenvectorUnitary : Matrix n n ℂ) = U at e hU ⊢
  generalize hA.eigenvalues = ev at e ⊢
  subst e
  have : U * diagonal (RCLike.ofReal ∘ ev) * star U *
      (U * diagonal (RCLike.ofReal ∘ f ∘ ev) * star U) =
      U * (diagonal (RCLike.ofReal ∘ ev) * diagonal (RCLike.ofReal ∘ f ∘ ev)) * star U := by
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc (star U), hU, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, diagonal_mul_diagonal,
    trace_diagonal]
  simp [Complex.re_sum, Function.comp]

lemma p58_vn {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    vnEntropy A = -(A * cfc (Real.logb 2) A).trace.re := by
  rw [p58_trace_mul_cfc hA, vnEntropy, dif_pos hA]

lemma p58_cfc_pure {n : Type} [Fintype n] {_ : DecidableEq n} {A : Matrix n n ℂ}
    (hA : A * A = A) : cfc (Real.logb 2) A = 0 := by
  have hs := IsIdempotentElem.spectrum_subset ℝ (p := A) hA
  rw [cfc_congr (g := fun _ => (0:ℝ)), cfc_const_zero]
  intro x hx
  rcases hs hx with h | h <;> simp_all

lemma p58_coe_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) (p : Fin n → ℝ) (σ : Fin n → Matrix (a × b) (a × b) ℂ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hσ : ∀ i, IsPureState (σ i)) :
    ∑ i, ((p i : ℝ) : EReal) * EisertEntQIT.ModifiedREE.relEntEnt (σ i) ≤
      EisertEntQIT.ModifiedREE.relEntEnt (∑ i, (p i : ℂ) • σ i) + ((vnEntropy (∑ i, (p i : ℂ) • σ i) : ℝ) : EReal) := by
  classical
  set τ := ∑ i, (p i : ℂ) • σ i with hτdef
  have hpsd : ∀ i, (σ i).PosSemidef := fun i => (hσ i).1.1
  have hτpsd : τ.PosSemidef :=
    posSemidef_sum _ (fun i _ => (hpsd i).smul (Complex.zero_le_real.mpr (hp i)))
  have hτH : τ.IsHermitian := hτpsd.isHermitian
  -- kernel inclusion
  have hker : ∀ i, 0 < p i → ∀ v : a × b → ℂ, τ *ᵥ v = 0 → σ i *ᵥ v = 0 := by
    intro i hpi v hv
    have h0 : star v ⬝ᵥ τ *ᵥ v = 0 := by rw [hv, dotProduct_zero]
    have hexp : star v ⬝ᵥ τ *ᵥ v = ∑ j, (p j : ℂ) * (star v ⬝ᵥ σ j *ᵥ v) := by
      rw [hτdef, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (p j : ℂ) * (star v ⬝ᵥ σ j *ᵥ v) := fun j _ =>
      mul_nonneg (Complex.zero_le_real.mpr (hp j)) ((hpsd j).dotProduct_mulVec_nonneg v)
    rw [hexp] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ _)
    have hpi' : (p i : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have ht : star v ⬝ᵥ σ i *ᵥ v = 0 := (mul_eq_zero.1 this).resolve_left hpi'
    exact ((hpsd i).dotProduct_mulVec_zero_iff v).1 ht
  set S := vnEntropy τ with hS
  set LHS := ∑ i, ((p i : ℝ) : EReal) * EisertEntQIT.ModifiedREE.relEntEnt (σ i) with hLHS
  suffices key : ∀ ρ, EisertEntQIT.Negativity.IsSeparable ρ →
      LHS ≤ WildeQIT.QMemory.qRelEntropy τ ρ + (S : EReal) by
    have h1 : LHS + ((-S : ℝ) : EReal) ≤ EisertEntQIT.ModifiedREE.relEntEnt τ := by
      refine le_iInf₂ fun ρ hρ => ?_
      have := add_le_add (key ρ hρ) (le_refl ((-S : ℝ) : EReal))
      rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at this
    have := add_le_add h1 (le_refl (S : EReal))
    rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at this
  intro ρ hρ
  rw [WildeQIT.QMemory.qRelEntropy]
  split_ifs with hk
  swap
  · rw [EReal.top_add_coe]
    exact le_top
  set L := cfc (Real.logb 2) ρ
  calc LHS ≤ ∑ i, (((p i * -(σ i * L).trace.re) : ℝ) : EReal) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases (hp i).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have hki : LinearMap.ker (Matrix.toLin' ρ) ≤ LinearMap.ker (Matrix.toLin' (σ i)) := by
            intro v hv
            have hv' := hk hv
            simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hv' ⊢
            exact hker i hpos v hv'
          calc ((p i : ℝ) : EReal) * EisertEntQIT.ModifiedREE.relEntEnt (σ i)
              ≤ ((p i : ℝ) : EReal) * WildeQIT.QMemory.qRelEntropy (σ i) ρ :=
                mul_le_mul_of_nonneg_left (iInf₂_le ρ hρ) (EReal.coe_nonneg.mpr (hp i))
            _ = _ := by
                rw [WildeQIT.QMemory.qRelEntropy]
                split_ifs with hh
                swap
                · exact absurd hki hh
                rw [p58_cfc_pure (hσ i).2,
                  Matrix.mul_zero, trace_zero, Complex.zero_re, zero_sub, ← EReal.coe_mul]
                congr 4
                · exact (rfl : L = L) ▸ (by unfold L; congr! )
    _ = (((∑ i, p i * -(σ i * L).trace.re) : ℝ) : EReal) := (p58_coe_sum _ _).symm
    _ = _ := by
        have : (τ * L).trace.re = ∑ i, p i * (σ i * L).trace.re := by
          simp [hτdef, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        have key2 : ∑ i, p i * -(σ i * L).trace.re =
            (τ * cfc (Real.logb 2) τ).trace.re - (τ * L).trace.re + vnEntropy τ := by
          rw [p58_vn hτH, this]
          simp only [mul_neg, Finset.sum_neg_distrib]
          ring
        rw [← EReal.coe_add]
        congr 1
        convert key2
