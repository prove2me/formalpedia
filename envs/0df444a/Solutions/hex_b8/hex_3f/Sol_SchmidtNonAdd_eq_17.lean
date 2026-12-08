-- Prove2me | solution 1 for SchmidtNonAdd.eq_17
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T16:23:09.468192+00:00
-- url     : https://prove2.me/submissions/07a6e098-473a-4616-9f48-453d098b12c2

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence
import Theorems.hex_a7.hex_0c.Thm_SchmidtNonAdd_eq_16

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

open SchmidtNonAdd

theorem solution (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (coherenceNumber ρ : ℝ) ≥ l1Norm ρ + 1 := by
  let S_coh : Set ℕ := {k : ℕ | ∃ (m : ℕ) (v : Fin m → Fin d → ℂ),
    (∀ a, coherenceRankVec (v a) ≤ k) ∧ ρ = ∑ a, proj (v a)}
  have hS_ne : S_coh.Nonempty := by
    have hpsd : ρ.PosSemidef := hρ.1
    have hH : ρ.IsHermitian := hpsd.isHermitian
    let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
    let ev : Fin d → ℝ := hH.eigenvalues
    have hev_nonneg : ∀ a : Fin d, 0 ≤ ev a := hpsd.eigenvalues_nonneg
    refine ⟨d, d, fun a i => ((Real.sqrt (ev a) : ℝ) : ℂ) * U i a, ?_, ?_⟩
    · intro a
      calc coherenceRankVec (fun i => ((Real.sqrt (ev a) : ℝ) : ℂ) * U i a)
          = (Function.support (fun i => ((Real.sqrt (ev a) : ℝ) : ℂ) * U i a)).ncard := rfl
        _ ≤ (Set.univ : Set (Fin d)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = d := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · have hspec : ρ = U * Matrix.diagonal (Complex.ofReal ∘ ev) * Uᴴ := by
        rw [← Matrix.star_eq_conjTranspose]
        exact hH.spectral_theorem
      ext i j
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.sum_apply, proj, Matrix.of_apply, Function.comp_apply,
        Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_ite_eq Finset.univ a]
      simp only [Finset.mem_univ, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (ev a) : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ) = (ev a : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt (hev_nonneg a)
      calc U i a * (ev a : ℂ) * (starRingEnd ℂ) (U j a)
          = (ev a : ℂ) * (U i a * (starRingEnd ℂ) (U j a)) := by ring
        _ = ((Real.sqrt (ev a) : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ) *
              (U i a * (starRingEnd ℂ) (U j a)) := by rw [hsq]
        _ = ((Real.sqrt (ev a) : ℝ) : ℂ) * U i a *
              (((Real.sqrt (ev a) : ℝ) : ℂ) * (starRingEnd ℂ) (U j a)) := by ring
  have hmem : coherenceNumber ρ ∈ S_coh := Nat.sInf_mem hS_ne
  rcases hmem with ⟨m, v, hrank, hdecomp⟩
  let p : Fin m → ℝ := fun a => ∑ i : Fin d, ‖v a i‖ ^ 2
  have hp_nonneg : ∀ a, 0 ≤ p a := fun a =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hp_sum : ∑ a : Fin m, p a = 1 := by
    have htr : ((∑ a : Fin m, p a : ℝ) : ℂ) = 1 := by
      rw [← hρ.2, hdecomp, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.sum_apply, proj, Matrix.of_apply, p, Complex.ofReal_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective htr
  have hterm : ∀ a : Fin m, l1Norm (proj (v a)) + p a ≤ p a * (coherenceNumber ρ : ℝ) := by
    intro a
    by_cases hpa : p a = 0
    · have hv0 : ∀ i : Fin d, v a i = 0 := by
        intro i
        have hi : ‖v a i‖ ^ 2 = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v a j‖)).mp hpa i (Finset.mem_univ i)
          exact this
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      have hl1_0 : l1Norm (proj (v a)) = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        simp [proj, hv0 q.1]
      rw [hl1_0, hpa]
      norm_num
    · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp_nonneg a) (Ne.symm hpa)
      have hsqrt_pos : 0 < Real.sqrt (p a) := Real.sqrt_pos.mpr hpa_pos
      let c : ℝ := (Real.sqrt (p a))⁻¹
      have hc_pos : 0 < c := inv_pos.mpr hsqrt_pos
      let ψ : Fin d → ℂ := fun i => (c : ℂ) * v a i
      have hψ_unit : IsUnitVec ψ := by
        rw [IsUnitVec]
        have : ∑ i : Fin d, ‖ψ i‖ ^ 2 = c ^ 2 * p a := by
          simp only [ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow, p,
            ← Finset.mul_sum]
        rw [this]
        have hc2 : c ^ 2 = (p a)⁻¹ := by
          simp only [c, inv_pow, Real.sq_sqrt hpa_pos.le]
        rw [hc2, inv_mul_cancel₀ hpa_pos.ne']
      have hψ_rank : coherenceRankVec ψ = coherenceRankVec (v a) := by
        have hsupp : Function.support ψ = Function.support (v a) := by
          ext i
          simp [ψ, Function.mem_support, Complex.ofReal_eq_zero, hc_pos.ne']
        rw [coherenceRankVec, coherenceRankVec, hsupp]
      have hψ_l1 : l1Norm (proj (v a)) = p a * l1Norm (proj ψ) := by
        simp only [l1Norm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        simp only [proj, Matrix.of_apply, ψ, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le]
        have hpc : p a * (c * c) = 1 := by
          have hc2 : c * c = (p a)⁻¹ := by
            rw [← sq]
            simp only [c, inv_pow, Real.sq_sqrt hpa_pos.le]
          rw [hc2, mul_inv_cancel₀ hpa_pos.ne']
        calc ‖v a q.1‖ * ‖v a q.2‖ = 1 * (‖v a q.1‖ * ‖v a q.2‖) := (one_mul _).symm
          _ = (p a * (c * c)) * (‖v a q.1‖ * ‖v a q.2‖) := by rw [hpc]
          _ = p a * (c * ‖v a q.1‖ * (c * ‖v a q.2‖)) := by ring
      have h16 := (SchmidtNonAdd.eq_16 d ψ hψ_unit).1
      rw [hψ_rank] at h16
      have hle : l1Norm (proj ψ) + 1 ≤ (coherenceNumber ρ : ℝ) :=
        le_trans h16 (Nat.cast_le.mpr (hrank a))
      have hmul := mul_le_mul_of_nonneg_left hle hpa_pos.le
      rw [mul_add, mul_one, ← hψ_l1] at hmul
      exact hmul
  have htri : l1Norm ρ ≤ ∑ a : Fin m, l1Norm (proj (v a)) := by
    rw [l1Norm, hdecomp]
    calc ∑ q ∈ (Finset.univ : Finset (Fin d)).offDiag, ‖(∑ a : Fin m, proj (v a)) q.1 q.2‖
        = ∑ q ∈ (Finset.univ : Finset (Fin d)).offDiag, ‖∑ a : Fin m, proj (v a) q.1 q.2‖ := by
          apply Finset.sum_congr rfl; intro q _; simp [Matrix.sum_apply]
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin d)).offDiag, ∑ a : Fin m, ‖proj (v a) q.1 q.2‖ :=
          Finset.sum_le_sum fun q _ => norm_sum_le _ _
      _ = ∑ a : Fin m, l1Norm (proj (v a)) := Finset.sum_comm
  calc l1Norm ρ + 1
      = l1Norm ρ + ∑ a : Fin m, p a := by rw [hp_sum]
    _ ≤ (∑ a : Fin m, l1Norm (proj (v a))) + ∑ a : Fin m, p a := add_le_add htri le_rfl
    _ = ∑ a : Fin m, (l1Norm (proj (v a)) + p a) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ a : Fin m, p a * (coherenceNumber ρ : ℝ) := Finset.sum_le_sum fun a _ => hterm a
    _ = (∑ a : Fin m, p a) * (coherenceNumber ρ : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (coherenceNumber ρ : ℝ) := by rw [hp_sum, one_mul]
