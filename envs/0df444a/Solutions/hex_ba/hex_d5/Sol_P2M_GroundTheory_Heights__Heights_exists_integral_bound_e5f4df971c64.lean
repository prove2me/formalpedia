-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_exists_integral_bound_e5f4df971c64
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:29:28.086447+00:00
-- url     : https://prove2.me/submissions/ea0f8acd-4669-402a-bee9-dbb61128acda

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral
import Theorems.hex_93.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_norm_le_of_monic_root_3d4ba46c3d81
import Theorems.hex_2c.hex_07.Thm_P2M_GroundTheory_Heights__Heights_norm_eval__le_of_norm_eq_one_2019cc684d41
import Theorems.hex_30.hex_94.Thm_P2M_GroundTheory_Heights__Heights_clearsDen_prod_den_a14251d2c53b
import Theorems.hex_e6.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_ClearsDen_mul_left_c2d720598446
import Theorems.hex_45.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_isIntegral_mul_aeval_6144718c840b
import Theorems.hex_29.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_isIntegral_of_pow_eq_one_b1236929ef47

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {B : Type*} [CommRing B] [Algebra ℚ B] {s : ℕ}
    (g0 : MvPolynomial (Fin s) ℚ →ₐ[ℚ] B) (hint : g0.IsIntegral) (b : B) :
    ∃ (δ : ℕ) (R : ℝ), 0 < δ ∧ 1 ≤ R ∧ ∀ ψ : B →ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ j, ∃ N : ℕ, 0 < N ∧ ψ (g0 (MvPolynomial.X j)) ^ N = 1) →
      IsIntegral ℤ ((δ : AlgebraicClosure ℚ) * ψ b) ∧ ∀ σ : AlgebraicClosure ℚ →+* ℂ, ‖σ (ψ b)‖ ≤ R := by
  obtain ⟨p, hpm, hpb⟩ := hint b
  set m := p.natDegree with hm_def
  set δ : ℕ := ∏ j ∈ Finset.range m, ∏ μ ∈ (p.coeff j).support, ((p.coeff j).coeff μ).den with hδ_def
  have hδpos : 0 < δ := Finset.prod_pos fun j _ ↦ Finset.prod_pos fun μ _ ↦ Rat.den_pos _
  have hδ : ∀ j < m, ClearsDen δ (p.coeff j) := by
    intro j hj
    rw [hδ_def, ← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hj)]
    exact (clearsDen_prod_den (p.coeff j)).mul_left _
  set M : ℕ → ℝ := fun j ↦ ∑ μ ∈ (p.coeff j).support, |(((p.coeff j).coeff μ : ℚ) : ℝ)|
  refine ⟨δ, max 1 (∑ j ∈ Finset.range m, M j), hδpos, le_max_left _ _, fun ψ hψ ↦ ?_⟩
  set φ : MvPolynomial (Fin s) ℚ →ₐ[ℚ] AlgebraicClosure ℚ := ψ.comp g0 with hφ_def
  set y : Fin s → AlgebraicClosure ℚ := fun j ↦ φ (X j) with hy_def
  have hφ : ∀ q, φ q = aeval y q := fun q ↦ by
    conv_lhs => rw [MvPolynomial.aeval_unique φ]
    rfl
  have hy : ∀ j, IsIntegral ℤ (y j) := fun j ↦ by
    obtain ⟨N, hN, h⟩ := hψ j
    exact isIntegral_of_pow_eq_one hN h
  have hw : p.eval₂ (φ : MvPolynomial (Fin s) ℚ →+* AlgebraicClosure ℚ) (ψ b) = 0 := by
    have h := congrArg (ψ : B →+* AlgebraicClosure ℚ) hpb
    rw [map_zero, Polynomial.hom_eval₂] at h
    exact h
  constructor
  ·
    set O := integralClosure ℤ (AlgebraicClosure ℚ)
    set q : Polynomial (AlgebraicClosure ℚ) :=
      (p.map (φ : MvPolynomial (Fin s) ℚ →+* AlgebraicClosure ℚ)).scaleRoots (δ : AlgebraicClosure ℚ)
    have hqm : q.Monic :=
      (Polynomial.monic_scaleRoots_iff _).mpr (hpm.map _)
    have hq0 : q.eval ((δ : AlgebraicClosure ℚ) * ψ b) = 0 := by
      have h := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id (AlgebraicClosure ℚ))
        (s := (δ : AlgebraicClosure ℚ)) (r := ψ b) (p := p.map (φ : MvPolynomial (Fin s) ℚ →+* _))
        (by rw [Polynomial.eval₂_map]; exact hw)
      exact h
    have hnat : (p.map (φ : MvPolynomial (Fin s) ℚ →+* AlgebraicClosure ℚ)).natDegree = m :=
      hpm.natDegree_map _
    have hcoeff : ∀ i, q.coeff i ∈ O := by
      intro i
      rw [Polynomial.coeff_scaleRoots, hnat, Polynomial.coeff_map]
      rcases lt_trichotomy i m with hi | hi | hi
      · obtain ⟨e, he⟩ : ∃ e, m - i = e + 1 := ⟨m - i - 1, by omega⟩
        rw [he, pow_succ, show ∀ a b c : AlgebraicClosure ℚ, a * (b * c) = (c * a) * b from
          fun a b c ↦ by ring]
        refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ (natCast_mem _ δ) _)
        · rw [mem_integralClosure_iff]
          simpa [hφ] using isIntegral_mul_aeval hy (hδ i hi)
      · have hc : p.coeff m = 1 := hpm.coeff_natDegree
        rw [hi, hc, map_one, Nat.sub_self, pow_zero, mul_one]
        exact Subalgebra.one_mem _
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
        exact Subalgebra.zero_mem _
    have hlifts : q ∈ Polynomial.lifts (algebraMap O (AlgebraicClosure ℚ)) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      exact ⟨⟨q.coeff i, hcoeff i⟩, rfl⟩
    obtain ⟨q', hq'map, -, hq'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hqm
    have hO : IsIntegral O ((δ : AlgebraicClosure ℚ) * ψ b) :=
      ⟨q', hq'm, by rw [← Polynomial.eval_map, hq'map]; exact hq0⟩
    exact isIntegral_trans _ hO
  · intro σ
    refine norm_le_of_monic_root p hpm
      (σ.comp (φ : MvPolynomial (Fin s) ℚ →+* AlgebraicClosure ℚ)) (σ (ψ b)) ?_ M ?_
    · rw [← Polynomial.hom_eval₂, hw, map_zero]
    · intro j _
      have hz : ∀ i, ‖σ (y i)‖ = 1 := fun i ↦ by
        obtain ⟨N, hN, h⟩ := hψ i
        have h' : y i ^ N = 1 := h
        exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h', map_one]) hN.ne'
      have h1 : (σ.comp (φ : MvPolynomial (Fin s) ℚ →+* AlgebraicClosure ℚ)) (p.coeff j) =
          eval₂ (algebraMap ℚ ℂ) (fun i ↦ σ (y i)) (p.coeff j) := by
        show σ (φ (p.coeff j)) = _
        rw [hφ, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
        congr 1
        exact Subsingleton.elim _ _
      rw [h1]
      exact norm_eval₂_le_of_norm_eq_one _ _ hz
end GroundTheory.Heights₂.Heights
