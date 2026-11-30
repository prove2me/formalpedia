-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_mul_congruenceSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:02:53.065624+00:00
-- url     : https://prove2.me/submissions/736fd9d3-b57d-4ebf-b78c-8a01ef491642

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_cf.hex_b5.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_invariant
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsSchwartzBruhat
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) :
    ∃ r : ℕ, ∀ X : Matrix (Fin n) (Fin n) F, ∀ k ∈ congruenceSubgroup F n r,
      Φ (X * (k : Matrix (Fin n) (Fin n) F)) = Φ X := by
  obtain ⟨r₀, A, hinv, hsupp⟩ := hΦ.exists_invariant
  have hϖ : (uniformizer F : F) ≠ 0 := Cartan.uniformizer_ne_zero F

  have key : ∀ X : Matrix (Fin n) (Fin n) F, Φ X ≠ 0 → ∀ k ∈ congruenceSubgroup F n (r₀ + A),
      Φ (X * (k : Matrix (Fin n) (Fin n) F)) = Φ X := by
    intro X hX k hk
    obtain ⟨-, hk⟩ := (mem_congruenceSubgroup_iff F n).1 hk
    have ha : ∀ i j, ∃ a ∈ 𝒪[F], (k : Matrix (Fin n) (Fin n) F) i j -
        (1 : Matrix (Fin n) (Fin n) F) i j = (uniformizer F : F) ^ (r₀ + A) * a := by
      intro i j
      refine ⟨((k : Matrix (Fin n) (Fin n) F) i j - (1 : Matrix (Fin n) (Fin n) F) i j) /
        (uniformizer F : F) ^ (r₀ + A), ?_, by field_simp⟩
      rw [Valuation.mem_integer_iff, map_div₀, map_pow]
      exact div_le_one_of_le₀ (hk i j) zero_le
    choose a ha hka using ha
    have hXA := hsupp X hX
    have hY : ∀ i j, ∃ b ∈ 𝒪[F], (X * ((k : Matrix (Fin n) (Fin n) F) - 1)) i j =
        (uniformizer F : F) ^ r₀ * b := by
      intro i j
      refine ⟨∑ l, ((uniformizer F : F) ^ A * X i l) * a l j,
        Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hXA i l) (ha l j), ?_⟩
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.sub_apply, hka l j, pow_add]
      ring
    have := hinv X _ hY
    rwa [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel] at this
  refine ⟨r₀ + A, fun X k hk => ?_⟩
  by_cases hX : Φ X = 0
  · rw [hX]
    by_contra hne
    have h2 := key _ hne k⁻¹ (inv_mem hk)
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at h2
    exact hne (h2.symm.trans hX)
  · exact key X hX k hk
end IsSchwartzBruhat
end GroundTheory.Automorphic.GodementJacquet
