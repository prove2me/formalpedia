-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.exists_theta_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:01.685886+00:00
-- url     : https://prove2.me/submissions/66640c6b-37b8-41d9-8453-4e13df495975

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_50.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_eq_of_generators
import Theorems.hex_b4.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_lp_base
import Theorems.hex_c4.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_lp_injective
import Theorems.hex_49.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_theta
import Theorems.hex_47.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_theta_differentiable
import Theorems.hex_3c.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_theta_add
import Theorems.hex_e0.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_theta_ne_zero_iff
import Theorems.hex_3c.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_val_ratio
import Theorems.hex_f6.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_eq_zero_of_smul_mem
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (L : LB A.left) (g : ℕ) (u : HolUnif A L g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ), L.IsLB → IsAbelianScheme A → Out.RelAmple A L → (∀ (l : u.Λ) i z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U i → u.fr i z = χ l * Complex.exp (Real.pi * (z ⬝ᵥ Hm.mulVec (star (l : Fin g → ℂ))) + Real.pi / 2 * ((l : Fin g → ℂ) ⬝ᵥ Hm.mulVec (star (l : Fin g → ℂ)))) * u.fr i (z + l)) → ∃ (N : ℕ) (J : Type) (Θ : J → (Fin g → ℂ) → ℂ), 0 < N ∧ (∀ i, Differentiable ℂ (Θ i)) ∧ (∀ i (l : u.Λ) z, Θ i (z + l) = (χ l * Complex.exp (Real.pi * (z ⬝ᵥ Hm.mulVec (star (l : Fin g → ℂ))) + Real.pi / 2 * ((l : Fin g → ℂ) ⬝ᵥ Hm.mulVec (star (l : Fin g → ℂ))))) ^ N * Θ i z) ∧ (∃ i, Θ i ≠ 0) ∧ ∀ w : Fin g → ℂ, w ≠ 0 → ¬ ∀ i (t : ℂ) z, Θ i (z + t • w) = Θ i z := by
  intro A _ L g u Hm χ hL _ hamp hlaw
  obtain ⟨N, hN, M, s, hcov, H⟩ := hamp ⊤ (isAffineOpen_top _)
  choose Θ hΘ using fun i => exists_theta u hL (s i)
  obtain ⟨i, hi0⟩ : ∃ i, Θ i 0 ≠ 0 := by
    have hm : (lp (u.ex 0)) (default : PrimeSpectrum ℂ) ∈ ⨆ i, Out.nonzeroLocus (s i) := by
      rw [hcov]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hm
    exact ⟨i, (theta_ne_zero_iff hL (hΘ i) 0).2 ((GlobalTheory.top_le_preimage_iff_mem _ _).2 hi)⟩
  refine ⟨N, Fin (M + 1), Θ, hN, fun i => theta_differentiable hL (hΘ i),
    fun i l z => theta_add hL (hΘ i) l z _ fun i' h => hlaw l i' z h,
    ⟨i, fun h => hi0 (by rw [h]; rfl)⟩, fun w hw hinv => hw ?_⟩
  obtain ⟨haff, r, hr, hs⟩ := H i
  have hconst : ∀ j (t : ℂ), Θ j (t • w) = Θ j 0 := fun j t => by simpa using hinv j t 0
  have hD0 := (theta_ne_zero_iff hL (hΘ i) 0).1 hi0
  have hD : ∀ t : ℂ, ⊤ ≤ (lp (u.ex (t • w))) ⁻¹ᵁ Out.nonzeroLocus (s i) := fun t =>
    (theta_ne_zero_iff hL (hΘ i) _).1 (by rw [hconst]; exact hi0)
  have hy : ∀ t : ℂ, lp (u.ex (t • w)) = lp (u.ex 0) := fun t =>
    eq_of_generators (A.hom ∣_ ⊤) haff r hs (hD t) hD0 (lp_base _ _) fun j => by
      have h1 := val_ratio hL (hΘ i) (hΘ j) (r j) (hr j) (t • w) (hD t)
      have h2 := val_ratio hL (hΘ i) (hΘ j) (r j) (hr j) 0 hD0
      rw [hconst, hconst] at h1
      exact mul_right_cancel₀ hi0 (h1.trans h2.symm)
  refine eq_zero_of_smul_mem u.Λ u.discrete w fun t => (u.ker _).1 ?_
  rw [lp_injective (hy t)]
  exact (u.ker 0).2 (zero_mem _)
end GlobalTheory.CompanionTheory.Ar.SecTheta
