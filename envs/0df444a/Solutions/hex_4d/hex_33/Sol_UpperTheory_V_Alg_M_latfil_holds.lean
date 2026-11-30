-- Prove2me | solution 1 for UpperTheory.V.Alg.M.latfil_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:09:48.023547+00:00
-- url     : https://prove2.me/submissions/96418ee4-66ed-4df9-9d9b-9b978698a13e

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_6a.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_NegWeightLe
import Definitions.hex_15.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_Satfil
import Definitions.hex_13.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_Latfil
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_98.hex_77.Thm_UpperTheory_V_Alg_M_fil_holds
import Theorems.hex_d1.hex_fd.Thm_UpperTheory_V_Alg_M_mem_oz
import Theorems.hex_66.hex_63.Thm_UpperTheory_V_Alg_M_satfil_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Alg.M.mem_oz


section
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
section SlopeTestRemainingChoices
variable {O A E τ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing E] [Algebra O E]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜] (wt : τ → ℤ) (φ : A →ₐ[O] MvPowerSeries τ E)
private theorem fil_of_wt {j : ℤ} {g : MvPowerSeries τ E} (hg : g ∈ wtPart E wt j) : g ∈ fil E wt (-j).toNat :=
  (fil_holds E τ wt 0 0 g g (mem_fil_zero wt g) (mem_fil_zero wt g)).2 j hg
private theorem sf_mul {j j' : ℤ} {n n' : ℕ} {M M' : Submodule (𝒜 0) A} (h : M ≤ sf 𝒜 wt φ j n)
    (h' : M' ≤ sf 𝒜 wt φ j' n') : M * M' ≤ sf 𝒜 wt φ (j + j') (n + n') := by
  rw [Submodule.mul_le]
  intro a ha b hb
  obtain ⟨ha1, ha2⟩ := h ha
  obtain ⟨hb1, hb2⟩ := h' hb
  refine ⟨SetLike.GradedMul.mul_mem ha1 hb1, ?_⟩
  rw [map_mul]
  exact fil_mul wt ha2 hb2
private theorem sf_pow {j : ℤ} {n : ℕ} {M : Submodule (𝒜 0) A} (h : M ≤ sf 𝒜 wt φ j n) (k : ℕ) :
    M ^ k ≤ sf 𝒜 wt φ (k * j) (k * n) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [Submodule.one_le]
    refine ⟨SetLike.GradedOne.one_mem, ?_⟩
    exact mem_fil_zero wt _
  | succ k ih =>
    have := sf_mul 𝒜 wt φ ih h
    rw [pow_succ]
    convert this using 2 <;> push_cast <;> ring
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
namespace UpperTheory.V.Alg.M
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
      (A : Type) [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜] [IsCO O (𝒜 0)] (x : A →ₐ[O] O), IsWRing 𝒜 x →
    ∀ (τ : Type) [Fintype τ] (wt : τ → ℤ) (φ : A →ₐ[O] MvPowerSeries τ (FractionRing O)), IsChart0 𝒜 x wt φ →
    ∀ F ∈ 𝒜 (-1), F ∈ satSq x → ∀ (μ : Fin 3 →₀ ℕ) (f : A), f ∈ lat (mN 𝒜 F) μ →
      f ∈ 𝒜 (2 * ((μ 1 : ℤ) - μ 0 - μ 2)) ∧ φ f ∈ fil (FractionRing O) wt (2 * μ 0 + 4 * μ 2) := by
  intro O _ _ _ _ _ A _ _ 𝒜 _ _ x hW τ _ wt φ hφ F hF hFs μ f hf
  have h0 : oz 𝒜 (-2) ≤ sf 𝒜 wt φ (-2) 2 := fun g hg => ⟨hg, fil_of_wt wt (hφ.graded (-2) g hg)⟩
  have h1 : oz 𝒜 2 ≤ sf 𝒜 wt φ 2 0 := fun g hg => ⟨hg, mem_fil_zero wt _⟩
  have hF2 : φ F ∈ fil (FractionRing O) wt 2 := (satfil_holds O A 𝒜 x hW τ wt φ hφ).1 F hF hFs
  have h2 : Submodule.span (𝒜 0) {F ^ 2} ⊔ oz 𝒜 (-2) * oz 𝒜 (-2) * oz 𝒜 2 ≤ sf 𝒜 wt φ (-2) 4 := by
    refine sup_le ?_ (sf_mul 𝒜 wt φ (sf_mul 𝒜 wt φ h0 h0) h1)
    rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨sq_mem_neg 𝒜 hF, ?_⟩
    rw [sq, map_mul]
    exact fil_mul wt hF2 hF2
  rw [lat, Fin.prod_univ_three] at hf
  have key := sf_mul 𝒜 wt φ (sf_mul 𝒜 wt φ (sf_pow 𝒜 wt φ h0 (μ 0)) (sf_pow 𝒜 wt φ h1 (μ 1)))
    (sf_pow 𝒜 wt φ h2 (μ 2)) hf
  have e1 : 2 * ((μ 1 : ℤ) - μ 0 - μ 2) = μ 0 * (-2) + μ 1 * 2 + μ 2 * (-2) := by ring
  have e2 : 2 * μ 0 + 4 * μ 2 = μ 0 * 2 + μ 1 * 0 + μ 2 * 4 := by ring
  rw [e1, e2]
  exact key
end UpperTheory.V.Alg.M
