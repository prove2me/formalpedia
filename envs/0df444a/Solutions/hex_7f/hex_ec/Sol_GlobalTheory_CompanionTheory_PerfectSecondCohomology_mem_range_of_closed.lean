-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.mem_range_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:46:09.837131+00:00
-- url     : https://prove2.me/submissions/52b6d65f-e588-444c-b5ac-0b4d37958f25

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R : Type} [CommRing R] {A₀ A₁ A₂ D₀ D₁ D₂ : Type}
  [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
  (k : Type) [AddCommGroup k] [Module R k]
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution (a : A₀ →ₗ[R] A₁) (b : A₁ →ₗ[R] A₂) (d : D₀ →ₗ[R] D₁) (d' : D₁ →ₗ[R] D₂)
    (ψ : A₁ →ₗ[R] D₁) (ψ' : A₂ →ₗ[R] D₂) (hψ : ψ' ∘ₗ b = d' ∘ₗ ψ) (S : Submodule R A₁)
    (haS : LinearMap.range a ≤ S) (hSb : S ≤ LinearMap.ker b)
    (hq : ∀ x, b.lTensor k x = 0 → (∃ y, d.lTensor k y = ψ.lTensor k x) → ∃ y, a.lTensor k y = x)
    (hs : ∀ z, d'.lTensor k z = 0 → ∃ (s : k ⊗[R] S) (y : k ⊗[R] D₀),
      ψ.lTensor k (S.subtype.lTensor k s) - z = d.lTensor k y)
    (x : k ⊗[R] A₁) (hx : b.lTensor k x = 0) : x ∈ LinearMap.range (S.subtype.lTensor k) := by
  have hbS : b ∘ₗ S.subtype = 0 := LinearMap.ext fun s ↦ hSb s.2
  have hbS' : ∀ s, b.lTensor k (S.subtype.lTensor k s) = 0 := fun s ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hbS, LinearMap.lTensor_zero]; rfl
  have hz : d'.lTensor k (ψ.lTensor k x) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← hψ, LinearMap.lTensor_comp,
      LinearMap.comp_apply, hx, map_zero]
  obtain ⟨s, y, hy⟩ := hs _ hz
  obtain ⟨u, hu⟩ := hq (S.subtype.lTensor k s - x) (by rw [map_sub, hbS', hx, sub_zero])
    ⟨y, by rw [map_sub, hy]⟩
  let a' : A₀ →ₗ[R] S := a.codRestrict S fun v ↦ haS ⟨v, rfl⟩
  have ha' : S.subtype ∘ₗ a' = a := LinearMap.ext fun _ ↦ rfl
  refine ⟨s - a'.lTensor k u, ?_⟩
  rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ha', hu]
  abel
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
