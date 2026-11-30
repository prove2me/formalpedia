-- Prove2me | solution 1 for MarkovScattering.ParticleRootMass.survey_spatialWilson_tendsto_maxwellJoint
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:23:08.696858+00:00
-- url     : https://prove2.me/submissions/2d6fb1ec-234f-4b33-a9a8-d60bd3071a13

import Definitions.hex_75.hex_b1.Def_MarkovScatteringJoint_ParticleRootMassPhotonJoint

namespace MarkovScattering.ParticleRootMass

open scoped BigOperators Matrix Topology
open Filter ParticleDiracLine
open ParticlePhoton (bitSign maxwellRho maxwellSpatial)
open ParticlePhoton.Limit (latticeMode amputate latticeSource finiteSpatialResponse_tendsto_orders)

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
/-- The continuum momentum of a subset is the incoming electron momentum
plus precisely the transferred four-momenta in that subset. -/
private theorem latticeMode_zero_subset (t : ℝ) (p : Fin 3 → ℝ) (ω : J → ℝ)
    (k : J → Fin 3 → ℝ) (S : Finset J) :
    latticeMode 0 (t + ∑ j ∈ S, ω j) (fun d => p d + ∑ j ∈ S, k j d) =
      sourceMomentum (latticeMode 0 t p) (fun j => latticeMode 0 (ω j) (k j)) S := by
  funext i
  refine Fin.cases ?_ (fun d => ?_) i
  · simp [sourceMomentum, latticeMode, Finset.sum_apply]
  · simp [sourceMomentum, latticeMode, ParticlePhoton.freeSlope, Finset.sum_apply]

private theorem positive_maxwellFrequency (k : Fin 3 → ℝ) (h : k ≠ 0) :
    0 < maxwellSpatial 0 k := by
  have hn : 0 ≤ maxwellSpatial 0 k := Real.sqrt_nonneg _
  obtain ⟨d,hd⟩ : ∃ d, k d ≠ 0 := by
    by_contra! hh
    exact h (funext hh)
  have hs : 0 < ∑ i, k i ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hd) (Finset.single_le_sum
      (f := fun i => k i ^ 2) (fun i _ => sq_nonneg (k i)) (Finset.mem_univ d))
  have hf := ParticlePhoton.maxwellSpatial_massless k
  by_contra! he
  have hz := le_antisymm he hn
  simp [hz] at hf
  exact hs.ne' hf.symm

end
end MarkovScattering.ParticleRootMass

open scoped BigOperators Matrix Topology
open Filter MarkovScattering MarkovScattering.ParticleRootMass MarkovScattering.ParticleDiracLine
open MarkovScattering.ParticlePhoton (bitSign maxwellRho maxwellSpatial)
open MarkovScattering.ParticlePhoton.Limit (latticeMode amputate latticeSource finiteSpatialResponse_tendsto_orders)

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem solution
    (clock g gp radius : ℝ) (L : FamilyLaw) (root : RootPair) (i : Fin 3)
    (hg : 0 < g) (hp : 0 < gp) (hr : radius ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (p : Fin 3 → ℝ)
    (k : J → Fin 3 → ℝ) (hk : ∀ j, k j ≠ 0) (incoming : J → Bool)
    (ε : J → Fin 3 → ℂ) (u v : Spinor)
    (hreg : ∀ S, S ≠ ∅ → S ≠ Finset.univ →
      virtuality (sourceMomentum (latticeMode 0 t p)
        (fun j => latticeMode 0 (photonTransferEnergy (incoming j) (k j)) (k j)) S)
        (clock * gain L i : ℝ) ≠ 0) :
    let surveyReading := survey clock g gp radius L root
    let m := surveyReading.signedMass i
    let c := surveyReading.coupling
    let ω := fun j => photonTransferEnergy (incoming j) (k j)
    let E := fun S => t + ∑ j ∈ S, ω j
    let P := fun S d => p d + ∑ j ∈ S, k j d
    let D := fun a => amputate (fun S => freeKinetic (latticeMode a (E S) (P S)) (m : ℂ))
    let V := fun j => (c : ℂ) • slash (Fin.cases 0 (ε j))
    let ρ := fun j => maxwellRho δ (maxwellSpatial 0 (k j))
    ((∀ x : J → (J → Bool × Bool), 0 < externalLaw (resolvedBitLaw ρ) x) ∧
      (∑ x : J → (J → Bool × Bool), externalLaw (resolvedBitLaw ρ) x) = 1) ∧
    Tendsto (fun a => v ⬝ᵥ fun d =>
      ((sourcedKinetic (D a) (latticeSource a c P k ε))⁻¹ *ᵥ sourceBoundary u) (d,Finset.univ))
      (𝓝[≠] 0)
      (𝓝 (maxwellJointReading δ k (D 0) V u v)) := by
  dsimp only
  rw [survey_mass, survey_coupling _ _ _ _ _ _ hg hp hr]
  let m : ℝ := clock * gain L i
  let c : ℝ := neutralCurrent g gp root (ParticleSpecies.Bosons.photonAxis g gp) / fieldNorm g gp
  let ω := fun j => photonTransferEnergy (incoming j) (k j)
  let E := fun S => t + ∑ j ∈ S, ω j
  let P := fun S d => p d + ∑ j ∈ S, k j d
  let D := fun a => amputate (fun S => freeKinetic (latticeMode a (E S) (P S)) (m : ℂ))
  let G := fun a => amputate (fun S => freePropagator (latticeMode a (E S) (P S)) (m : ℂ))
  let V := fun j => (c : ℂ) • slash (Fin.cases 0 (ε j))
  let ρ := fun j => maxwellRho δ (maxwellSpatial 0 (k j))
  have hρ (j : J) : 0 < ρ j := ParticlePhoton.maxwellRho_pos _ _
  have hρ' (j : J) : ρ j < 1 := ParticlePhoton.maxwellRho_lt_one hδ (positive_maxwellFrequency _ (hk j))
  obtain ⟨hpos, hsum⟩ := resolvedBitLaw_probability ρ (fun j => (hρ j).le) hρ'
  constructor
  · refine ⟨fun x => Finset.prod_pos (fun j _ => hpos (x j)), ?_⟩
    exact (externalLaw_probability (resolvedBitLaw ρ) (fun x => (hpos x).le) hsum).2
  have hroute (S : Finset J) : latticeMode 0 (E S) (P S) =
      sourceMomentum (latticeMode 0 t p) (fun j => latticeMode 0 (ω j) (k j)) S :=
    latticeMode_zero_subset t p ω k S
  have hvirt (S : Finset J) (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
      virtuality (latticeMode 0 (E S) (P S)) (m : ℂ) ≠ 0 := by
    rw [hroute]
    exact hreg S h₀ h₁
  have hl := finiteSpatialResponse_tendsto_orders c m E P k ε u hvirt
  have hf : Continuous (fun z : SourceRegister J → ℂ =>
      v ⬝ᵥ (fun d => z (d,Finset.univ))) := by
    unfold dotProduct
    exact continuous_finset_sum _ (fun d _ => continuous_const.mul (continuous_apply (d,Finset.univ)))
  have hcont := hf.continuousAt.tendsto.comp hl
  have hG : G 0 = amputatedDiagonal (fun S => freePropagator
      (sourceMomentum (latticeMode 0 t p) (fun j => latticeMode 0 (ω j) (k j)) S) (m : ℂ)) := by
    funext S
    simp [G, amputate, amputatedDiagonal, hroute]
  have hD : D 0 = amputatedDiagonal (fun S => freeKinetic
      (sourceMomentum (latticeMode 0 t p) (fun j => latticeMode 0 (ω j) (k j)) S) (m : ℂ)) := by
    funext S
    simp [D, amputate, amputatedDiagonal, hroute]
  have hej : maxwellJointReading δ k (D 0) V u v =
      affineResponseObserve (G 0) V u v := by
    rw [hD, hG]
    exact (by
      simpa only [maxwellJointReading, V, slash_smul] using
        diracExternal_joint (I := J) (m : ℂ) (latticeMode 0 t p)
          (fun j => latticeMode 0 (ω j) (k j)) (fun j => (c : ℂ) • Fin.cases 0 (ε j)) u v hreg ρ hρ)
  rw [hej, affineResponseObserve_eq_orders]
  exact hcont
