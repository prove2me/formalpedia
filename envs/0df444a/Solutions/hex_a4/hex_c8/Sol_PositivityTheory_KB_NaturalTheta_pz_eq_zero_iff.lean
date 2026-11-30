-- Prove2me | solution 1 for PositivityTheory.KB.NaturalTheta.pz_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:40.061514+00:00
-- url     : https://prove2.me/submissions/9e41073c-fce7-4166-8f0a-7c83a8471b4e

import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains
import Definitions.hex_0d.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ICyclesInjective
import Theorems.hex_1e.hex_d0.Thm_PositivityTheory_KB_NaturalTheta_i_cz
import Theorems.hex_56.hex_ab.Thm_PositivityTheory_KB_NaturalTheta_iCycles_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory groupHomology UpperTheory.V.KL Finsupp
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable (G : Type) [Group G]
variable (k : ℕ)
namespace PositivityTheory.KB.NaturalTheta
theorem _root_.solution (x : LinearMap.ker (Dz G k)) :
    pz G k x = 0 ↔ x.1 ∈ LinearMap.range (Dz G (k + 1)) := by
  set K := inhomogeneousChains (Rep.trivial ℤ G ℤ) with hK
  have hex := ShortComplex.exact_of_g_is_cokernel
    (S := ShortComplex.mk (K.toCycles (k + 2) (k + 1)) (K.homologyπ (k + 1))
      (K.toCycles_comp_homologyπ (k + 2) (k + 1)))
    (K.homologyIsCokernel (k + 2) (k + 1) (by simp))
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have hti : ∀ w, (iCycles (Rep.trivial ℤ G ℤ) (k + 1)).hom ((K.toCycles (k + 2) (k + 1)).hom w)
      = Dz G (k + 1) w := by
    intro w
    have h0 := congrArg (fun φ => φ.hom w) (K.toCycles_i (k + 2) (k + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h0
    rw [← d_hom]
    exact h0
  constructor
  · intro h0
    obtain ⟨w, hw⟩ := hex (cz G k x) h0
    refine ⟨w, ?_⟩
    rw [← hti, ← i_cz G k x]
    exact congrArg _ hw
  · rintro ⟨w, hw⟩
    have hc : (K.toCycles (k + 2) (k + 1)).hom w = cz G k x := by
      apply iCycles_injective
      rw [hti, i_cz, hw]
    simp only [pz, LinearMap.comp_apply, ← hc]
    have h1 := congrArg (fun φ => φ.hom w) (K.toCycles_comp_homologyπ (k + 2) (k + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    exact h1
end PositivityTheory.KB.NaturalTheta
