-- Prove2me | solution 1 for GlobalTheory.FamAlg.projective_of_veryDense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:36:32.748848+00:00
-- url     : https://prove2.me/submissions/a8839673-2dc2-4b6c-80f6-f0307625049a

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
import Theorems.hex_04.hex_cc.Thm_GlobalTheory_projective_of_finite_of_isLocallyConstant_finrank_fiber


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont
namespace GlobalTheory.FamAlg
theorem _root_.solution {R : Type} [CommRing R] [IsReduced R] {P : Set (Ideal R)} (hP : VeryDense P)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (r : ℚ)
    (h : ∀ q : PrimeSpectrum R, q.asIdeal ∈ P →
      (finrank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[R] M) : ℚ) = r) :
    Module.Projective R M := by
  have key : ∀ q : PrimeSpectrum R,
      (finrank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[R] M) : ℚ) = r := by
    intro q
    obtain ⟨_, ⟨f, rfl⟩, hqf, hf⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff).1
      (eventually_finrank_fiber_le (M := M) q)
    obtain ⟨p, hp, hpp, hqp, hfp⟩ := hP q.asIdeal f q.isPrime hqf
    rw [← h ⟨p, hpp⟩ hp]
    congr 1
    refine le_antisymm ?_ (hf (show (⟨p, hpp⟩ : PrimeSpectrum R) ∈ _ from hfp))
    have hs : q ⤳ (⟨p, hpp⟩ : PrimeSpectrum R) := (PrimeSpectrum.le_iff_specializes _ _).1 hqp
    exact (hs.nhds_le_nhds.trans' (pure_le_nhds q)) (eventually_finrank_fiber_le (M := M) ⟨p, hpp⟩)
  refine projective_of_finite_of_isLocallyConstant_finrank_fiber
    (IsLocallyConstant.of_constant _ fun p q => ?_)
  exact_mod_cast (key p).trans (key q).symm
end GlobalTheory.FamAlg
