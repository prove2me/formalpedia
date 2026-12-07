-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicFourier.continuous_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:47.830486+00:00
-- url     : https://prove2.me/submissions/7e7b3a73-4193-42d3-9265-1dda44f7ef87

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_cd.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementarySubgroupInvariance
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.CompactAbelianFourier
open scoped NumberField.AdeleRing ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicFourier
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GlobalTheory.CompanionTheory.AdelicFourier
theorem _root_.solution {f : (ι → 𝔸[K]) → ℂ} (hc : Continuous f)
    (hper : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x) :
    ∃ φ : C(VecQuot K ι, ℂ), ∀ x, φ (toQuot x) = conj (f x) := by
  have hs : ∀ a b : ι → 𝔸[K], (QuotientAddGroup.leftRel (vecLattice K ι)) a b → f a = f b := by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    have e := hper _ hab a
    have e2 : -a + b + a = b := by abel
    rw [e2] at e
    exact e.symm
  refine ⟨⟨fun q => conj (Quotient.liftOn' (Multiplicative.toAdd q) f hs), ?_⟩, fun x => rfl⟩
  exact Complex.continuous_conj.comp ((hc.quotient_liftOn' hs).comp continuous_toAdd)
end GlobalTheory.CompanionTheory.AdelicFourier
