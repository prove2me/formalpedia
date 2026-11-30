-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamConstr.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:12:03.738172+00:00
-- url     : https://prove2.me/submissions/1662936d-3dcd-4e8a-bbb9-084ee949758e

import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_de.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AffineGenerators
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFacts
import Theorems.hex_c0.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamConstr
variable (o : Type) [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
variable {x : (Σ k, ι k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.FamConstr
theorem _root_.solution {A : (∀ k, ι k) → AddSubgroup V} {B : (∀ k, ι k) → AddSubgroup V₁}
    (hA : IsLatFamily o x A) (hB : IsLatFamily o x B) :
    IsLatFamily o x fun c => (A c).prod (B c) := by
  refine ⟨fun c hc a ha v hv => ?_, fun c t hc ht v hv => ?_⟩
  · have h := AddSubgroup.mem_prod.1 hv
    exact AddSubgroup.mem_prod.2 ⟨hA.1 c hc a ha _ h.1, hB.1 c hc a ha _ h.2⟩
  · have h := AddSubgroup.mem_prod.1 hv
    obtain ⟨m₁, h₁⟩ := hA.2 c t hc ht _ h.1
    obtain ⟨m₂, h₂⟩ := hB.2 c t hc ht _ h.2
    exact ⟨m₁ + m₂, AddSubgroup.mem_prod.2 ⟨up hA ht (Nat.le_add_right _ _) h₁,
      up hB ht (Nat.le_add_left _ _) h₂⟩⟩
end GlobalTheory.CompanionTheory.Ar.Num.FamConstr
