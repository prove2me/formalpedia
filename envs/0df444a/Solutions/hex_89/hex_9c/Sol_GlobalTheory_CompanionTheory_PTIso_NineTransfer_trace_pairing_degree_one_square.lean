-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PTIso.NineTransfer.trace_pairing_degree_one_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T12:55:28.367995+00:00
-- url     : https://prove2.me/submissions/37e64f0e-57ae-43f6-9e12-1622248edf39

import Mathlib
import Definitions.hex_43.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GelfandSpectralNormalisation_NormalisedInvariants_PTConclAt
import Definitions.hex_03.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NineTermExactIff
import Definitions.hex_e1.hex_87.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_TransportA
import Definitions.hex_74.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateSequenceTransport
import Theorems.hex_65.hex_00.Thm_GlobalTheory_CompanionTheory_PTIso_NineTransfer_piE_apply
import Theorems.hex_e6.hex_ea.Thm_GlobalTheory_CompanionTheory_PTIso_subgroupIso_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.PTIso.subgroupIso_coe


attribute [local simp] GlobalTheory.CompanionTheory.PTIso.NineTransfer.piE_apply

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.PoitouTateConclusion GlobalTheory.CompanionTheory.PTIso ReciprocityTheory.Neutral.Bridge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PTIso GlobalTheory.CompanionTheory.PTIso.NineTransfer
variable {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R] {Γ Γ' : Type}
  [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] {I I' : Type} [Fintype I]
  [Fintype I'] {D : I → Type} {D' : I' → Type} [∀ i, Group (D i)] [∀ i, TopologicalSpace (D i)]
  [∀ i, Group (D' i)] [∀ i, TopologicalSpace (D' i)]
  (φ : ∀ i, D i →* Γ) (hφ : ∀ i, Continuous (φ i)) (φ' : ∀ i, D' i →* Γ')
  (hφ' : ∀ i, Continuous (φ' i)) (χ : Γ →* Rˣ) (χ' : Γ' →* Rˣ)
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (ρ : Representation R Γ M) (ρ' : Representation R Γ' M)
  (eG : Γ ≃ₜ* Γ') (eI : I ≃ I') (eD : ∀ i, D i ≃ₜ* D' (eI i))
  (hD : ∀ i d, φ' (eI i) (eD i d) = eG (φ i d)) (hχ : ∀ g, χ' (eG g) = χ g)
  (hc : ∀ g m, ρ' (eG g) m = ρ g m)
  (hd : ∀ g f, twDual χ' ρ' (eG g) f = twDual χ ρ g f)
  (hl : ∀ i d m, (ρ'.comp (φ' (eI i))) (eD i d) m = (ρ.comp (φ i)) d m)
variable (j : ∀ i, H2 ((charRep χ).comp (φ i)) →ₗ[R] R)
  (j' : ∀ i, H2 ((charRep χ').comp (φ' i)) →ₗ[R] R)
  (hj : ∀ (i : I) (z : Z2 ((charRep χ).comp (φ i))) (z' : Z2 ((charRep χ').comp (φ' (eI i)))),
    (∀ g h, z'.1 (eD i g, eD i h) = z.1 (g, h)) →
      j' (eI i) (Submodule.Quotient.mk z') = j i (Submodule.Quotient.mk z))
include hD hc hj
namespace GlobalTheory.CompanionTheory.PTIso.NineTransfer
theorem _root_.solution (hρ : ContAction ρ) (hρ' : ContAction ρ')
    (x : ∀ i', H1 (ρ'.comp (φ' i'))) (y : H1 (twDual χ' ρ')) :
    gtr1 φ hφ χ j ρ hρ (P1 φ φ' ρ ρ' eI eD hl x) (equivH1OfIso eG _ _ hd y) =
      gtr1 φ' hφ' χ' j' ρ' hρ' x y := by
  simp only [gtr1, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.proj_apply, LinearMap.flip_apply]
  rw [← Equiv.sum_comp eI]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show P1 φ φ' ρ ρ' eI eD hl x i =
    equivH1OfIso (eD i) (ρ'.comp (φ' (eI i))) (ρ.comp (φ i)) (hl i) (x (eI i)) from rfl]
  generalize x (eI i) = u
  induction y using Submodule.Quotient.induction_on with
  | H a =>
    induction u using Submodule.Quotient.induction_on with
    | H b =>
      refine (hj i _ _ fun g h => ?_).symm
      show (a.1 (φ' (eI i) (eD i g))) (ρ' (φ' (eI i) (eD i g)) (b.1 (eD i h))) =
        (a.1 (eG (φ i g))) (ρ (φ i g) (b.1 (eD i h)))
      rw [hD, hc]
end GlobalTheory.CompanionTheory.PTIso.NineTransfer
