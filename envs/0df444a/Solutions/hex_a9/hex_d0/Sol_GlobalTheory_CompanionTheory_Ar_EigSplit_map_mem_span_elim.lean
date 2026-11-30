-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigSplit.map_mem_span_elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:08.844878+00:00
-- url     : https://prove2.me/submissions/89300b8a-cd1d-4356-84b7-aea07721c284

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigSplit
open Module NumberField
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.EigSplit
theorem _root_.solution {S : Type} [Semiring S] [Module S E] (e : E →ₗ[S] E) {J J' : Type}
    (f : J → E) (f' : J' → E) (hf : ∀ i, e (f i) = f i) (hf' : ∀ i, e (f' i) = 0) {w : E}
    (hw : w ∈ Submodule.span S (Set.range (Sum.elim f f'))) : e w ∈ Submodule.span S (Set.range f) := by
  have h : Submodule.span S (Set.range (Sum.elim f f')) ≤ (Submodule.span S (Set.range f)).comap e := by
    rw [Submodule.span_le]
    rintro _ ⟨i | i, rfl⟩
    · simp only [Sum.elim_inl, SetLike.mem_coe, Submodule.mem_comap, hf]
      exact Submodule.subset_span ⟨i, rfl⟩
    · simp only [Sum.elim_inr, SetLike.mem_coe, Submodule.mem_comap, hf']
      exact Submodule.zero_mem _
  exact h hw
end GlobalTheory.CompanionTheory.Ar.EigSplit
