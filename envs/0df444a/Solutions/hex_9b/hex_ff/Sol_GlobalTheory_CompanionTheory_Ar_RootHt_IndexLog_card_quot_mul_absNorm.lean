-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog.card_quot_mul_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:34:38.840682+00:00
-- url     : https://prove2.me/submissions/4cf4247d-8483-4649-bb7d-dd8e7460f8d8

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_23.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseHeight
import Definitions.hex_c3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBound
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (𝓞 L) M] (ψ : M →ₗ[𝓞 L] 𝓞 L) (s : M) :
    Nat.card (M ⧸ Submodule.comap ψ (Ideal.span {ψ s} : Ideal (𝓞 L))) * Ideal.absNorm (LinearMap.range ψ) =
      Ideal.absNorm (Ideal.span {ψ s} : Ideal (𝓞 L)) := by
  set T : Ideal (𝓞 L) := Ideal.span {ψ s} with hT
  have hST : T ≤ LinearMap.range ψ :=
    (Ideal.span_singleton_le_iff_mem _).mpr ⟨s, rfl⟩
  have h := Submodule.card_quotient_mul_card_quotient (LinearMap.range ψ) T hST
  have hk : LinearMap.ker (T.mkQ ∘ₗ ψ) = Submodule.comap ψ T := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : LinearMap.range (T.mkQ ∘ₗ ψ) = (LinearMap.range ψ).map T.mkQ := LinearMap.range_comp _ _
  have hc : Nat.card (M ⧸ Submodule.comap ψ T) = Nat.card ((LinearMap.range ψ).map T.mkQ) := by
    rw [← hk, ← hr]
    exact Nat.card_congr (T.mkQ ∘ₗ ψ).quotKerEquivRange.toEquiv
  rw [hc]
  simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact h
end GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
