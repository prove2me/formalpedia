-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.exists_point_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:37.408908+00:00
-- url     : https://prove2.me/submissions/35e42038-ad70-4cc7-b6f5-0daa41952c2d

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_02.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVar
import Definitions.hex_be.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularValuesInAdjoinedField
import Definitions.hex_58.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothChartOfNonzero
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPoint
import Definitions.hex_6a.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousLiftToJoin
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {X : Scheme.{0}} {W₀ : X.Opens} (hW₀ : IsAffineOpen W₀) {F : Type} [Field F]
    (ψ : Γ(X, W₀) →+* F) : ∃ t ∈ W₀, ∀ a : Γ(X, W₀), t ∈ X.basicOpen a ↔ ψ a ≠ 0 := by
  let P : PrimeSpectrum Γ(X, W₀) := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  refine ⟨hW₀.fromSpec P, ?_, fun a => ?_⟩
  · have := hW₀.range_fromSpec
    have h2 : hW₀.fromSpec P ∈ Set.range hW₀.fromSpec := ⟨P, rfl⟩
    rw [this] at h2
    exact h2
  · have h := hW₀.fromSpec_preimage_basicOpen a
    have h2 : hW₀.fromSpec P ∈ X.basicOpen a ↔ P ∈ hW₀.fromSpec ⁻¹ᵁ X.basicOpen a := Iff.rfl
    rw [h2, h]
    change a ∉ RingHom.ker ψ ↔ _
    rw [RingHom.mem_ker]
end GlobalTheory.CompanionTheory.Ar.Giv
