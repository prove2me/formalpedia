-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IsoTypes.commute_of_inner_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:28.098357+00:00
-- url     : https://prove2.me/submissions/d61842c2-0982-4803-a42d-2d4312ccfc76

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFiniteStatement
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_1b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutMult
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsoTypes
variable {G K : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ρ : G →* (K →L[ℂ] K)}
namespace GlobalTheory.CompanionTheory.IsoTypes
theorem _root_.solution {Γ : Type} [MeasurableSpace Γ] {μ : Measure Γ} {p : Γ → G} {f : Γ → ℂ}
    {A : K →L[ℂ] K} (hA : ∀ y x, ⟪y, A x⟫_ℂ = ∫ g, f g * ⟪y, ρ (p g) x⟫_ℂ ∂μ) {S : K →L[ℂ] K}
    (hS : S ∈ homIn ρ ρ ⊤) (x : K) : A (S x) = S (A x) := ext_inner_left ℂ fun y => by
  rw [← ContinuousLinearMap.adjoint_inner_left S, hA, hA]
  refine integral_congr_ae (.of_forall fun g => ?_)
  change f g * _ = f g * _
  rw [← hS.2, ContinuousLinearMap.adjoint_inner_left]
end GlobalTheory.CompanionTheory.IsoTypes
