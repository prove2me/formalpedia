-- Prove2me | solution 1 for PositivityTheory.TfC.OccursIff.admissible_and_equiv_of_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:02:50.760553+00:00
-- url     : https://prove2.me/submissions/70298ca8-2e02-4516-8967-7920ec01c6e3

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_3e.hex_3f.Def_Development_WeilBound_CuspidalAdmissibility_OccPair
import Definitions.hex_8a.hex_bc.Def_Development_WeilBound_CuspidalAdmissibility_OccTrace
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Definitions.hex_78.hex_54.Def_Development_WeilBound_CuspidalAdmissibility_OccursIff
import Theorems.hex_84.hex_73.Thm_PositivityTheory_TfC_OccursIff_Pair_admissible_and_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.OccursIff
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.TfC.OccursIff
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (σ : Representation ℂ G X) (π : Representation ℂ G Y)
    (hσ : GroundTheory.Automorphic.IsSmooth σ) (hσi : σ.IsIrreducible)
    (hπ : GroundTheory.Automorphic.IsAdmissible π) (hπi : π.IsIrreducible)
    (B : X →ₗ[ℂ] Y →ₗ⋆[ℂ] ℂ) (hB : ∀ g x y, B (σ g x) (π g y) = B x y) (hB0 : B ≠ 0)
    (C : Y →ₗ[ℂ] Y →ₗ⋆[ℂ] ℂ) (hC : ∀ g x y, C (π g x) (π g y) = C x y) (hC0 : C ≠ 0) :
    GroundTheory.Automorphic.IsAdmissible σ ∧ Nonempty (σ.Equiv π) :=
  PositivityTheory.TfC.OccursIff.Pair.admissible_and_equiv σ π hσ hσi hπ hπi B hB hB0 C hC hC0
end PositivityTheory.TfC.OccursIff
