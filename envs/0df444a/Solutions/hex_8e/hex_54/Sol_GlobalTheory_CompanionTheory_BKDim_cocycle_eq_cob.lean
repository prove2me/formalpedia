-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BKDim.cocycle_eq_cob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:06:55.350206+00:00
-- url     : https://prove2.me/submissions/8f611a60-f114-4bc3-b669-198054d1ec5a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_b3.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LinearRelationExactSequenceDimStatement
import Definitions.hex_f8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TmulOneMemDcris
import Theorems.hex_b6.hex_ff.Thm_GlobalTheory_BKRightExact_tmul_one_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
include PD
namespace GlobalTheory.CompanionTheory.BKDim
theorem _root_.solution {c : G → V} {v : V} {x : V ⊗[Qp] B}
    (hc : ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) (hx : x = v ⊗ₜ[Qp] (1 : B)) :
    c ∈ B1 ρ := by
  refine ⟨v, funext fun g => GlobalTheory.BKRightExact.tmul_one_injective PD ?_⟩
  have : cob ρ v g = ρ g v - v := rfl
  rw [this, hc g, hx, actVB_tmul_one, sub_tmul]
end GlobalTheory.CompanionTheory.BKDim
