-- Prove2me | solution 1 for Formalism.MainNotions.N.cj_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:56:04.33878+00:00
-- url     : https://prove2.me/submissions/eea42f89-4168-4401-96bf-db2e35439886

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_3a.hex_3f.Thm_Formalism_MainNotions_N_cj_of_exact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
variable {PD}
namespace Formalism.MainNotions.N
theorem _root_.solution (hF : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAt PD LL O) {S : (K →ₐ[Qp] LL) → Set ℤ} (A : GRep G Qp LL O)
    (U : Submodule LL A.V) (hU : ∀ g, ∀ u ∈ U, A.ρ g u ∈ U) (hA : CJ PD A S) : CJ PD (A.sub U hU) S := by
  have h5 : LinearMap.range U.subtype = LinearMap.ker U.mkQ :=
    (Submodule.range_subtype U).trans (Submodule.ker_mkQ U).symm
  exact (cj_of_exact hF (A.sub U hU) A (A.quot U hU) U.subtype U.mkQ (fun g x => rfl) (fun g x => rfl)
    Subtype.coe_injective (Submodule.mkQ_surjective U) h5 hA).1
end Formalism.MainNotions.N
