-- Prove2me | solution 2 for GlobalTheory.TorsLL.tors_repX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:07.132228+00:00
-- url     : https://prove2.me/submissions/080123f2-7cd9-43a9-b583-8c512b102ecc

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_43.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSmulCocycleEqCoboundary
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEquivariant
import Definitions.hex_f9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationallyStatement
import Definitions.hex_25.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionExponentDevissageCommRing
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHyp
import Theorems.hex_67.hex_44.Thm_GlobalTheory_TorsLL_repX_res
import Theorems.hex_51.hex_2e.Thm_GlobalTheory_TorsLL_tors_of_subgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.TorsLL
namespace GlobalTheory.TorsLL
theorem _root_.solution {O Γ WC : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [CommRing WC]
    [Algebra O WC] {AA : Subalgebra O WC} {act : Γ →* (WC ≃ₐ[O] WC)} {ξ : WCˣ} (G H : Subgroup Γ)
    (hHG : H ≤ G) {T : Type} [AddCommGroup T] [Module O T] (ρ : ↥G →* (T →ₗ[O] T))
    (ρ' : ↥H →* (T →ₗ[O] T)) (hρ : ∀ g, ρ' g = ρ (Subgroup.inclusion hHG g))
    (hG : XiOK AA (act.comp G.subtype) ξ) (hH : XiOK AA (act.comp H.subtype) ξ) (a b : ℤ)
    [TopologicalSpace (TensorProduct O T (Qab AA ξ a b))] (l v c : ℕ)
    (hl : l ≠ 0) (hidx : H.relIndex G = l ^ v)
    (hT : TorsKilledBy (repX ρ' hH a b) (l : O) ((l : O) ^ c)) :
    TorsKilledBy (repX ρ hG a b) (l : O) ((l : O) ^ (v + c)) :=
  tors_of_subgroup G H hHG _ _
    (fun g => repX_res ρ hG (Subgroup.inclusion hHG) _ (fun _ => rfl) ρ' hρ hH a b g) l v c hl hidx hT
end GlobalTheory.TorsLL
