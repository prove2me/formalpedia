-- Prove2me | solution 1 for GlobalTheory.CrysExt.isCrystalline_iff_mem_H1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:05:10.495159+00:00
-- url     : https://prove2.me/submissions/893380c5-9b22-4301-ab1a-de6b5301bfe6

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineExtensions
import Definitions.hex_af.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_JumpMultiplicityDual
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Theorems.hex_58.hex_2d.Thm_GlobalTheory_CrysExt_coboundary_iff_lift
import Theorems.hex_c3.hex_d1.Thm_GlobalTheory_CrysExt_lift_iff_surjective
import Theorems.hex_5a.hex_54.Thm_GlobalTheory_CrysExt_isCrys_iff_surjective
import Theorems.hex_59.hex_f0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CrystallineExtensions_mk_mem_H1fSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrysExt
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N TensorProduct Module GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
namespace GlobalTheory.CrysExt
theorem _root_.solution [FiniteDimensional Qp LL] {V W : Type} [AddCommGroup V] [Module LL V] [Module Qp V]
    [IsScalarTower Qp LL V] [FiniteDimensional LL V] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousConstSMul LL V] [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]
    {ρ : Representation LL G V} {ρ' : Representation LL G W} {i : V →ₗ[LL] W} {p : W →ₗ[LL] LL}
    (hV : IsCrys PD ρ) (h : IsExt ρ ρ' i p) (c : ↥(continuousCocycles ρ)) (hc : IsCocycleOf ρ' i p (c : G → V)) :
    IsCrys PD ρ' ↔ (Submodule.Quotient.mk c : H1V ρ) ∈ H1fSubmodule PD ρ := by
  rw [mk_mem_H1fSub, isCrys_iff_surjective PD hV h, ← lift_iff_surjective PD h, ← coboundary_iff_lift PD h hc]
  exact ⟨fun hx => ⟨c.2, hx⟩, fun hx => hx.2⟩
end GlobalTheory.CrysExt
