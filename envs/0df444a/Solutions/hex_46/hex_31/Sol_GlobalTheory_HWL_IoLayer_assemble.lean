-- Prove2me | solution 1 for GlobalTheory.HWL.IoLayer.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:49.637616+00:00
-- url     : https://prove2.me/submissions/65acffb5-37fb-4d0c-a0ed-809f9f2244db

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
import Theorems.hex_04.hex_ec.Thm_GlobalTheory_HWL_IoLayer_sep_of_haus
import Theorems.hex_11.hex_31.Thm_GlobalTheory_HWL_IoLayer_ext_unique
import Theorems.hex_99.hex_fd.Thm_GlobalTheory_HWL_IoLayer_ext_exists
import Theorems.hex_5c.hex_66.Thm_GlobalTheory_Fon_EE_dense
import Theorems.hex_f6.hex_c3.Thm_GlobalTheory_Fon_EE_sat
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
namespace GlobalTheory.HWL.IoLayer
theorem _root_.solution (R : WSer Γ) {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] (inclR : RA →ₐ[O] RW) (φR : RW →ₐ[O] RW) (gR : G → (RW →ₐ[O] RW)) (πA : RA)
    (φA : RA →ₐ[O] RA) (gA : G → (RA →ₐ[O] RA)) (hφ : inclR.comp φA = φR.comp inclR)
    (hg : ∀ g, inclR.comp (gA g) = (gR g).comp inclR)
    (hc : IsAdicComplete (Ideal.span {((PD.p : ℕ) : RW)}) RW) (io : LetA O n →ₐ[O] RA)
    (hπ : io letπ = πA) (hu : IsUnit (inclR πA)) (h1 : io.comp (letφ R.φ₀) = φA.comp io)
    (h2 : ∀ g, io.comp (letγ (R.γ₀ (Γ.resΓ g))) = (gA g).comp io) :
    ∃ I : WIo R RA RW inclR φR gR πA, I.io = io := by
  obtain ⟨F, hF⟩ := ext_exists PD.p letπ R.EE_dense R.EE_sat (inclR.comp io)
    (by rw [AlgHom.comp_apply, hπ]; exact hu)
  refine ⟨⟨io, hπ, F, hF, ?_, fun g => ?_⟩, rfl⟩
  · refine ext_unique PD.p letπ R.EE_π R.EE_dense (sep_of_haus _) (F.comp R.φE) (φR.comp F) fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, R.φE_ext, hF, hF]
    exact (congrArg inclR (DFunLike.congr_fun h1 a)).trans (DFunLike.congr_fun hφ (io a))
  · refine ext_unique PD.p letπ R.EE_π R.EE_dense (sep_of_haus _) (F.comp (R.γE (Γ.resΓ g)))
      ((gR g).comp F) fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, R.γE_ext, hF, hF]
    exact (congrArg inclR (DFunLike.congr_fun (h2 g) a)).trans (DFunLike.congr_fun (hg g) (io a))
end GlobalTheory.HWL.IoLayer
