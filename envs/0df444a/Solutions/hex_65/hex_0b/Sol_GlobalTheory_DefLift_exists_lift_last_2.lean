-- Prove2me | solution 2 for GlobalTheory.DefLift.exists_lift_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:38:30.75922+00:00
-- url     : https://prove2.me/submissions/ba31e8cc-e414-4396-80b4-f2e5ef4f319d

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_95.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnHighestWeightPolynomialMapStatement
import Definitions.hex_1a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnHighestRowIntertwinersProportionalStatement
import Definitions.hex_40.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColStableDisjointStatement
import Definitions.hex_53.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomiaStatement
import Definitions.hex_33.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDegreeBoundOfRowUnitaryInvariantPairingStatement
import Definitions.hex_88.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducibleStatement
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducibStatement
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaIntegralIntegrableContinuousStatement
import Definitions.hex_5a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaIntegralInvariantRealTranslateStatement
import Definitions.hex_cc.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryRealPointsActFockSubstitutionStatement
import Definitions.hex_65.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMultTOfEquivariantStatement
import Definitions.hex_33.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicitySpaceDefiniteContinuousInvariantEquiStatement
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsLevelCharacterConditionsHold
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastStepVectorLiftPairFlagLevelCharactersStatement
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKOContinuousAndRatInvariant
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFiniteOfHcFinite
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_f6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultiplicityLiftLastChainStep
import Theorems.hex_8b.hex_89.Thm_GlobalTheory_DefLift_ioExists_definite
import Theorems.hex_f1.hex_9f.Thm_GlobalTheory_DefLift_allPlus_of_le
import Theorems.hex_bc.hex_05.Thm_GlobalTheory_DefLift_isFockVacAt_stepVec
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a9.hex_44.Thm_GlobalTheory_Chain_SourceLaw_isLift_of_mem
import Theorems.hex_44.hex_67.Thm_GlobalTheory_Chain_SourceLaw_isLift_one
import Theorems.hex_cd.hex_e4.Thm_GlobalTheory_Chain_SourceLaw_law_of_pair
import Theorems.hex_5a.hex_d2.Thm_GlobalTheory_DefiniteEnd_endForms
import Theorems.hex_30.hex_86.Thm_GlobalTheory_FiniteFock_pureTensorO_one
import Theorems.hex_b8.hex_96.Thm_GlobalTheory_GoodFiniteDim_exists_open_subgroup
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_37.hex_04.Thm_GlobalTheory_T_lastVector_lift_pair_flagLevel_characters
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefLift
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
  Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DefLift
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam →
    R.IsModels → R.chain_ωX → R.chain_vX → R.chain_ptX → R.chain_ItX →
    ∃ io, ({ R with ioX := io } : RealDat D A Ks).chain_ioX := by
  intro D G _ _ Pl0 T A Ks _ _ _ R hL _ hM hω hv hpt hIt
  have h : IoXSt R := fun t => by
    obtain ⟨J', χ', hC⟩ := GlobalTheory.DefiniteEnd.endForms D G Pl0 T A Ks R hM.inf hM.cX hM.prX hM.HX t
    have hf : IsThetaFunO R.ψ _ _ (R.vX t) := by
      have := hpt t 1
      rwa [RealDat.ptX, GlobalTheory.FiniteFock.pureTensorO_one] at this
    refine ioExists_definite (R.MY (D.R.m - 1)) R.MX hM.inf (hω t) (D.sp.Y_sig _) D.sp.X'_sig ?_
      (allPlus_of_le _ (le_min le_rfl (Nat.sub_le _ _)) _) (allPlus_of_le _ (Nat.sub_le _ _) _) (hpt t)
      (isFockVacAt_stepVec (hv t) hf) (hIt t) (fun κ hκ => ⟨hκ.1, ?_⟩) (GlobalTheory.GoodFiniteDim.exists_open_subgroup _ _ _)
      (hM.νX t).1.1 (hM.νX t).2 hC
    · rw [D.sp.Y_rank _ (min_le_right _ _), D.sp.X'_rank]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right _ _)) _
    · exact SourceLaw.law_of_pair (R.βY (D.R.m - 1)) (R.datYt t (D.R.m - 1) R.triv) R.βX (R.datXt t)
        (GlobalTheory.T.lastVector_lift_pair_flagLevel_characters R hL hM.inf hω hv t 1 κ 1 (SourceLaw.isLift_of_mem _ _ (R.datYt t (D.R.m - 1) R.triv) hκ)
          (SourceLaw.isLift_one _ _ (R.datXt t)))
  exact ⟨fun t => (h t).choose, fun t => (h t).choose_spec⟩
end GlobalTheory.DefLift
