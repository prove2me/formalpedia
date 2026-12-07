-- Prove2me | solution 1 for GlobalTheory.Mem.Th.exists_allTied_eqTied_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:07:05.220631+00:00
-- url     : https://prove2.me/submissions/36072459-a7d7-4884-84b4-9501be172eb1

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_84.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PetIntOfCuspRapidDecay
import Definitions.hex_e7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumNormEmb
import Definitions.hex_a9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureLeOfCover
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_63.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypAddOfDiscreteSeries
import Definitions.hex_22.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicWeilRepresentationWithRulesExistsStatement
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToTWsmallZero
import Definitions.hex_a6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTow
import Definitions.hex_3f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealPlaceRecordTied
import Definitions.hex_64.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilOnEqExOfKnownTheorem
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsDetRoot
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftAutEq
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqualRankSplittingCharsAdmissibleMulRight
import Definitions.hex_fe.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealisedE
import Definitions.hex_09.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaChrTied
import Definitions.hex_51.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAllTiedEqTiedOnOfRealised
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Mem_Th_exists_allTied_eqTied_on_of_realised
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_20.hex_22.Thm_GlobalTheory_Mem_BesselIntegrable_besInt
import Theorems.hex_a5.hex_05.Thm_GlobalTheory_Mem_Lift_liftAut
import Theorems.hex_02.hex_ee.Thm_GlobalTheory_Mem_Lift_liftAutEq
import Theorems.hex_26.hex_55.Thm_GlobalTheory_Mem_Th_petInt_of_cuspRapidDecay
import Theorems.hex_f5.hex_d4.Thm_GlobalTheory_Mem_TopIntegrand_topInt
import Theorems.hex_85.hex_f5.Thm_GlobalTheory_Mem_TrueRecordEq_exists_realisedE
import Theorems.hex_38.hex_e8.Thm_GlobalTheory_Mem_WeilEqRank_exists_weilFun_eqRank
import Theorems.hex_f4.hex_1f.Thm_GlobalTheory_Mem_WeilEqRank_weilOnEqEx_of_weilRepresentation
import Theorems.hex_15.hex_b1.Thm_GlobalTheory_Mem_WeilTwist_weilTwEq
import Theorems.hex_0d.hex_d5.Thm_GlobalTheory_T_adelicWeilRepresentation_with_rules_exists
import Theorems.hex_75.hex_45.Thm_GlobalTheory_TowerSpaces_exists_tow
import Theorems.hex_e2.hex_6f.Thm_GlobalTheory_TypeSum_typAdd_of_discreteSeries
import Theorems.hex_de.hex_01.Thm_GlobalTheory_exists_realPlace_record_tied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Th
namespace GlobalTheory.Mem.Th
theorem _root_.solution : GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.CuspRapidDecay → (∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ), Formalism.QuantumDeterminants.IsHCParam lam → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsDS ε lam σ) → (∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ), Formalism.QuantumDeterminants.IsHCParam lam → ∀ (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')), Formalism.MainNotions.S.IsDS ε lam σ → Formalism.MainNotions.S.IsDS ε lam σ' → ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g ∈ Formalism.MainNotions.S.UJset ε, ∀ v, U (σ g v) = σ' g (U v)) → (∀ (p q : ℕ) (T : GrpData p q) (lam : Ix p q → ℚ), IsParam lam → ∃ R : DSRep T, HasParam R lam) → ∀ (D : D7) (C : Formalism.L2.Host.CharFrame D) (xi : D.what₂.Tup → Formalism.L2.Host.HChar D.host.E) (U : Set D.what₂.Tup), RealTied D → (∀ θ : InfF D, IsInfFam θ → ∀ ψ, IsStdChar D ψ (-1) → ∀ Wf : WeilFun D ψ, ∃ Rc : RecFun D θ ψ, Rc.ChrIs C xi ∧ Rc.IoTie Wf ∧ ∀ μ ∈ U, ∀ j, j ≤ D.R.m → ∀ x y : D.what₂.Mult μ j, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt (D.sp.Y j) (Rc.mY μ j * Rc.petC (D.sp.Y j)) (fun h => star ((Rc.row μ j x).1 h) * (Rc.row μ j y).1 h) (inner ℂ x y)) → ∃ X : ThetaX D, X.TieIo ∧ (∀ μ ∈ U, ∀ j, j ≤ D.R.m → ∀ x y : D.what₂.Mult μ j, X.petY μ j ((X.rowAF μ j x : X.cusp _) : X.AF _) (X.rowAF μ j y) = inner ℂ x y) ∧ ∃ (A : ProvA) (a : AllTied D X A), WeilThetaCompatibility a.W ∧ ∀ (nch : NChoice D) (Tp : Formalism.L2.Host.TupTied D C nch), Tp.xi = xi → ∃ H : Formalism.L2.Host.ThetaChrTied D C nch Tp X, ∀ c, Formalism.IndefR.Links.ChrEq (a.T.eChr c) (H.eChr c) := by
  intro hW hC hex huniq hds D C xi U hr hR
  exact exists_allTied_eqTied_on_of_realised (GlobalTheory.TypeSum.typAdd_of_discreteSeries D hex huniq)
    (GlobalTheory.Mem.WeilEqRank.exists_weilFun_eqRank D (GlobalTheory.T.adelicWeilRepresentation_with_rules_exists hW D) (GlobalTheory.Mem.WeilEqRank.weilOnEqEx_of_weilRepresentation hW D)
      (GlobalTheory.Mem.WeilTwist.weilTwEq D))
    ((GlobalTheory.TowerSpaces.exists_tow D).elim fun Tw _ => ⟨Tw⟩)
    (GlobalTheory.Mem.TrueRecordEq.exists_realisedE D (petInt_of_cuspRapidDecay hC D) (GlobalTheory.Mem.TopIntegrand.topInt hC D)
      (GlobalTheory.Mem.BesselIntegrable.besInt hC D) (GlobalTheory.Mem.Lift.liftAut hC D) (GlobalTheory.Mem.Lift.liftAutEq hC D))
    (GlobalTheory.exists_realPlace_record_tied hds D) C xi U hr hR
end GlobalTheory.Mem.Th
