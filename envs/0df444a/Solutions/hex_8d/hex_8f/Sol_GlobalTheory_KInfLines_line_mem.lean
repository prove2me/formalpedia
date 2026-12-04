-- Prove2me | solution 1 for GlobalTheory.KInfLines.line_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:40:38.892697+00:00
-- url     : https://prove2.me/submissions/f387e5a1-f1da-4871-8da4-ece034a811c9

import Mathlib
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_e8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchimedeanCharExponentsConjOfHasInfExp
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_23.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMultTOfEquivariant
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieAlgebraExpEqOfCommuteCartanInvolutionStatement
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_59.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactElementGaussianList
import Theorems.hex_b5.hex_bc.Thm_GlobalTheory_KInfLines_isInfFam_thetaC
import Theorems.hex_04.hex_6b.Thm_GlobalTheory_KInfLines_commute_exp
import Theorems.hex_21.hex_a3.Thm_GlobalTheory_KInfLines_mem_UAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fe.hex_2f.Thm_Formalism_IndefR_Eqv_infMat_thetaC
import Theorems.hex_cb.hex_50.Thm_Formalism_IndefR_Eqv_isInfFam_thetaC
import Theorems.hex_c5.hex_7b.Thm_GlobalTheory_AdelicU_placeOf_bijective
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_dd.hex_cc.Thm_GlobalTheory_Mem_Lift_isAtTau_oneP
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.KInfLines
variable {D : D7} {W : HSp D} {V : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc D.host.F D.host.E W.rank}
namespace GlobalTheory.KInfLines
theorem _root_.solution (hJ : V.J = (1 : D.host.E) • W.gram) (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base D.host.F D.host.E)
    (C : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ)
    (hC : ∀ t (x : GA D W) (A : Matrix (Fin W.rank) (Fin W.rank) ℂ),
        (Eqv.matA D W x).map (Eqv.psiT D t) = A → Commute A (C t) →
        Commute ((GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W 1 hJ x)).map
          (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.piInf (Bs.emb (GlobalTheory.AdelicU.placeOf D t)))) (V.θ (GlobalTheory.AdelicU.placeOf D t)))
    {t : D.what₂.Tau} {Z : Matrix (Fin W.rank) (Fin W.rank) ℂ} (hZ : Z ∈ lieAt W t) (hZC : Commute Z (C t)) (s' : ℝ) :
    GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W 1 hJ (oneP (Eqv.thetaC D) W t Z s') ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf D.sp.cm.sig V Bs.emb := by
  have hat := GlobalTheory.Mem.Lift.isAtTau_oneP (isInfFam_thetaC D) hZ s'
  refine ⟨mem_UAt hJ hat.1, fun w => ?_⟩
  obtain ⟨t', rfl⟩ := (GlobalTheory.AdelicU.placeOf_bijective D).2 w
  by_cases e : t' = t
  · subst e
    exact hC t' _ _ (by rw [← Eqv.infMat_thetaC]; exact hat.2.1) (commute_exp hZC s')
  · exact hC t' _ 1 (by rw [← Eqv.infMat_thetaC]; exact hat.2.2 t' e) (Commute.one_left _)
end GlobalTheory.KInfLines
