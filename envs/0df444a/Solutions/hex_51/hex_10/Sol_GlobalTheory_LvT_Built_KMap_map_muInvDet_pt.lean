-- Prove2me | solution 1 for GlobalTheory.LvT.Built.KMap.map_muInvDet_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:19:54.495081+00:00
-- url     : https://prove2.me/submissions/459911d6-002c-4078-b8d0-30b48d7cbe52

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_0d.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRecordDat
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedCompAtDetIdl
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TameCharacterValuesEqHeckeCharLocalValuesStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharEqHeckeCharLocalComponentOfValues
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntAtOfLocTop
import Definitions.hex_83.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdSubEqOrdDet
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TildeQDetPtEqChiId
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_LvT_Built_KMap_map_muInvDet
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_KerT_Hyp_g_mem
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_8d.hex_d6.Thm_GlobalTheory_Mem_Col2_ColIn_Q_subset_SQ
import Theorems.hex_cd.hex_87.Thm_GlobalTheory_Mem_Col2_DetProj_toDtQ_detPt
import Theorems.hex_53.hex_71.Thm_GlobalTheory_Mem_Col2_KDq_anti
import Theorems.hex_56.hex_96.Thm_GlobalTheory_Mem_Col2_frsF_eq_ptFr
import Theorems.hex_85.hex_21.Thm_GlobalTheory_Mem_Col2_reference_characters_factor_tame
import Theorems.hex_7c.hex_1d.Thm_GlobalTheory_Mem_Col2_tildeQ_toDtQ
import Theorems.hex_7e.hex_0b.Thm_GlobalTheory_Mem_Col2_xiDet_eq
import Theorems.hex_7a.hex_a3.Thm_GlobalTheory_Mem_LevTwist_levOk_twists
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Proof_NarrowJetMoments_g_mem
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.KMap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2
open Formalism.L2.Forms (fnOf shiftOf)
open Formalism.L2.Host (HChar)
open GlobalTheory.GO.ChSrc (trueWt nuEnd sS sD polFn fnPol)
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (InBox)
open GlobalTheory.Mem GlobalTheory.Mem.Chr
attribute [local instance] GlobalTheory.LvT.Built.KMap.starHost
variable {B : Base} {X : PreX B.toPre} (I : ColIn B X)
namespace GlobalTheory.LvT.Built.KMap
theorem _root_.solution (h : I.Ok) (a : I.ι) (u : B.Word) (j : Fin B.R.m) {n : ℕ}
    (p : ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u n) :
    B.embLL (muInvDet (X := B.fields) I.sel (rowSG (B.primes X) I.sel (I.tup a)) (mUof (R := B.R) I.Ch (I.tup a) j.1)
      (muAtT (R := B.R) I.Ch I.sel (I.tup a) (I.cst a) j.1) p.deco.1.N (frsF I.sel (I.tup a) p)) =
      (((I.C.mu0 j * I.xi a).1 (ptIdl B.host I.SQ p) : ℂˣ) : ℂ)⁻¹ := by
  obtain ⟨hX, hPr, -⟩ := base_fields_primes_ok B X
  obtain ⟨h1, -, h2⟩ := GlobalTheory.Mem.LevTwist.levOk_twists B X I h
  have hk : KDq B.host (I.Q a) ≤ ((I.C.mu0 j * I.xi a).1.comp (finPartI B.host.E)).ker := fun x hx => by
    have e1 : (I.C.mu0 j).1 (finPartI B.host.E x) = 1 := reference_characters_factor_tame (I.Q a) I.C j hx
    have e2 : (I.xi a).1 (finPartI B.host.E x) = 1 := (h2 a).1 hx
    show (I.C.mu0 j).1 (finPartI B.host.E x) * (I.xi a).1 (finPartI B.host.E x) = 1
    rw [e1, e2, one_mul]
  rw [← xiDet_eq I.SQ ((KDq_anti B.host (I.Q_subset_SQ a)).trans hk), xiDet, ← tildeQ_toDtQ (I.Q_subset_SQ a) hk,
    DetProj.toDtQ_detPt B.R B.host _ _ _ _ _ (I.Q_subset_SQ a) p h1, ← xiDet, xiDet_eq _ hk,
    funext (frsF_eq_ptFr I.sel (I.tup a) p)]
  exact map_muInvDet hX hPr h.sel_ok h.g_mem h.ch_tied (h.idx_ok a).muqG (h.xi_reads a) j ⟨p.deco.2.lat, p.deco.2.uni⟩ (ptFr p)
end GlobalTheory.LvT.Built.KMap
