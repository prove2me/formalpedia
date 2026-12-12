-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.QChi.prCat_last_le_GLint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:08:29.653958+00:00
-- url     : https://prove2.me/submissions/b385d093-6548-4431-aaac-9bcb2f753c55

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NearPair
import Definitions.hex_32.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongAtOfNearSame
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGroupCharacterInverseTypeAtLifts
import Definitions.hex_ce.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MidLevMulBeforeLast
import Theorems.hex_35.hex_63.Thm_GlobalTheory_Mem_Col2_QChi_last_rep_one
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.QChi
namespace GlobalTheory.Mem.Col2.QChi
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (a : I.ι) (P : SBof I a) :
    prCat (Pr := B.primes X) (R := B.R) (I.cst a).sharp (B.R.m - 1) P.1 1 ≤ Formalism.L2.Col.GLint B.fields.E (B.R.N (B.R.m - 1)) P.1 := by
  obtain ⟨b, hb⟩ := last_rep_one I hOk a
  have h := (hOk.idx_ok a).int (B.R.m - 1) b P
  rwa [hb P] at h
end GlobalTheory.Mem.Col2.QChi
