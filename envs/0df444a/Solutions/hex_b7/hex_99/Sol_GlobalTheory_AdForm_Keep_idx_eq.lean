-- Prove2me | solution 1 for GlobalTheory.AdForm.Keep.idx_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T08:54:27.235113+00:00
-- url     : https://prove2.me/submissions/85086b2a-c258-446d-aacc-eda7c7a62851

import Mathlib
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_8b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SameCosetOfMemCosetIn
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Definitions.hex_71.hex_eb.Def_Formalism_LocalToGlobal_Columns_ChainOneP
import Definitions.hex_36.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerFormValueStepStatement
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Definitions.hex_2c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReferenceTupleOffPrimesEmpty
import Theorems.hex_ad.hex_1d.Thm_GlobalTheory_AdForm_Keep_reference_tuple_off_primes_empty
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bf.hex_c8.Thm_Formalism_L2_Col_twSt_subsingleton
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_idx
import Theorems.hex_32.hex_35.Thm_GlobalTheory_GO_SpIdx_eq_top
import Theorems.hex_7a.hex_79.Thm_GlobalTheory_Mem_Col2_Idx_eq_top
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_Mem_Col2_Idx_of_get
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Keep
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open scoped Classical
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.AdForm.Keep
theorem _root_.solution (ht : I.IsTw) (i : ℕ) (b b' : Idx I.sel (I.tup I.mu0) (I.idx I.mu0) i) : b = b' := by
  by_cases hi : i < B.R.m
  · have e : ∀ al al' : (I.idx I.mu0).β i, al = al' := by
      rw [(ht I.mu0).2]
      exact twSt_subsingleton reference_tuple_off_primes_empty i
    rw [← b.of_get hi hi, ← b'.of_get hi hi, e (b.get hi) (b'.get hi)]
  · rw [b.eq_top (not_lt.1 hi), b'.eq_top (not_lt.1 hi)]
end GlobalTheory.AdForm.Keep
