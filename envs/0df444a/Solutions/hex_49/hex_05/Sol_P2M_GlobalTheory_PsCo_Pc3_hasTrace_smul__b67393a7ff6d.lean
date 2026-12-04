-- Prove2me | solution 1 for P2M_GlobalTheory_PsCo_Pc3_hasTrace_smul__b67393a7ff6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:15.864899+00:00
-- url     : https://prove2.me/submissions/3593e72c-74f2-4c0f-929e-174091893412

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_82.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryLieAlgebraMemIffEntriesStatement
import Definitions.hex_48.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousExpGAndToMInv
import Definitions.hex_8b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRinvUJ
import Definitions.hex_f5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSmul
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK expG inG)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
namespace GlobalTheory.PsCo.Pc3
theorem _root_.solution {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    {T : U →L[ℂ] U} {a : ℂ} (c : ℂ) (hT : HasTrace T a) : HasTrace (c • T) (c * a) :=
  ⟨hT.1.smul c, by rw [trace_smul, hT.2]⟩
end GlobalTheory.PsCo.Pc3
