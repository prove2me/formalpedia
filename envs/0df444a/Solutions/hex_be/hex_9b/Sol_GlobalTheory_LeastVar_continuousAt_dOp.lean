-- Prove2me | solution 1 for GlobalTheory.LeastVar.continuousAt_dOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:05:01.101849+00:00
-- url     : https://prove2.me/submissions/c0e42015-7176-4517-b038-5eda3d07c2a2

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
import Theorems.hex_6e.hex_32.Thm_GlobalTheory_LeastVar_continuous_opN
import Theorems.hex_8a.hex_df.Thm_GlobalTheory_LeastVar_opN_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.LeastVar
namespace GlobalTheory.LeastVar
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    ContinuousAt (fun g : Matrix (Fin n) (Fin n) ℂ => dOp g) 1 := by
  have h0 : opN (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := by
    rw [opN_one hn]
    exact one_ne_zero
  have h : ContinuousAt (fun g : Matrix (Fin n) (Fin n) ℂ => Real.log (opN g)) 1 :=
    (continuous_opN.continuousAt).log h0
  exact h
end GlobalTheory.LeastVar
