-- Prove2me | solution 1 for GlobalTheory.ConstTermSmooth.Good.continuousOn_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:04:00.962193+00:00
-- url     : https://prove2.me/submissions/f759a95e-9c51-454a-a06e-0315b59620d0

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Theorems.hex_3b.hex_b1.Thm_GlobalTheory_ConstTermSmooth_continuousOn_chart
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_ConstTermSmooth_contDiffOn_coef
import Theorems.hex_d8.hex_a9.Thm_GlobalTheory_ConstTermSmooth_fderiv_chart
import Theorems.hex_fa.hex_67.Thm_GlobalTheory_ConstTermSmooth_Good_continuousOn_chart
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ConstTermSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.ConstTermSmooth
namespace Good
theorem _root_.solution {φ : Sm E a} (h : Good φ) :
    ContinuousOn (fun p : GA E a × Lie E a => fderiv ℝ (chart φ.1 p.1) p.2) (Set.univ ×ˢ invSet E a) := by
  refine ContinuousOn.congr ?_ fun p hp => fderiv_chart φ p.1 hp.2
  exact continuousOn_finset_sum _ fun i _ => (h.lie _).continuousOn_chart.smul
    ((contDiffOn_coef i).continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2)
end Good
end GlobalTheory.ConstTermSmooth
