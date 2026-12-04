-- Prove2me | solution 1 for GlobalTheory.HatNF.RadBound.Bd.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:40:40.04632+00:00
-- url     : https://prove2.me/submissions/3b66a845-ae3b-4bfc-8fef-ea99847db891

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_25.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedOfMemBoundedFactorsMonoidStatement
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersMemNormalFormProductSpanStatement
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ListProdHatLettersMemNormalFormProductSpanStatement
import Definitions.hex_81.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialMultipliersSatisfyNormalFormRelationsStatement
import Definitions.hex_55.hex_19.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedRadialOpsClosureAndFunctionsStatement
import Definitions.hex_1d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorColumnMemNormalFormProductSpanStatement
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersProdMulMultiplierLeibnizStatement
import Definitions.hex_75.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorRadialPointwiseBound
import Theorems.hex_70.hex_1f.Thm_GlobalTheory_HatNF_RadBound_sum_val_nonneg
import Theorems.hex_55.hex_1d.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_wt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.RadBound
variable {ι α : Type}
variable {p : ι → Prop} {ok : α → Prop} {val : α → ι → ℝ}
namespace GlobalTheory.HatNF.RadBound
namespace Bd
theorem _root_.solution (hv : ∀ H i, 0 ≤ val H i) {wt f g : ι → ℝ} (hw : ∀ i, p i → 0 ≤ wt i)
    (hf : Bd p ok val wt f) (hg : Bd p ok val wt g) : Bd p ok val wt (fun i => f i + g i) := by
  obtain ⟨C, Ts, hC, hT, h⟩ := hf
  obtain ⟨C', Ts', hC', hT', h'⟩ := hg
  refine ⟨C + C', Ts ++ Ts', add_nonneg hC hC', ?_, fun i hi => ?_⟩
  · intro H hH
    rcases List.mem_append.1 hH with h1 | h1
    · exact hT H h1
    · exact hT' H h1
  · rw [List.map_append, List.sum_append]
    have h1 := h i hi
    have h2 := h' i hi
    have s1 := sum_val_nonneg hv Ts i
    have s2 := sum_val_nonneg hv Ts' i
    have w := hw i hi
    have e1 := mul_nonneg (mul_nonneg hC w) s2
    have e2 := mul_nonneg (mul_nonneg hC' w) s1
    nlinarith
end Bd
end GlobalTheory.HatNF.RadBound
