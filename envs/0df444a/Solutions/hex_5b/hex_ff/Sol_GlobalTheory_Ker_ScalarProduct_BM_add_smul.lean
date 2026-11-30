-- Prove2me | solution 1 for GlobalTheory.Ker.ScalarProduct.BM.add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:58:45.464215+00:00
-- url     : https://prove2.me/submissions/6326939d-e414-4740-a36c-4972d36c14d7

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.ScalarProduct
open GlobalTheory.HeisOrtho
variable {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
omit [IsFiniteMeasure ν]
namespace GlobalTheory.Ker.ScalarProduct
namespace BM
theorem _root_.solution {f g : X → ℂ} (hf : BM f) (hg : BM g) (c : ℂ) : BM (f + c • g) := by
  obtain ⟨hfm, bf, hbf⟩ := hf
  obtain ⟨hgm, bg, hbg⟩ := hg
  refine ⟨hfm.add (hgm.const_smul c), bf + ‖c‖ * bg, fun w => ?_⟩
  show ‖f w + c * g w‖ ≤ bf + ‖c‖ * bg
  calc ‖f w + c * g w‖ ≤ ‖f w‖ + ‖c * g w‖ := norm_add_le _ _
    _ = ‖f w‖ + ‖c‖ * ‖g w‖ := by rw [norm_mul]
    _ ≤ bf + ‖c‖ * bg := add_le_add (hbf w) (mul_le_mul_of_nonneg_left (hbg w) (norm_nonneg c))
end BM
end GlobalTheory.Ker.ScalarProduct
