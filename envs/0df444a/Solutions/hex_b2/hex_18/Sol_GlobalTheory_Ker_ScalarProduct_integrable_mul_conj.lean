-- Prove2me | solution 1 for GlobalTheory.Ker.ScalarProduct.integrable_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:12:29.786487+00:00
-- url     : https://prove2.me/submissions/90d5766d-82eb-4052-8fe1-3e4d1675db67

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_FockCompare_ThetaCont_continuous_conj
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
namespace GlobalTheory.Ker.ScalarProduct
theorem _root_.solution {f g : X → ℂ} (hf : BM f) (hg : BM g) :
    Integrable (fun w => f w * conj (g w)) ν := by
  obtain ⟨hfm, bf, hbf⟩ := hf
  obtain ⟨hgm, bg, hbg⟩ := hg
  refine Integrable.mono' (integrable_const (bf * bg))
    (hfm.mul (Complex.continuous_conj.measurable.comp hgm)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hbf w) (hbg w) (norm_nonneg _) ((norm_nonneg _).trans (hbf w))
end GlobalTheory.Ker.ScalarProduct
