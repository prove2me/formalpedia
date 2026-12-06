-- Prove2me | solution 1 for GlobalTheory.SkewPlaneIdeal.count_eq_zero_of_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:48:38.927696+00:00
-- url     : https://prove2.me/submissions/36c26f28-3cab-4c0b-b9c0-ff4ad160a7e1

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_b3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTraceStatement
import Definitions.hex_09.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDenominatorIntegralStatement
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprime
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SkewPlaneIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SkewPlaneIdeal
theorem _root_.solution {K : Type} [Field K] [NumberField K] {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0)
    (w : HeightOneSpectrum (𝓞 K)) (h1 : ∀ s ∈ I, w.valuation K s ≤ 1) (h2 : ∃ s ∈ I, 1 ≤ w.valuation K s) :
    FractionalIdeal.count K w I = 0 := by
  obtain ⟨y, hy, hvy⟩ := GlobalTheory.Idele.exists_mem_valuation_eq hI w
  obtain ⟨s, hs, hvs⟩ := h2
  have a := h1 y hy
  have b := (GlobalTheory.Idele.mem_iff_valuation_le hI s).1 hs w
  rw [hvy, ← WithZero.exp_zero, WithZero.exp_le_exp] at a
  have c := hvs.trans b
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at c
  omega
end GlobalTheory.SkewPlaneIdeal
