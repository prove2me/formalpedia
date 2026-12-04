-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.caseB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:22:58.089823+00:00
-- url     : https://prove2.me/submissions/985b2d55-1044-4437-a6f6-7effd8e31c69

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_SigmaLogDeriv2
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_d2.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_PDeriv
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_ad.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_TorsValsFinite
import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_9b.hex_1c.Thm_Formalism_L2_KerInert_AlgP_pSeries_eq_map
import Theorems.hex_c9.hex_94.Thm_Formalism_L2_Th1_B_Map_map_sgStar
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_51.hex_ad.Thm_Formalism_L2_Th1_E_AnaSys_taylorSgStar
import Theorems.hex_c0.hex_9a.Thm_Formalism_L2_Th1_F_Taylor_taylor0_const
import Theorems.hex_62.hex_32.Thm_Formalism_L2_Th1_F_Taylor_taylor0_mul
import Theorems.hex_d1.hex_d7.Thm_Formalism_L2_Th1_F_opUTh0
import Theorems.hex_dd.hex_e7.Thm_Formalism_L2_Th1_F_sgStarBasic
import Theorems.hex_66.hex_66.Thm_Formalism_L2_Th1_F_sgStarFixed
import Theorems.hex_b5.hex_94.Thm_Formalism_L2_Th1_F_taylorSgStar
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) (ω₀ s : ℂ) (hu : s + ω₀ / 2 ∈ L.lattice) (M : IntermediateField ℚ ℂ)
    (h2 : L.g₂ ∈ M) (h3 : L.g₃ ∈ M) (hs2 : s2 L ∈ M) (hd0 : deriv (opU L s (th0 L (ω₀ / 2))) 0 ∈ M) :
    CoefIn1 (opU L s (th0 L (ω₀ / 2))) M := by
  have hψ : semiChar L (s + ω₀ / 2) ≠ 0 := by
    unfold semiChar
    split_ifs <;> norm_num
  set K : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE L s (ω₀ / 2) : ℂ)) / semiChar L (s + ω₀ / 2)
    / opU L (ω₀ / 2) (sgStar L) 0 with hK
  have eg : opU L s (th0 L (ω₀ / 2)) = fun z => K * sgStar L z := by
    funext z
    rw [opUTh0 L (ω₀ / 2) s z]
    have hf := sgStarFixed L (s + ω₀ / 2) z hu
    have e : opU L (s + ω₀ / 2) (sgStar L) z = sgStar L z / semiChar L (s + ω₀ / 2) := by
      rw [← hf, mul_div_cancel_left₀ _ hψ]
    rw [e, hK]
    ring
  have hsd := sgStarBasic L
  have hK0 : K ∈ M := by
    have e : deriv (opU L s (th0 L (ω₀ / 2))) 0 = K := by
      rw [eg, deriv_const_mul _ (hsd.1 0), hsd.2.2.2.1, mul_one]
    rw [← e]
    exact hd0
  let j : M →+* ℂ := algebraMap M ℂ
  let PM : PowerSeries M := Formalism.L2.Th1.F.pOf (⟨L.g₂, h2⟩ : M) ⟨L.g₃, h3⟩
  have hS : taylor0 (sgStar L) = PowerSeries.map j (Formalism.L2.Th1.B.sgStar (⟨s2 L, hs2⟩ : M) PM) := by
    rw [taylorSgStar L, Formalism.L2.Th1.B.Map.map_sgStar, ← pSeries_eq_map M L h2 h3]
    rfl
  have hsA : AnalyticAt ℂ (sgStar L) 0 := (hsd.1).analyticAt 0
  intro k
  rw [eg, Taylor.taylor0_mul analyticAt_const hsA, Taylor.taylor0_const, PowerSeries.coeff_C_mul, hS,
    PowerSeries.coeff_map]
  exact mul_mem hK0 (PowerSeries.coeff k (Formalism.L2.Th1.B.sgStar (⟨s2 L, hs2⟩ : M) PM)).2
end Formalism.L2.KerInert.AlgP
