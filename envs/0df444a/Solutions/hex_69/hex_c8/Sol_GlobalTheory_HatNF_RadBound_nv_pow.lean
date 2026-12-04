-- Prove2me | solution 1 for GlobalTheory.HatNF.RadBound.nv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:17:19.059935+00:00
-- url     : https://prove2.me/submissions/9e5a753e-45ad-4845-ac76-885cbd6bc2b4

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
import Theorems.hex_47.hex_a3.Thm_GlobalTheory_HatNF_RadBound_Bd_zero
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_HatNF_RadBound_fst_mul
import Theorems.hex_99.hex_21.Thm_GlobalTheory_HatNF_RadBound_fst_one
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_e8.hex_70.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_mul
import Theorems.hex_48.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_one
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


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
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
namespace GlobalTheory.HatNF.RadBound
theorem _root_.solution {y : RA P Bs} {x : (Fin P.r → ℂ) × Q.Mx P.k P.r} {t : ℝ}
    (h : ∀ Φ, nv (y.1 Φ) x = t * nv Φ x) (n : ℕ) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') :
    nv ((y ^ n).1 Φ) x = t ^ n * nv Φ x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, fst_one, one_mul]
  | succ n ih => rw [pow_succ', fst_mul, h, ih, pow_succ']; ring
end GlobalTheory.HatNF.RadBound
