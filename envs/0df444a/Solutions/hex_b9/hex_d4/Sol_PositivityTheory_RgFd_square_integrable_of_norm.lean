-- Prove2me | solution 1 for PositivityTheory.RgFd.square_integrable_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:04:05.301279+00:00
-- url     : https://prove2.me/submissions/37a55774-3495-4103-84a6-0d403ee14d9b

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_9b.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_OperatorNormSigns_ExplicitFunctionSquareIntegrable
import Theorems.hex_3e.hex_ec.Thm_PositivityTheory_RgFd_pl_opNorm_le
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
import Theorems.hex_d3.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_continuousOn
import Theorems.hex_a9.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_muCD_isHaar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace PositivityTheory.RgFd
theorem _root_.solution : PsiNorm → PositivityTheory.RgDs.ExplicitFunctionSquareIntegrable := by
  intro hN n ε lam T μ hl hμ ν hν
  have hfin := hN n ε lam hl T μ hμ
  have := muCD_isHaar ε
  set f : UJ ε → (T.V →L[ℂ] T.V) := fun g => PsiM T μ (toM g) with hf
  have hcont : Continuous f :=
    (psiM_continuousOn T μ hμ).comp_continuous (continuous_toM ε) (fun g => g.2)
  have hmCD : MemLp f 2 (muCD ε) := by
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hle : ∀ g : Formalism.REAL.UJ ε, ‖‖f g‖ ^ 2‖ₑ ≤
        ENNReal.ofReal (Module.finrank ℂ T.V : ℝ) * ENNReal.ofReal (hsOp (PsiM T μ (Formalism.MainNotions.S.umat g))) := by
      intro g
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), Real.enorm_eq_ofReal (by positivity)]
      exact ENNReal.ofReal_le_ofReal (pl_opNorm_le _)
    calc ∫⁻ g, ‖‖f g‖ ^ 2‖ₑ ∂(muCD ε) ≤ ∫⁻ g : Formalism.REAL.UJ ε, ENNReal.ofReal (Module.finrank ℂ T.V : ℝ) *
          ENNReal.ofReal (hsOp (PsiM T μ (Formalism.MainNotions.S.umat g))) ∂(muCD ε) := lintegral_mono hle
      _ = ENNReal.ofReal (Module.finrank ℂ T.V : ℝ) *
          ∫⁻ g : Formalism.REAL.UJ ε, ENNReal.ofReal (hsOp (PsiM T μ (Formalism.MainNotions.S.umat g))) ∂(muCD ε) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := by rw [hfin]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  haveI hH : (show Measure (UJ ε) from muCD ε).IsHaarMeasure := muCD_isHaar ε
  have heq := Measure.isMulLeftInvariant_eq_smul ν (show Measure (UJ ε) from muCD ε)
  rw [heq]
  exact hmCD.smul_measure ENNReal.coe_ne_top
end PositivityTheory.RgFd
