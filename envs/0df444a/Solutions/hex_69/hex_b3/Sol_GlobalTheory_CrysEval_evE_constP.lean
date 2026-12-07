-- Prove2me | solution 1 for GlobalTheory.CrysEval.evE_constP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:39:46.854416+00:00
-- url     : https://prove2.me/submissions/9bb3c344-037c-4248-a8fe-1e710a0a61e5

import Mathlib
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomExtDense
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSetStatement
import Definitions.hex_1d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemPPSetCongrStatement
import Definitions.hex_04.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittPowerSeriesMemDividedPowerSeriesGeStatement
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGeneratStatement
import Definitions.hex_d7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialMulCoeffMemDividedPowerSeriesSubringStatement
import Definitions.hex_0a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdPolyEvaluationOfMemDividedTwoVariableSetStatement
import Definitions.hex_05.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPolynomialApproxDividedTwoVariableSetStatement
import Definitions.hex_ca.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineEvalRingHomFrobeniusTaylor
import Theorems.hex_3e.hex_c3.Thm_GlobalTheory_CrysEval_sep_teich_acris
import Theorems.hex_76.hex_e8.Thm_GlobalTheory_CrysEval_constP_inclS_mem
import Theorems.hex_1c.hex_4f.Thm_GlobalTheory_CrysEval_evE_constP_coe
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysEval
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O)
variable (ϖ : PiSys l e) (g : ↥(GK (ϖ.field a)))
namespace GlobalTheory.CrysEval
theorem _root_.solution (x : (Wq l a)⟦X⟧) (hx : constP a K (inclS t K x) ∈ PPd t K e) :
    evE t ϖ g ⟨_, hx⟩ = ainfToAcris l (ϖ.ev a x) := by
  let φ : (Wq l a)⟦X⟧ →+* Per.Acris l :=
    (evE t ϖ g).comp (((constP a K).comp (inclS t K)).codRestrict _ (constP_inclS_mem t))
  have hφ : ∀ q : Polynomial (Wq l a), φ q = ainfToAcris l (ϖ.ev a q) := fun q =>
    evE_constP_coe t ϖ g q _
  have hφX : φ X = ainfToAcris l ϖ.teich := by
    have := hφ Polynomial.X
    rwa [Polynomial.coe_X, PiSys.ev_X] at this
  have h := ringHom_ext_of_sep φ ((ainfToAcris l).toRingHom.comp (ϖ.ev a)) (fun w => ?_) ?_
    (fun y hy => sep_teich_acris ϖ y fun n => hφX ▸ hy n)
  · exact RingHom.congr_fun h x
  · have := hφ (Polynomial.C w)
    rwa [Polynomial.coe_C] at this
  · have := hφ Polynomial.X
    rwa [Polynomial.coe_X] at this
end GlobalTheory.CrysEval
