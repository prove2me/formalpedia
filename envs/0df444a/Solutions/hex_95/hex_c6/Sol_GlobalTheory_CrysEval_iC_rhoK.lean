-- Prove2me | solution 1 for GlobalTheory.CrysEval.iC_rhoK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:35:38.882056+00:00
-- url     : https://prove2.me/submissions/81f825e3-2cda-4dbd-b6a5-2ff8c8b52a80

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
import Theorems.hex_55.hex_6c.Thm_GlobalTheory_BKReal_PiSys_iC_of_mem
import Theorems.hex_9c.hex_02.Thm_GlobalTheory_BKReal_PiSys_iTot_toAc
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_BKReal_toOCr_tmul
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_07.hex_cd.Thm_GlobalTheory_CrysEval_rhoK_eq_toAc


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
theorem _root_.solution (q : Polynomial (Wq l a)) (hq : ∀ τ, rhoK K t τ q ∈ S O K e) :
    ϖ.iC t K (fun τ => ⟨rhoK K t τ q, hq τ⟩) = 1 ⊗ₜ ainfToAcris l (ϖ.ev a q) := by
  have h : (fun τ => (⟨rhoK K t τ q, hq τ⟩ : S O K e)) =
      fun τ => ⟨(toAc t K (q : (Wq l a)⟦X⟧) τ : K⟦X⟧), A_le_S l e (toAc t K (q : (Wq l a)⟦X⟧) τ).2⟩ :=
    funext fun τ => Subtype.ext (rhoK_eq_toAc t q τ)
  rw [h, PiSys.iC_of_mem, PiSys.iTot_toAc, toOCr_tmul]
end GlobalTheory.CrysEval
