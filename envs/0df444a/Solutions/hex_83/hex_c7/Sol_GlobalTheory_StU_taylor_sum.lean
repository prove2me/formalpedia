-- Prove2me | solution 1 for GlobalTheory.StU.taylor_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:13.525408+00:00
-- url     : https://prove2.me/submissions/10ff9466-8c9d-43f5-b24b-80233df58e86

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_b0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistablePeriodMatrixOfIsSemistable
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusMatrixCrystallineModuleOverWitt
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulUnramifiedEqWittBcris
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariants
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKurOfActStFixed
import Definitions.hex_b5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodMatrixAtLogZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.StU
open Polynomial
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {d : ℕ}
namespace GlobalTheory.StU
theorem _root_.solution (r s : P.R.B) (p : Bst P) (N : ℕ) (hN : p.natDegree < N) :
    Polynomial.eval (s + r) p = ∑ k ∈ Finset.range N,
      (s ^ k * algebraMap ℚ_[l] P.R.B ((k.factorial : ℚ_[l])⁻¹)) * Polynomial.eval r (derivative^[k] p) := by
  rw [← Polynomial.taylor_eval, Polynomial.eval_eq_sum_range' (by rwa [Polynomial.natDegree_taylor])]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.taylor_coeff, mul_comm, mul_assoc]
  congr 1
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := P.R.B) k) p
  rw [LinearMap.smul_apply] at h
  rw [← h, Polynomial.eval_smul, ← Algebra.smul_def, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), one_smul]
end GlobalTheory.StU
