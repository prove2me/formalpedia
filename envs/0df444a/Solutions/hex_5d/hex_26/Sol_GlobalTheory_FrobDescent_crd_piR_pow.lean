-- Prove2me | solution 1 for GlobalTheory.FrobDescent.crd_piR_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:14:15.413158+00:00
-- url     : https://prove2.me/submissions/e076a478-02b1-46c3-9c56-3fafd1893153

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_a8.Thm_GlobalTheory_Decompl_coeff_zero_piW
import Theorems.hex_0c.hex_5c.Thm_GlobalTheory_Decompl_crd_mul
import Theorems.hex_90.hex_2a.Thm_GlobalTheory_Decompl_piR_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.FrobDescent
theorem _root_.solution (LL : FinExt l) (s k : ℕ) (x : RW LL) (i) :
    (crd (basisO LL) i (piR AI LL s ^ k * x)).coeff 0 =
      algebraMap (OCb l) (Cb l) ((AI.εroot s - 1) ^ k) * (crd (basisO LL) i x).coeff 0 := by
  have h1 : piR AI LL s ^ k = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (inclW l (piW AI s) ^ k) := by
    rw [piR_eq, Algebra.TensorProduct.tmul_pow, one_pow]
  have h4 : (inclW l (piW AI s) ^ k).coeff 0 = (inclW l (piW AI s)).coeff 0 ^ k :=
    map_pow (WittVector.constantCoeff : WCb l →+* Cb l) _ _
  rw [h1, crd_mul, WittVector.mul_coeff_zero, h4, coeff_zero_piW, map_pow]
end GlobalTheory.FrobDescent
