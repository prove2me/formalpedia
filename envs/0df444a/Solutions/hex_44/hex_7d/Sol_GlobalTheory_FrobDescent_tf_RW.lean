-- Prove2me | solution 1 for GlobalTheory.FrobDescent.tf_RW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:33:01.519591+00:00
-- url     : https://prove2.me/submissions/fd983cf6-a804-48bf-a3f4-6da29461005e

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_Decompl_crd_natCast_mul
import Theorems.hex_4e.hex_ce.Thm_GlobalTheory_Decompl_ext_crd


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
theorem _root_.solution (LL : FinExt l) (x : RW LL) (hx : (l : RW LL) * x = 0) : x = 0 := by
  refine ext_crd (basisO LL) fun i => ?_
  have := congrArg (crd (basisO LL) i) hx
  rw [crd_natCast_mul, LinearMap.map_zero] at this
  rw [LinearMap.map_zero]
  exact (mul_eq_zero.1 this).resolve_left (WittVector.p_nonzero l (Cb l))
end GlobalTheory.FrobDescent
