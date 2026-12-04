-- Prove2me | solution 1 for GlobalTheory.HeckeMobius.scal_mul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:54:51.36935+00:00
-- url     : https://prove2.me/submissions/154145cc-af9e-4366-a28e-2907a6666dc0

import Mathlib
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_12.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumCardSubspaces
import Definitions.hex_a0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidue
import Definitions.hex_71.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardSubspacesFinrankCongr
import Definitions.hex_08.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumHeckeIndicatorIntegralEqPrimitive
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_HeckeMobius_scal_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SplitHecke GlobalTheory.ExportSeries
open GlobalTheory GlobalTheory.HeckeMobius
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]
namespace GlobalTheory.HeckeMobius
theorem _root_.solution {n : ℕ} (a : K) (ha : a ≠ 0) (g : GL (Fin n) K) : (scal a ha * g).1 = a • g.1 := by
  rw [Units.val_mul, scal_val, Matrix.scalar_apply, smul_eq_diagonal_mul]
end GlobalTheory.HeckeMobius
