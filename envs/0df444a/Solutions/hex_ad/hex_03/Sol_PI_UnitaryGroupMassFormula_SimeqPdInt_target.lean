-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.SimeqPdInt.target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T11:25:46.11927+00:00
-- url     : https://prove2.me/submissions/b07c1ca4-86bd-4d75-b471-a243d45024b2

import Mathlib
import Definitions.hex_0d.hex_22.Def_Formalism_PeriodIntegrals_SimeqPdInt
import Definitions.hex_a6.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CubeFormalIdentities_CoeffPowMulPowEqZero
import Definitions.hex_30.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialCoefficientSeries_CoeffExpMvEqTs
import Theorems.hex_20.hex_57.Thm_PI_UnitaryGroupMassFormula_SimeqPdInt_pd_eq
import Theorems.hex_d7.hex_3c.Thm_PI_UnitaryGroupMassFormula_SimeqPdInt_pderiv_expMv
import Theorems.hex_a4.hex_c4.Thm_PI_UnitaryGroupMassFormula_SimeqPdInt_int_pderiv
import Theorems.hex_12.hex_29.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_expMv_add
import Theorems.hex_ac.hex_6e.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_expMv_zero
import Theorems.hex_5d.hex_63.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_int_expMv_neg
import Theorems.hex_79.hex_e8.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_int_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.SimeqPdInt
variable {p : ℕ} [Fact p.Prime] {σ : Type*}
namespace PI.UnitaryGroupMassFormula.SimeqPdInt
theorem _root_.solution : PI.SimeqPdInt.Target := by
  intro p _ σ _ f hf k
  obtain ⟨h0, hE⟩ := hf
  rw [sub_zero] at h0 hE
  have hE' : PI.FglGram.IntegralMv (PI.FglGram.expMv f) := hE
  have hinv := PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram.int_expMv_neg h0 hE'
  have hWV : PI.FglGram.expMv (-f) * PI.FglGram.expMv f = 1 := by
    rw [← PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram.expMv_add (by rw [map_neg, h0, neg_zero]) h0, neg_add_cancel,
      PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram.expMv_zero]
  have key : PI.SimeqPdInt.pd k f =
      PI.FglGram.expMv (-f) * pderiv ℂ_[p] k (PI.FglGram.expMv f) := by
    rw [pd_eq, pderiv_expMv k h0, ← mul_assoc, hWV, one_mul]
  rw [key]
  exact PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram.int_mul hinv (int_pderiv k hE')
end PI.UnitaryGroupMassFormula.SimeqPdInt
