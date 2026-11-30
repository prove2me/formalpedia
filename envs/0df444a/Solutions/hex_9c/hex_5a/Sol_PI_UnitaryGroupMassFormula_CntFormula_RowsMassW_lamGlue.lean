-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.lamGlue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:46:12.085815+00:00
-- url     : https://prove2.me/submissions/7312038b-88ba-41a3-90cc-e31fd9ffad0f

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
import Definitions.hex_f7.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AbsNormSpanNatCast
import Theorems.hex_51.hex_22.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_isMaximal_of_mem_nfT
import Theorems.hex_91.hex_4e.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_tprod_supT
import Theorems.hex_34.hex_a4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_prod_absNorm_pow
import Theorems.hex_a1.hex_be.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_etaF_cases
import Theorems.hex_3a.hex_76.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_factor_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution : LamGlue := by
  intro K F _ _ _ _ k T hk hT
  have e1 := tprod_supT (F := F) hT (fun P => (Ideal.absNorm P : ℝ) ^ ((k - 1) * vT F T P) *
    (1 - etaF K F P ^ k * (Ideal.absNorm P : ℝ) ^ (-(k : ℤ))) / (1 - etaF K F P * (Ideal.absNorm P : ℝ)⁻¹))
  have e2 := tprod_supT (F := F) hT (fun P => (Ideal.absNorm P : ℝ) ^ vT F T P *
    (1 - etaF K F P * (Ideal.absNorm P : ℝ)⁻¹))
  have e3 := tprod_supT (F := F) hT (fun P => 1 - etaF K F P ^ k * (Ideal.absNorm P : ℝ) ^ (-(k : ℤ)))
  beta_reduce at e1 e2 e3
  unfold lamT glueT
  rw [e1, e2, e3, ← Finset.prod_mul_distrib, pow_mul', ← prod_absNorm_pow hT, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P hP => ?_
  have hmax : P.IsMaximal := isMaximal_of_mem_nfT hT (Multiset.mem_toFinset.1 hP)
  have hq : (Ideal.absNorm P : ℝ) ≠ 1 := by
    rw [Ne, Nat.cast_eq_one, Ideal.absNorm_eq_one_iff]
    exact hmax.ne_top
  exact factor_eq _ _ _ hq (Nat.cast_nonneg _) (etaF_cases K F P) k _ hk
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
