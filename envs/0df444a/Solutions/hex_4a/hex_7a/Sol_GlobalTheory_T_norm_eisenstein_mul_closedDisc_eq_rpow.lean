-- Prove2me | solution 1 for GlobalTheory.T.norm_eisenstein_mul_closedDisc_eq_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:26:30.125506+00:00
-- url     : https://prove2.me/submissions/2aaf8af5-f5af-4c94-9821-a2c44fa4419f

import Mathlib
import Definitions.hex_30.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEisensteinMulClosedDiscEqRpow
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_a3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEisensteinMulClosedDiscEqRpowStatement
import Theorems.hex_23.hex_8f.Thm_GlobalTheory_BSP_BK_norm_toDisc_E_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), bk.ρ₀ ≤ ρ → ρ < 1 → ∀ y : bk.DS ρ, ‖toDisc l (X : bk.S) ρ bk.E * y‖ = (ρ : ℝ) ^ bk.Ep.natDegree * ‖y‖ := by
  first | exact @GlobalTheory.BSP.BK.norm_toDisc_E_mul | exact GlobalTheory.BSP.BK.norm_toDisc_E_mul | (intros; apply GlobalTheory.BSP.BK.norm_toDisc_E_mul <;> assumption)
