-- Prove2me | solution 1 for GlobalTheory.BSP.norm_toDisc_natPow_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:04:22.691487+00:00
-- url     : https://prove2.me/submissions/c4f6eefa-0950-4358-ac77-2a435dbadf21

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_11.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscCoefficientsTopologicallyFreeStatement
import Definitions.hex_1e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMemSpanCoeffPeriodPowStatement
import Definitions.hex_2c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodModuleIsClosedLAdic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
theorem _root_.solution {l : ℕ} [hl : Fact l.Prime] {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0) (n : ℕ)
    (w : A) : ‖toDisc l u ρ ((l : A) ^ n * w)‖ ≤ ((l : ℝ)⁻¹) ^ n := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl.out.pos
  have hm : algebraMap A (PreDisc l u ρ) ((l : A) ^ n * u ^ 0) * IsLocalization.Away.invSelf (l : A) ^ 0 ∈
      ball l u ρ (((l : ℝ)⁻¹) ^ n) :=
    Submodule.subset_span ⟨n, 0, 0, by rw [pow_zero, pow_zero, mul_one, ← mul_pow, inv_mul_cancel₀ hl0.ne', one_pow], rfl⟩
  have e : algebraMap A (PreDisc l u ρ) ((l : A) ^ n * w) =
      w • (algebraMap A (PreDisc l u ρ) ((l : A) ^ n * u ^ 0) * IsLocalization.Away.invSelf (l : A) ^ 0) := by
    rw [Algebra.smul_def, pow_zero, pow_zero, mul_one, mul_one, ← map_mul, mul_comm]
  show ‖ofPre l u ρ (algebraMap A _ _)‖ ≤ _
  rw [norm_ofPre, e]
  exact gauge_le l u ρ (by positivity) (Submodule.smul_mem _ w hm)
end GlobalTheory.BSP
