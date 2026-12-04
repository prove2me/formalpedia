-- Prove2me | solution 1 for GlobalTheory.BSP.DiscZero.normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:28.362785+00:00
-- url     : https://prove2.me/submissions/b5f66c7a-0629-4617-9d70-354c28a0a078

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOneProperties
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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
namespace GlobalTheory.BSP.DiscZero
theorem _root_.solution (y : Pk) (hy : y ≠ 0) :
    ∃ (v : (𝕎k)ˣ) (m n : ℕ), y = (l : Pk) ^ m * (sI ^ n * algebraMap (𝕎k) (Pk) v) := by
  obtain ⟨n, w, h⟩ := IsLocalization.Away.surj (l : 𝕎k) y
  have e : y = sI ^ n * algebraMap (𝕎k) (Pk) w := by
    calc y = y * (algebraMap (𝕎k) (Pk) (l : 𝕎k) * sI) ^ n := by
          rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
      _ = sI ^ n * (y * algebraMap (𝕎k) (Pk) (l : 𝕎k) ^ n) := by ring
      _ = _ := by rw [h]
  have hw : w ≠ 0 := by rintro rfl; exact hy (by rw [e, map_zero, mul_zero])
  obtain ⟨m, v, hv⟩ := WittVector.exists_eq_pow_p_mul' w hw
  refine ⟨v, m, n, ?_⟩
  rw [e, hv, map_mul, map_pow, map_natCast]
  ring
end GlobalTheory.BSP.DiscZero
