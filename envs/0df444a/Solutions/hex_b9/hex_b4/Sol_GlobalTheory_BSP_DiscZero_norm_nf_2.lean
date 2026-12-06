-- Prove2me | solution 2 for GlobalTheory.BSP.DiscZero.norm_nf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:08.46017+00:00
-- url     : https://prove2.me/submissions/77a84a1f-e0b3-4989-892a-9450f36afed8

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOneProperties
import Theorems.hex_22.hex_5d.Thm_GlobalTheory_BSP_DiscZero_norm_l_pow_mul
import Theorems.hex_04.hex_94.Thm_GlobalTheory_BSP_DiscZero_norm_inv_pow_mul
import Theorems.hex_0e.hex_5b.Thm_GlobalTheory_BSP_DiscZero_norm_alg_unit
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
theorem _root_.solution (v : (𝕎k)ˣ) (m n : ℕ) :
    ‖(l : Pk) ^ m * (sI ^ n * algebraMap (𝕎k) (Pk) v)‖ = (l : ℝ) ^ n / (l : ℝ) ^ m := by
  rw [norm_l_pow_mul, norm_inv_pow_mul, norm_alg_unit, one_mul]
end GlobalTheory.BSP.DiscZero
