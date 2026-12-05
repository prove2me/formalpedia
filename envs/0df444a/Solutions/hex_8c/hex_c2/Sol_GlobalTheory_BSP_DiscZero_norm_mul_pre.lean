-- Prove2me | solution 1 for GlobalTheory.BSP.DiscZero.norm_mul_pre
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:09:31.287911+00:00
-- url     : https://prove2.me/submissions/5b4abf44-dcba-4316-ae58-e9a4d7d10016

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOneProperties
import Theorems.hex_b9.hex_b4.Thm_GlobalTheory_BSP_DiscZero_norm_nf
import Theorems.hex_62.hex_3f.Thm_GlobalTheory_BSP_DiscZero_normal_form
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
theorem solution (x y : Pk) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨v, m, n, rfl⟩ := normal_form x hx
  obtain ⟨v', m', n', rfl⟩ := normal_form y hy
  have e : (l : Pk) ^ m * (sI ^ n * algebraMap (𝕎k) (Pk) v) *
      ((l : Pk) ^ m' * (sI ^ n' * algebraMap (𝕎k) (Pk) v')) =
      (l : Pk) ^ (m + m') * (sI ^ (n + n') * algebraMap (𝕎k) (Pk) ↑(v * v')) := by
    rw [Units.val_mul, map_mul]; ring
  rw [e, norm_nf, norm_nf, norm_nf, pow_add, pow_add, mul_div_mul_comm]
