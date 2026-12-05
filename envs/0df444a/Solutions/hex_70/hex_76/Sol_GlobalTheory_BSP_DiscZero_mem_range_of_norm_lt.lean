-- Prove2me | solution 1 for GlobalTheory.BSP.DiscZero.mem_range_of_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:32.308646+00:00
-- url     : https://prove2.me/submissions/d03ffd14-bdb2-4bd5-91ca-735908bf05ad

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOneProperties
import Theorems.hex_80.hex_f7.Thm_GlobalTheory_BSP_DiscZero_l_mul_inv
import Theorems.hex_33.hex_be.Thm_GlobalTheory_BSP_DiscZero_l_pos
import Theorems.hex_b9.hex_b4.Thm_GlobalTheory_BSP_DiscZero_norm_nf
import Theorems.hex_62.hex_3f.Thm_GlobalTheory_BSP_DiscZero_normal_form
import Theorems.hex_54.hex_75.Thm_GlobalTheory_BSP_DiscZero_one_lt_l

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
theorem solution (y : Pk) (hy : ‖y‖ < l) : ∃ w : 𝕎k, y = algebraMap (𝕎k) (Pk) w := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp⟩
  obtain ⟨v, m, n, rfl⟩ := normal_form y hy0
  rw [norm_nf, div_lt_iff₀ (pow_pos l_pos m), ← pow_succ'] at hy
  have hnm : n ≤ m := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ one_lt_l).1 hy)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine ⟨(l : 𝕎k) ^ d * v, ?_⟩
  rw [map_mul, map_pow, map_natCast]
  calc (l : Pk) ^ (n + d) * (sI ^ n * algebraMap (𝕎k) (Pk) v)
      = ((l : Pk) * sI) ^ n * ((l : Pk) ^ d * algebraMap (𝕎k) (Pk) v) := by ring
    _ = _ := by rw [l_mul_inv, one_pow, one_mul]
