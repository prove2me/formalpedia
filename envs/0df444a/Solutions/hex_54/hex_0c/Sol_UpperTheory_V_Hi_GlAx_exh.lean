-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.exh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:51:53.842514+00:00
-- url     : https://prove2.me/submissions/e92ec87f-7e42-4e3c-8383-f47afe4a0f12

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_5d.hex_22.Thm_UpperTheory_V_Hi_GlAx_conj_up
import Theorems.hex_f7.hex_2e.Thm_UpperTheory_V_Hi_GlAx_up_sub_one
import Theorems.hex_6b.hex_94.Thm_UpperTheory_V_Hi_GlAx_val_zpow
import Theorems.hex_a9.hex_be.Thm_UpperTheory_V_Hi_GlAx_Bd_mono
import Theorems.hex_53.hex_27.Thm_UpperTheory_V_Hi_GlAx_exists_bd
import Theorems.hex_5c.hex_57.Thm_UpperTheory_V_Hi_GlAx_mem_KO
import Theorems.hex_20.hex_9e.Thm_UpperTheory_V_Hi_GlAx_conj_Kc
import Theorems.hex_e5.hex_cb.Thm_UpperTheory_V_Hi_GlAx_upow_pow
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution {x : GL (Fin n) k} (hx : x ∈ unipB k (Fin n)) :
    ∃ m : ℕ, (glData k n).z ^ m * x * ((glData k n).z ^ m)⁻¹ ∈ (glData k n).N := by
  obtain ⟨a, ha⟩ := exists_bd x
  obtain ⟨b, hb⟩ := exists_bd x⁻¹
  refine ⟨a + b, ?_⟩
  change upow k n _ ^ _ * x * (upow k n _ ^ _)⁻¹ ∈ _
  rw [upow_pow]
  refine ⟨conj_up _ hx, mem_KO.2 (conj_Kc (c := -((a + b : ℕ) : ℤ)) hx ⟨ha.mono (by omega), hb.mono (by omega)⟩ _ _
    (fun i => val_zpow _) fun i j => (le_or_gt j i).imp (fun h _ hx => up_sub_one hx h) fun h => ?_)⟩
  have h2 : ((i : ℕ) : ℤ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg (a + b))]
end UpperTheory.V.Hi.GlAx
