-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.cellChar_eq_one_of_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:24:02.408296+00:00
-- url     : https://prove2.me/submissions/bc566795-f30f-4ab3-b598-a29918fae21b

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_5a.hex_a0.Thm_GroundTheory_Automorphic_Parabolic_cellLeviParabolic_le_levi
import Theorems.hex_08.hex_1f.Thm_GroundTheory_Automorphic_Parabolic_conj_mem_unipotentCompactG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
variable (β γ w)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {k : GL (Fin n) F}
    (hk : k ∈ cellLeviParabolic F β γ w) (hk' : k ∈ integralGL F n) :
    cellChar F β γ w k = 1 := by
  have hkM := cellLeviParabolic_le_levi hk
  have hmap : (unipotentCompactG (F := F) γ 0).map (MulAut.conj k⁻¹).toMonoidHom =
      unipotentCompactG γ 0 := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact conj_mem_unipotentCompactG ((levi F n γ).inv_mem hkM) ((integralGL F n).inv_mem hk') hu
    · intro u hu
      refine ⟨k * u * k⁻¹, conj_mem_unipotentCompactG hkM hk' hu, ?_⟩
      show k⁻¹ * (k * u * k⁻¹) * k⁻¹⁻¹ = u
      group
  rw [cellChar, hmap, div_self (cellNorm_pos (isCellCompact_unipotentCompactG 0)).ne']
end GroundTheory.Automorphic.Parabolic
