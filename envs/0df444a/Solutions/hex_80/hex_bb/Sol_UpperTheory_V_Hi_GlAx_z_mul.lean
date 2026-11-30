-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.z_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:58:08.880879+00:00
-- url     : https://prove2.me/submissions/f1726e5c-73fa-4e59-aafe-abca1e6b936e

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_4e.hex_f6.Thm_UpperTheory_V_Hi_GlAx_upow_add
import Theorems.hex_e5.hex_cb.Thm_UpperTheory_V_Hi_GlAx_upow_pow
import Theorems.hex_ae.hex_65.Thm_UpperTheory_V_Hi_GlAx_exists_anti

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
theorem _root_.solution (o : Fin n → ℤ) : ∃ m : ℕ, (glData k n).z ^ m * upow k n o ∈ (glData k n).P := by
  obtain ⟨m, hm⟩ := exists_anti o
  refine ⟨m, _, hm, ?_⟩
  change upow k n _ ^ _ * _ = _
  rw [upow_pow, ← upow_add]
  rfl
end UpperTheory.V.Hi.GlAx
