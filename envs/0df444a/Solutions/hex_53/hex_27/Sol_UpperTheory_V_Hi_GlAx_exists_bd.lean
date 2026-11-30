-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.exists_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:08:35.214125+00:00
-- url     : https://prove2.me/submissions/9a4ef7ae-dba9-4e39-8dbb-b8be4658119b

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_62.hex_35.Thm_UpperTheory_V_Hi_GlAx_exists_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution (g : GL (Fin n) k) : ∃ m : ℕ, Bd (-m) g := by
  choose f hf using fun p : Fin n × Fin n => exists_le ((g.val - 1) p.1 p.2)
  obtain ⟨m, hm⟩ := (Set.finite_range fun p => (f p).natAbs).bddAbove
  refine ⟨m, fun i j => (hf (i, j)).trans (zpow_le ?_)⟩
  have : (f (i, j)).natAbs ≤ m := hm ⟨(i, j), rfl⟩
  omega
end UpperTheory.V.Hi.GlAx
