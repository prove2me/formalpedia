-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.reduce_lo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:41:04.846675+00:00
-- url     : https://prove2.me/submissions/6be3a37e-d9aa-4402-a265-00f8ada742a7

import Definitions.hex_63.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHInt
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Definitions.hex_4c.hex_e0.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_CoveringOfTransferenceVariant
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_c1.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHRed
import Theorems.hex_9e.hex_d2.Thm_Formalism_MainNotions_S_Pv_HH_reduce_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution {N : ℕ} (L : Matrix (Fin N) (Fin N) D.host.E) (hL : IsLoUni L) :
    ∃ A : Matrix (Fin N) (Fin N) (𝓞 D.host.E), (∀ a b, a < b → A a b = 0) ∧ (∀ a, A a a = 1) ∧
      ∀ i j, (A.map (fun x => (x : D.host.E)) * L) i j ∈ boxS D := by
  have hU : IsUpUni L.transpose := fun i j => ⟨fun h => (hL j i).1 h, fun h => h ▸ (hL i i).2 rfl⟩
  obtain ⟨B, hB0, hB1, hBF⟩ := reduce_up D L.transpose hU
  refine ⟨B.transpose, fun a b h => hB0 b a h, fun a => hB1 a, fun i j => ?_⟩
  have e : (B.transpose.map (fun x => (x : D.host.E)) * L) =
      (L.transpose * B.map (fun x => (x : D.host.E))).transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_map]
  rw [e]
  exact hBF j i
end Formalism.MainNotions.S.Pv.HH
