-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.u_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:40:41.317378+00:00
-- url     : https://prove2.me/submissions/955800d9-cf44-4797-84aa-954865016726

import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Theorems.hex_3f.hex_26.Thm_PositivityTheory_UnitaryDecomposition_u_mul
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_3f.hex_e0.Thm_Formalism_MainNotions_BridgeCSchur_umat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
open PositivityTheory PositivityTheory.UnitaryDecomposition
open Formalism.REAL Formalism.MainNotions.S Formalism.MainNotions.BridgeCSchur CompanionTheory.D.Upq.Sm
variable {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)}
namespace PositivityTheory.UnitaryDecomposition
theorem _root_.solution (hU : IsURepOn (UJset ε) π) (g : UJ ε) (x y : H) : ⟪π (um g) x, y⟫_ℂ = ⟪x, π (um g⁻¹) y⟫_ℂ := by
  have hy : y = π (um g) (π (um g⁻¹) y) := by
    rw [← u_mul hU, mul_inv_cancel]
    exact (DFunLike.congr_fun hU.1.1 y).symm
  conv_lhs => rw [hy]
  exact (LinearIsometry.mk (π (um g) : H →ₗ[ℂ] H) (hU.2.1 _ (umat_mem g))).inner_map_map x _
end PositivityTheory.UnitaryDecomposition
