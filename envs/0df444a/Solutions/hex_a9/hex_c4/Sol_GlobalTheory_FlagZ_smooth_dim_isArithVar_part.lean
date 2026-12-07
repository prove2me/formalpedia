-- Prove2me | solution 1 for GlobalTheory.FlagZ.smooth_dim_isArithVar_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:33:31.912341+00:00
-- url     : https://prove2.me/submissions/b99cb24c-9520-4b3c-9362-9e0da51a1523

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_1e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersionStatement
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCellStatement
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Theorems.hex_ae.hex_b0.Thm_GlobalTheory_FlagZ_smoothOfRelativeDimension_str_of_cells
import Theorems.hex_3b.hex_23.Thm_GlobalTheory_FlagZ_topologicalKrullDim_part_of_cells
import Theorems.hex_74.hex_44.Thm_GlobalTheory_FlagZ_isArithVar_of_dim
import Theorems.hex_99.hex_d1.Thm_GlobalTheory_T_flag_point_in_some_cell
import Theorems.hex_27.hex_77.Thm_GlobalTheory_T_schubert_cell_open_immersion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
namespace GlobalTheory.FlagZ
theorem _root_.solution : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)),
    SmoothOfRelativeDimension (Nat.card (CellVar a l)) (str a l) ∧
      topologicalKrullDim (Part a l) = (Nat.card (CellVar a l) + 1 : ℕ) ∧
      GlobalTheory.IsArithVar (str a l) (Nat.card (CellVar a l)) := fun ι κ _ _ N a l =>
  have ho := GlobalTheory.T.schubert_cell_open_immersion ι κ N a l
  have hc := GlobalTheory.T.flag_point_in_some_cell ι κ N a l
  ⟨smoothOfRelativeDimension_str_of_cells a l ho hc, topologicalKrullDim_part_of_cells a l ho hc,
    isArithVar_of_dim a l (topologicalKrullDim_part_of_cells a l ho hc)⟩
end GlobalTheory.FlagZ
