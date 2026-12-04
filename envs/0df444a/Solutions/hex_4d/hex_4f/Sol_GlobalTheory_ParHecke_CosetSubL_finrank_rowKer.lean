-- Prove2me | solution 1 for GlobalTheory.ParHecke.CosetSubL.finrank_rowKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:36:29.020666+00:00
-- url     : https://prove2.me/submissions/2c29679a-da0d-4961-9b25-36e7a13684c7

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsSubspacesContaining
import Theorems.hex_fa.hex_13.Thm_GlobalTheory_ParHecke_CosetSubL_rank_projE
import Theorems.hex_7e.hex_a4.Thm_GlobalTheory_ParHecke_CosetSubL_isUnit_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSubL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.ParHecke.CosetSubL
theorem _root_.solution (s : Finset n) (κ : GL n 𝒪[k]) :
    Module.finrank 𝓀[k] (rowKer s κ) + s.card = Fintype.card n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (projE 𝓀[k] s * red (k := k) (κ⁻¹).1).mulVecLin
  have h2 : (projE 𝓀[k] s * red (k := k) (κ⁻¹).1).rank = s.card := by
    rw [← rank_projE 𝓀[k] s]
    exact rank_mul_eq_left_of_isUnit_det _ _ (isUnit_red κ⁻¹)
  rw [Matrix.rank] at h2
  rw [Module.finrank_fintype_fun_eq_card] at h1
  unfold rowKer
  omega
end GlobalTheory.ParHecke.CosetSubL
