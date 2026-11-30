-- Prove2me | solution 1 for PositivityTheory.RgUd.CellA.twKer_le_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:52.028699+00:00
-- url     : https://prove2.me/submissions/9401dfe9-7f60-46e8-91f0-74930dd490ee

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_6c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetTensorProductEquivStatement
import Definitions.hex_28.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_Bridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r m : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {G V' W' : Type} [Group G] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
namespace PositivityTheory.RgUd.CellA
theorem _root_.solution {ρ : Representation ℂ G V'} {σ : Representation ℂ G W'} (f : ρ.IntertwiningMap σ)
    (N : Subgroup G) (χ : N →* ℂˣ) : twKer ρ N χ ≤ (twKer σ N χ).comap f.toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, v, rfl⟩
  refine Submodule.subset_span ⟨n, f v, ?_⟩
  show f (ρ n v - (χ n : ℂ) • v) = _
  rw [map_sub, map_smul, f.isIntertwining]
end PositivityTheory.RgUd.CellA
