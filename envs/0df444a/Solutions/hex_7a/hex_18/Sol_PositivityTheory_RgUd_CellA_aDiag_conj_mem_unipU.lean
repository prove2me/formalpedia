-- Prove2me | solution 1 for PositivityTheory.RgUd.CellA.aDiag_conj_mem_unipU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:47:17.068893+00:00
-- url     : https://prove2.me/submissions/85be7543-d11e-4305-8bfc-572641619328

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
import Theorems.hex_dc.hex_70.Thm_PositivityTheory_RgUd_CellA_aDiag_conj_mem_unipB
import Theorems.hex_7a.hex_bc.Thm_PositivityTheory_RgUd_CellA_conj_aDiag
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer_lower
import Theorems.hex_ea.hex_da.Thm_PositivityTheory_RgUd_CellA_hdd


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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {r m : ℕ}
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellA
theorem _root_.solution (z : kˣ) {u : GL (Fin (r + m)) k} (hu : u ∈ unipU k (dd r m) (hdd r m)) :
    aDiag k (r + m) m z * u * (aDiag k (r + m) m z)⁻¹ ∈ unipU k (dd r m) (hdd r m) := by
  refine ⟨aDiag_conj_mem_unipB k _ _ z hu.1, ?_⟩
  have h2 : pm k (wOpen (dd r m) (hdd r m)) * u * (pm k (wOpen (dd r m) (hdd r m)))⁻¹ ∈
      unipRadLower k (stdBlocks (dd r m) (hdd r m)) := hu.2
  have hN := leviEmb_mem_normalizer_lower k (stdBlocks (dd r m) (hdd r m)) (levZ k r m z)
  have h3 := (Subgroup.mem_normalizer_iff.1 hN _).1 h2
  rw [← conj_aDiag] at h3
  show pm k (wOpen (dd r m) (hdd r m)) * (aDiag k (r + m) m z * u * (aDiag k (r + m) m z)⁻¹) *
    (pm k (wOpen (dd r m) (hdd r m)))⁻¹ ∈ unipRadLower k (stdBlocks (dd r m) (hdd r m))
  convert h3 using 1
  group
end PositivityTheory.RgUd.CellA
