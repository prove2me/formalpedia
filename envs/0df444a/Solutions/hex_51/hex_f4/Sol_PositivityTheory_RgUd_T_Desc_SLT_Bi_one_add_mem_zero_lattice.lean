-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.one_add_mem_zero_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:22:47.735229+00:00
-- url     : https://prove2.me/submissions/7ca59e02-3f3c-4ecc-8c68-39a45b69fce9

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) {j : ℕ} {x : Matrix (Fin n) (Fin n) k}
    (hx : x ∈ Lat Z j) : 1 + x ∈ Lat Z 0 := by
  obtain ⟨hxB, hxv⟩ := hx
  refine ⟨fun a ha => ?_, fun r s => ?_⟩
  · rw [mul_add, add_mul, mul_one, one_mul, hxB a ha]
  · have hpi : valuation k (pi k) ^ j ≤ 1 := pow_le_one' (GLnLocal.valuation_uniformizer_lt_one k).le j
    rw [pow_zero, Matrix.add_apply]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ((hxv r s).trans hpi))
    rw [Matrix.one_apply]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
      exact zero_le'
end PositivityTheory.RgUd.T.Desc.SLT.Bi
