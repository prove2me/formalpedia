-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.relIndex_Lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:51:29.877407+00:00
-- url     : https://prove2.me/submissions/a0790c09-28b4-44e9-a181-af51321c5df9

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Theorems.hex_51.hex_f4.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_one_add_mem_zero_lattice
import Theorems.hex_40.hex_17.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_mem_Lc_iff
import Theorems.hex_7f.hex_c8.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_exists_Lc
import Theorems.hex_b9.hex_5a.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_eq_of_coset
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix GroundTheory.Automorphic ValuativeRel
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem mul_mem_Lat_of_mem_Lat_zero (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) {j : ℕ}
    {y x : Matrix (Fin n) (Fin n) k} (hy : y ∈ Lat Z 0) (hx : x ∈ Lat Z j) : y * x ∈ Lat Z j := by
  refine ⟨fun a ha => ?_, fun r s => ?_⟩
  · rw [← mul_assoc, hy.1 a ha, mul_assoc, hx.1 a ha, mul_assoc]
  · rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]
    calc _ ≤ 1 * valuation k (pi k) ^ j :=
          mul_le_mul' ((hy.2 r l).trans_eq (pow_zero _)) (hx.2 l s)
      _ = _ := one_mul _
end PositivityTheory.RgUd.T.Desc.SLT.Bi
end
end

set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) {m m' : ℕ} (hm : 1 ≤ m) (hmm : m ≤ m') :
    (Lc Z m').relIndex (Lc Z m) = (Lat Z m').relIndex (Lat Z m) := by
  apply relIndex_eq_of_coset
  · intro h hh
    exact (mem_Lc_iff Z hm h).1 hh
  · intro a ha
    exact exists_Lc Z hm ha
  · intro h hh x hx
    have := one_add_mem_zero_lattice Z ((mem_Lc_iff Z hm h).1 hh)
    rw [add_sub_cancel] at this
    exact mul_mem_Lat_of_mem_Lat_zero Z this hx
  · intro h
    exact mem_Lc_iff Z (hm.trans hmm) h
end PositivityTheory.RgUd.T.Desc.SLT.Bi
