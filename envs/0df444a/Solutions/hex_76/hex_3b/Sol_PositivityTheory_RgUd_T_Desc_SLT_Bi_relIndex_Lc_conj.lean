-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.relIndex_Lc_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:06:13.560356+00:00
-- url     : https://prove2.me/submissions/5363ca92-f20e-4b92-a7b1-1aa89416def5

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Theorems.hex_51.hex_f4.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_one_add_mem_zero_lattice
import Theorems.hex_40.hex_17.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_mem_Lc_iff
import Theorems.hex_7f.hex_c8.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_exists_Lc
import Theorems.hex_b9.hex_5a.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_eq_of_coset
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_34.hex_7d.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_conjA_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.RgUd.T.Desc.SLT.Bi.conjA_apply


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
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (g : GL (Fin n) k) (hg : g ∈ Gz Z)
    (c : ℕ) (hc : ∀ j : ℕ, ∀ x ∈ Lat Z (j + c), conjA g x ∈ Lat Z j ∧ conjA g⁻¹ x ∈ Lat Z j)
    {m m' : ℕ} (hm : 1 ≤ m) (hcm : c ≤ m) (hmm : m ≤ m') :
    (Lc Z m').relIndex ((Lc Z m).map (MulAut.conj g).toMonoidHom) =
      (Lat Z m').relIndex ((Lat Z m).map (conjA g)) := by
  apply relIndex_eq_of_coset
  · intro h hh
    obtain ⟨h0, hh0, rfl⟩ := Subgroup.mem_map.1 hh
    refine AddSubgroup.mem_map.2 ⟨h0.val - 1, (mem_Lc_iff Z hm h0).1 hh0, ?_⟩
    rw [conjA_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Units.val_mul, Units.val_mul,
      mul_sub, sub_mul, mul_one, Units.mul_inv]
  · intro a ha
    obtain ⟨a0, ha0, rfl⟩ := AddSubgroup.mem_map.1 ha
    obtain ⟨h0, hh0, hv⟩ := exists_Lc Z hm ha0
    refine ⟨g * h0 * g⁻¹, Subgroup.mem_map.2 ⟨h0, hh0, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]⟩, ?_⟩
    rw [conjA_apply, Units.val_mul, Units.val_mul, hv, mul_add, add_mul, mul_one, Units.mul_inv]
  · intro h hh x hx
    obtain ⟨h0, hh0, rfl⟩ := Subgroup.mem_map.1 hh
    have hd : h0.val - 1 ∈ Lat Z ((m - c) + c) := by
      rw [Nat.sub_add_cancel hcm]
      exact (mem_Lc_iff Z hm h0).1 hh0
    have hy := one_add_mem_zero_lattice Z (hc _ _ hd).1
    have he : 1 + conjA g (h0.val - 1) = ((MulAut.conj g).toMonoidHom h0).val := by
      rw [conjA_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Units.val_mul, Units.val_mul,
        mul_sub, sub_mul, mul_one, Units.mul_inv]
      abel
    rw [he] at hy
    exact mul_mem_Lat_of_mem_Lat_zero Z hy hx
  · intro h
    exact mem_Lc_iff Z (hm.trans hmm) h
end PositivityTheory.RgUd.T.Desc.SLT.Bi
