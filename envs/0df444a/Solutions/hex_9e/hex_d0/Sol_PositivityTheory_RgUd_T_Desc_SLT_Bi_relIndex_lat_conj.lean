-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.relIndex_lat_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:41:26.506706+00:00
-- url     : https://prove2.me/submissions/839ffa40-1f51-4535-ac54-ceae676603d4

import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Definitions.hex_80.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin
import Definitions.hex_6d.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
import Theorems.hex_81.hex_12.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_Lat_eq_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8a.hex_83.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_Lat_add
import Theorems.hex_5b.hex_23.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_conjA_injective
import Theorems.hex_b4.hex_1b.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_conjA_inv_conjA
import Theorems.hex_16.hex_58.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_conjA_smulA
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id


section
noncomputable section
open Matrix GroundTheory.Automorphic
namespace PositivityTheory.RgUd.T.Desc.SLT
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT.Bi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem smulA_injective' (m : ℕ) :
    Function.Injective (smulA (k := k) (n := n) (pi k ^ m)) := by
  have hp : pi k ^ m ≠ 0 :=
    pow_ne_zero _ ((Valuation.ne_zero_iff _).1 (GLnLocal.valuation_uniformizer_ne_zero k))
  intro x y hxy
  exact smul_right_injective (Matrix (Fin n) (Fin n) k) hp hxy
end PositivityTheory.RgUd.T.Desc.SLT
end
end

set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT.Bi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT
namespace Bi
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (g : GL (Fin n) k) (m r : ℕ) :
    (Lat Z (m + r)).relIndex ((Lat Z m).map (conjA g)) = ((Lat Z r).map (conjA g⁻¹)).relIndex (Lat Z 0) := by
  rw [Lat_add Z m r, Lat_eq_map Z m]
  have hcomm : ((Lat Z 0).map (smulA (pi k ^ m))).map (conjA g) =
      ((Lat Z 0).map (conjA g)).map (smulA (pi k ^ m)) := by
    rw [AddSubgroup.map_map, AddSubgroup.map_map]
    congr 1
    ext1 x
    exact conjA_smulA g _ x
  rw [hcomm, AddSubgroup.relIndex_map_map_of_injective _ _ (smulA_injective' m)]
  have hid : (conjA g⁻¹).comp (conjA g) = AddMonoidHom.id _ := by
    ext1 x
    exact conjA_inv_conjA g x
  have := AddSubgroup.relIndex_map_map_of_injective (Lat Z r) ((Lat Z 0).map (conjA g))
    (conjA_injective g⁻¹)
  rw [AddSubgroup.map_map, hid, AddSubgroup.map_id] at this
  exact this.symm
end Bi
end PositivityTheory.RgUd.T.Desc.SLT
