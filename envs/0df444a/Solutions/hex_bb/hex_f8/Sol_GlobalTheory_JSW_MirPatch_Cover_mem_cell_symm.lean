-- Prove2me | solution 1 for GlobalTheory.JSW.MirPatch.Cover.mem_cell_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:40:40.985816+00:00
-- url     : https://prove2.me/submissions/3dc07df1-3399-4e7b-aeb9-d1d26a031d8a

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_10.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenSubgroupSubsetNhdsOne
import Definitions.hex_4c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDisjointUnipotentCellsCoverCompactMiraboli
import Theorems.hex_f5.hex_64.Thm_GlobalTheory_JSW_MirPatch_Cover_NA_inv
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirPatch GlobalTheory.JSW.MirPatch.Cover
open GlobalTheory.JSW GlobalTheory.JSW.MirPatch Topology
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.MirPatch.Cover
theorem _root_.solution {K : Subgroup (GL (Fin a) (Af E))} {q x : GA E a} (hx : x ∈ cell K q) : q ∈ cell K x := by
  obtain ⟨u, hu, k, hk, y, rfl⟩ := hx
  refine ⟨u⁻¹, NA_inv hu, k⁻¹, K.inv_mem hk, y⁻¹, ?_⟩
  rw [map_inv, map_inv]
  have e := infGL_comm (E := E) y k⁻¹
  calc q = u⁻¹ * (u * q * finGL E a k * infGL E a y) * (infGL E a y)⁻¹ * (finGL E a k)⁻¹ := by group
    _ = u⁻¹ * (u * q * finGL E a k * infGL E a y) * ((infGL E a y)⁻¹ * (finGL E a k)⁻¹) := by group
    _ = _ := by
      rw [← map_inv, ← map_inv, infGL_comm, map_inv, map_inv]; group
end GlobalTheory.JSW.MirPatch.Cover
