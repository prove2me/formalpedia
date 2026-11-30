-- Prove2me | solution 1 for PositivityTheory.Xgn.GoodLatticeBaseChange.range_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:37:47.100302+00:00
-- url     : https://prove2.me/submissions/fb6e9e8b-a986-4e5f-8a55-9b954d768e31

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_ba.hex_2f.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_eq_sum
import Theorems.hex_45.hex_3d.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_linMap_bc
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C]
  (R : Subalgebra o Ω) (RC : Subalgebra o C)
variable {F : Type} [Zero F] [Fintype F] {n : ℕ}
omit [Zero F] [Fintype F]
namespace PositivityTheory.Xgn.GoodLatticeBaseChange
theorem _root_.solution (χ : F → Ω) :
    LinearMap.range (linMap n (fun a => algebraMap Ω C (χ a))) =
      Submodule.span C (bcMap Ω C _ '' LinearMap.range (linMap n χ)) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have h := eq_sum g (1 : Ω)
    rw [map_one, one_smul] at h
    rw [h, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [map_smul, linMap_bc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, linMap_bc χ g⟩
end PositivityTheory.Xgn.GoodLatticeBaseChange
