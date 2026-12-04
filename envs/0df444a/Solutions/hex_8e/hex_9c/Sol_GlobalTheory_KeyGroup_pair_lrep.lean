-- Prove2me | solution 1 for GlobalTheory.KeyGroup.pair_lrep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:06:05.84879+00:00
-- url     : https://prove2.me/submissions/fcc482e4-0890-4cd4-98b0-835dbdac9543

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubgroupUnitriangularPairsKeepingDoubleCos
import Theorems.hex_bd.hex_39.Thm_GlobalTheory_KeyGroup_mem_iff_of_gmap
import Theorems.hex_3b.hex_ce.Thm_GlobalTheory_KeyGroup_lrep_iff
import Theorems.hex_40.hex_71.Thm_GlobalTheory_KeyGroup_mem_Xsp_mapLF
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_37.hex_64.Thm_Formalism_L2_SG_NGCut_CorankRelation_mem_Xsp_mapLF
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KeyGroup
variable {D : D7} {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F0' : FlagG (VS D) D.R.rS T') (Λ : LV D)
variable {F F0' Λ}
namespace GlobalTheory.KeyGroup
theorem _root_.solution {Λ' : LV D} {γ₁ γ₂ : GV D} (h1 : γ₁ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (h2 : γ₂ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hΛ1 : Formalism.HermitianLatticesTheory.gmap γ₁ Λ' = Λ) (hΛ2 : Formalism.HermitianLatticesTheory.gmap γ₂ Λ' = Λ)
    (x : (VS D).V) :
    (γ₂ * γ₁⁻¹) x ∈ Lrep Λ (mapLF γ₂ (lf D F0')) ↔ x ∈ Lrep Λ (mapLF γ₁ (lf D F0')) := by
  have hi : γ₂ * γ₁⁻¹ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := (Formalism.HermitianLatticesTheory.isom _).mul_mem h2 ((Formalism.HermitianLatticesTheory.isom _).inv_mem h1)
  refine lrep_iff hi (fun y => ?_) (fun y => ?_) x
  · show γ₂ (γ₁.symm y) ∈ Λ ↔ y ∈ Λ
    rw [mem_iff_of_gmap hΛ2, ← mem_iff_of_gmap hΛ1, LinearEquiv.apply_symm_apply]
  · rw [mem_Xsp_mapLF F0' h2, mem_Xsp_mapLF F0' h1]
    show γ₂.symm (γ₂ (γ₁.symm y)) ∈ _ ↔ _
    rw [LinearEquiv.symm_apply_apply]
end GlobalTheory.KeyGroup
