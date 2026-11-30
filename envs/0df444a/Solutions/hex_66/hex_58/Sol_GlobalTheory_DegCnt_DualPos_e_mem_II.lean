-- Prove2me | solution 1 for GlobalTheory.DegCnt.DualPos.e_mem_II
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:39:33.2627+00:00
-- url     : https://prove2.me/submissions/494cb7f7-8ee2-4460-9565-36ac23cfa437

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
import Theorems.hex_2a.hex_9c.Thm_GlobalTheory_DegCnt_DualPos_e_mem_X
import Theorems.hex_0d.hex_63.Thm_GlobalTheory_DegCnt_DualPos_c_ne
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_05.hex_c3.Thm_GlobalTheory_DegCnt_Kill_c_ne
import Theorems.hex_ff.hex_63.Thm_GlobalTheory_DegCnt_NFGeom_c_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.DualPos
theorem _root_.solution {H : HermSpace K V} {r : ℕ} (N : NF H r) (a : Fin r) (ha : N.j ≤ a.val) :
    N.F.e a.castSucc ∈ II N.F N.F' := by
  refine ⟨e_mem_X _ a, ?_⟩
  have := e_mem_X N.F' a
  rw [N.same _ (by simpa using ha)] at this
  exact (Submodule.smul_mem_iff _ (c_ne N)).1 this
end GlobalTheory.DegCnt.DualPos
