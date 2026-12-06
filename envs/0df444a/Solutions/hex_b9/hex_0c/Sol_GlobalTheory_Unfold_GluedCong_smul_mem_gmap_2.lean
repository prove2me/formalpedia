-- Prove2me | solution 2 for GlobalTheory.Unfold.GluedCong.smul_mem_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:15.752748+00:00
-- url     : https://prove2.me/submissions/9c95bd2e-ac0e-4457-b60e-f4f0fc6aaf41

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_be.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalUnitriangularOfLocalCongruence
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitAndSmulCompletedLatticeLeAtLevelPrimeStatement
import Definitions.hex_b5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFlagFrameVectorMemRowLatticeStatement
import Definitions.hex_d2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalAdaptedIsometryFrameUpperTriangularExpansioStatement
import Definitions.hex_cf.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameScaleIsUnitAtPrimeOverLevelStatement
import Definitions.hex_ae.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermFamiliesCongrModUnitriangularStatement
import Definitions.hex_0f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedFrameCongruentUnitriangularAtPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.GluedCong
namespace GlobalTheory.Unfold.GluedCong
theorem _root_.solution (D : D7) (γ : GV D) (I : Ideal (𝓞 D.host.E))
    (L : LV D) (v : (VS D).V) (s : 𝓞 D.host.E) (h : s • v ∈ I • L) :
    s • γ v ∈ I • Formalism.HermitianLatticesTheory.gmap γ L := by
  have hg1 : I • Formalism.HermitianLatticesTheory.gmap γ L = (I • L).map ((γ : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) := by
    unfold Formalism.HermitianLatticesTheory.gmap
    rw [Submodule.map_smul'']
  rw [hg1]
  refine Submodule.mem_map.2 ⟨s • v, h, ?_⟩
  exact (γ : (VS D).V →ₗ[D.host.E] (VS D).V).map_smul_of_tower s v
end GlobalTheory.Unfold.GluedCong
