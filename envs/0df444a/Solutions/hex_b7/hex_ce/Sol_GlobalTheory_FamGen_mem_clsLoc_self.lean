-- Prove2me | solution 1 for GlobalTheory.FamGen.mem_clsLoc_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:56:40.836477+00:00
-- url     : https://prove2.me/submissions/7df385b4-8272-4236-b08e-625bdce4ce72

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermLiesOverLocalDatumAfterIsometryStatement
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseDataOfGlobalTermStatement
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitRepsOver
import Definitions.hex_8d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataWithTermSingleOrbitPrimeToStatement
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsAtPointOfRelevantTermRelevantFiniteStatement
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsSameRowSameWeightSameLocalDataStatement
import Definitions.hex_c3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalObjectFamilyClassesDetermineRows
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs
open scoped Classical
open GlobalTheory GlobalTheory.FamGen
open Formalism.MainNotions.S.Lat GlobalTheory.LocOver
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FamGen
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Formalism.MainNotions.S.Loc.Model F E) {r : ℕ} (Y0 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) : Y0 ∈ clsLoc M Y0 := by
  have hI : IntUni M (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) := by
    refine ⟨fun a b h => Matrix.one_apply_ne h.ne', fun a => Matrix.one_apply_eq a, fun a b => ?_⟩
    rw [Matrix.one_apply]
    split_ifs
    · exact M.L.O.one_mem
    · exact M.L.O.zero_mem
  refine ⟨1, 1, hI, hI, fun a b => ?_, ?_⟩
  · rw [sub_self]; exact Submodule.zero_mem _
  · rw [Matrix.transpose_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]
end GlobalTheory.FamGen
