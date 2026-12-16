-- Prove2me | solution 1 for GlobalTheory.VacFixKAt.latAt_le_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:21:39.710646+00:00
-- url     : https://prove2.me/submissions/f82507f4-0fa3-4f60-85b5-d13a471c3072

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeStabiliserFixesVacuumStatement
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_20.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFixesVacuumNonsplit
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_fa.hex_46.Thm_GlobalTheory_ThK_LocalOps_evFin_of_at
import Theorems.hex_99.hex_f6.Thm_GlobalTheory_ThK_LocalOps_evI_of_at
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.VacFixKAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.VacFixKAt
theorem _root_.solution {d : ℕ} (W : Spc F E d) (v : Pl F) : GlobalTheory.InertSph.latAt W v ≤ latHat W := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro z ⟨a, ha, hai, y, hy, rfl⟩
  refine AddSubgroup.subset_closure ⟨a, GlobalTheory.ThK.LocalOps.evI_of_at ha, fun w => ?_, y, hy, rfl⟩
  by_cases hw : w = v
  · subst hw; exact hai
  · rw [GlobalTheory.ThK.LocalOps.evFin_of_at hw ha]; exact zero_mem _
end GlobalTheory.VacFixKAt
