-- Prove2me | solution 1 for GlobalTheory.DefU.ClassFin.continuous_toFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:47:39.090042+00:00
-- url     : https://prove2.me/submissions/f63bf202-6bcb-4c6e-90c4-98bfede01f85

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Theorems.hex_6a.hex_1c.Thm_GlobalTheory_DefU_ClassFin_continuous_finAdEquiv
import Theorems.hex_69.hex_00.Thm_GlobalTheory_DefU_ClassFin_continuous_finGL
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.ClassFin
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
namespace GlobalTheory.DefU.ClassFin
theorem _root_.solution : Continuous (toFin E n) := by
  have h1 : Continuous (GeneralLinearGroup.map (AEq (E := E)) : GL (Fin n) _ → GL (Fin n) (Af E)) :=
    Continuous.units_map _ (continuous_id.matrix_map continuous_finAdEquiv)
  have h2 : Continuous (toGL E n) := h1.comp continuous_subtype_val
  exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_finGL.comp h2) _) _
end GlobalTheory.DefU.ClassFin
