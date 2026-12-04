-- Prove2me | solution 1 for PositivityTheory.KCo.IsSec.extM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:32:55.398489+00:00
-- url     : https://prove2.me/submissions/2609a4e8-0cde-46aa-9b84-e0112bb82aa5

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
import Theorems.hex_fb.hex_a7.Thm_PositivityTheory_KCo_kd_at_matrix
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β γ : Type}
open PositivityTheory.KCo.IsSec
variable (h : IsSec σ t sec)
include h
namespace PositivityTheory.KCo.IsSec
theorem _root_.solution {z z' : Matrix α β (AE F E)} (ha : At (evFin F v) (z - z')) (h1 : z.map (piW t) = z'.map (piW t))
    (h2 : z.map (piW (t.comp σ)) = z'.map (piW (t.comp σ))) : z = z' := Matrix.ext fun i j =>
  sub_eq_zero.1 (h.ext _ (kd_at_matrix.1 ha i j) (by rw [map_sub, sub_eq_zero]; exact congrFun (congrFun h1 i) j)
    (by rw [map_sub, sub_eq_zero]; exact congrFun (congrFun h2 i) j))
end PositivityTheory.KCo.IsSec
