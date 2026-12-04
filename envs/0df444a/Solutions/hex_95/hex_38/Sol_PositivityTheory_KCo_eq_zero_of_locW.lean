-- Prove2me | solution 1 for PositivityTheory.KCo.eq_zero_of_locW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:00:40.752412+00:00
-- url     : https://prove2.me/submissions/3cc8c827-6a24-4ca7-8db2-dcf8a7d817d3

import Definitions.hex_0b.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdExistsInv
import Definitions.hex_e8.hex_64.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_EqZeroOfLocW
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_47.hex_69.Thm_PositivityTheory_KCo_kd_at_iff
import Theorems.hex_ff.hex_08.Thm_PositivityTheory_KCo_mul_sgl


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
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype κ] {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.KCo
theorem _root_.solution {w : (κ → AF F) × (κ → AF F)} (ha : At (evFin F v) w) (h : locW v w = 0) : w = 0 := by
  rw [← kd_at_iff.1 ha]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have : evFin F v (w.1 i) = 0 := congrFun (congrArg Prod.fst h) i
    change sgl v 1 * w.1 i = 0
    rw [mul_comm, mul_sgl, this, zero_mul, map_zero]
  · have : evFin F v (w.2 i) = 0 := congrFun (congrArg Prod.snd h) i
    change sgl v 1 * w.2 i = 0
    rw [mul_comm, mul_sgl, this, zero_mul, map_zero]
end PositivityTheory.KCo
