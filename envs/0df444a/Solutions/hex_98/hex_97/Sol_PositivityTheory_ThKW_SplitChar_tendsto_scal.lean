-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitChar.tendsto_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:47:36.041943+00:00
-- url     : https://prove2.me/submissions/ec3100d7-b4eb-442e-9ec9-64357d621a03

import Mathlib
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_1f.hex_57.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsMore
import Definitions.hex_71.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsSplitAt
import Theorems.hex_64.hex_7f.Thm_PositivityTheory_ThKW_SplitChar_tendsto_AE
import Theorems.hex_65.hex_79.Thm_PositivityTheory_ThKW_SplitChar_inf_scal
import Theorems.hex_82.hex_1a.Thm_PositivityTheory_ThKW_SplitChar_fin_scal
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_SplitCharTrivial_fin_scal
import Theorems.hex_2f.hex_4b.Thm_GlobalTheory_SplitCharTrivial_inf_scal
import Theorems.hex_41.hex_1e.Thm_GlobalTheory_SplitCharTrivial_tendsto_AE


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
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitCharTrivial GlobalTheory.SplitIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E}
namespace PositivityTheory.ThKW.SplitChar
theorem _root_.solution {w : ℕ → E} {u : E} {e : ℕ → Af F}
    (t1 : Tendsto (fun k => inclR (F := F) (Ainf F) (w k)) atTop (𝓝 (inclR (F := F) (Ainf F) u)))
    (t2 : Tendsto (fun k => ((1 - e k) ⊗ₜ[F] (w k - 1) : Af F ⊗[F] E)) atTop (𝓝 0)) :
    Tendsto (fun k => 1 + (1 - fj E (e k)) * (incAF F E (w k) - 1)) atTop
      (𝓝 (1 + (1 - fj E 1) * (incAF F E u - 1))) := by
  have : IsModuleTopology (Af F) (Af F ⊗[F] E) := ⟨rfl⟩
  have : ContinuousAdd (Af F ⊗[F] E) := IsModuleTopology.toContinuousAdd (Af F) _
  refine tendsto_AE ?_ ?_
  · rw [inf_scal 1 u, funext fun k => inf_scal (e k) (w k)]
    exact t1
  · rw [fin_scal 1 u, sub_self, TensorProduct.zero_tmul, funext fun k => fin_scal (e k) (w k)]
    exact t2.const_add 1
end PositivityTheory.ThKW.SplitChar
