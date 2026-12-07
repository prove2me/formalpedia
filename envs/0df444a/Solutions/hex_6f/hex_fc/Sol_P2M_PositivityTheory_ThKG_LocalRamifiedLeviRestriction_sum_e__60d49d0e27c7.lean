-- Prove2me | solution 1 for P2M_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_sum_e__60d49d0e27c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:02.367351+00:00
-- url     : https://prove2.me/submissions/d8cd3c05-4d5f-447d-9bd5-350631f32a53

import Definitions.hex_06.hex_2f.Def_Development_WeilBound_ThetaLifts_LocalTheory_IsArchimedeanLocalEquivariantMap
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ChgApply
import Definitions.hex_57.hex_15.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitCharacterFacts
import Definitions.hex_8f.hex_24.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_AtSingle
import Theorems.hex_cf.hex_10.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_sum_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix GlobalTheory.ThK
open PositivityTheory.KCo PositivityTheory.ThK PositivityTheory.ThK.SplitAsm ValuativeRel
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
  (e : Fin d₁ ⊕ Bool ≃ Fin d)
variable {e}
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution {R : Type} [AddCommMonoid R] (a : Fin d → R) : ∑ j, a j = ∑ s, a (e (.inl s)) + (a (e (.inr true)) + a (e (.inr false))) := by
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_bool]
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
