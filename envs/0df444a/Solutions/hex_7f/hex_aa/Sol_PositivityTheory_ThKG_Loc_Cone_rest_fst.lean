-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.rest_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:58:31.153047+00:00
-- url     : https://prove2.me/submissions/130b6080-d3a9-4d39-a345-c16f66904243

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Theorems.hex_7d.hex_66.Thm_PositivityTheory_ThKG_Loc_Cone_real_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (T : Finset (Pl F)) : (rest T).1 = 0 := by
  have : ∀ a : AF F, a.1 = fstA F a := fun _ => rfl
  rw [this, rest, map_sub, map_sub, map_one, map_sum, ← this, real_fst, sub_self, zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero fun v _ => rfl
end PositivityTheory.ThKG.Loc.Cone
