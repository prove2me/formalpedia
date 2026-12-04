-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.evFin_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:59:05.298356+00:00
-- url     : https://prove2.me/submissions/1cf042a1-2ac9-433a-a96a-966a7146ff9d

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Theorems.hex_29.hex_cc.Thm_PositivityTheory_ThKG_Loc_Cone_evFin_idem_self_k
import Theorems.hex_8a.hex_3c.Thm_PositivityTheory_ThKG_Loc_Cone_evFin_idem_ne_k
import Theorems.hex_02.hex_b9.Thm_PositivityTheory_ThKG_Loc_Cone_evFin_real_k
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm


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
open Classical
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (T : Finset (Pl F)) (v : Pl F) : evFin F v (rest T) = if v ∈ T then 0 else 1 := by
  rw [rest, map_sub, map_sub, map_one, map_sum, evFin_real_k, sub_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem v h fun u _ hu => evFin_idem_ne_k hu.symm, evFin_idem_self_k, sub_self]
  · rw [Finset.sum_eq_zero fun u hu => evFin_idem_ne_k (fun e : v = u => h (by rw [e]; exact hu)), sub_zero]
end PositivityTheory.ThKG.Loc.Cone
