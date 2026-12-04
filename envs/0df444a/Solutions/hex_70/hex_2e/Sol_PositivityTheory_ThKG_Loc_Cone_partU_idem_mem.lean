-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.partU_idem_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:10:13.072628+00:00
-- url     : https://prove2.me/submissions/7badedc6-7e82-4507-9039-bdb135b5bdcb

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_88.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqSumWeilComponentsAddTwoSmulLattice
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Theorems.hex_72.hex_a4.Thm_PositivityTheory_ThKG_Loc_Cone_at_idem
import Theorems.hex_3a.hex_c2.Thm_PositivityTheory_ThKG_Loc_Cone_partU_sub_one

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
variable {n : ℕ} {X : Spc F E n}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (v : Pl F) (g : UA σ X.J) : partU (idem_mul_self v) g ∈ UAt σ X (evFin F v) := by
  show At _ _
  rw [partU_sub_one]; exact at_idem v _
end PositivityTheory.ThKG.Loc.Cone
