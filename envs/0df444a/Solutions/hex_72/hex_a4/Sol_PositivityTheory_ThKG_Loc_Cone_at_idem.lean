-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.at_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:51:14.699482+00:00
-- url     : https://prove2.me/submissions/85416fcb-f679-4bcb-8077-a4a1434b9d29

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_88.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqSumWeilComponentsAddTwoSmulLattice
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Theorems.hex_f0.hex_7b.Thm_Formalism_L2_Pj_evI_mul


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
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {M : Type} [AddCommMonoid M] [Module (AF F) M] (v : Pl F) (z : M) : At (evFin F v) (idem F v • z) := fun u hu => by
  rw [smul_smul, show u * idem F v = 0 from af_ext' (by rw [evI_mul, evI_idem, mul_zero, evI_zero]) fun t => by
    rcases eq_or_ne t v with rfl | h
    · rw [map_mul, hu, zero_mul, map_zero]
    · rw [map_mul, evFin_idem_ne h, mul_zero, map_zero], zero_smul]
end PositivityTheory.ThKG.Loc.Cone
