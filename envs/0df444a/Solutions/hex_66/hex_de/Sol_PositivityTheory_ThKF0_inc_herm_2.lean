-- Prove2me | solution 2 for PositivityTheory.ThKF0.inc_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:43:32.141614+00:00
-- url     : https://prove2.me/submissions/bc85bdb4-59e9-4d85-8053-f68b7b6b7f02

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_42.hex_08.Thm_GlobalTheory_VacIndic_cA_inclR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
namespace PositivityTheory.ThKF0
theorem _root_.solution {α : Type} {J : Matrix α α E} {η : ℤ} (hJ : ∀ i j, σ (J j i) = η * J i j) (i j : α) :
    cA σ (incM F J j i) = η * incM F J i j := by
  show cA σ (inclR (F := F) (AF F) _) = _ * inclR (F := F) (AF F) _
  rw [GlobalTheory.VacIndic.cA_inclR, hJ, map_mul, map_intCast]
end PositivityTheory.ThKF0
