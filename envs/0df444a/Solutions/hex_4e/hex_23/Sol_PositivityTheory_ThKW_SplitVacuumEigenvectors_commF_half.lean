-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitVacuumEigenvectors.commF_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:55.957096+00:00
-- url     : https://prove2.me/submissions/fc012429-43e7-4d0c-a90b-689b12eb48a8

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_05.hex_6e.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilOrthogonalFiniteCover
import Definitions.hex_ca.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a8.hex_50.Thm_GlobalTheory_SplitInvFormF_symplOHF_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitVacuumEigenvectors
open GlobalTheory.SplitInvFormF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {xi0 : E}
  {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKW.SplitVacuumEigenvectors
theorem _root_.solution {e : AEF F E} (he : IsSplitIdemF σ e) {x y : WOF F E nS nT} (hx : x ∈ conjHalf σ e nS nT)
    (hy : y ∈ conjHalf σ e nS nT) : commF σ JS JT xi0 ψ x y = 1 := by
  unfold commF
  rw [symplOHF_half he hx hy, symplOHF_half he hy hx, sub_zero, AddChar.map_zero_eq_one]
end PositivityTheory.ThKW.SplitVacuumEigenvectors
