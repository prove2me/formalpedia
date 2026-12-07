-- Prove2me | solution 1 for GlobalTheory.Published.ThetaConvModel.rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:33:49.247068+00:00
-- url     : https://prove2.me/submissions/5fe81a96-a7cc-475a-b3f5-bb4b59e4839e

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSchwartzAOfIsSchwartzBruhat
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_fe.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsSchwartz_4574905ec869e469
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ThetaConvModel
variable {D : D7}
namespace GlobalTheory.Published.ThetaConvModel
theorem _root_.solution (V : HSp D) (hV : V.rank = 0) (ν : Measure (GA D V)) [ν.IsHaarMeasure] {n : ℕ} (φ : Mx D V.rank n → ℂ) :
    absThetaInt V ν φ < ⊤ := by
  have : IsEmpty (Fin V.rank) := by rw [hV]; infer_instance
  have h3 : descend (GQ V) (absTheta V φ) = fun _ => ‖φ 0‖ₑ := funext fun q => by
    have hs : Subsingleton (Matrix (Fin V.rank) (Fin n) D.host.E) := ⟨fun x y => Matrix.ext fun i => isEmptyElim i⟩
    rw [AutomorphicL2Unitary.descend, absTheta, tsum_eq_single 0 fun b hb => (hb (Subsingleton.elim _ _)).elim]
    exact congrArg (fun z => ‖φ z‖ₑ) (Matrix.ext fun i => isEmptyElim i)
  rw [absThetaInt, h3, lintegral_const]
  exact ENNReal.mul_lt_top enorm_lt_top (measure_lt_top _ _)
end GlobalTheory.Published.ThetaConvModel
