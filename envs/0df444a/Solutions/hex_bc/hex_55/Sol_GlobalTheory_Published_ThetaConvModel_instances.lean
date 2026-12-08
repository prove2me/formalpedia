-- Prove2me | solution 1 for GlobalTheory.Published.ThetaConvModel.instances
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:31:31.469483+00:00
-- url     : https://prove2.me/submissions/b7358a8c-71d0-4257-b70a-f6e36fa7ee84

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSchwartzAOfIsSchwartzBruhat
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_fe.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsSchwartz_4574905ec869e469
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_Published_ThetaConvModel_exists_schwartz
import Theorems.hex_e5.hex_be.Thm_GlobalTheory_Published_ThetaConvModel_absThetaInt_pos
import Theorems.hex_8a.hex_1e.Thm_GlobalTheory_AdelicU_exists_isInfFam
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_cb.hex_0f.Thm_GlobalTheory_SiegelFormula_Model_wittIdx_dblSp
import Theorems.hex_c1.hex_bb.Thm_GlobalTheory_SiegelFormula_Model_wittIdx_pos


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
theorem _root_.solution (H : GlobalTheory.Published.WeilThetaConvergence) (D : D7) (n : ℕ) (hn : 1 ≤ n) :
    (∃ (θ : InfFam D) (Φ : schwartzA θ (pos D 1).rank n), IsInfFam θ ∧
      0 < absThetaInt (pos D 1) Measure.haar Φ.1 ∧ absThetaInt (pos D 1) Measure.haar Φ.1 < ⊤) ∧
    (∃ (θ : InfFam D) (Φ : schwartzA θ (dblSp (pos D 2)).rank 1), IsInfFam θ ∧ Formalism.MainNotions.SchurIrreducible.wittIdx (dblSp (pos D 2)) = 2 ∧
      0 < absThetaInt (dblSp (pos D 2)) Measure.haar Φ.1 ∧ absThetaInt (dblSp (pos D 2)) Measure.haar Φ.1 < ⊤) := by
  obtain ⟨θ, hθ⟩ := GlobalTheory.AdelicU.exists_isInfFam D
  obtain ⟨Φ, hΦ⟩ := exists_schwartz θ (pos D 1).rank n
  obtain ⟨Ψ, hΨ⟩ := exists_schwartz θ (dblSp (pos D 2)).rank 1
  refine ⟨⟨θ, Φ, hθ, absThetaInt_pos _ _ _ hΦ, H D n _ hn (.inl (wittIdx_pos 1)) θ hθ _ inferInstance Φ⟩,
    ⟨θ, Ψ, hθ, wittIdx_dblSp _, absThetaInt_pos _ _ _ hΨ, H D 1 _ le_rfl (.inr ?_) θ hθ _ inferInstance Ψ⟩⟩
  rw [wittIdx_dblSp]; exact show 1 + 2 < 2 + 2 by decide
end GlobalTheory.Published.ThetaConvModel
