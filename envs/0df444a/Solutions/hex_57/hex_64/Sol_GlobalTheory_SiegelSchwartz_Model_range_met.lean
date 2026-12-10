-- Prove2me | solution 1 for GlobalTheory.SiegelSchwartz.Model.range_met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:15:14.539277+00:00
-- url     : https://prove2.me/submissions/1a68d0c2-95fb-40b1-adef-e3603ace4114

import Mathlib
import Definitions.hex_4a.hex_1b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilSiegelFormula_8ab34a23f7f69cc1
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_0c.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeftInvTerm_8490c51f15d16bc2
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelSchwartz GlobalTheory.SiegelSchwartz.Model
open GlobalTheory.StdUnn
variable {D : D7} {n : ℕ}
namespace GlobalTheory.SiegelSchwartz.Model
theorem _root_.solution (D : D7) : (∃ V : HSp D, 2 * 1 < V.rank ∧ Formalism.MainNotions.SchurIrreducible.wittIdx V = 0) ∧
    ∃ V : HSp D, 2 * 1 < V.rank ∧ 0 < Formalism.MainNotions.SchurIrreducible.wittIdx V :=
  ⟨⟨GlobalTheory.SiegelFormula.Model.pos D 3, show 2 * 1 < 3 by decide, GlobalTheory.SiegelFormula.Model.wittIdx_pos 3⟩,
    ⟨dblSp (GlobalTheory.SiegelFormula.Model.pos D 2), show 2 * 1 < 2 + 2 by decide, by
      rw [GlobalTheory.SiegelFormula.Model.wittIdx_dblSp]; exact show 0 < 2 by decide⟩⟩
end GlobalTheory.SiegelSchwartz.Model
