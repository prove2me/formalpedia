-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke.sum_oe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:28:34.935022+00:00
-- url     : https://prove2.me/submissions/170115fc-1fd4-4cce-8f22-2e3cd0931c75

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_76.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_SumPairSignEqRho
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke
namespace PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke
theorem _root_.solution {n m : ℕ} (S : Finset (Fin n)) (h : S.card = m) (g : Fin n → ℤ) :
    ∑ i, g (S.orderEmbOfFin h i) = ∑ k ∈ S, g k := by
  rw [← Finset.sum_coe_sort S g]
  exact Fintype.sum_equiv (S.orderIsoOfFin h).toEquiv _ _ (fun i => rfl)
end PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke
