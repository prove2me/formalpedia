-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CellTop.idem_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:47:37.974761+00:00
-- url     : https://prove2.me/submissions/5d0c885f-6507-4294-ada6-6287aeda3b3a

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5e.hex_81.Thm_GlobalTheory_CompanionTheory_AdeleComp_eq_zero_of_comps
import Theorems.hex_d3.hex_e2.Thm_GlobalTheory_CompanionTheory_SPartTensor_evFin_sS_one_mem
import Theorems.hex_38.hex_39.Thm_GlobalTheory_CompanionTheory_SPartTensor_evFin_sS_one_not
import Theorems.hex_7a.hex_41.Thm_GlobalTheory_CompanionTheory_SPartTensor_evInf_sS_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open GlobalTheory.CompanionTheory.SPartTensor
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.CellTop
theorem _root_.solution {S : Finset (Pl D)} {e : AE D} (he : IsIdem S e) :
    e = algebraMap (AF D.host.F) (AE D) (sS S 1) := by
  rw [← sub_eq_zero]
  refine GlobalTheory.CompanionTheory.AdeleComp.eq_zero_of_comps D _ (fun w => ?_) (fun v => ?_)
  · rw [RingHom.map_sub, he.1 w, sub_eq_zero]
    change (1 : _) = evInf D.host.F w (sS S 1) ⊗ₜ[D.host.F] (1 : D.host.E)
    rw [evInf_sS_one]; rfl
  · rw [RingHom.map_sub, he.2 v, sub_eq_zero]
    change _ = evFin D.host.F v (sS S 1) ⊗ₜ[D.host.F] (1 : D.host.E)
    by_cases h : v ∈ S
    · rw [if_pos h, evFin_sS_one_mem h]; rfl
    · rw [if_neg h, evFin_sS_one_not h, TensorProduct.zero_tmul]
end GlobalTheory.CompanionTheory.CellTop
