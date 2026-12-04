-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_mul__5f124fd42843
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:20:34.256141+00:00
-- url     : https://prove2.me/submissions/cfdfe36a-223b-4b41-bb1f-317a571b32df

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
import Theorems.hex_8d.hex_bb.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_eq_psiT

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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {D : D7} {n : ℕ}
open PositivityTheory.Rg.Sw.Glob.PlaceFactsH
namespace PositivityTheory.Rg.Sw.Glob.PlaceFactsH
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (τ : D.what₂.Tau) {a : ℕ} (A B : Mx D a a) :
    compAt θ τ (A * B) = compAt θ τ A * compAt θ τ B := by
  rw [compAt_eq_psiT hθ, compAt_eq_psiT hθ, compAt_eq_psiT hθ, Matrix.map_mul]
end PositivityTheory.Rg.Sw.Glob.PlaceFactsH
