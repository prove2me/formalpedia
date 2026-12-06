-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.Glob.lIl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:46.426138+00:00
-- url     : https://prove2.me/submissions/21fdae79-527b-4a98-b7e7-1eb1d4b7a666

import Definitions.hex_d2.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstSt
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanParametersAddCharUnique
import Definitions.hex_c8.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocLawL
import Theorems.hex_5b.hex_ea.Thm_PositivityTheory_Rg_Sw_Glob_LocLawH_exists_realPar_ne
import Theorems.hex_23.hex_db.Thm_GlobalTheory_StdUnn_RealPar_realPar_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open LocLawH
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution : LIl := by
  intro D n V ψ χ θ μ ω H l s ν τ ε fr ι hC
  obtain ⟨l', hl', hne⟩ := exists_realPar_ne D ψ hC.hψ θ hC.hθ
  rw [GlobalTheory.StdUnn.RealPar.realPar_unique D ψ θ hC.hθ l l' hC.hl hl']
  exact hne τ
end PositivityTheory.Rg.Sw.Glob
