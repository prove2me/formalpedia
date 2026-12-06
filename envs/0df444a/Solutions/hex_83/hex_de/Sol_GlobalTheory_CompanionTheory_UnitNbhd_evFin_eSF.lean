-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNbhd.evFin_eSF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:27:41.03648+00:00
-- url     : https://prove2.me/submissions/1afe5813-f432-4e61-a482-d348c0698704

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3e.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalVSum
import Definitions.hex_6b.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenMulEqIdem
import Theorems.hex_e5.hex_0f.Thm_GlobalTheory_CompanionTheory_RgEisUnif_EIdemP_eSF_eq
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_CompanionTheory_RgEisUnif_EIdemP_evalV_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNbhd
open PositivityTheory.RgEis (eSF)
open Classical
namespace GlobalTheory.CompanionTheory.UnitNbhd
theorem _root_.solution {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) : evFin F v (eSF S) = if v ∈ S then 1 else 0 := by
  rw [GlobalTheory.CompanionTheory.RgEisUnif.EIdemP.eSF_eq]
  exact GlobalTheory.CompanionTheory.RgEisUnif.EIdemP.evalV_sum S v
end GlobalTheory.CompanionTheory.UnitNbhd
