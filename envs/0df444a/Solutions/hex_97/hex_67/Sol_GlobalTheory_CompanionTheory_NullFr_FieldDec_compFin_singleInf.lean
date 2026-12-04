-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.FieldDec.compFin_singleInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:09:33.796321+00:00
-- url     : https://prove2.me/submissions/cb62f502-7d33-4c22-8ee8-a0a1e56783de

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_03.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompInfSingleInfSelf
import Theorems.hex_4f.hex_2f.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_evFin_infJ
import Theorems.hex_ad.hex_22.Thm_GlobalTheory_AutFunCompare_map_tensNU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.FieldDec
open scoped TensorProduct
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.NullFr.FieldDec
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (w : InfinitePlace F) (y : w.Completion ⊗[F] E) :
    compFin F E v (singleInf E w y) = 0 :=
  GlobalTheory.AutFunCompare.map_tensNU_zero (evFin F v) _ _ (evFin_infJ v w) y
end GlobalTheory.CompanionTheory.NullFr.FieldDec
