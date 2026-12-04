-- Prove2me | solution 1 for GlobalTheory.TwistIndex.l_eq_plc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:37:08.30815+00:00
-- url     : https://prove2.me/submissions/1aaff7dd-444d-434e-8b54-57b3bceb49c4

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_ae.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_4d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafTW1OfAllConjugatesGood
import Theorems.hex_f5.hex_0f.Thm_GlobalTheory_TwistIndex_plc_eq_prW
import Theorems.hex_93.hex_2b.Thm_Formalism_L2_Col_prW_D


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistIndex
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.OnTies GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
open GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators (FmExt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.TwistIndex
theorem _root_.solution (c : NChoice D) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) :
    D.ntw.l (c.twI (D.plEq.symm v)) = Formalism.EigenvalueLevelCeiling.plc v := by
  rw [c.twI_l, ← Formalism.L2.Col.prW_D, Equiv.apply_symm_apply, plc_eq_prW]
end GlobalTheory.TwistIndex
