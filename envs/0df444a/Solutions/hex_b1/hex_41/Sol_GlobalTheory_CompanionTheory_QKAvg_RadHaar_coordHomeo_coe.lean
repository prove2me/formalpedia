-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QKAvg.RadHaar.coordHomeo_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:26:44.699484+00:00
-- url     : https://prove2.me/submissions/77e5ced2-b7d1-4861-b768-63bf5c6ab493

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_5e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsMulRightInvariantMapWittFlagCoordinatesHaar
import Definitions.hex_52.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalHaarFromProduct
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QKAvg GlobalTheory.CompanionTheory.QKAvg.RadHaar
variable {D : D7} {B W : HSp D} {t : ℕ} (d : HypDec B W t)
attribute [local instance] GlobalTheory.CompanionTheory.QKAvg.RadHaar.topRingAE
attribute [local instance] GlobalTheory.CompanionTheory.QKAvg.RadHaar.topGrpGA
namespace GlobalTheory.CompanionTheory.QKAvg.RadHaar
theorem _root_.solution (p : skewA D t × Mx D t W.rank) :
    (((coordHomeo d p : radN d) : GlobalTheory.RegSW.stab d) : GA D B) = d.nC p.1 * d.nB p.2 := rfl
end GlobalTheory.CompanionTheory.QKAvg.RadHaar
