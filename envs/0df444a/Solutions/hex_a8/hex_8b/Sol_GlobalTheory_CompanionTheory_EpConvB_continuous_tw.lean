-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpConvB.continuous_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:55:29.893702+00:00
-- url     : https://prove2.me/submissions/dbde8420-228b-4959-8528-686622a981e8

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
import Theorems.hex_cf.hex_7b.Thm_GlobalTheory_CompanionTheory_EpConvB_continuous_adeleWeight
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EpConvB
theorem _root_.solution (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (A : ℕ) (a : K) :
    Continuous fun t : IdeleGroup K ↦ tw L A t a :=
  (continuous_adeleWeight L A).comp (Units.continuous_val.mul continuous_const)
end GlobalTheory.CompanionTheory.EpConvB
