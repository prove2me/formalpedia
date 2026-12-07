-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatticeSum.infinitePlace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:12:48.349563+00:00
-- url     : https://prove2.me/submissions/aa8acca7-fa06-464f-ba38-9d8b3e94d8f0

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableInverseQuarticOverLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeSum
open NumberField.mixedEmbedding
open scoped Classical
namespace GlobalTheory.CompanionTheory.LatticeSum
theorem _root_.solution (K : Type) [Field K] [NumberField K] (h2 : Module.finrank ℚ K = 2)
    (hc : IsTotallyComplex K) (w w' : InfinitePlace K) : w = w' := by
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K
  have h3 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h4 : Fintype.card (InfinitePlace K) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h3]
    omega
  exact Fintype.card_le_one_iff.1 h4.le w w'
end GlobalTheory.CompanionTheory.LatticeSum
