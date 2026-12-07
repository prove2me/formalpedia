-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusAverage.avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:32.925491+00:00
-- url     : https://prove2.me/submissions/24ac9403-6af1-4929-bbaa-8224db664ead

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_7d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusAverageIdentity
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_CompanionTheory_TorusAverage_admissible_twisted_local_data
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CompanionTheory_TorusAverage_Gp_twM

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusAverage
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.TorusAverage
theorem _root_.solution (K : Type) [Field K] [NumberField K] : Ad3.K.QuadraticBaseChangeGL3.Th.AVG K := by
  intro hT h2 hcx DK c n t S hc M hM R Sv γ hγ g hg
  unfold thA
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext u
  rw [hT h2 hcx DK c n t S hc (twM M Sv m u) (admissible_twisted_local_data hM Sv m u) γ hγ g
    (by rw [Gp_twM]; exact hg)]
end GlobalTheory.CompanionTheory.TorusAverage
