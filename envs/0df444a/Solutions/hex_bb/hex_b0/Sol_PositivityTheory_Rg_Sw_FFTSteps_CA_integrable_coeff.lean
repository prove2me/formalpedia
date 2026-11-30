-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.integrable_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:03:31.988137+00:00
-- url     : https://prove2.me/submissions/a3ecfa6a-b544-43ec-a3ef-26def9c90419

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_e9.hex_68.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_continuous_gK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
variable (ε : Fin m → Bool)
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (P : PX m n) (t) : Integrable (fun k => coeff t (subR (gK ε k) P)) (Formalism.REAL.muK ε) :=
  (CC.subR (continuous_gK ε) P t).integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _))
end PositivityTheory.Rg.Sw.FFTSteps.CA
