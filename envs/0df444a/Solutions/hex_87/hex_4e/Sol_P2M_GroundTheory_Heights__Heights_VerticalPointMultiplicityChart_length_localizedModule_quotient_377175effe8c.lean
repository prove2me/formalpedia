-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointMultiplicityChart_length_localizedModule_quotient_377175effe8c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:17:37.563616+00:00
-- url     : https://prove2.me/submissions/d5683b68-952c-48c4-85b7-30dbed865522

import Mathlib
import Definitions.hex_0d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointNagata
import Definitions.hex_4f.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointResidue
import Definitions.hex_ce.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointMultChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointMultiplicityChart
namespace GroundTheory.Heights₂.Heights.VerticalPointMultiplicityChart
theorem _root_.solution {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] (I : Ideal R) :
    Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ I)) =
      Module.length (Localization.AtPrime p)
        (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p))) := by
  have := IsLocalization.linearMap_compatibleSMul p.primeCompl
  let e := (IsLocalizedModule.linearEquiv p.primeCompl
    (I.toLocalizedQuotient' (Localization.AtPrime p) p.primeCompl
      (Algebra.linearMap R (Localization.AtPrime p)))
    (LocalizedModule.mkLinearMap p.primeCompl (R ⧸ I))).restrictScalars (Localization.AtPrime p)
  rw [← e.length_eq]
  exact (Submodule.quotEquivOfEq _ _ (Ideal.localized'_eq_map _ _ I)).length_eq
end GroundTheory.Heights₂.Heights.VerticalPointMultiplicityChart
