-- Prove2me | solution 1 for GlobalTheory.LocalDepthCompare.valV_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:09:07.98683+00:00
-- url     : https://prove2.me/submissions/bc8c161b-e6c7-46b8-b71d-cba7f5ae94ff

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_98.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOverLaOfNotCharZero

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
open NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS)
open Formalism.L2.Pj
open GlobalTheory GlobalTheory.LocalDepthCompare
variable {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K'] [Algebra V K']
  [IsFractionRing V K']
namespace GlobalTheory.LocalDepthCompare
theorem _root_.solution (v : V) : valV V (algebraMap V K' v) ≤ 1 :=
  HeightOneSpectrum.valuation_le_one _ v
end GlobalTheory.LocalDepthCompare
