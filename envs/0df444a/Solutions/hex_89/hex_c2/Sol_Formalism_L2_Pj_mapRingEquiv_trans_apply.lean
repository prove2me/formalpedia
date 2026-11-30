-- Prove2me | solution 1 for Formalism.L2.Pj.mapRingEquiv_trans_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:05:23.187143+00:00
-- url     : https://prove2.me/submissions/2a643e72-7fc1-4e6d-baa9-f481c302d877

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {K K' K'' : Type} [Field K] [Field K'] [Field K''] (e : K ≃+* K') (e' : K' ≃+* K'')
    (x : 𝓞 K) :
    RingOfIntegers.mapRingEquiv (e.trans e') x = RingOfIntegers.mapRingEquiv e' (RingOfIntegers.mapRingEquiv e x) :=
  RingOfIntegers.ext rfl
end Formalism.L2.Pj
