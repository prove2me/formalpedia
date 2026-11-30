-- Prove2me | solution 1 for Formalism.L2.Pj.In66.liesTotal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:35:34.79307+00:00
-- url     : https://prove2.me/submissions/afaca1be-e46e-4080-9f09-44be185e6861

import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime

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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} (Q : Par D)
variable {Q}
namespace Formalism.L2.Pj
namespace In66
theorem _root_.solution (G : In66 Q) (h1 : G.PinPts) (h2 : G.BaseChange) {j : ℕ} (hj : InR D j) :
    LiesTotal (Q.Xo j) Q.c (algCls (Q.Xo j) Q.c) (fun la => G.PY j (WeightAlgebra.resCh la)) (G.lies j) := by
  intro la T io e ho y hy
  by_cases hm : j < D.R.m
  · obtain ⟨z, hz⟩ := h2 j hj.1 hm la T io e ho y hy
    obtain ⟨η, hη⟩ := (h1 j hj.1 hm la z ⟨T, io, e, y, ho, hy, hz⟩).1
    exact ⟨η, fun _ => ⟨z, hη, hz⟩⟩
  · exact ⟨(G.P.ex (G.dat j) (WeightAlgebra.resCh la)).yEta
      (Classical.choice ((G.P.ex (G.dat j) (WeightAlgebra.resCh la)).genNe _)), fun h => absurd h hm⟩
end In66
end Formalism.L2.Pj
