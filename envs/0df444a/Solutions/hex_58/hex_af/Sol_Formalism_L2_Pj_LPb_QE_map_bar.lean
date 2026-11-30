-- Prove2me | solution 1 for Formalism.L2.Pj.LPb.QE_map_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:41:32.247044+00:00
-- url     : https://prove2.me/submissions/9188a48c-e0ae-4b39-9ad7-ae03f69bc936

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb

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
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)
namespace Formalism.L2.Pj.LPb
theorem _root_.solution (p : ℕ) (e : ℤ) : (QE D p e).map (bH D) = QE D p (1 - e) := by
  rw [QE, QE, Ideal.map_span, Set.image_pair, map_sub, map_natCast, map_intCast]
  have hb : bH D (w0E D) = 1 - w0E D := conj_w0E D
  rw [hb]
  have : (1 - w0E D - (e : 𝓞 D.host.E)) = -(w0E D - ((1 - e : ℤ) : 𝓞 D.host.E)) := by push_cast; ring
  rw [this, Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_neg]
end Formalism.L2.Pj.LPb
