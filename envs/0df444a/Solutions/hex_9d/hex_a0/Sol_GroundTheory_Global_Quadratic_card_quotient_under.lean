-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.card_quotient_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:26.520571+00:00
-- url     : https://prove2.me/submissions/48f5c4aa-55ff-4362-bb31-62d527b5d6c0

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_90.hex_d3.Thm_GroundTheory_Global_DirichletHecke_absNorm_asIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
omit [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution : Nat.card (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) = prime v := by
  rw [← Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal), ← DirichletHecke.absNorm_asIdeal,
    Ideal.absNorm_apply, Submodule.cardQuot_apply]
end GroundTheory.Global.Quadratic
