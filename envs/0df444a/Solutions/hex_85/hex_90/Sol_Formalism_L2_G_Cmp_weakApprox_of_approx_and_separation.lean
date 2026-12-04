-- Prove2me | solution 1 for Formalism.L2.G.Cmp.weakApprox_of_approx_and_separation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:40.426051+00:00
-- url     : https://prove2.me/submissions/77cc0c25-3e4b-4312-b414-57a8f3306419

import Definitions.hex_8b.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeakApproxDVR
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Definitions.hex_dc.hex_4f.Def_Formalism_PeriodIntegrals_WeakApproxDVR
import Definitions.hex_71.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_WeakApproxPI
import Theorems.hex_69.hex_ed.Thm_weakApprox_of_dvr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b8.hex_db.Thm_weak_approximation_dvr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G
namespace Formalism.L2.G.Cmp
theorem _root_.solution {p : ℕ} (G : GAtP p) {E : Type} [Field E]
    (iw : ∀ v : Fin G.P.nV, E →+* G.P.Qq v)
    (hfr : ∀ v, IsFractionRing (G.P.W v) (G.P.Qq v))
    (hp : ∀ v, (p : G.P.Qq v) ≠ 0) (hpu : ∀ v, ¬ IsUnit (p : G.P.W v))
    (hden : ∀ v (x : G.P.Qq v) (N : ℕ), ∃ a : E, ∃ c : G.P.W v,
      iw v a = x + (p : G.P.Qq v) ^ N * algebraMap (G.P.W v) (G.P.Qq v) c)
    (hdist : ∀ v v', v ≠ v' → ∃ a : E, iw v a ∈ Set.range (algebraMap (G.P.W v) (G.P.Qq v)) ∧
      iw v' a ∉ Set.range (algebraMap (G.P.W v') (G.P.Qq v'))) :
    Formalism.L2.G.Cmp.WeakApprox G iw :=
  weakApprox_of_dvr weak_approximation_dvr G iw hfr hp hpu hden hdist
end Formalism.L2.G.Cmp
