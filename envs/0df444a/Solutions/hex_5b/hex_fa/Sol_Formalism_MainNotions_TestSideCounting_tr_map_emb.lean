-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.tr_map_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:28:23.407127+00:00
-- url     : https://prove2.me/submissions/a6cb2e3b-8d62-44d6-ae22-83b12e3c1e2c

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_20.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {k n : ℕ} (s : S)
    (P : MvPolynomial (Fin k × Fin n) R) : map f (blockEmb R s P) = blockEmb R' s (map f P) := by
  unfold blockEmb
  exact map_rename f _ P
end Formalism.MainNotions.TestSideCounting
