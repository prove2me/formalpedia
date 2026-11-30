-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Rep.zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:06.99354+00:00
-- url     : https://prove2.me/submissions/0b9c73ff-05c5-41f0-aaba-cb1abd548239

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_ea.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_inv
import Theorems.hex_70.hex_9b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
namespace Rep
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {x : X.G.Kf} {N : ℤ} (hx : Rep X x N) (k : ℤ) :
    Rep X (x ^ k) (k * N) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have := Rep.pow X hfr hx n
    rwa [zpow_natCast]
  · have := Rep.inv X (Rep.pow X hfr hx n)
    rw [zpow_neg, zpow_natCast, neg_mul]
    exact this
end Rep
end Formalism.MainNotions.FormalGroupSystem.Pf
