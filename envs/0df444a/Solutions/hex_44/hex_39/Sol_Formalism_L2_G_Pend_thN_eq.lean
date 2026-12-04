-- Prove2me | solution 1 for Formalism.L2.G.Pend.thN_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:06:04.209238+00:00
-- url     : https://prove2.me/submissions/57ff5814-75b5-458c-a9b4-ecc6b581f919

import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (c : X.Lv.comp j) (L : (X.Pj j).Tup) (La' : X.Lt (j + 1)) :
    thFN X Kc hfin (thGeo X Kc hfin ThR) j (c, L) La' =
      MvPowerSeries.C ((kapG X Kc j c (delt X hfin j c L))⁻¹) * SA X Kc j (gamAt X j c (delt X hfin j c L))
        (ThR j (c, (X.Lv.lev j c).smul (delt X hfin j c L)⁻¹ L) La') := rfl
end Formalism.L2.G.Pend
