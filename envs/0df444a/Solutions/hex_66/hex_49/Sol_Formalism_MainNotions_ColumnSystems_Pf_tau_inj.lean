-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tau_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:24:37.81814+00:00
-- url     : https://prove2.me/submissions/976ccd71-3153-4f42-996f-c07e23376822

import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
import Definitions.hex_b4.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
import Theorems.hex_18.hex_6e.Thm_Formalism_MainNotions_ColumnSystems_Pf_rho_tau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r] (D : BlockData N)
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : Function.Injective (tau (O := O) (r := r) D) := by
  intro f g h
  apply IsFractionRing.injective (MvPolynomial (BVar N r D.T.t) (KK O))
    (FractionRing (MvPolynomial (BVar N r D.T.t) (KK O)))
  rw [← rho_tau D f, ← rho_tau D g, h]
end Formalism.MainNotions.ColumnSystems.Pf
