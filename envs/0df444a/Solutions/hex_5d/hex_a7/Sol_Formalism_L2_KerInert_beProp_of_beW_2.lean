-- Prove2me | solution 2 for Formalism.L2.KerInert.beProp_of_beW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:08:23.424285+00:00
-- url     : https://prove2.me/submissions/5f4920d5-9274-4997-9e27-0e18f42fedcd

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
import Theorems.hex_2c.hex_3d.Thm_Formalism_L2_KerInert_beta_property_of_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
namespace Formalism.L2.KerInert
theorem _root_.solution {D : Formalism.BasicNotions.D7} (hW : beW D) {cc : Ideal (NumberField.RingOfIntegers D.host.K)} {δ : ℂ} {p : ℕ}
    [Fact p.Prime] {g : G1 p} (hLT : LTIso g) (hAt : At D cc δ g) (h5 : 5 ≤ p) (hin : InertK D p)
    (hM : ModelOverW g.lam g.abelian₂ g.C) : Formalism.MainNotions.FormalGroupSystem.BeProp p (beLT hLT) :=
  beta_property_of_weight D cc δ p g hLT hAt h5 hin hM (hW p cc δ g hAt h5 hin hM)
end Formalism.L2.KerInert
