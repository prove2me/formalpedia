-- Prove2me | solution 1 for Formalism.L2.G.Pend.SA_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:22:02.168977+00:00
-- url     : https://prove2.me/submissions/d328101f-fe48-45d4-be80-73a234d888cd

import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Theorems.hex_95.hex_1e.Thm_Formalism_L2_G_Pend_hasSubst_actS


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
theorem _root_.solution (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) (a : Kc)
    (f : MvPowerSeries (X.ZA j) Kc) :
    SA X Kc j B (MvPowerSeries.C a * f) = MvPowerSeries.C a * SA X Kc j B f := by
  unfold SA
  rw [← MvPowerSeries.coe_substAlgHom (hasSubst_actS X Kc j B), map_mul,
    MvPowerSeries.coe_substAlgHom (hasSubst_actS X Kc j B), MvPowerSeries.subst_C]
end Formalism.L2.G.Pend
