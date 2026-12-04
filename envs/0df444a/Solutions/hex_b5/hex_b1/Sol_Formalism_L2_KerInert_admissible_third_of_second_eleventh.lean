-- Prove2me | solution 1 for Formalism.L2.KerInert.admissible_third_of_second_eleventh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:32:59.182561+00:00
-- url     : https://prove2.me/submissions/7cab7b0c-7c6b-420f-b8e3-79644aa521ef

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
import Theorems.hex_88.hex_53.Thm_Formalism_L2_KerInert_admissible_third_of_low_kernel_law
import Theorems.hex_70.hex_94.Thm_Formalism_L2_KerInert_low_order_vanishing_of_admissible
import Theorems.hex_f4.hex_ae.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_adm_three_iff_representative
import Theorems.hex_f9.hex_06.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_adm_two_pendant_iff_representative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.G.Pend
namespace Formalism.L2.KerInert
theorem _root_.solution (D : Formalism.BasicNotions.D7) {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf]
    (E : CEmbC X.G) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv) {g : Formalism.MainNotions.GL3Theta.G1 p}
    (hLT : LTIso g) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p]) :
    Formalism.MainNotions.FormalGroupSystem.adm2b D X (pendT X E hfin hst hLT pos F) → Formalism.MainNotions.FormalGroupSystem.adm11 D X (pendT X E hfin hst hLT pos F) →
      Formalism.MainNotions.FormalGroupSystem.adm3 D X (pendT X E hfin hst hLT pos F) :=
  fun h2b h11 => (adm_three_iff_representative D X E hfin hst hLT pos F).2
    (admissible_third_of_low_kernel_law X E hfin _ pos F (low_order_vanishing_of_admissible D X E hfin hst hLT pos F h11)
      ((adm_two_pendant_iff_representative D X E hfin hst hLT pos F).1 h2b))
end Formalism.L2.KerInert
