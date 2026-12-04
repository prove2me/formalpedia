-- Prove2me | solution 1 for Formalism.L2.KerInert.admissible_second_of_variant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:59:07.004758+00:00
-- url     : https://prove2.me/submissions/63ef2be8-897b-4432-959e-a4b9be773733

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_db.hex_25.Thm_Formalism_L2_KerInert_first_kernel_local_of_general
import Theorems.hex_f3.hex_8d.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_adm_two_iff_local_representative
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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.Loc Formalism.L2.G.Pend
namespace Formalism.L2.KerInert
theorem _root_.solution (D : Formalism.BasicNotions.D7) {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf]
    (E : CEmbC X.G) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv) {g : Formalism.MainNotions.GL3Theta.G1 p}
    (hLT : LTIso g) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p]) :
    Formalism.MainNotions.FormalGroupSystem.adm2b D X (pendT X E hfin hst hLT pos F) → Formalism.MainNotions.FormalGroupSystem.adm2 D X (pendT X E hfin hst hLT pos F) :=
  fun h => (adm_two_iff_local_representative D X E hfin hst hLT pos F).2
    (first_kernel_local_of_general X E hfin _ pos F ((adm_two_pendant_iff_representative D X E hfin hst hLT pos F).1 h))
end Formalism.L2.KerInert
