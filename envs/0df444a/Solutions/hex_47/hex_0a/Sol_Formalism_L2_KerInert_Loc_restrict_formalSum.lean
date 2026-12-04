-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.restrict_formalSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:09:25.993559+00:00
-- url     : https://prove2.me/submissions/437decd8-d557-402d-8207-535025ab9d23

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_b1.hex_f0.Thm_Formalism_L2_KerInert_Loc_resV_subst
import Theorems.hex_fc.hex_d8.Thm_Formalism_L2_KerInert_Loc_hasSubst_pair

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution {ι κ : Type} [Finite ι] {f : κ → ι} (hf : Function.Injective f) (be : MvPowerSeries (Fin 2) (K0 p))
    {x y : MvPowerSeries ι (K0 p)} (hx : MvPowerSeries.constantCoeff x = 0)
    (hy : MvPowerSeries.constantCoeff y = 0) :
    resV f (sub2 p be x y) = sub2 p be (resV f x) (resV f y) := by
  rw [sub2, sub2, resV_subst hf (hasSubst_pair hx hy)]
  congr 1
  funext i
  fin_cases i <;> rfl
end Formalism.L2.KerInert.Loc
