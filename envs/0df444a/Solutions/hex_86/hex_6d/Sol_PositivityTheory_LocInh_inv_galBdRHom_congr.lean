-- Prove2me | solution 1 for PositivityTheory.LocInh.inv_galBdRHom_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:12:36.116481+00:00
-- url     : https://prove2.me/submissions/d744e84a-a059-4224-b43d-aaff6dd36fac

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Theorems.hex_3e.hex_16.Thm_PositivityTheory_LocInh_inv_galQuot_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace PositivityTheory.LocInh
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (τ : Gal(PadicAlgCl p/L))
    (h : ∀ x, σ x = τ x) (x : 𝔹) : galBdRHom σ x = galBdRHom τ x :=
  IsPerfectoidField.evalB_ext fun n => by
    rw [evalB_galBdRHom, evalB_galBdRHom, inv_galQuot_congr σ τ h]
end PositivityTheory.LocInh
