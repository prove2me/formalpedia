-- Prove2me | solution 1 for GlobalTheory.T.dvd_of_valuation_le_all_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:16.595028+00:00
-- url     : https://prove2.me/submissions/a8816598-7d7b-4bc4-8262-4eb73ddf6cf4

import Mathlib
import Definitions.hex_19.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfValuationLeAllDvr
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfValuationLeAllDvrStatement
import Theorems.hex_fd.hex_c5.Thm_GlobalTheory_dvd_of_forall_complete_dvr_order_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R], IsNoetherianRing R → IsIntegrallyClosed R →
    ∀ r s : R, r ≠ 0 →
    (∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ ϖ : W, Irreducible ϖ → ∀ f : R →+* W,
      Function.Injective f → ∀ n m : ℕ, Associated (f r) (ϖ ^ n) → Associated (f s) (ϖ ^ m) → n ≤ m) → r ∣ s := by
  first | exact @GlobalTheory.dvd_of_forall_complete_dvr_order_le | exact GlobalTheory.dvd_of_forall_complete_dvr_order_le | (intros; apply GlobalTheory.dvd_of_forall_complete_dvr_order_le <;> assumption)
end _root_.GlobalTheory.T
