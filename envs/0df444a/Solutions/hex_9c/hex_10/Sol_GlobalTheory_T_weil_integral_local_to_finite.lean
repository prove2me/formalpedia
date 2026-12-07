-- Prove2me | solution 1 for GlobalTheory.T.weil_integral_local_to_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:54:47.384448+00:00
-- url     : https://prove2.me/submissions/34a17f3c-e36e-4a17-b225-ad5254466959

import Mathlib
import Definitions.hex_82.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIntegralLocalToFinite
import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIntegralLocalToFiniteStatement
import Theorems.hex_6f.hex_cb.Thm_GlobalTheory_WeilIntegral_weilIntegralFinite_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] (Λ : Type) [CommRing Λ] [StarRing Λ] (P : Point p v O Λ), WeilIntegralLocal P → WeilIntegralFinite P := by
  first | exact @GlobalTheory.WeilIntegral.weilIntegralFinite_of_local | exact GlobalTheory.WeilIntegral.weilIntegralFinite_of_local | (intros; apply GlobalTheory.WeilIntegral.weilIntegralFinite_of_local <;> assumption)
end _root_.GlobalTheory.T
