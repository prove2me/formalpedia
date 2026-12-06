-- Prove2me | solution 1 for GlobalTheory.HTLat.KernelDim.finrank_W
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:02:23.311035+00:00
-- url     : https://prove2.me/submissions/9df6b274-e5ce-4ff3-b08c-1eb6095505f9

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaFreeFiniteBijectiveOfSmooth
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWEqDimension
import Theorems.hex_b3.hex_02.Thm_GlobalTheory_HTLat_KernelDim_range_alC
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_HTLat_KernelDim_finrank_OmC
import Theorems.hex_85.hex_24.Thm_GlobalTheory_HTLat_Point_finrank_V


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.KernelDim
namespace GlobalTheory.HTLat.KernelDim
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] (Λ : Type) [CommRing Λ] [StarRing Λ] (P : Point p v O Λ), CokernelBound P → Module.finrank C P.W = P.A.g := by
  intro p _ C _ _ _ v O _ _ _ _ _ _ _ Λ _ _ P h
  have h₁ := LinearMap.finrank_range_add_finrank_ker P.alC
  rw [range_alC P h, finrank_top, finrank_OmC, P.finrank_V] at h₁
  change Module.finrank C (LinearMap.ker P.alC) = _
  omega
end GlobalTheory.HTLat.KernelDim
