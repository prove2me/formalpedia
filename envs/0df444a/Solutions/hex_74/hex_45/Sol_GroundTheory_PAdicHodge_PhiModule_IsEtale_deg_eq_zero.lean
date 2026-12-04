-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.IsEtale.deg_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:02.703432+00:00
-- url     : https://prove2.me/submissions/4376db27-596e-447c-b3b9-7c0b750731dc

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_8c.hex_c8.Thm_GroundTheory_PAdicHodge_Robba_ord_eq_zero_iff
import Theorems.hex_ba.hex_03.Thm_GroundTheory_PAdicHodge_PhiModule_IsEtale_isUnit_det
import Theorems.hex_7d.hex_c0.Thm_GroundTheory_PAdicHodge_PhiModule_deg_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
open Matrix
variable {ψ : Robba K →+* Robba K} {Q : ℕ}
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
namespace GroundTheory.PAdicHodge.PhiModule
namespace IsEtale
theorem _root_.solution (hψn : ∀ u : (Robba K)ˣ, Robba.norm1 (ψ u) = Robba.norm1 (u : Robba K))
    {Ψ : M →ₛₗ[ψ] M} (h : IsEtale Ψ) : deg (Robba.unitOrd ψ hψn) Ψ = 0 := by
  classical
  obtain ⟨b, hb⟩ := h
  rw [deg_eq _ b _ ((isPhiModule_iff_isUnit_det b Ψ).2 (IsEtale.isUnit_det hb)), degIn]
  exact (Robba.ord_eq_zero_iff _).2 hb.2
end IsEtale
end GroundTheory.PAdicHodge.PhiModule
