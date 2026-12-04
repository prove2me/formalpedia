-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.IsEtale.isPhiModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:18.801069+00:00
-- url     : https://prove2.me/submissions/0e18aa4d-9ae9-49b2-b666-11bc79193518

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_ba.hex_03.Thm_GroundTheory_PAdicHodge_PhiModule_IsEtale_isUnit_det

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
theorem _root_.solution {Ψ : M →ₛₗ[ψ] M} (h : IsEtale Ψ) : IsPhiModule Ψ := by
  obtain ⟨b, hb⟩ := h
  exact (isPhiModule_iff_isUnit_det b Ψ).2 (IsEtale.isUnit_det hb)
end IsEtale
end GroundTheory.PAdicHodge.PhiModule
