-- Prove2me | solution 1 for GlobalTheory.LieDisc.isIntegral_trace_of_mem_endLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:52.764029+00:00
-- url     : https://prove2.me/submissions/24a0980d-4060-4745-a4fc-42f85ccbdd3d

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_f3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegral
import Theorems.hex_52.hex_c7.Thm_GlobalTheory_LieDisc_isIntegral_trace_of_isIntegral_matrix
import Theorems.hex_29.hex_f9.Thm_GlobalTheory_LieDisc_isIntegral_of_mapsTo_lattice
import Theorems.hex_88.hex_dd.Thm_GlobalTheory_LieDisc_mem_endLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix Polynomial GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace GlobalTheory.LieDisc
theorem _root_.solution [IsCMField E] (G : Matrix (Fin r) (Fin r) E)
    (Λ : Submodule (𝓞 E) (Fin r → E)) (Y : Matrix (Fin r) (Fin r) E) (hS : SelfDualLat G Λ)
    (hY : Y ∈ endLat Λ) : IsIntegral ℤ Y.trace :=
  isIntegral_trace_of_isIntegral_matrix Y
    (@isIntegral_trans ℤ (𝓞 E) _ _ _ _ _ _ _ AddCommGroup.intIsScalarTower _ Y
      (isIntegral_of_mapsTo_lattice Λ hS.2.2.1 hS.2.2.2.1 Y (mem_endLat.mp hY)))
end GlobalTheory.LieDisc
