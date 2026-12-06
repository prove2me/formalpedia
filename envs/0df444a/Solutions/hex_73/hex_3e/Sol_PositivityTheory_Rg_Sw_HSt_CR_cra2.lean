-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CR.cra2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:55:49.928873+00:00
-- url     : https://prove2.me/submissions/9e88943b-d1e5-40a8-b373-6f14dd344682

import Definitions.hex_90.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicSectionLoweringInvariant
import Definitions.hex_e8.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CauchyRiemannFacts
import Theorems.hex_c9.hex_a4.Thm_PositivityTheory_Rg_Sw_HSt_CR_da_F0E
import Theorems.hex_e1.hex_bc.Thm_PositivityTheory_Rg_Sw_HSt_CR_da_zOfE
import Theorems.hex_d1.hex_d7.Thm_PositivityTheory_Rg_Sw_HSt_CR_fderiv_F0E_low
import Theorems.hex_1f.hex_f1.Thm_PositivityTheory_Rg_Sw_HSt_CR_fderiv_zOfE_low
import Theorems.hex_c7.hex_65.Thm_PositivityTheory_Rg_Sw_HSt_CR_fderiv_zOfE_raise
import Theorems.hex_2a.hex_3a.Thm_PositivityTheory_Rg_Sw_HSt_CR_orbital_function_eq_weighted
import Theorems.hex_32.hex_b3.Thm_PositivityTheory_Rg_Sw_HSt_CR_sig_low
import Theorems.hex_d0.hex_27.Thm_PositivityTheory_Rg_Sw_HSt_CR_wm_det
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution : CauchyRiemannFacts := by
  refine ⟨fun n m e y => orbital_function_eq_weighted m e y, fun n x h0 h => ⟨da_zOfE x h, fun m e => da_F0E m e x h0 h, fun Q =>
    ⟨fderiv_zOfE_low x h Q, fun m e => fderiv_F0E_low m e x h0 h Q⟩, fun R => ?_, fun hx => wm_det x hx h⟩⟩
  rw [sig_low]
  exact fderiv_zOfE_raise x h Rᴴ
