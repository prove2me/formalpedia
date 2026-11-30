-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.shift_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:57:03.27578+00:00
-- url     : https://prove2.me/submissions/f6528fc7-5436-445a-8003-b80de1badbfe

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_53.hex_b2.Thm_Formalism_ExponentWindows_G_PT_ofPS_unit_X
import Theorems.hex_d3.hex_d6.Thm_Formalism_ExponentWindows_G_PT_unit_smul_mem
import Theorems.hex_a9.hex_d9.Thm_Formalism_ExponentWindows_G_PT_xi_mono
import Theorems.hex_bc.hex_57.Thm_Formalism_ExponentWindows_G_xi_module_structure
import Theorems.hex_88.hex_7c.Thm_Formalism_ExponentWindows_G_xi_shift_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution {X : ℤ → Submodule LL D} (hX : Monotone X) (ε : (PowerSeries Ks)ˣ) (a : ℕ)
    (f : Amb LL Ks D) :
    HahnSeries.ofPowerSeries ℤ Ks ((ε : PowerSeries Ks) * PowerSeries.X ^ a) • f ∈
      Xi Ks (fun i => X (i - a)) ↔ f ∈ Xi Ks X := by
  have hX' : Monotone fun i : ℤ => X (i - a) := fun i j hij => hX (by omega)
  rw [ofPS_unit_X, mul_smul]
  constructor
  · intro h
    have h1 := unit_smul_mem hX' ε.isUnit h
    rw [xi_shift_holds LL Ks D] at h1
    exact xi_mono (fun i => le_of_eq (by simp)) h1
  · intro h
    refine xi_module_structure LL Ks D _ hX' _ _ ?_
    rw [xi_shift_holds LL Ks D]
    exact xi_mono (fun i => le_of_eq (by simp)) h
end Formalism.ExponentWindows.G.BR
