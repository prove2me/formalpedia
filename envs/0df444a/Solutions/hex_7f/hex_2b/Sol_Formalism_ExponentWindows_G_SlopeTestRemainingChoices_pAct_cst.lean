-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pAct_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:38:05.619792+00:00
-- url     : https://prove2.me/submissions/d0541893-d23a-4ff8-8452-cfdfa4a79862

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_20.hex_99.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_tmul
import Theorems.hex_aa.hex_d8.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_amb_ext
import Theorems.hex_21.hex_98.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst
import Theorems.hex_49.hex_07.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_pAct
import Theorems.hex_59.hex_88.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_zero
import Theorems.hex_73.hex_c9.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_fix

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
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (P : Polynomial LL) (d : D) :
    Lev.pAct P (cstD Ks d) = cstD Ks (P.eval 1 • d) := by
  apply amb_ext
  intro i
  rw [cf_pAct]
  simp only [cf_cst]
  split_ifs with h
  · subst h
    rw [aeval_fix (Ti Lev D 0) ((1 : Ks) ⊗ₜ[LL] d) (by rw [Ti_zero, tD_tmul, map_one]) P,
      TensorProduct.tmul_smul]
  · exact map_zero _
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
