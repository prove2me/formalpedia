-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.cst_mem_wp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:37:14.909057+00:00
-- url     : https://prove2.me/submissions/07611323-2ee6-443c-9b85-6569a6365ceb

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_21.hex_98.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst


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
variable {r : ℕ} (lam : Fin r → D)
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution {W : Submodule LL D} {d : D} (hd : d ∈ W) : cstD Ks d ∈ Xi Ks (Wp W) := by
  intro i
  rw [cf_cst]
  split_ifs with h
  · subst h
    simp only [Wp, lt_irrefl, if_false]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hd
  · exact Submodule.zero_mem _
end Formalism.ExponentWindows.G.BR
