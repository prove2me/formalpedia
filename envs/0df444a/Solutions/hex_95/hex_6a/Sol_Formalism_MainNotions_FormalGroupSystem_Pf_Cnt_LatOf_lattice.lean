-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.LatOf_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:45:40.42951+00:00
-- url     : https://prove2.me/submissions/5dad9c10-f3a2-477f-bf08-dbbc3adff312

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Theorems.hex_7d.hex_35.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_LatOf_le
import Theorems.hex_c7.hex_41.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_smul_mem_LatOf
import Theorems.hex_fe.hex_c1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_isLattice_between


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
variable {π : W}
variable [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution (h : Res π F) (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det)
    (U : Submodule F (Fin n → F)) : IsLattice W (LatOf (W := W) g U) :=
  isLattice_between π h.ne g hg _ (LatOf_le g U) (smul_mem_LatOf h g hg U)
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
