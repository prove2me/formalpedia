-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.psi_mem_LatOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:23:20.542889+00:00
-- url     : https://prove2.me/submissions/b36cce1d-f527-4b12-b887-5630e5a46ec3

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Theorems.hex_eb.hex_d8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_inj
import Theorems.hex_23.hex_17.Thm_Formalism_TwoAdicCyclotomicDecomposition_psi_inj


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
theorem _root_.solution (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) (U : Submodule F (Fin n → F))
    (w : Fin n → W) : psi g w ∈ LatOf (W := W) g U ↔ red F n w ∈ U := by
  unfold LatOf
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w', hw', he⟩
    rw [← psi_inj (IsFractionRing.injective W Qq) g hg he]
    exact hw'
  · intro hw
    exact ⟨w, hw, rfl⟩
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
