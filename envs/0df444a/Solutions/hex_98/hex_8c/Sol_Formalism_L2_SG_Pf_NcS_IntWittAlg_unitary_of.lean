-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.IntWittAlg.unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:40.526164+00:00
-- url     : https://prove2.me/submissions/dc9b3cf0-a144-418f-8e50-57648d18a0cc

import Mathlib
import Definitions.hex_34.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittSt
import Definitions.hex_29.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittAlg
import Theorems.hex_9e.hex_36.Thm_Formalism_L2_SG_Pf_NcS_IntWittAlg_hform_single
import Theorems.hex_98.hex_97.Thm_Formalism_L2_SG_Pf_NcS_IntWittAlg_hform_entry
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (s : S →+* S) {n : ℕ} (J : Matrix (Fin n) (Fin n) S)
namespace Formalism.L2.SG.Pf.NcS.IntWittAlg
theorem _root_.solution (T : Matrix (Fin n) (Fin n) S) (h : ∀ z w, hform s J (T *ᵥ z) (T *ᵥ w) = hform s J z w) :
    cT s T * J * T = J := by
  ext i j
  rw [hform_entry, h, hform_single]
end Formalism.L2.SG.Pf.NcS.IntWittAlg
