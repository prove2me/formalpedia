-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.nablaLTw_le_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:04:12.829134+00:00
-- url     : https://prove2.me/submissions/ea0e93e9-a23b-404f-a3bd-459d587fb73b

import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Theorems.hex_46.hex_95.Thm_Formalism_MainNotions_G_Inhab_mem_span_one
import Theorems.hex_33.hex_24.Thm_Formalism_MainNotions_G_Inhab_nuOf_zero
import Theorems.hex_b5.hex_75.Thm_Formalism_MainNotions_G_Inhab_const_of_dualWeyl
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_G_Inhab_mem_ccInt
import Theorems.hex_bf.hex_1c.Thm_Formalism_MainNotions_G_Inhab_nablaLTw_le_ccInt
import Theorems.hex_e0.hex_6a.Thm_Formalism_MainNotions_G_LatticeSystems_la_nablaLTw_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (m : ℕ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hg : IsUnit g.det) :
    nablaLTw R K m 0 g ≤ Submodule.span R {1} := by
  intro F hF
  have h1 := LatticeSystems.la_nablaLTw_le m 0 g hg F hF
  rw [nuOf_zero] at h1
  have h2 := const_of_dualWeyl K _ _ F h1
  obtain ⟨a, ha⟩ := (mem_ccInt R K _).1 (nablaLTw_le_ccInt R K m g hF)
  exact (mem_span_one R K F).2 ⟨a, by rw [ha]; exact h2⟩
end Formalism.MainNotions.G.Inhab
