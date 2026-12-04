-- Prove2me | solution 1 for Formalism.L2.G.Cmp.npDescF_of_valRatF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:50:07.944143+00:00
-- url     : https://prove2.me/submissions/3c5ad57e-e931-4ac8-91c8-7cc7e6d54a3c

import Definitions.hex_ad.hex_b9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescOfValRat
import Definitions.hex_bf.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_20.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescFOfValRatF
import Theorems.hex_81.hex_50.Thm_Formalism_L2_G_Cmp_npDesc_of_valRat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
namespace Formalism.L2.G.Cmp
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : ValRatF Fm) : NPDescF Fm := by
  obtain ⟨x0, hx0⟩ := h
  refine ⟨x0, fun x hx i hx1 => ?_⟩
  refine npDesc_of_valRat _ (Fm.gatT x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK ?_ (hx0 x hx i hx1)
  exact (Fm.ex x hx1 i).lat.vram
end Formalism.L2.G.Cmp
