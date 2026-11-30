-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restFunY_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:51:32.168014+00:00
-- url     : https://prove2.me/submissions/df9468ea-5af3-4dad-b5d5-81b501caa27d

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
import Theorems.hex_a7.hex_b8.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cmap_mem_restrictSupport
import Theorems.hex_07.hex_01.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cmap_ycond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution : RestFunY := by
  intro O _ _ p _ ι N r _ LL q J M f hf y hy
  obtain ⟨hP, hC⟩ := hy
  refine ⟨cmap_mem_restrictSupport f y hP, ?_⟩
  have hC' : y ∈ ⨅ k, Formalism.MainNotions.G.YCond (KK O) (r := r) LL (J k) (M k) := hC
  show cmap f y ∈ ⨅ k, Formalism.GM.M.YCond p (r := r) (gmL LL) (J k) (M k)
  rw [Submodule.mem_iInf] at hC' ⊢
  exact fun k => cmap_ycond f ι hf LL (J k) (M k) y (hC' k)
end Formalism.MainNotions.G.SymmetricFormBlocks
