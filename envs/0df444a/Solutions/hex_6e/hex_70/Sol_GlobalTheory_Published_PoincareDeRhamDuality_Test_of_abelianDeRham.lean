-- Prove2me | solution 1 for GlobalTheory.Published.PoincareDeRhamDuality.Test.of_abelianDeRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:06.596907+00:00
-- url     : https://prove2.me/submissions/171f0697-1006-4eb4-9c97-b1855f98f371

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
import Theorems.hex_dd.hex_b0.Thm_GlobalTheory_Published_PoincareDeRhamDuality_Test_isPerfect_of_isDual
import Theorems.hex_b4.hex_16.Thm_GlobalTheory_AbDual_IsCorrForm_perfect
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoincareDeRhamDuality GlobalTheory.Published.PoincareDeRhamDuality.Test
namespace GlobalTheory.Published.PoincareDeRhamDuality.Test
theorem _root_.solution (D : DualAbelianScheme) (H : AbelianDeRham) : PoincareDeRhamDuality := by
  intro R _ A B _ _ g hA hB hg hg' P hP φ hφ
  obtain ⟨h1, h2, -⟩ := hφ.perfect H hA hg hB hg' (isPerfect_of_isDual D hA hP)
  exact ⟨h1, fun x hx ↦ (h2 x).1 hx⟩
end GlobalTheory.Published.PoincareDeRhamDuality.Test
