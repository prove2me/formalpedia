-- Prove2me | solution 1 for GlobalTheory.InterModel.interNumSub_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:02:30.133155+00:00
-- url     : https://prove2.me/submissions/9dc9ce1c-72d1-4c5b-a82b-4d10fbd357a7

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Theorems.hex_72.hex_b5.Thm_GlobalTheory_interNumOn_eq_interNumSub
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.interNumOn_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
variable (k) {ι : Type} [Fintype ι]
namespace GlobalTheory.InterModel
theorem _root_.solution (L : ι → LB X) :
    interNumSub k ⊥ L = interNum k (structureModule X) L := by
  rw [← interNumOn_id, interNumOn_eq_interNumSub]
  congr 1
  exact (Scheme.Hom.ker_eq_bot_of_isIso _).symm
end GlobalTheory.InterModel
