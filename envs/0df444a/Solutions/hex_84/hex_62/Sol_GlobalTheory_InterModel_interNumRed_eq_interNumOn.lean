-- Prove2me | solution 1 for GlobalTheory.InterModel.interNumRed_eq_interNumOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:09:02.997826+00:00
-- url     : https://prove2.me/submissions/6efd3dde-ac93-4855-85f4-09466f58393a

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Theorems.hex_75.hex_f4.Thm_GlobalTheory_InterModel_radical_ker
import Theorems.hex_72.hex_b5.Thm_GlobalTheory_interNumOn_eq_interNumSub
import Theorems.hex_57.hex_93.Thm_GlobalTheory_interNumRed_def
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
variable (k) {ι : Type} [Fintype ι]
namespace GlobalTheory.InterModel
theorem _root_.solution (f : Z ⟶ X) [IsClosedImmersion f] [IsReduced Z]
    (C : Closeds X) (h : Set.range f = C) (L : ι → LB X) :
    interNumRed k C L = interNumOn k f L := by
  rw [interNumOn_eq_interNumSub, interNumRed_def, ← radical_ker f,
    ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 2
  ext1
  rw [Scheme.Hom.support_ker, h, C.isClosed.closure_eq]
end GlobalTheory.InterModel
