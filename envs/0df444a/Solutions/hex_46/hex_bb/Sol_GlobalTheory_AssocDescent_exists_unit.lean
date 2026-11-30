-- Prove2me | solution 1 for GlobalTheory.AssocDescent.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:21:26.92554+00:00
-- url     : https://prove2.me/submissions/b34794cc-fbe9-4437-81c5-475ee1e503b4

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
import Theorems.hex_50.hex_54.Thm_GlobalTheory_AssocDescent_exists_local_unit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}
namespace GlobalTheory.AssocDescent
theorem _root_.solution [IsIntegral X] {V : X.Opens} (a b : Γ(X, V)) (ha : ∀ x ∈ V, gs (𝟙 X) x V a ≠ 0)
    (h : ∀ x ∈ V, Associated (gs (𝟙 X) x V a) (gs (𝟙 X) x V b)) :
    ∃ w : Γ(X, V)ˣ, ∀ y ∈ V, gs (𝟙 X) y V b = (gm (𝟙 X) y V w).val * gs (𝟙 X) y V a := by
  choose W hW hx u hu using fun x : V => exists_local_unit a b x.1 x.2 (h x.1 x.2)
  obtain ⟨w, hw⟩ := glue_unit V W hW (fun y hy => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hx _⟩) u
    fun i j y hy => Units.ext (mul_right_cancel₀ (ha y (hW i hy.1)) ((hu i y hy.1).symm.trans (hu j y hy.2)))
  refine ⟨w, fun y hy => ?_⟩
  rw [hu ⟨y, hy⟩ y (hx _), ← hw ⟨y, hy⟩, gm_res _ y _ (hx ⟨y, hy⟩)]
end GlobalTheory.AssocDescent
