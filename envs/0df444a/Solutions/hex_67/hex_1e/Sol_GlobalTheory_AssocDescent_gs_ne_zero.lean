-- Prove2me | solution 1 for GlobalTheory.AssocDescent.gs_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:01:46.706724+00:00
-- url     : https://prove2.me/submissions/db93aa99-3097-4a6b-b84c-3da992fbc199

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
import Theorems.hex_fc.hex_5e.Thm_GlobalTheory_AssocDescent_eq_of_gs_eq
import Theorems.hex_07.hex_84.Thm_GlobalTheory_AssocDescent_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat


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
theorem _root_.solution [IsIntegral X] {L : LB X} (s : L.Sec) (hs : ∃ i, s.f i ≠ 0) (x : X) (j : L.ι) (hj : x ∈ L.U j) :
    gs (𝟙 X) x _ (s.f j) ≠ 0 := by
  obtain ⟨i, hi⟩ := hs
  intro h
  have g : ∀ {U : X.Opens} {y : X}, y ∈ U → genericPoint X ∈ U := fun {U y} h =>
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨y, trivial, h⟩
  have h0 : s.f j = 0 := eq_of_gs_eq x _ hj (h.trans (gs_zero x _ hj).symm)
  refine hi (fn_ext fun y hy => congrArg _ (eq_of_gs_eq (genericPoint X) _ (g hy) ?_))
  rw [gs_compat s (𝟙 X) (genericPoint X) (g hy) (g hj), h0, gs_zero _ _ (g hj), gs_zero _ _ (g hy), mul_zero]
end GlobalTheory.AssocDescent
