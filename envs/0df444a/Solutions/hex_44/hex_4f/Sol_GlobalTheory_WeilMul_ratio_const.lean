-- Prove2me | solution 1 for GlobalTheory.WeilMul.ratio_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:23:30.473075+00:00
-- url     : https://prove2.me/submissions/ecd85479-a62c-46b9-b7dd-47614bcd0159

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Theorems.hex_c8.hex_40.Thm_GlobalTheory_WeilMul_exists_ratio
import Theorems.hex_eb.hex_d2.Thm_GlobalTheory_WeilMul_val_pull_tv
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_52.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilMul
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ}
namespace GlobalTheory.WeilMul
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {T : Over S}
    (θ θ' : ThetaGrp A L k T) (h : θ.pt = θ'.pt) {T' : Over S} (t : T' ⟶ T) (a b : T' ⟶ A) {z : T'.left} {J}
    (hJ : Good L z J) : tv θ t a z J * (tv θ' t a z J)⁻¹ = tv θ t b z J * (tv θ' t b z J)⁻¹ := by
  obtain ⟨x, φ, hφ⟩ := θ
  obtain ⟨x', φ', hφ'⟩ := θ'
  obtain rfl : x = x' := h
  obtain ⟨c, hc⟩ := exists_ratio hL (snd A T).left (surj_snd hG hA T)
    (DVR.pullGen_isGen _ _ _ _ hφ (lift (snd A T) (fst A T)).left)
    (DVR.pullGen_isGen _ _ _ _ hφ' (lift (snd A T) (fst A T)).left)
  have key : ∀ a : T' ⟶ A, (tv ⟨x, φ, hφ⟩ t a z J * (tv ⟨x, φ', hφ'⟩ t a z J)⁻¹).val = gs t.left z ⊤ c := fun a => by
    have e₁ := val_pull_tv ⟨x, φ, hφ⟩ (snd A T) (fst A T) (lift a t) hJ
    have e₂ := val_pull_tv ⟨x, φ', hφ'⟩ (snd A T) (fst A T) (lift a t) hJ
    rw [lift_fst, lift_snd] at e₁ e₂
    have := hc _ (lift a t).left z J hJ
    rw [← Over.comp_left, lift_snd] at this
    rw [← e₁, ← e₂]
    exact this
  exact Units.ext ((key a).trans (key b).symm)
end GlobalTheory.WeilMul
