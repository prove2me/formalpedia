-- Prove2me | solution 1 for GlobalTheory.UU.TowerEx.nonempty_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:15:45.959813+00:00
-- url     : https://prove2.me/submissions/92925a8f-6ab9-4f6b-ad42-f66fe970b4f8

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_e6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenPull
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Theorems.hex_71.hex_97.Thm_GlobalTheory_UU_TowerEx_isNilpotent_max
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_UU_TowerEx_isGrpPullback_thickMap
import Theorems.hex_4d.hex_28.Thm_GlobalTheory_UU_TowerEx_exists_isCPMap_thickMap
import Theorems.hex_d7.hex_6b.Thm_GlobalTheory_UU_TowerEx_exists_levelMap
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_4c.hex_ff.Thm_GlobalTheory_IsoDesc_exists_lift
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_ea.hex_02.Thm_GlobalTheory_TorusLift_exists_lift
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_79.hex_61.Thm_GlobalTheory_UU_BiLift_exists_lift
import Theorems.hex_cd.hex_20.Thm_GlobalTheory_UU_TowerEx_exists_lift
import Theorems.hex_d1.hex_bd.Thm_GlobalTheory_UU_TowerEx_nonempty_desc
import Theorems.hex_2f.hex_6e.Thm_GlobalTheory_UU_exists_isLevelCP
import Theorems.hex_3f.hex_e0.Thm_GlobalTheory_UU_nonempty_desc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.TowerEx
namespace GlobalTheory.UU.TowerEx
theorem _root_.solution : (AllSet fun s => Nonempty (Tower s)) := by
  intro V _ _ _ A G _ _ s
  have := s.semi.smooth
  have := s.semi.geomConnected
  have hs : ∀ e, Smooth (thickObj V (IsLocalRing.maximalIdeal V) e G).hom := fun e => by
    show Smooth (pullback.snd _ _); infer_instance
  have hc : ∀ e, GeometricallyConnected (thickObj V (IsLocalRing.maximalIdeal V) e G).hom := fun e => by
    show GeometricallyConnected (pullback.snd _ _); infer_instance
  let L : ℕ → Type 1 := fun e => {l : Lev (IsLocalRing.maximalIdeal V) s.P s.X e // ∃ σ : CubTriv l.Pe.c l.Q.i, σ.Even}
  have step : ∀ (e : ℕ) (l : L e), ∃ l' : L (e + 1),
      TorusCompat (thickTrans V _ e) (thickMap V _ e G) l.1.Q.i l'.1.Q.i := fun e l => by
    obtain ⟨P₁, h₁⟩ := exists_isLevelCP (IsLocalRing.maximalIdeal V) (e + 1) s.P
    obtain ⟨_, hP⟩ := exists_isCPMap_thickMap l.1.lev h₁
    obtain ⟨Q, hQ, hσ⟩ := exists_lift (isNilpotent_max (e + 1)) _ (Ideal.Quotient.factor_surjective _) _ _
      (isGrpPullback_thickMap _ e G) hP l.1.Q l.2
    obtain ⟨D⟩ := nonempty_desc _ (isNilpotent_max (e + 1)) _ P₁ Q hσ
    exact ⟨⟨⟨Q, P₁, h₁, D⟩, hσ⟩, hQ⟩
  choose nxt hnxt using step
  obtain ⟨D₀⟩ := nonempty_desc _ (isNilpotent_max 0) _ s.P₀ s.Q₀ s.even₀
  let l : ∀ e, L e := fun e => Nat.rec (motive := L) ⟨⟨s.Q₀, s.P₀, s.lev₀, D₀⟩, s.even₀⟩ nxt e
  have tor : ∀ e, TorusCompat (thickTrans V _ e) (thickMap V _ e G) (l e).1.Q.i (l (e + 1)).1.Q.i :=
    fun e => hnxt e (l e)
  choose β hβ hq using fun e => exists_levelMap s.semi (l e).1 (l (e + 1)).1 (tor e)
  exact ⟨⟨fun e => (l e).1, tor, β, hβ, hq⟩⟩
end GlobalTheory.UU.TowerEx
