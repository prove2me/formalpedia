-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.ratio_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:34:13.42266+00:00
-- url     : https://prove2.me/submissions/c0b52f36-0c59-46f7-9225-a29a86623677

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_8d.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_fst
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {L : LB A.left} (hL : L.IsLB) {T : Over S} {K K' : Type}
    [Fintype K] [Fintype K'] {φ : K → ((T ⊗ A).left ⟶ A.left)} {ε : K → ℤ} {φ' : K' → ((T ⊗ A).left ⟶ A.left)} {ε' : K' → ℤ}
    (hF : FormEq φ' ε' φ ε) {u : LB.Gen (LB.LinComb L φ ε)} {u' : LB.Gen (LB.LinComb L φ' ε')} (hu : u.IsGen) (hu' : u'.IsGen)
    {T' : Over S} (σ : T' ⟶ T) (y : T' ⟶ A) {z : T'.left} {J} (hJ : Good L z J) :
    val u (lift σ y).left z J * val u' (lift σ 1).left z J = val u' (lift σ y).left z J * val u (lift σ 1).left z J := by
  let n : T ⊗ A ⟶ T ⊗ A := lift (fst T A) 1
  have hn : ∀ {T' : Over S} (σ : T' ⟶ T) (y : T' ⟶ A), (lift σ y).left ≫ n.left = (lift σ 1).left := fun σ y => by
    rw [← Over.comp_left, comp_lift, lift_fst, MonObj.comp_one]
  have key := gen_unique' hL (fun U _ h => (prod_sum₂ (K := K') (K' := K) (U := U) _ (hF U h)
      (c' := ∏ k, h (n.left ≫ φ k) ^ ε k) rfl).trans (prod_sum₂ (K := K) (K' := K') (U := U) _ rfl
      (hF U fun q => h (n.left ≫ q))).symm) (fst T A).left (lift (𝟙 T) (1 : T ⟶ A)).left
    (congrArg (fun q => q.left) (lift_fst _ _ : lift (𝟙 T) (1 : T ⟶ A) ≫ _ = _)) (surj_fst hG hA T)
    (mulGen_isGen _ _ _ _ _ _ _ hu (pullGen_isGen _ _ _ _ hu' n.left))
    (mulGen_isGen _ _ _ _ _ _ _ hu' (pullGen_isGen _ _ _ _ hu n.left)) (fun w I hI => by
      rw [val_mul hI, val_mul hI, val_pull hI, val_pull hI, hn, mul_comm]) _ (lift σ y).left z J hJ
  rwa [val_mul hJ, val_mul hJ, val_pull hJ, val_pull hJ, hn] at key
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
