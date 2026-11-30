-- Prove2me | solution 1 for GlobalTheory.ThetaGerm.germ_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:44:31.197517+00:00
-- url     : https://prove2.me/submissions/cb8e2d77-b976-4edc-b7ec-e3b3a57effe1

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_aa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaFamilyOriginGermOfMultiplication
import Theorems.hex_77.hex_ff.Thm_GlobalTheory_ThetaGerm_associated_gs_down
import Theorems.hex_e4.hex_29.Thm_GlobalTheory_PowSec_appLE_injective
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaCoord_sv_act
import Theorems.hex_50.hex_9f.Thm_GlobalTheory_ThetaCoord_sv_mulPull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaGerm
namespace GlobalTheory.ThetaGerm
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (N m : ℕ) (J : Type) (x : J → ((Out.baseOver (Sp K)) ⟶ P.A)) (th : LB.Sec (Out.LPow P.A P.L 1 (Out.baseOver (Sp K)))) (t : J → LB.Sec (Out.LPow P.A P.L N (Out.baseOver (Sp K)))) (ρ : P.A.left ⟶ ((Out.baseOver (Sp K)) ⊗ P.A).left) (e : ρ ≫ (snd (Out.baseOver (Sp K)) P.A).left = 𝟙 P.A.left) (a : J), Out.IsGenSec P.A P.L 1 th → IsThetaFamily P N m x th t → x a = 1 → (∃ l, (PowSec.down P.L (snd (Out.baseOver (Sp K)) P.A).left ρ e ((1 : ℕ) : ℤ) (th)).f l ≠ 0) ∧ (∀ (y : P.A.left) k l, y ∈ (lbPow P.L N).U k → (Out.mulA P.A m).left y ∈ (lbPow P.L 1).U l → Associated (gs (𝟙 P.A.left) y ((lbPow P.L N).U k) ((PowSec.down P.L (snd (Out.baseOver (Sp K)) P.A).left ρ e ((N : ℕ) : ℤ) (t a)).f k)) (gs (Out.mulA P.A m).left y ((lbPow P.L 1).U l) ((PowSec.down P.L (snd (Out.baseOver (Sp K)) P.A).left ρ e ((1 : ℕ) : ℤ) (th)).f l))) := by
  intro hLaw K _ _ P N m J x th t ρ e a hth H hx
  let π : P.A ⟶ Out.baseOver (Sp K) := Over.homMk P.A.hom (Category.comp_id _)
  let ρ' : P.A ⟶ Out.baseOver (Sp K) ⊗ P.A := lift π (𝟙 _)
  have ρ₂ : ρ'.left ≫ (snd (Out.baseOver (Sp K)) P.A).left = 𝟙 _ :=
    congrArg (fun q => q.left) (lift_snd _ _ : ρ' ≫ _ = _)
  have ρ₁ : ρ'.left ≫ (fst (Out.baseOver (Sp K)) P.A).left = P.A.hom :=
    congrArg (fun q => q.left) (lift_fst _ _ : ρ' ≫ _ = _)
  have ρ₃ : (snd (Out.baseOver (Sp K)) P.A).left ≫ ρ'.left = 𝟙 _ := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ρ₁).trans (pullback.condition.symm.trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ρ₂).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  obtain rfl : ρ = ρ'.left := by
    rw [← Category.comp_id ρ, ← ρ₃, ← Category.assoc, e, Category.id_comp]
  haveI : IsIso ρ'.left := ⟨_, ρ₂, ρ₃⟩
  refine ⟨?_, fun y k l hk hl => ?_⟩
  · by_contra hne
    push_neg at hne
    have hz : Out.SecM.ofSec P.A th = 0 := by
      refine Subtype.ext (funext fun j => ?_)
      obtain ⟨k, rfl⟩ : ∃ k, j = fun _ => k := ⟨j 0, funext fun q => by rw [Subsingleton.elim q 0]⟩
      exact PowSec.appLE_injective ρ'.left _ _
        (PowSec.chart_eq P.L (snd (Out.baseOver (Sp K)) P.A).left ρ'.left ρ₂ (fun _ => k))
        ((hne fun _ => k).trans (map_zero _).symm)
    have : Subsingleton (Out.SecM P.A P.L (1 : ℕ) (Out.baseOver (Spec (CommRingCat.of K)))) :=
      subsingleton_of_forall_eq 0 fun y => by
        obtain ⟨r, hr⟩ := hth (Out.SecM.toSec P.A y)
        have e : y = r • Out.SecM.ofSec P.A th := Subtype.ext (funext hr)
        exact e.trans ((congrArg (r • ·) hz).trans (smul_zero r))
    have hnt : Nontrivial Γ((Out.baseOver (Spec (CommRingCat.of K))).left, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.domain_nontrivial
    have := hLaw.globalSectionsRank K P 1 le_rfl
    rw [Module.finrank_zero_of_subsingleton, one_pow] at this
    exact zero_ne_one this
  · obtain ⟨s, α, U, -, hs, hU, ht⟩ := H
    choose I hI using fun χ : P.A.left ⟶ P.A.left => exists_chart P.isLB (χ y)
    have hI' : Good P.L y I := hI
    have b₁ := ThetaCoord.sv_act ((hU a).pt_eq.trans hx) (ht a) π hI' (𝟙 _)
    have b₂ := ThetaCoord.sv_mulPull hs π hI' (𝟙 _)
    rw [MonObj.comp_one, _root_.one_mul, b₂] at b₁
    have e₁ : (Out.mulA P.A m).left ≫ ρ'.left = (lift π (𝟙 P.A ^ m)).left := by
      rw [← Over.comp_left, comp_lift, Category.comp_id]
      congr 2
      exact Over.OverMorphism.ext (Over.w (Out.mulA P.A m))
    have a₁ := associated_gs_down P.L _ _ e (N : ℤ) (t a) (𝟙 _) y k hk hI'
    have a₂ := associated_gs_down P.L _ _ e ((1 : ℕ) : ℤ) th (Out.mulA P.A m).left y l hl hI'
    rw [Category.id_comp] at a₁
    rw [e₁] at a₂
    refine a₁.trans (Associated.trans ?_ a₂.symm)
    exact (Associated.of_eq b₁).trans ((associated_unit_mul_left _ _ (Units.isUnit _)).trans
      (associated_unit_mul_left _ _ (Units.isUnit _)))
end GlobalTheory.ThetaGerm
