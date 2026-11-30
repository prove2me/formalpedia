-- Prove2me | solution 1 for GlobalTheory.ChartPush.isGerm_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:30:29.119067+00:00
-- url     : https://prove2.me/submissions/f82e17b4-1c5b-41c0-bb8f-2613463ac9d2

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Theorems.hex_3d.hex_cd.Thm_GlobalTheory_ChartPush_val_eL
import Theorems.hex_3d.hex_7b.Thm_GlobalTheory_ChartPush_sv_of_isValueAt
import Theorems.hex_87.hex_16.Thm_GlobalTheory_ChartPush_isValueAt_of_sv
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_ChartPush_sv_pullSec
import Theorems.hex_12.hex_b1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_exists_pullSec
import Theorems.hex_b5.hex_b7.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_formEq_eL
import Theorems.hex_c4.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_genPowG_isGen
import Theorems.hex_d0.hex_2d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_val_genPowG
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
open GlobalTheory.FrameAdjSeries
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X} {x0' : Sp S ⟶ X'}
variable {d : ℕ} {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t'.G.left)} {uvec : κ → Fin d → S}
  {x' : ∀ m, jOG x0' d m 1 ⟶ t'.G} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {e' : ∀ m, FrTyG t' x0' d x' m} {e : ∀ m, FrTyG t x0 d x m}
variable {wP : PrimTyG t} {wP' : PrimTyG t'}
namespace GlobalTheory.ChartPush
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (hw : w.IsGen)
    (hr : LB.Gen.Maps (LB.linCombIso w (K := PUnit.{1}) (fun _ => eSec t'.G) (fun _ => 1)) t'.PP.rig
      (ν.cm.rigPull t.PP.L t.PP.rig)) (hP : IsPrimG t wP) (hP' : IsPrimG t' wP')
    (hc : IsChartG t' x0' d F act tg uvec x') {tg₁ : κ → (Sp (DualNumber S) ⟶ t.G.left)}
    (hc₁ : IsChartG t x0 d F act tg₁ uvec x) (hx : ∀ m, (x' m).left ≫ ν.φ = (x m).left) (he : FrRel w e' e)
    (hg : ∀ m, (e m).IsGen) {pm : (Over.mk x0' ⊗ t'.G).left ⟶ (Over.mk x0 ⊗ t.G).left}
    (p₁ : pm ≫ (fst (Over.mk x0) t.G).left = (fst (Over.mk x0') t'.G).left)
    (p₂ : pm ≫ (snd (Over.mk x0) t.G).left = (snd (Over.mk x0') t'.G).left ≫ ν.φ) {k : ℕ}
    {s' : LB.Sec (LPow t'.G t'.PP.L k (Over.mk x0'))} {s : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))}
    (hs : ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x0' ⊗ t'.G).left) (z : Z) J J', Good t.PP.L z J → Good t'.PP.L z J' →
      sv t s (r ≫ pm) z J = (om w z J J' (r ≫ (snd (Over.mk x0') t'.G).left) ^ k).val * sv t' s' r z J')
    {f : MvPowerSeries (Fin 1 × Fin d) S} (h : IsGermG t' x0' d x' act e' wP' k s' f) :
    IsGermG t x0 d x act e wP k s f := by
  intro m
  obtain ⟨s₁', τ', hp', hτ', hv'⟩ := h m
  have heL : (eLG t x0 d x act e wP m).IsGen :=
    DVR.mulGen_isGen t.PP.L _ _ _ _ _ _ (DVR.pullGen_isGen t.PP.L _ _ _ hP.1 _) (DVR.pullGen_isGen t.PP.L _ _ _ (hg m) _)
  obtain ⟨τ, -, hτ⟩ : ∃ τ : LB.Gen (LB.LinComb t.PP.L (Y := (jOG x0 d m 1).left) (K := Fin 1) (fun _ => (x m).left)
      fun _ => (k : ℤ)), τ.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ (jOG x0 d m 1).left) (z : Z)
        (J : (Z ⟶ t.G.left) → t.PP.L.ι), Good t.PP.L z J →
          val τ r z J = val (genPowG t _ _ (eLG t x0 d x act e wP m) k) r z J := by
    refine exists_gen t.PP.isLB ?_ _ (GermD.genPowG_isGen t _ _ _ heL k)
    intro U _ hU
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_one, Category.comp_id, _root_.mul_one,
      GermD.formEq_eL hc₁ m]
    rw [_root_.mul_assoc, ← Finset.prod_mul_distrib]
    simp only [← zpow_add, _root_.mul_neg, neg_add_cancel, zpow_zero, Finset.prod_const_one, _root_.mul_one]
  obtain ⟨s₁, hp⟩ := GermD.exists_pullSec t.G t.PP.L (k : ℤ) (jBaseG x0 d m 1 ▷ t.G) (whiskerRight_snd _ _) s
  refine ⟨s₁, τ, hp, corr_of_val t.PP.isLB fun y J hJ => hτ _ _ y J hJ,
    isValueAt_of_sv t' fun Z r z J J' hJ hJ' => ?_⟩
  have q₁ := sv_of_isValueAt hv' r z hJ'
  have q₂ := (val_corr hJ' hτ' r).trans (GermD.val_genPowG t' _ _ _ k r z J')
  have q₃ := (hτ _ r z J hJ).trans (GermD.val_genPowG t _ _ _ k r z J)
  have q₄ := val_eL hG hA hw hr hP hP' hc hx he hJ hJ' m r
  have q₅ := hs _ ((r ≫ (ptSecT t'.G (x' m)).left) ≫ (jBaseG x0' d m 1 ▷ t'.G).left) z J J' hJ hJ'
  have a₁ : ∀ {X : Scheme.{0}} {t : SAB H X} {x0 : Sp S ⟶ X} (a : jOG x0 d m 1 ⟶ t.G),
      ((ptSecT t.G a).left ≫ (jBaseG x0 d m 1 ▷ t.G).left) ≫ (snd (Over.mk x0) t.G).left = a.left ∧
      ((ptSecT t.G a).left ≫ (jBaseG x0 d m 1 ▷ t.G).left) ≫ (fst (Over.mk x0) t.G).left =
        spMap (algebraMap S (Jet S (Fin 1 × Fin d) m)) := fun a => by
    constructor
    · rw [← Over.comp_left, ← Over.comp_left, ptSecT, lift_whiskerRight, lift_snd]
    · rw [← Over.comp_left, ← Over.comp_left, ptSecT, lift_whiskerRight, lift_fst, Category.id_comp]; rfl
  have a₂ : ((ptSecT t'.G (x' m)).left ≫ (jBaseG x0' d m 1 ▷ t'.G).left) ≫ pm =
      (ptSecT t.G (x m)).left ≫ (jBaseG x0 d m 1 ▷ t.G).left := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) p₁).trans ((a₁ (x' m)).2.trans (a₁ (x m)).2.symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) p₂).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ν.φ) (a₁ (x' m)).1).trans ((hx m).trans (a₁ (x m)).1.symm))))
  have q₆ := sv_pullSec hp' (r ≫ (ptSecT t'.G (x' m)).left) z hJ'
  rw [← q₆, q₁, q₂, Category.assoc r, Category.assoc r, Category.assoc r, a₂, (a₁ (x' m)).1] at q₅
  refine (sv_pullSec hp _ z hJ).trans ?_
  rw [Category.assoc r]
  refine q₅.trans ?_
  rw [q₃, q₄, mul_pow, Units.val_mul]
  exact mul_left_comm _ _ _
end GlobalTheory.ChartPush
