-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.sym_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:45:31.031059+00:00
-- url     : https://prove2.me/submissions/44602180-f2fb-4f6c-bea4-1118805654db

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {T : Over S} {k : ℤ} {n : ℕ} {x : T ⟶ A} {M : LB A.left} {U : ThetaGrp A M k T} (h : SymLift A M k n x U) :
    ∃ ν : LB.Gen (negLB A M k T), ν.IsGen ∧ ∀ {T' : Over S} (σ : T' ⟶ T) {z : T'.left} {J}, Good M z J →
      (∏ j ∈ Finset.range n, val (L := M) (φ := ![(snd T A).left, (translPt A U.pt).left]) (ε := ![k, -k]) U.φ
        (lift σ ((σ ≫ U.pt) ^ j)).left z J = 1) ∧
      val (L := M) (φ := ![(snd T A).left, (translPt A U.pt).left]) (ε := ![k, -k]) U.φ (lift σ (σ ≫ U.pt)⁻¹).left z J *
        val (L := M) (φ := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left]) (ε := ![k, -k]) ν (lift σ 1).left z J *
        (val (L := M) (φ := ![(snd T A).left, (translPt A U.pt).left]) (ε := ![k, -k]) U.φ (lift σ 1).left z J *
        (val (L := M) (φ := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left]) (ε := ![k, -k]) ν
          (lift σ (σ ≫ U.pt)⁻¹).left z J)⁻¹) = 1 := by
  obtain ⟨ν, hν, hs⟩ := h.sym
  refine ⟨ν, hν, fun {T'} σ z J hJ => ⟨?_, ?_⟩⟩
  · have e := (val_corr hJ h.pow_eq (lift σ 1).left).trans (val_one _)
    have hz := hJ.mem (powφ A U.pt n) (lift σ (1 : T' ⟶ A)).left
    rw [← Fin.prod_univ_eq_prod_range (fun j => val (L := M) (φ := ![(snd T A).left, (translPt A U.pt).left]) (ε := ![k, -k])
      U.φ (lift σ ((σ ≫ U.pt) ^ j)).left z J)]
    refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_) ((map_prod _ _ _).symm.trans e)
    refine Eq.trans ?_ ((gm_res _ z _ hz _).trans (val_pull hJ U.φ (translT A (U.pt ^ (j : ℕ))).left (lift σ 1).left)).symm
    rw [← Over.comp_left, lift_transl, _root_.mul_one, MonObj.comp_pow]
  · have e := (val_corr hJ hs (lift σ 1).left).trans (val_one _)
    have t₁ : (lift σ (1 : T' ⟶ A)).left ≫ (translT A U.pt⁻¹).left = (lift σ (σ ≫ U.pt)⁻¹).left := by
      rw [← Over.comp_left, lift_transl, _root_.mul_one, GrpObj.comp_inv]
    have t₂ : (lift σ (1 : T' ⟶ A)).left ≫ (negT A T).left = (lift σ 1).left := by
      rw [← Over.comp_left, negT, comp_lift, lift_fst, lift_snd_assoc]
      exact congrArg (fun q => (lift σ q).left) (inv_one : (1 : T' ⟶ A)⁻¹ = 1)
    refine Eq.trans ?_ e
    refine Eq.symm ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
      ((val_pull hJ _ _ _).trans (by rw [t₁])) rfl)) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
      ((val_pull hJ _ _ _).trans (by rw [t₂])) ((val_inv _ _).trans (congrArg (·⁻¹) ((val_pull hJ _ _ _).trans (by rw [t₁]))))))))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
