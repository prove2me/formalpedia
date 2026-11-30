-- Prove2me | solution 1 for GlobalTheory.FormalPoint.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:05:08.928047+00:00
-- url     : https://prove2.me/submissions/6d2a9c78-3c93-4d03-a6e1-75ead8cc01d5

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Theorems.hex_f5.hex_a3.Thm_GlobalTheory_FormalPoint_exists_ratio
import Theorems.hex_e0.hex_44.Thm_GlobalTheory_FormalPoint_val_eq_of_epi
import Theorems.hex_f3.hex_06.Thm_GlobalTheory_FormalPoint_val_s_add
import Theorems.hex_2b.hex_a8.Thm_GlobalTheory_FormalPoint_val_t_add
import Theorems.hex_50.hex_1f.Thm_GlobalTheory_FormalPoint_im_eq
import Theorems.hex_8f.hex_24.Thm_GlobalTheory_FormalPoint_val_t_weight
import Theorems.hex_22.hex_4d.Thm_GlobalTheory_FormalPoint_formEq_of_comp
import Theorems.hex_88.hex_56.Thm_GlobalTheory_exists_splitTorus_points_mulEquiv
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_d8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_idx_exists
import Theorems.hex_d9.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_i_q


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable (c : GtCoord I D e G)
namespace GlobalTheory.FormalPoint
theorem _root_.solution {T : Over (Spec (CommRingCat.of R))} (g : GtPt D T)
    {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (r : (Over.map (thick R I e)).obj Z ⟶ T) :
    ∃ x : Z.left ⟶ (thickObj R I e G).left, x ≫ c.pG.left = r.left ≫ g.b.left ∧
      ∀ χ (W : Scheme.{0}) (k : W ⟶ Z.left) (z : W) (J), Good D.P.L z J →
        val (c.t χ) (k ≫ x) z J = val (g.s χ) (k ≫ r.left) z J := by
  have := c.q_flat
  have := c.q_surj
  have := c.q_affine
  have := c.q_hom
  let β : Z.left ⟶ (thickObj R I e D.P.A).left := pullback.lift (r ≫ g.b).left Z.hom (Over.w (r ≫ g.b))
  have β₁ : β ≫ pullback.fst D.P.A.hom (thick R I e) = (r ≫ g.b).left := pullback.lift_fst _ _ _
  have β₂ : β ≫ (thickObj R I e D.P.A).hom = Z.hom := pullback.lift_snd _ _ _
  let W : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) :=
    Over.mk (pullback.fst c.q.left β ≫ (thickObj R I e G).hom)
  let y : W ⟶ thickObj R I e G := Over.homMk (pullback.fst c.q.left β) rfl
  let p : W ⟶ Z := Over.homMk (pullback.snd c.q.left β) (by
    change pullback.snd c.q.left β ≫ Z.hom = pullback.fst c.q.left β ≫ (thickObj R I e G).hom
    rw [← β₂, ← Over.w c.q, pullback.condition_assoc])
  have hE : EffectiveEpi p.left := inferInstanceAs (EffectiveEpi (pullback.snd c.q.left β))
  let s : (Over.map (thick R I e)).obj W ⟶ T := (Over.map (thick R I e)).map p ≫ r
  have hy : TorusCoord.im c y = s ≫ g.b := Over.OverMorphism.ext (by
    change pullback.fst c.q.left β ≫ c.q.left ≫ pullback.fst D.P.A.hom (thick R I e) =
      (pullback.snd c.q.left β ≫ r.left) ≫ g.b.left
    rw [pullback.condition_assoc, β₁, Category.assoc]; rfl)
  have H : ∀ χ, ∃ ρ : Γ(W.left, ⊤)ˣ, ∀ (V : Scheme.{0}) (k : V ⟶ W.left) (z : V) (J), Good D.P.L z J →
      val (g.s χ) (k ≫ s.left) z J = gm k z ⊤ ρ * val (c.t χ) (k ≫ y.left) z J := fun χ => by
    obtain ⟨ρ, hρ⟩ := exists_ratio D.P.isLB (formEq_of_comp c g.b s ((Over.map (thick R I e)).map y) hy χ)
      (LB.pullGen D.P.L _ _ (g.s χ) s.left) (LB.pullGen D.P.L _ _ (c.t χ) y.left)
      (pullGen_isGen _ _ _ _ (g.isGen χ) _) (pullGen_isGen _ _ _ _ (c.t_gen χ) _)
    exact ⟨ρ, fun V k z J hJ => (val_pull hJ _ _ _).symm.trans ((hρ V k z J hJ).trans
      (congrArg₂ (· * ·) rfl (val_pull hJ _ _ _)))⟩
  choose ρ hρ using H
  have hm : ∀ χ χ', ρ (χ + χ') = ρ χ * ρ χ' := fun χ χ' => unit_ext (V := ⊤) fun z _ => by
    obtain ⟨J, hJ⟩ := TLinPf.idx_exists D.P.L D.P.isLB z
    have a₀ := hρ (χ + χ') _ (𝟙 _) z J hJ
    have a₁ := hρ χ _ (𝟙 _) z J hJ
    have a₂ := hρ χ' _ (𝟙 _) z J hJ
    rw [Category.id_comp, Category.id_comp] at a₀ a₁ a₂
    have b₁ := val_s_add g s (z := z) hJ χ χ'
    have b₂ := val_t_add c ((Over.map (thick R I e)).map y) (z := z) hJ χ χ'
    rw [← hy] at b₁
    have key : ∀ {U : Type} [CommGroup U] (s₀ s₁ s₂ t₀ t₁ t₂ r₀ r₁ r₂ θ : U), s₀ = r₀ * t₀ → s₁ = r₁ * t₁ →
        s₂ = r₂ * t₂ → s₀ * θ = s₁ * s₂ → t₀ * θ = t₁ * t₂ → r₀ = r₁ * r₂ := by
      intro U _ s₀ s₁ s₂ t₀ t₁ t₂ r₀ r₁ r₂ θ h₀ h₁ h₂ h₃ h₄
      rw [h₀, h₁, h₂, _root_.mul_assoc, h₄, _root_.mul_mul_mul_comm] at h₃
      exact mul_right_cancel h₃
    exact (key _ _ _ _ _ _ _ _ _ _ a₀ a₁ a₂ b₁ b₂).trans (map_mul _ _ _).symm
  obtain ⟨E, hE'⟩ := exists_splitTorus_points_mulEquiv _ D.X W
  obtain ⟨τ, hτ⟩ := E.surjective (MonoidHom.mk' (fun χ => ρ χ.toAdd) fun χ χ' => hm _ _)
  have hτ' : ∀ χ, pullU τ.left ⊤ (charUnit _ D.X χ) = ρ χ := fun χ =>
    Units.ext ((hE' τ χ).symm.trans (by rw [hτ]; rfl))
  let y' : W ⟶ thickObj R I e G := (τ ≫ c.i) * y
  have hv : ∀ χ (V : Scheme.{0}) (k : V ⟶ W.left) (z : V) (J), Good D.P.L z J →
      val (c.t χ) (k ≫ y'.left) z J = val (g.s χ) (k ≫ s.left) z J := fun χ V k z J hJ =>
    (val_t_weight c χ τ y k hJ).trans ((congrArg₂ (· * ·)
      ((gm_pull k τ.left z ⊤ trivial _).symm.trans (congrArg (gm k z ⊤) (hτ' χ))) rfl).trans (hρ χ V k z J hJ).symm)
  have hq : y' ≫ c.q = y ≫ c.q := by
    rw [MonObj.mul_comp, Category.assoc, WeightPf.i_q, ← Category.assoc, comp_toUnit, ← Hom.one_def,
      _root_.one_mul]
  have hb : y'.left ≫ c.pG.left = p.left ≫ r.left ≫ g.b.left := by
    have h₁ : TorusCoord.im c y' = s ≫ g.b := by rw [im_eq, hq, ← im_eq, hy]
    exact (congrArg (fun q => q.left) h₁).trans (Category.assoc _ _ _)
  have hd : ∀ {V : Scheme.{0}} (g₁ g₂ : V ⟶ W.left), g₁ ≫ p.left = g₂ ≫ p.left → g₁ ≫ y'.left = g₂ ≫ y'.left := by
    intro V g₁ g₂ h
    refine TorusCoord.ext_of_val c _ _ (by rw [Category.assoc, Category.assoc, hb, reassoc_of% h]) fun χ z J hJ => ?_
    have h' : g₁ ≫ s.left = g₂ ≫ s.left := by
      change g₁ ≫ p.left ≫ r.left = g₂ ≫ p.left ≫ r.left
      rw [reassoc_of% h]
    rw [hv χ V g₁ z J hJ, hv χ V g₂ z J hJ, h']
  have hx := EffectiveEpi.fac p.left y'.left hd
  generalize EffectiveEpi.desc p.left y'.left hd = x at hx
  have hxb : x ≫ c.pG.left = r.left ≫ g.b.left := by
    rw [← cancel_epi p.left, reassoc_of% hx, hb]
  let x' : (Over.map (thick R I e)).obj Z ⟶ (Over.map (thick R I e)).obj (thickObj R I e G) :=
    Over.homMk x ((congrArg (x ≫ ·) (Over.w c.pG).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ D.P.A.hom) hxb).trans (Over.w (r ≫ g.b)))))
  refine ⟨x, hxb, fun χ V k z J hJ => ?_⟩
  refine (val_pull hJ _ _ _).symm.trans (Eq.trans ?_ (val_pull hJ _ _ _))
  refine (val_eq_of_epi D.P.isLB (formEq_of_comp c g.b r x' (Over.OverMorphism.ext hxb) χ)
    (pullGen_isGen _ _ _ _ (g.isGen χ) r.left) (pullGen_isGen _ _ _ _ (c.t_gen χ) x) p.left
    (fun w J hJ => ?_) V k z J hJ).symm
  have h := hv χ _ (𝟙 _) w J hJ
  rw [Category.id_comp, Category.id_comp, ← hx] at h
  exact (val_pull hJ _ _ _).trans (h.symm.trans (val_pull hJ _ _ _).symm)
end GlobalTheory.FormalPoint
