-- Prove2me | solution 1 for GlobalTheory.FrameBaseChange.eigen_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:29.800798+00:00
-- url     : https://prove2.me/submissions/4a5b356b-49d5-452b-97b1-7adcaf50248c

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_1c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBaseChangeEigenBasis
import Theorems.hex_42.hex_fb.Thm_GlobalTheory_FrameBaseChange_epsEnd_comp
import Theorems.hex_34.hex_56.Thm_GlobalTheory_FrameBaseChange_epsEnd_zero
import Theorems.hex_8d.hex_e0.Thm_GlobalTheory_FrameBaseChange_isTanAt_epsEnd
import Theorems.hex_d3.hex_b2.Thm_GlobalTheory_FrameBaseChange_comp_prod
import Theorems.hex_ff.hex_93.Thm_GlobalTheory_FrameBaseChange_prod_comp
import Theorems.hex_0b.hex_3e.Thm_GlobalTheory_FrameBaseChange_exists_embK_ne
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {T : Type} [CommRing T] {x : Sp T ⟶ Xo.X}
namespace GlobalTheory.FrameBaseChange
theorem _root_.solution (c : Coeff l) [Algebra c.F T] (U : Lt1 Dw → (tEps x ⟶ Xo.univ.t.G))
    (hU : ∀ k, IsTanAt x (U k).left) (hE : ∀ k, IsEigAt c k.1 (U k).left)
    (hb : ∀ W : tEps x ⟶ Xo.univ.t.G, IsTanAt x W.left → ∃! a : Lt1 Dw → T, ∏ k, epsEnd x (a k) ≫ U k = W)
    (τ : E →+* ℂ) (W : tEps x ⟶ Xo.univ.t.G) (hW : IsTanAt x W.left) (hWE : IsEigAt c τ W.left) :
    ∃! a : Fin (Dw.mult τ) → T, ∏ i, epsEnd x (a i) ≫ U ⟨τ, i⟩ = W := by
  classical
  obtain ⟨a, ha, huniq⟩ := hb W hW
  have hUk : ∀ (k : Lt1 Dw) (b : 𝓞 E),
      U k ≫ Xo.univ.t.act.act b = epsEnd x (algebraMap c.F T (embK c k.1 b)) ≫ U k :=
    fun k b => Over.OverMorphism.ext (hE k b)
  have hWb : ∀ b : 𝓞 E, W ≫ Xo.univ.t.act.act b = epsEnd x (algebraMap c.F T (embK c τ b)) ≫ W :=
    fun b => Over.OverMorphism.ext (hWE b)
  have key : ∀ (b : 𝓞 E) (k : Lt1 Dw),
      a k * algebraMap c.F T (embK c k.1 b) = algebraMap c.F T (embK c τ b) * a k := by
    intro b
    have := Xo.univ.t.act.hom b
    have hW' : IsTanAt x (W ≫ Xo.univ.t.act.act b).left := by
      rw [hWb b]; exact isTanAt_epsEnd _ W hW
    obtain ⟨a', -, hu'⟩ := hb _ hW'
    have e1 : ∏ k, epsEnd x (a k * algebraMap c.F T (embK c k.1 b)) ≫ U k = W ≫ Xo.univ.t.act.act b := by
      rw [← ha, prod_comp]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Category.assoc, hUk k b, ← Category.assoc, epsEnd_comp]
    have e2 : ∏ k, epsEnd x (algebraMap c.F T (embK c τ b) * a k) ≫ U k = W ≫ Xo.univ.t.act.act b := by
      rw [hWb b, ← ha, comp_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Category.assoc, epsEnd_comp]
    have := (hu' (fun k => a k * algebraMap c.F T (embK c k.1 b)) e1).trans
      (hu' (fun k => algebraMap c.F T (embK c τ b) * a k) e2).symm
    intro k
    exact congrFun this k
  have hz : ∀ k : Lt1 Dw, k.1 ≠ τ → a k = 0 := by
    intro k hk
    obtain ⟨b, hb'⟩ := exists_embK_ne c hk
    have hu : IsUnit (algebraMap c.F T (embK c k.1 b - embK c τ b)) :=
      ((sub_ne_zero.2 hb').isUnit).map (algebraMap c.F T)
    have h0 : a k * algebraMap c.F T (embK c k.1 b - embK c τ b) = 0 := by
      rw [map_sub, mul_sub, key b k]; ring
    exact hu.mul_left_eq_zero.1 h0
  have red : ∀ A : Lt1 Dw → T, (∀ k : Lt1 Dw, k.1 ≠ τ → A k = 0) →
      ∏ k, epsEnd x (A k) ≫ U k = ∏ i, epsEnd x (A ⟨τ, i⟩) ≫ U ⟨τ, i⟩ := by
    intro A hA
    rw [Fintype.prod_sigma, Finset.prod_eq_single τ]
    · intro σ _ hσ
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hA ⟨σ, i⟩ hσ]
      exact epsEnd_zero _ (hU _)
    · intro h; exact absurd (Finset.mem_univ τ) h
  refine ⟨fun i => a ⟨τ, i⟩, ?_, ?_⟩
  · show ∏ i, epsEnd x (a ⟨τ, i⟩) ≫ U ⟨τ, i⟩ = W
    rw [← red a hz]
    exact ha
  · intro a'' ha''
    have hAτ : ∀ i, (fun k : Lt1 Dw => if h : k.1 = τ then a'' (h ▸ k.2) else 0) ⟨τ, i⟩ = a'' i :=
      fun i => dif_pos rfl
    have hAW : ∏ k, epsEnd x ((fun k : Lt1 Dw => if h : k.1 = τ then a'' (h ▸ k.2) else 0) k) ≫ U k = W := by
      rw [red _ (fun k hk => dif_neg hk)]
      refine (Finset.prod_congr rfl fun i _ => ?_).trans ha''
      rw [dif_pos rfl]
    have hA := huniq _ hAW
    funext i
    rw [← hAτ i, hA]
end GlobalTheory.FrameBaseChange
