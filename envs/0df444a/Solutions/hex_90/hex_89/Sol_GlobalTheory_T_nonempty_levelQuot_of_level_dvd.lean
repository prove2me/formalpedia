-- Prove2me | solution 1 for GlobalTheory.T.nonempty_levelQuot_of_level_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:32:36.554115+00:00
-- url     : https://prove2.me/submissions/a6b99007-23ee-4429-81a8-96cdffa2f830

import Mathlib
import Definitions.hex_c9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyLevelQuot
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyLevelQuotStatement
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_7c.hex_bb.Thm_GlobalTheory_LevelFibre_sec_w
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_1b.hex_3f.Thm_GlobalTheory_LevelGroup_Twist_lowers
import Theorems.hex_91.hex_fd.Thm_GlobalTheory_LevelGroup_etaA_eq_of_point
import Theorems.hex_d9.hex_ae.Thm_GlobalTheory_LevelGroup_eta_eq_of_point
import Theorems.hex_cb.hex_95.Thm_GlobalTheory_LevelGroup_exists_twist_of_lowers
import Theorems.hex_bf.hex_95.Thm_GlobalTheory_LevelGroup_pull_univ
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_LevelGroup_spMap_inj
import Theorems.hex_4d.hex_e6.Thm_GlobalTheory_LevelTower_etale_of_numberField
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_LevelTower_exists_inclusion
import Theorems.hex_7f.hex_e4.Thm_GlobalTheory_LevelTower_finiteDimensional_KA
import Theorems.hex_ce.hex_58.Thm_GlobalTheory_LevelTower_finite_of_numberField
import Theorems.hex_77.hex_78.Thm_GlobalTheory_Moduli_LevelAction_exists_comp_sabMap
import Theorems.hex_81.hex_f3.Thm_GlobalTheory_Moduli_LevelAction_lowerBase_rho
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_ObjMaps_id_comp_cancel
import Theorems.hex_7c.hex_8c.Thm_GlobalTheory_T_exists_abelianTriple_descent_galoisCover
import Theorems.hex_e9.hex_ca.Thm_GlobalTheory_T_isQProjOver_target_of_isGaloisCover
import Theorems.hex_5b.hex_d2.Thm_GlobalTheory_T_smoothOfRelativeDimension_descends_etale_cover
import Theorems.hex_87.hex_e3.Thm_GlobalTheory_ZM_exists_isGaloisCover_of_isQProjOver
import Theorems.hex_47.hex_fc.Thm_GlobalTheory_isQProjOver_baseChange_and_finite_restrict
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_e2.hex_f2.Thm_GlobalTheory_moduli_rep_of_base
import Theorems.hex_82.hex_57.Thm_GlobalTheory_obj_descend_lower_level
import Theorems.hex_ad.hex_e7.Thm_GlobalTheory_obj_isAbelianScheme_dim_rigidified_sym
import Theorems.hex_6d.hex_fa.Thm_GlobalTheory_obj_rigid_closed
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Action
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
variable {Xo jK}
end Action
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Action
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
end Action
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Action
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
variable {Xo jK}
end Action
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Action
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
variable {Xo jK}
end Action
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Action
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
variable {Xo jK}
end Action
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Action
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
variable {Xo jK}
end Action
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Field
end Field
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Action
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
variable {Xo jK}
theorem Twist.eq_id_of_fixed (hL : Out.Laws) (hpq : 1 ≤ D.p + D.q) (hd : l.Dvd l₂)
    (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ))
    {g : Sim D} {σ : KA l₂ →+* KA l₂} {f : Xo.X ⟶ Xo.X} (h : Twist Xo jK g σ f)
    {k : Type} [Field k] [IsAlgClosed k] (y : Sp k ⟶ Xo.X) (hy : y ≫ f = y) : f = 𝟙 _ := by
  obtain ⟨ν, a, b⟩ := h.map
  obtain ⟨o, ⟨p⟩⟩ := pull_univ (lowUniv Xo hd hj) y
  obtain ⟨n, hn⟩ := exists_comp_sabMap (t' := Xo.univ.t) p.toSABMap ν hy
  have hrig : n.φ = p.toSABMap.φ := obj_rigid_closed hL E H D l _ _ _ _ _ _ _ _ (lowUniv Xo hd hj) o y
    (Or.inl inferInstance) n p.toSABMap fun x => ⟨_, by
      have h₁ : (o.eta x).left ≫ p.toSABMap.φ = y ≫ (Xo.univ.eta x ^ (l₂.M / l.M)).left := p.eta x
      have h₂ := (h.lowers ν a b).1 x
      refine Eq.trans ?_ h₁.symm
      rw [hn]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ν.φ) h₁).trans ?_)
      rw [Category.assoc, h₂, ← Category.assoc, hy], rfl⟩
  have hid : ∀ τ : 𝟙_ (Over Xo.X) ⟶ Xo.univ.t.G, y ≫ τ.left ≫ ν.φ = y ≫ τ.left := fun τ => by
    have hq : p.toSABMap.cart.1.lift (y ≫ τ.left) (𝟙 _) ((Category.assoc _ _ _).trans
        ((congrArg (y ≫ ·) (sec_w τ)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))) ≫ p.toSABMap.φ = y ≫ τ.left :=
      p.toSABMap.cart.1.lift_fst _ _ _
    rw [← Category.assoc, ← hq]
    exact (Category.assoc _ _ _).trans (congrArg _ (hn.symm.trans hrig))
  obtain ⟨β, hβ⟩ := exists_spMap (y ≫ Xo.s)
  have hσ : β.comp σ = β := spMap_inj (by
    rw [← spMap_comp', ← hβ, Category.assoc, ← h.comm, ← Category.assoc, hy])
  refine h.unique hpq hj Twist.one (RingHom.ext fun x => β.injective (RingHom.congr_fun hσ x))
    (fun x => eta_eq_of_point _ y ?_) (fun x => etaA_eq_of_point _ y ?_)
  · rw [← hid, a, ← Category.assoc, hy]; rfl
  · rw [← hid, b, ← Category.assoc, hy]; rfl
end Action
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem exists_group_action : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l₂ : Level H) (Xo₂ : Moduli D l₂) (jK : KA l →+* KA l₂), 1 ≤ D.p + D.q → l.Dvd l₂ → (∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ)) → ∃ (Ga : Type) (_ : Group Ga) (_ : Finite Ga) (ρ : Ga → (Xo₂.X ⟶ Xo₂.X)) (ν : ∀ a, SABMap Xo₂.univ.t Xo₂.univ.t (ρ a)), ρ 1 = 𝟙 _ ∧ (∀ a c, ρ (a * c) = ρ a ≫ ρ c) ∧ (ν 1).φ = 𝟙 _ ∧ (∀ a c, (ν (a * c)).φ = (ν a).φ ≫ (ν c).φ) ∧ (∀ a, ρ a ≫ Xo₂.s ≫ spMap jK = Xo₂.s ≫ spMap jK) ∧ (∀ a, Lowers l Xo₂.univ (fun x => Xo₂.univ.eta x ^ (l₂.M / l.M)) (fun x => Xo₂.univ.etaA x ^ (l₂.A / l.A)) (ρ a) (ν a).φ) ∧ (∀ (k : Type) [Field k] [IsAlgClosed k] (y : Sp k ⟶ Xo₂.X) (a : Ga), y ≫ ρ a = y → a = 1) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (y y' : Sp K ⟶ Xo₂.X) (t : SAB H (Sp K)) (mu : SABMap t Xo₂.univ.t y) (mu' : SABMap t Xo₂.univ.t y') (eM eA : D.La → (𝟙_ (Over (Sp K)) ⟶ t.G)), y ≫ Xo₂.s ≫ spMap jK = y' ≫ Xo₂.s ≫ spMap jK → Lowers l Xo₂.univ eM eA y mu.φ → Lowers l Xo₂.univ eM eA y' mu'.φ → ∃ a, y ≫ ρ a = y' := by
  intro hL _ E _ _ _ H D l l₂ Xo jK hpq hd hj
  have hν : ∀ a : Grp Xo jK, ∃ ν : SABMap Xo.univ.t Xo.univ.t a.1,
      Lowers l Xo.univ (fun x => Xo.univ.eta x ^ (l₂.M / l.M)) (fun x => Xo.univ.etaA x ^ (l₂.A / l.A)) a.1 ν.φ :=
    fun a => by
      obtain ⟨g, σ, h⟩ := a.2
      obtain ⟨ν, b, c⟩ := h.map
      exact ⟨ν, h.lowers ν b c⟩
  choose ν hν using hν
  have rig : ∀ (f : Xo.X ⟶ Xo.X) (m m' : SABMap Xo.univ.t Xo.univ.t f),
      (∀ x, (Xo.univ.eta x ^ (l₂.M / l.M)).left ≫ m.φ = (Xo.univ.eta x ^ (l₂.M / l.M)).left ≫ m'.φ) → m.φ = m'.φ :=
    fun f m m' h => obj_rigid_closed hL E H D l _ _ _ _ _ _ _ _ (lowUniv Xo hd hj) (lowUniv Xo hd hj) f
      (Or.inl (reduced Xo)) m m' fun x => ⟨_, h x, rfl⟩
  refine ⟨Grp Xo jK, Grp.group hpq hj, Grp.finite hpq hj, fun a => a.1, ν, rfl, fun _ _ => rfl, ?_, fun a c => ?_,
    fun a => ?_, hν, fun k _ _ y a hy => ?_, fun K _ _ y y' t mu mu' eM eA hs hl hl' => ?_⟩
  · exact rig (𝟙 _) (ν 1) (ObjLower.sabId _) fun x =>
      ((hν 1).1 x).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  · obtain ⟨n, hn⟩ := exists_comp_sabMap (ν a) (ν c) rfl
    refine (rig (a.1 ≫ c.1) (ν (a * c)) n fun x => ((hν (a * c)).1 x).trans ?_).trans hn
    have h₁ := (hν a).1 x
    have h₂ := (hν c).1 x
    simp only at h₁ h₂
    rw [hn, ← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]
    rfl
  · obtain ⟨g, σ, h⟩ := a.2
    rw [← Category.assoc, h.comm, Category.assoc, spMap_comp', h.fix]
  · obtain ⟨g, σ, h⟩ := a.2
    exact Subtype.ext (h.eq_id_of_fixed hL hpq hd hj y hy)
  · obtain ⟨g, σ, f, h, e⟩ := exists_twist_of_lowers hL hpq hd hj y y' t mu mu' eM eA hs hl hl'
    exact ⟨⟨f, g, σ, h⟩, e⟩
end GlobalTheory.LevelGroup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory
open LevelTower
theorem nonempty_levelQuot : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l₂ : Level H) (Xo₂ : Moduli D l₂), 1 ≤ D.p + D.q → l.Dvd l₂ → Nonempty (LevelQuot l Xo₂) := by
  intro hL hL2 hTh E _ _ _ H D l l₂ Xo₂ hpq hdvd
  have hA : l.A ∣ l₂.A := hdvd.2.2
  obtain ⟨jK, hj, hjρ, hjζ⟩ := exists_inclusion hA
  haveI := finiteDimensional_KA l₂
  obtain ⟨Ga, _, _, ρ, ν, h1, hmul, hν1, hνmul, hover, hlow, hfree, htrans⟩ :=
    GlobalTheory.LevelGroup.exists_group_action hL hL2 E H D l l₂ Xo₂ jK hpq hdvd hj
  have hq : IsQProjOver (Xo₂.s ≫ spMap jK) :=
    (isQProjOver_baseChange_and_finite_restrict _ _ jK Xo₂.X (Xo₂.s ≫ spMap jK)).2 Xo₂.s
      (finite_of_numberField jK) Xo₂.qproj
  obtain ⟨Y, π, sY, hπ, hG, hsep, hft, -⟩ :=
    exists_isGaloisCover_of_isQProjOver (KA l) Xo₂.X (Xo₂.s ≫ spMap jK) Ga ρ hq h1 hmul hover hfree
  have hqY : IsQProjOver sY := GlobalTheory.T.isQProjOver_target_of_isGaloisCover (KA l) _ Y π sY Ga ρ hG hsep hft (by rw [hπ]; exact hq)
  have hsm : SmoothOfRelativeDimension D.dim (π ≫ sY) := by
    rw [hπ]
    haveI := Xo₂.smooth
    haveI : Etale (spMap jK) := etale_of_numberField jK
    haveI : SmoothOfRelativeDimension 0 (spMap jK) := inferInstance
    have := smoothOfRelativeDimension_comp D.dim 0 Xo₂.s (spMap jK)
    rwa [Nat.add_zero] at this
  have hsY : SmoothOfRelativeDimension D.dim sY := GlobalTheory.T.smoothOfRelativeDimension_descends_etale_cover (KA l) _ Y π sY _ hG.etale hG.onto hft hsm
  obtain ⟨t', m, hνm, hp, ha, hk⟩ := GlobalTheory.T.exists_abelianTriple_descent_galoisCover hL hL2 hTh E H (KA l) _ Y π sY Ga ρ Xo₂.univ.t _ ν hG hqY
    Xo₂.univ.proper (obj_isAbelianScheme_dim_rigidified_sym E H D l₂ _ _ _ _ Xo₂.univ).2.1
    Xo₂.univ.ample Xo₂.univ.ktriv hν1 hνmul
  obtain ⟨ob, m', hη, hηA⟩ := obj_descend_lower_level hL hL2 E H D l l₂ _ _ (baseKA l) (baseKA l₂) jK _ Y π sY
    Xo₂.s Ga ρ Xo₂.univ (fun a => (ν a).φ) t' m hdvd hjρ hjζ
    hπ hG hνm hlow hp ha hk
  refine ⟨⟨Y, sY, hqY, hsY, ob, π, jK, hj, hπ, hG.fin, hG.etale, hG.onto, m', hη, hηA, ?_⟩⟩
  intro K _ _ y y' t mu mu' eM eA h₀ h₁ h₂
  obtain ⟨a, rfl⟩ := htrans K y y' t mu mu' eM eA h₀ h₁ h₂
  rw [Category.assoc, hG.inv]
end GlobalTheory
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
set_option maxHeartbeats 1000000
theorem solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l₂ : Level H) (Xo₂ : Moduli D l₂), 1 ≤ D.p + D.q → l.Dvd l₂ → Nonempty (LevelQuot l Xo₂) := by
  first | exact @GlobalTheory.nonempty_levelQuot | exact GlobalTheory.nonempty_levelQuot | (intros; apply GlobalTheory.nonempty_levelQuot <;> assumption)
