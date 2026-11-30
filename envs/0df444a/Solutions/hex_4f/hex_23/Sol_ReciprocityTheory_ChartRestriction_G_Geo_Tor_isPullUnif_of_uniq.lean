-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.isPullUnif_of_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:42:13.390805+00:00
-- url     : https://prove2.me/submissions/cb89a43c-dd3e-4ebf-ba3e-52d557d3c0fe

import Definitions.hex_71.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AdmissibleBasePowerSeries
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Theorems.hex_7f.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_isGen
import Theorems.hex_91.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gw_isoPullId
import Theorems.hex_78.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isoPullId_maps
import Theorems.hex_60.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_of_res_eq
import Theorems.hex_e5.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_res_eq_of_gm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
section Bundles
variable {X : Scheme.{0}}
private theorem gm_pullU_eq_gm_comp {X Y Z : Scheme.{0}} (φ : Y ⟶ X) (r : Z ⟶ Y) (z : Z) {U : X.Opens}
    (h : φ (r z) ∈ U) (x : Γ(X, U)ˣ) :
    gm r z (φ ⁻¹ᵁ U) (pullU φ U x) = gm (r ≫ φ) z U x := by
  have h₁ : r z ∈ φ ⁻¹ᵁ U := h
  have h₂ : (r ≫ φ) z ∈ U := h
  simp only [gm, dif_pos h₁, dif_pos h₂, MonoidHom.comp_apply]
  ext
  simp only [Units.coe_map, pullU, MonoidHom.coe_coe]
  first
    | rfl
    | (rw [Scheme.comp_app]; rfl)
private theorem res_eq_mul_res_of_gm_id_eq_mul {Y : Scheme.{0}} {V U₁ U₃ : Y.Opens} {h₁ : V ≤ U₁} {h₃ : V ≤ U₃}
    {a : Γ(Y, U₁)ˣ} {m : Γ(Y, V)ˣ} {c : Γ(Y, U₃)ˣ}
    (H : ∀ y ∈ V, gm (𝟙 Y) y U₁ a = gm (𝟙 Y) y V m * gm (𝟙 Y) y U₃ c) :
    res h₁ a = m * res h₃ c := by
  apply Units.ext
  refine TopCat.Presheaf.section_ext Y.sheaf V _ _ (fun y hy => ?_)
  have key := H y hy
  rw [← gm_res (𝟙 Y) y h₁ hy a, ← gm_res (𝟙 Y) y h₃ hy c, ← map_mul] at key
  have hy' : (𝟙 Y) y ∈ V := hy
  simp only [gm, dif_pos hy', MonoidHom.comp_apply] at key
  have key2 := congrArg Units.val key
  exact key2
end Bundles
section Unif
open ReciprocityTheory.ChartRestriction.G.Out
private theorem isoPullId_isGen_of_isGen {X : Scheme.{0}} {L' L : LB X} {w : LB.Iso L' L} (hw : w.IsGen)
    {F : X ⟶ X} (hF : F = 𝟙 X) : (isoPullId w hF).IsGen := by
  subst hF
  rintro ⟨J, k⟩ ⟨J', k'⟩
  have hpg : (L.pull (𝟙 X)).g J J' =
      res (U := (𝟙 X) ⁻¹ᵁ (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)))
        (V := LB.wchart L (fun _ => 𝟙 X) J ⊓ LB.wchart L (fun _ => 𝟙 X) J')
        (le_inf (inf_le_left.trans (LB.wchart_le L (fun _ => 𝟙 X) J PUnit.unit))
          (inf_le_right.trans (LB.wchart_le L (fun _ => 𝟙 X) J' PUnit.unit)))
        (pullU (𝟙 X) (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) (L.g (J PUnit.unit) (J' PUnit.unit))) := by
    change (∏ _k : PUnit, _) = _
    first
      | (rw [Fintype.prod_unique]; exact zpow_one _)
      | exact (Fintype.prod_unique _).trans (zpow_one _)
      | simp
  refine res_eq_mul_res_of_gm_id_eq_mul (fun z hz => ?_)
  have hz' : (𝟙 X) z ∈ ((L.pull (𝟙 X)).U J ⊓ L'.U k) ⊓ ((L.pull (𝟙 X)).U J' ⊓ L'.U k') := hz
  have hJa' := mem_pull.1 hz'.1.1
  have hJb' := mem_pull.1 hz'.2.1
  have hJa : (𝟙 X) z ∈ L.U (J PUnit.unit) := hJa'
  have hJb : (𝟙 X) z ∈ L.U (J' PUnit.unit) := hJb'
  have hk : (𝟙 X) z ∈ L'.U k := hz'.1.2
  have hk' : (𝟙 X) z ∈ L'.U k' := hz'.2.2
  have hzJJ : (𝟙 X) z ∈ LB.wchart L (fun _ => 𝟙 X) J ⊓ LB.wchart L (fun _ => 𝟙 X) J' := ⟨hz'.1.1, hz'.2.1⟩
  have eA : gm (𝟙 X) z ((L.pull (𝟙 X)).U J ⊓ (L.pull (𝟙 X)).U J') ((L.pull (𝟙 X)).g J J') =
      gm (𝟙 X) z (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) (L.g (J PUnit.unit) (J' PUnit.unit)) :=
    (congrArg (gm (𝟙 X) z _) hpg).trans ((gm_res (𝟙 X) z _ hzJJ _).trans
      ((gm_pullU_eq_gm_comp (𝟙 X) (𝟙 X) z (U := L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) ⟨hJa, hJb⟩
        (L.g (J PUnit.unit) (J' PUnit.unit))).trans (by rw [Category.comp_id])))
  have hdiv : (LB.div (L.pull (𝟙 X)) L').g (J, k) (J', k') =
      res (V := ((L.pull (𝟙 X)).U J ⊓ L'.U k) ⊓ ((L.pull (𝟙 X)).U J' ⊓ L'.U k'))
        (U := (L.pull (𝟙 X)).U J ⊓ (L.pull (𝟙 X)).U J')
        (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)) ((L.pull (𝟙 X)).g J J') *
      (res (V := ((L.pull (𝟙 X)).U J ⊓ L'.U k) ⊓ ((L.pull (𝟙 X)).U J' ⊓ L'.U k')) (U := L'.U k ⊓ L'.U k')
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) (L'.g k k'))⁻¹ := rfl
  have eB : gm (𝟙 X) z (((L.pull (𝟙 X)).U J ⊓ L'.U k) ⊓ ((L.pull (𝟙 X)).U J' ⊓ L'.U k'))
        ((LB.div (L.pull (𝟙 X)) L').g (J, k) (J', k')) =
      gm (𝟙 X) z (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) (L.g (J PUnit.unit) (J' PUnit.unit)) *
        (gm (𝟙 X) z (L'.U k ⊓ L'.U k') (L'.g k k'))⁻¹ := by
    rw [hdiv, map_mul, map_inv, gm_res (𝟙 X) z _ hz', gm_res (𝟙 X) z _ hz', eA]
  have eL := gw_isoPullId w rfl (𝟙 X) z (J PUnit.unit) k hJa hk
  have eR := gw_isoPullId w rfl (𝟙 X) z (J' PUnit.unit) k' hJb hk'
  exact eL.trans ((gm_isGen hw (𝟙 X) z (J PUnit.unit) (J' PUnit.unit) k k' hJa hJb hk hk').trans
    (congrArg₂ (· * ·) eB.symm eR.symm))
end Unif
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegData R I}
    {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] (U : Unif I D A G) (U' : Unif I D' A' G) (hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre)
    (wL : LB.Iso U'.LG.L U.LG.L) (hwg : wL.IsGen)
    (hwm : LB.Gen.Maps (LB.linCombIso wL (K := PUnit) (fun _ => eSec G) (fun _ => 1)) U'.LG.rig U.LG.rig)
    (hlev : ∀ n : ℕ,
      (U'.gt n).pG.left ≫ hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R)) =
        (U.gt n).pG.left ∧
      (∀ x : D'.toPre.X, ∃ hψ : ∀ k : Fin 4,
          D'.toPre.Oφ ((U'.gt n).pG) x k ≫ hD.e.hom.left ≫
              pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R)) =
            𝟙 _ ≫ D.toPre.Oφ ((U.gt n).pG) (hD.xe x) k,
        LB.Gen.Maps (LB.linCombIso hD.w _ Oinvε) ((U'.gt n).t x)
          (GeneratorPullback.pullAlong D.toPre.P.L (hD.e.hom.left ≫
                            pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) (𝟙 _) _
            Oinvε _ hψ ((U.gt n).t (hD.xe x)))) ∧
      ∀ (jM : PUnit → D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι) (jL' : U'.LG.L.ι) (jL : U.LG.L.ι),
        res (X := (thickObj R I n G).left) (inf_le_left.trans (inf_le_left.trans inf_le_left) :
            (U'.gt n).pG.left ⁻¹ᵁ (LB.div (D.toPre.P.L.pull (hD.e.hom.left ≫
                pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R)))) D'.toPre.P.L).U (jM, jM') ⊓
              (LB.div (D'.toPre.P.L.pull (U'.gt n).pG.left) (U'.LG.L.pull (fstG I n G).left)).U
                (fun _ => jM', fun _ => jL') ⊓
              (LB.div (D.toPre.P.L.pull (U.gt n).pG.left) (U.LG.L.pull (fstG I n G).left)).U
                (jM, fun _ => jL) ⊓
              (fstG I n G).left ⁻¹ᵁ (LB.div U.LG.L U'.LG.L).U (jL, jL') ≤
            (U'.gt n).pG.left ⁻¹ᵁ (LB.div (D.toPre.P.L.pull (hD.e.hom.left ≫
                pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R)))) D'.toPre.P.L).U (jM, jM'))
          (pullU (U'.gt n).pG.left _ (hD.w.s (jM, jM'))) *
        res (X := (thickObj R I n G).left) (inf_le_left.trans (inf_le_left.trans inf_le_right))
          ((U'.w n).s (fun _ => jM', fun _ => jL')) =
        res (X := (thickObj R I n G).left) (inf_le_left.trans inf_le_right)
          ((U.w n).s (jM, fun _ => jL)) *
        res (X := (thickObj R I n G).left) inf_le_right
          (pullU (fstG I n G).left _ (wL.s (jL, jL'))))
    (bc : G ≅ (Over.pullback (specOf (RingHom.id R))).obj G)
    (hbc : bc.hom.left ≫ pullback.fst G.hom (specOf (RingHom.id R)) = 𝟙 _) :
    IsPullUnif (RingHom.id R) hD bc U U' := by
  have he₀ : specOf (RingHom.id R) = 𝟙 _ := by
    first
      | simp [specOf]
      | exact Spec.map_id _
      | rfl
  have he : eSec G ≫ bc.hom.left ≫ pullback.fst G.hom (specOf (RingHom.id R)) =
      specOf (RingHom.id R) ≫ eSec G := by
    rw [hbc, Category.comp_id, he₀]
    exact (Category.id_comp _).symm
  refine ⟨⟨isoPullId wL hbc, isoPullId_isGen_of_isGen hwg hbc, he, isoPullId_maps hwm hbc he₀ he,
    fun n => ⟨𝟙 _, ?_, ?_, (hlev n).2.1, ?_⟩⟩⟩
  · rw [hbc, Category.comp_id, Category.id_comp]
  · rw [Category.id_comp]
    exact (hlev n).1
  · intro jM jM' jL' jL
    refine res_eq_of_gm (fun y hy => ?_)
    have h4' : (fstG I n G).left y ∈
        (U.LG.L.pull (bc.hom.left ≫ pullback.fst G.hom (specOf (RingHom.id R)))).U jL ⊓ U'.LG.L.U jL' := hy.2
    have h4a' := mem_pull.1 h4'.1
    have h4a : (fstG I n G).left y ∈ U.LG.L.U (jL PUnit.unit) := by
      rw [hbc] at h4a'
      exact h4a'
    have h4y : (fstG I n G).left y ∈ U'.LG.L.U jL' := h4'.2
    have hyh4 : (fstG I n G).left y ∈ U.LG.L.U (jL PUnit.unit) ⊓ U'.LG.L.U jL' := ⟨h4a, h4y⟩
    have key := gm_of_res_eq ((hlev n).2.2 jM jM' jL' (jL PUnit.unit)) (y := y)
      ⟨⟨⟨hy.1.1.1, hy.1.1.2⟩, hy.1.2⟩, hyh4⟩
    refine key.trans (congrArg₂ (· * ·) ?_ ?_)
    · exact ((gm_pullU_eq_gm_comp (𝟙 _) (𝟙 _) y
        (U := (LB.div (D.toPre.P.L.pull (U.gt n).pG.left) (U.LG.L.pull (fstG I n G).left)).U (jM, jL))
        hy.1.2 ((U.w n).s (jM, jL))).trans (by rw [Category.comp_id] <;> rfl)).symm
    · exact (gm_pullU_eq_gm_comp (fstG I n G).left (𝟙 _) y (U := (LB.div U.LG.L U'.LG.L).U (jL PUnit.unit, jL'))
        hyh4 (wL.s (jL PUnit.unit, jL'))).trans
        ((gw_isoPullId wL hbc (𝟙 _ ≫ (fstG I n G).left) y (jL PUnit.unit) jL' h4a h4y).symm.trans
          (gm_pullU_eq_gm_comp (fstG I n G).left (𝟙 _) y
            (U := (LB.div (U.LG.L.pull (bc.hom.left ≫ pullback.fst G.hom (specOf (RingHom.id R)))) U'.LG.L).U
              (jL, jL'))
            h4' ((isoPullId wL hbc).s (jL, jL'))).symm)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
