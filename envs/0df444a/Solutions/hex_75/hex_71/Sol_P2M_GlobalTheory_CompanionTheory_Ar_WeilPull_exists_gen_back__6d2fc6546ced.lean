-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_gen_back__6d2fc6546ced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:56.512643+00:00
-- url     : https://prove2.me/submissions/79c35faa-846b-4bcd-b37e-3c7fd7489bd4

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ca.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIff
import Theorems.hex_97.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_WeilPull_cg_cancel
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilPull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.WeilPull
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (w : LB.Iso L' (L.pull F)) (hw : PGen w)
    {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (φ' : K → (Y ⟶ X')) (ε : K → ℤ)
    (hc : ∀ k, φ' k ≫ F = φ k) (a : LB.Gen (LB.LinComb L' φ' ε)) (ha : a.IsGen) :
    ∃ t : LB.Gen (LB.LinComb L φ ε), t.IsGen ∧ PMaps w φ' φ ε a t (𝟙 Y) := by
  classical
  let O : (K → L.ι) → (K → L'.ι) → Y.Opens := fun p q => LB.wchart L φ p ⊓ LB.wchart L' φ' q
  have pF : ∀ k (y : Y), F (φ' k y) = φ k y := fun k y => by
    rw [← hc k]; rfl
  have memF : ∀ (p : K → L.ι) (y : Y), y ∈ LB.wchart L φ p → ∀ k, F (φ' k y) ∈ L.U (p k) := fun p y hy k => by
    rw [pF]; exact Set.mem_iInter.1 hy k
  have le1 : ∀ p q k, O p q ≤ φ' k ⁻¹ᵁ ((L.pull F).U (fun _ => p k) ⊓ L'.U (q k)) := fun p q k y hy =>
    ⟨mem_pull.2 (memF p y hy.1 k), Set.mem_iInter.1 hy.2 k⟩
  let v : ∀ p q, Γ(Y, O p q)ˣ := fun p q =>
    (∏ k, res (le1 p q k) (pullU (φ' k) _ (w.s (fun _ => p k, q k))) ^ ε k) * res inf_le_right (a.s q)
  have germ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p q, r z ∈ O p q →
      gm r z (O p q) (v p q) =
        (∏ k, gw w (r ≫ φ' k) z (p k) (q k) ^ ε k) * gm r z (LB.wchart L' φ' q) (a.s q) := by
    intro Z r z p q hz
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_prod _ _ _).trans (Finset.prod_congr rfl fun k _ => ?_))
      (gm_res r z (inf_le_right : O p q ≤ _) hz _))
    have m := le1 p q k hz
    exact (map_zpow _ _ _).trans (congrArg (· ^ ε k) ((gm_res r z (le1 p q k) hz _).trans (gm_pull r (φ' k) z _ m _)))
  have memO : ∀ p (y : Y), y ∈ LB.wchart L φ p → ∃ q, y ∈ O p q := fun p y hy => by
    choose q hq using fun k => exists_chart hL' (φ' k y)
    exact ⟨q, hy, Set.mem_iInter.2 hq⟩
  have glue : ∀ p, ∃ s : Γ(Y, LB.wchart L φ p)ˣ, ∀ q, res (inf_le_left : O p q ≤ _) s = v p q := by
    intro p
    refine glue_unit _ (O p) (fun q => inf_le_left) (fun y hy => ?_) (v p) fun q q' y hy => ?_
    · obtain ⟨q, hq⟩ := memO p y hy
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨q, hq⟩
    · rw [germ _ _ y p q hy.1, germ _ _ y p q' hy.2]
      have hp : ∀ k, F (φ' k y) ∈ L.U (p k) := memF p y hy.1.1
      have hq : ∀ k, φ' k y ∈ L'.U (q k) := fun k => Set.mem_iInter.1 hy.1.2 k
      have hq' : ∀ k, φ' k y ∈ L'.U (q' k) := fun k => Set.mem_iInter.1 hy.2.2 k
      have e3 : ∀ k, gw w (𝟙 Y ≫ φ' k) y (p k) (q k) =
          (gm (𝟙 Y ≫ φ' k) y _ (L'.g (q k) (q' k)))⁻¹ * gw w (𝟙 Y ≫ φ' k) y (p k) (q' k) := fun k => by
        rw [Category.id_comp, hw _ (φ' k) y (p k) (p k) (q k) (q' k) (hp k) (hp k) (hq k) (hq' k),
          gm_self hL _ y (hp k), _root_.one_mul]
      rw [gen_trans ha (𝟙 Y) y hy.1.2 hy.2.2]
      simp only [trF, e3, mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      exact cg_cancel _ _ _
  choose s hs using glue
  have vals : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p q, r z ∈ O p q →
      gm r z (LB.wchart L φ p) (s p) =
        (∏ k, gw w (r ≫ φ' k) z (p k) (q k) ^ ε k) * gm r z (LB.wchart L' φ' q) (a.s q) := by
    intro Z r z p q hz
    rw [← gm_res r z (inf_le_left : O p q ≤ _) hz, hs p q, germ Z r z p q hz]
  refine ⟨⟨s⟩, fun p p' => unit_ext fun y hy => ?_, fun Z r z p q hp hq => ?_⟩
  · have hp := memF p y hy.1
    have hp' := memF p' y hy.2
    choose q hq using fun k => exists_chart hL' (φ' k y)
    have m : y ∈ O p q := ⟨hy.1, Set.mem_iInter.2 hq⟩
    have m' : y ∈ O p' q := ⟨hy.2, Set.mem_iInter.2 hq⟩
    rw [gm_res _ y _ hy, map_mul, gm_res _ y _ hy]
    show gm (𝟙 Y) y (LB.wchart L φ p) (s p) = gm (𝟙 Y) y (LB.wchart L φ p ⊓ LB.wchart L φ p')
      ((LB.LinComb L φ ε).g p p') * gm (𝟙 Y) y (LB.wchart L φ p') (s p')
    rw [gm_linComb L φ ε (𝟙 Y) y p p' hy.1 hy.2, vals _ _ y p q m, vals _ _ y p' q m']
    have e1 : ∀ k, gw w (𝟙 Y ≫ φ' k) y (p k) (q k) =
        gm (𝟙 Y ≫ φ k) y _ (L.g (p k) (p' k)) * gw w (𝟙 Y ≫ φ' k) y (p' k) (q k) := fun k => by
      rw [Category.id_comp, Category.id_comp, hw _ (φ' k) y (p k) (p' k) (q k) (q k) (hp k) (hp' k) (hq k) (hq k),
        gm_self hL' _ y (hq k), inv_one, _root_.mul_one, hc]
    simp only [e1, mul_zpow, Finset.prod_mul_distrib]
    exact mul_assoc _ _ _
  · have m : r z ∈ O p q := ⟨Set.mem_iInter.2 fun k => by
      have := hp k
      rw [pF] at this
      exact this, Set.mem_iInter.2 hq⟩
    show gm (r ≫ 𝟙 Y) z _ (s p) = _ * gm r z _ (a.s q)
    rw [Category.comp_id]
    exact vals Z r z p q m
end GlobalTheory.CompanionTheory.Ar.WeilPull
