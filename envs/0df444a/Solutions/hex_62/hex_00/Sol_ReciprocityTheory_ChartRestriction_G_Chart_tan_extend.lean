-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.tan_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:12:27.812073+00:00
-- url     : https://prove2.me/submissions/6354f19f-97ff-4029-b8a3-76ca96513dd5

import Definitions.hex_0b.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ScalePowMono
import Definitions.hex_df.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PairCompat
import Theorems.hex_5a.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_Chart_away_ext
import Theorems.hex_ac.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pair_compat
import Theorems.hex_6b.hex_b9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_glue_tan__99c0e1067484
import Theorems.hex_6a.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_scale
import Theorems.hex_b3.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scale_pow_add
import Theorems.hex_66.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scale_pow_mono
import Theorems.hex_41.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_away_lift
import Theorems.hex_f9.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_away_uniq
import Theorems.hex_3c.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_restrict
import Theorems.hex_8d.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_scale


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Type} [CommRing S] {G : Over (Spec (CommRingCat.of S))} [GrpObj G] [∀ s : S, Smooth (Gs G s).hom]
set_option maxHeartbeats 800000
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution {n : ℕ} (s : Fin n → S) (hs : Ideal.span (Set.range s) = ⊤) (C : ∀ k, Chart (Gs G (s k)))
    (k0 : Fin n) {y₀ : sp (R₀ := S) (DualNumber (Localization.Away (s k0))) ⟶ G} (hy₀ : TanS y₀) :
    ∃ N : ℕ, ∃ w : sp (R₀ := S) (DualNumber S) ⟶ G, TanS w ∧
      spMap (dualMapS (Algebra.ofId S (Localization.Away (s k0)))) ≫ w =
        spMap (scaleS (S := S) (algebraMap S (Localization.Away (s k0)) (s k0) ^ N)) ≫ y₀ := by
  classical
  have h1 : ∀ k, ∃ N : ℕ, ∃ z : sp (R₀ := S) (DualNumber (Localization.Away (s k))) ⟶ G, TanS z ∧
      spMap (dualMapS (qL (s k) (s k0))) ≫ z =
        spMap (scaleS (S := S) (algebraMap S (Qv (s k) (s k0)) (s k0) ^ N)) ≫ spMap (dualMapS (qR (s k) (s k0))) ≫ y₀ :=
    fun k => tanS_away_lift (C k) (A := Localization.Away (s k)) (s k0) (tanS_restrict _ hy₀)
  choose N z hz hzr using h1
  let N₁ := Finset.univ.sup N
  obtain ⟨z', hz', hz'r⟩ : ∃ z' : ∀ k, sp (R₀ := S) (DualNumber (Localization.Away (s k))) ⟶ G, (∀ k, TanS (z' k)) ∧
      ∀ k, spMap (dualMapS (qL (s k) (s k0))) ≫ z' k =
        spMap (scaleS (S := S) (algebraMap S (Qv (s k) (s k0)) (s k0) ^ N₁)) ≫ spMap (dualMapS (qR (s k) (s k0))) ≫ y₀ := by
    refine ⟨fun k => spMap (scaleS (S := S) (algebraMap S (Localization.Away (s k)) (s k0) ^ (N₁ - N k))) ≫ z k,
      fun k => tanS_scale _ (hz k), fun k => ?_⟩
    rw [res_scale, hzr k, map_pow, AlgHom.commutes, scale_pow_add,
      Nat.sub_add_cancel (Finset.le_sup (f := N) (Finset.mem_univ k))]
  have h3 : ∀ k l, ∃ M : ℕ,
      spMap (scaleS (S := S) (algebraMap S (Qv (s k) (s l)) (s k0) ^ M)) ≫ spMap (dualMapS (qL (s k) (s l))) ≫ z' k =
        spMap (scaleS (S := S) (algebraMap S (Qv (s k) (s l)) (s k0) ^ M)) ≫ spMap (dualMapS (qR (s k) (s l))) ≫ z' l :=
    fun k l => pair_compat (s k) (s l) (s k0) (C k) (hz' k) (hz' l) N₁ (hz'r k) (hz'r l)
  have h4 : ∃ M₀ : ℕ,
      spMap (scaleS (S := S) (algebraMap S (Localization.Away (s k0)) (s k0) ^ M₀)) ≫ z' k0 =
        spMap (scaleS (S := S) (algebraMap S (Localization.Away (s k0)) (s k0) ^ M₀)) ≫
          spMap (scaleS (algebraMap S (Localization.Away (s k0)) (s k0) ^ N₁)) ≫ y₀ := by
    apply tanS_away_uniq (C k0) (A := Localization.Away (s k0)) (s k0) (hz' k0) (tanS_scale _ hy₀)
    rw [hz'r k0, res_scale, map_pow, AlgHom.commutes, show qR (s k0) (s k0) = qL (s k0) (s k0) from away_ext _ _ _]
  choose M hM using h3
  obtain ⟨M₀, hM₀⟩ := h4
  let M₂ := max M₀ (Finset.univ.sup fun p : Fin n × Fin n => M p.1 p.2)
  obtain ⟨w, hwd⟩ : ∃ w : ∀ k, sp (R₀ := S) (DualNumber (Localization.Away (s k))) ⟶ G,
      ∀ k, w k = spMap (scaleS (S := S) (algebraMap S (Localization.Away (s k)) (s k0) ^ M₂)) ≫ z' k :=
    ⟨_, fun _ => rfl⟩
  have hw : ∀ k, TanS (w k) := fun k => by rw [hwd]; exact tanS_scale _ (hz' k)
  have hQ : ∀ k l, spMap (dualMapS (qL (s k) (s l))) ≫ w k = spMap (dualMapS (qR (s k) (s l))) ≫ w l := by
    intro k l
    rw [hwd k, hwd l, res_scale, res_scale (qR (s k) (s l)), map_pow, map_pow, AlgHom.commutes, AlgHom.commutes]
    exact scale_pow_mono _ (le_trans (Finset.le_sup (f := fun p : Fin n × Fin n => M p.1 p.2) (Finset.mem_univ (k, l)))
      (le_max_right _ _)) (hM k l)
  obtain ⟨v, hv, hres⟩ := glue_tan' s hs w hw hQ
  refine ⟨M₂ + N₁, v, hv, ?_⟩
  rw [hres k0, hwd k0, scale_pow_mono _ (le_max_left _ _) hM₀, scale_pow_add]
end ReciprocityTheory.ChartRestriction.G.Chart
