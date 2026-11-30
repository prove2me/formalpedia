-- Prove2me | solution 1 for GlobalTheory.IntegralJets.subalgebra_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:11:57.783714+00:00
-- url     : https://prove2.me/submissions/ab8e600c-3c78-4697-9f8c-3c9e42d685c1

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_12.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_AlgChart
import Definitions.hex_80.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LocalResidues
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_68.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_jetAug_alt
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntegralJets
open Chart
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {g : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin g) m) ⟶ G}
namespace GlobalTheory.IntegralJets
theorem _root_.solution (hx : IsUnivChart G g x) (n : ℕ) (B : Subalgebra R (JetR R (Fin g) n))
    (y : Spec (CommRingCat.of B) ⟶ G.left) (hy : Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ y = (x n).left) :
    B = ⊤ := by
  have hw : y ≫ G.hom = (sp (R₀ := R) B).hom := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (y ≫ G.hom)
    have e : Spec.map (φ ≫ CommRingCat.ofHom B.val.toRingHom) =
        Spec.map (CommRingCat.ofHom (algebraMap R (JetR R (Fin g) n))) := by
      rw [Spec.map_comp, hφ, ← Category.assoc, hy]
      exact Over.w (x n)
    have e' := Spec.map_injective e
    rw [← hφ]
    show _ = Spec.map (CommRingCat.ofHom (algebraMap R B))
    congr 1
    ext r
    exact congrArg (fun q => q.hom r) e'
  let y' : sp (R₀ := R) B ⟶ G := Over.homMk y hw
  have hy' : spMap B.val ≫ y' = x n := Over.OverMorphism.ext hy
  let aug := (jetAug R (Fin g) n).comp B.val
  have hker : RingHom.ker aug ^ (n + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro t ht
    have hle : Ideal.map B.val (RingHom.ker aug) ≤ RingHom.ker (jetAug R (Fin g) n) :=
      Ideal.map_le_iff_le_comap.mpr fun s hs => hs
    have := Ideal.mem_map_of_mem B.val ht
    rw [Ideal.map_pow] at this
    have h2 := Ideal.pow_right_mono hle _ this
    rw [ker_jetAug_pow, Ideal.mem_bot] at h2
    exact Ideal.mem_bot.2 (Subtype.ext h2)
  have h0 : spMap (jetAug R (Fin g) n) ≫ x n = 1 := spMap_jetAug_alt hx n
  have h1 : spMap aug ≫ y' = 1 := by
    rw [← h0, ← hy', ← Category.assoc, spMap_comp]
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ := hx.2.2 B aug n hker y' h1
  obtain ⟨ψ₀, -, hu⟩ := hx.2.2 (JetR R (Fin g) n) (jetAug R (Fin g) n) n (ker_jetAug_pow _ _) (x n) h0
  have e1 : B.val.comp ψ = ψ₀ := hu _ ⟨hψ1, by rw [← spMap_comp, Category.assoc, ← hψ2, hy']⟩
  have e2 : AlgHom.id R _ = ψ₀ := hu _ ⟨rfl, by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, spMap_left]
    show _ = Spec.map (𝟙 _) ≫ _
    rw [Spec.map_id, Category.id_comp]⟩
  refine eq_top_iff.2 fun a _ => ?_
  have : a = B.val (ψ a) := AlgHom.congr_fun (e2.trans e1.symm) a
  rw [this]
  exact (ψ a).2
end GlobalTheory.IntegralJets
