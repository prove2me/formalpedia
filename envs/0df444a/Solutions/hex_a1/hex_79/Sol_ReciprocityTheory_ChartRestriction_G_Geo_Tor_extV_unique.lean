-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.extV_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:10:19.72129+00:00
-- url     : https://prove2.me/submissions/7935ed9f-82d3-4e81-8144-6f1e169f0951

import Definitions.hex_ab.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVStatement
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c3.hex_9b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_HomExtDvrSt
import Definitions.hex_36.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVGrp
import Theorems.hex_4a.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_extV_genIso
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hHom : HomExtDvrSt) (t t' : SAB H (Sp V)) (tK : SAB H (Sp (FractionRing V)))
    (m : SABMap tK t (spMap (algebraMap V (FractionRing V)))) (g₁ g₂ : t.G ⟶ t'.G) [IsMonHom g₁] [IsMonHom g₂]
    (h : m.φ ≫ g₁.left = m.φ ≫ g₂.left) : g₁ = g₂ := by
  obtain ⟨io, -, hio⟩ := extV_genIso t tK m
  have hmap : (Over.pullback (specMap V (FractionRing V))).map g₁ =
      (Over.pullback (specMap V (FractionRing V))).map g₂ := by
    have A : ∀ g : t.G ⟶ t'.G, ((Over.pullback (specMap V (FractionRing V))).map g).left ≫
        pullback.fst t'.G.hom (specMap V (FractionRing V)) =
          pullback.fst t.G.hom (specMap V (FractionRing V)) ≫ g.left := fun g => pullback.lift_fst _ _ _
    have B : ∀ g : t.G ⟶ t'.G, ((Over.pullback (specMap V (FractionRing V))).map g).left ≫
        pullback.snd t'.G.hom (specMap V (FractionRing V)) =
          pullback.snd t.G.hom (specMap V (FractionRing V)) := fun g => pullback.lift_snd _ _ _
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [A, A, ← hio, Category.assoc, Category.assoc, h]
    · rw [B, B]
  obtain ⟨ψ₀, -, hu⟩ := hHom V t.G t'.G t.semi t'.semi ((Over.pullback (specMap V (FractionRing V))).map g₁)
    inferInstance
  exact (hu g₁ ⟨inferInstance, rfl⟩).trans (hu g₂ ⟨inferInstance, hmap.symm⟩).symm
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
