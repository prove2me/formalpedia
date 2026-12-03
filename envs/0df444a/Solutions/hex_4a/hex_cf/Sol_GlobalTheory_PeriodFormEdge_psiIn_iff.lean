-- Prove2me | solution 1 for GlobalTheory.PeriodFormEdge.psiIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:23:58.521979+00:00
-- url     : https://prove2.me/submissions/afc1b7bb-7bbf-4e4c-be6e-81f199597ab0

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Theorems.hex_e0.hex_de.Thm_GlobalTheory_PsiCoordLocal_exists_trans
import Theorems.hex_b7.hex_64.Thm_GlobalTheory_PsiCoordLocal_generic_le
import Theorems.hex_44.hex_aa.Thm_GlobalTheory_PsiCoordLocal_jK_app_inj
import Theorems.hex_eb.hex_a2.Thm_GlobalTheory_PsiCoordLocal_toOpen_top_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodFormEdge
open ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj IsLocalRing
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PsiCoordLocal
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PeriodFormEdge
theorem _root_.solution {D : DegPre R} {χ : D.X} {r : R} (hr : PsiCoord D χ r) (J : Ideal R) : D.PsiIn χ J ↔ r ∈ J := by
  obtain ⟨j0, hc0, h0, e0⟩ := hr
  constructor
  · intro hJ
    obtain ⟨r', hr', e'⟩ := hJ j0 ⊤ (AlgebraicGeometry.isAffineOpen_top _) hc0 h0
    have hrr : r' = DegPre.toOpen ⊤ r := GlobalTheory.PsiCoordLocal.jK_app_inj ⊤ (e'.trans e0.symm)
    subst hrr
    rwa [← Ideal.mem_comap, Ideal.comap_map_of_bijective _ GlobalTheory.PsiCoordLocal.toOpen_top_bijective] at hr'
  · intro hJ j V hV hle h
    have h' := GlobalTheory.PsiCoordLocal.generic_le D χ j0 (le_top.trans hc0 : V ≤ _)
    obtain ⟨u, hu⟩ := GlobalTheory.PsiCoordLocal.exists_trans D χ j j0 hle (le_top.trans hc0) h h'
    refine ⟨(u : _) * DegPre.toOpen V r, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hJ), ?_⟩
    have hres := congrArg Units.val hu
    simp only [ReciprocityTheory.ChartRestriction.G.Semi.res, ReciprocityTheory.ChartRestriction.G.Semi.pullU, Units.val_mul, Units.coe_map,
      MonoidHom.coe_coe] at hres
    rw [map_mul]
    refine Eq.trans ?_ hres.symm
    congr 1
    have hVt : (TopologicalSpace.Opens.map (jK R).base).obj V ≤ (TopologicalSpace.Opens.map (jK R).base).obj ⊤ :=
      fun x _ => trivial
    have e1 := congrArg (CommRingCat.Hom.hom ((TK R).left.presheaf.map (CategoryTheory.homOfLE hVt).op)) e0
    refine Eq.trans ?_ (e1.trans ?_)
    · have hnat := AlgebraicGeometry.Scheme.Hom.naturality (jK R) (CategoryTheory.homOfLE (le_top : V ≤ ⊤)).op
      have ht : DegPre.toOpen V r = (CommRingCat.Hom.hom ((AlgebraicGeometry.Spec (CommRingCat.of R)).presheaf.map
          (CategoryTheory.homOfLE (le_top : V ≤ ⊤)).op)) (DegPre.toOpen ⊤ r) := by
        simp only [DegPre.toOpen, RingHom.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp]
        rfl
      rw [ht, ← CommRingCat.comp_apply, hnat, CommRingCat.comp_apply]
      rfl
    · rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
end GlobalTheory.PeriodFormEdge
