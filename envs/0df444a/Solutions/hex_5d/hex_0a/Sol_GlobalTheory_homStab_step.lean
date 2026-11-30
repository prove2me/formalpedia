-- Prove2me | solution 1 for GlobalTheory.homStab_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:34:10.582537+00:00
-- url     : https://prove2.me/submissions/abcb8c6a-9b4d-4a41-884b-e4ba5cbaa56d

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_0e.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_QuillenStaircaseStepSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k G : Type) [CommRing k] [Group G] (C₃ C₂ Z₁ C₁ Z₀ : Rep k G) (a : C₃ ⟶ C₂)
    (b : C₂ ⟶ Z₁) (ι : Z₁ ⟶ C₁) (e : C₁ ⟶ Z₀) (h : ι ≫ e = 0), (ShortComplex.mk ι e h).ShortExact →
    a ≫ b = 0 → ∀ q : ℕ, Function.Surjective (hMap b q).hom →
    Function.Exact (hMap a q).hom (hMap (b ≫ ι) q).hom → Function.Surjective (hMap e (q + 1)).hom := by
  intro k G _ _ C₃ C₂ Z₁ C₁ Z₀ a b ι e h hX hab q hb hex
  have hcomp : ∀ {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) (n : ℕ),
      hMap (f ≫ g) n = hMap f n ≫ hMap g n :=
    fun f g n => (groupHomology.functor k G n).map_comp f g
  have hzero : hMap (0 : C₃ ⟶ Z₁) q = 0 := (groupHomology.functor k G q).map_zero _ _
  have hinj : Function.Injective (hMap ι q).hom := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨y, rfl⟩ := hb z
    have hy : (hMap (b ≫ ι) q).hom y = 0 := by
      rw [hcomp]
      simpa using hz
    obtain ⟨x, rfl⟩ := (hex y).1 hy
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← hcomp, hab, hzero]
    rfl
  intro w
  have h3 := groupHomology.mapShortComplex₃_exact hX (i := q + 1) (j := q) rfl
  have hδ : (groupHomology.δ hX (q + 1) q rfl).hom w = 0 := by
    apply hinj
    rw [map_zero]
    exact (groupHomology.mapShortComplex₁ hX (i := q + 1) (j := q) rfl).moduleCat_zero_apply w
  exact (ShortComplex.moduleCat_exact_iff _).1 h3 w hδ
end GlobalTheory
