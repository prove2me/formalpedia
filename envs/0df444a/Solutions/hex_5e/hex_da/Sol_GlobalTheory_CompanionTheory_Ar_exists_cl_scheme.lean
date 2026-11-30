-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.exists_cl_scheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:07:34.370173+00:00
-- url     : https://prove2.me/submissions/a8a5e1bd-2dc8-48aa-9223-e80d1a5303fd

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_c9.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_injective
import Theorems.hex_df.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_ev_algebraMap
import Theorems.hex_94.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_mem_adjoin_iff_mem_range
import Theorems.hex_70.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_zeroMap_surjective
import Theorems.hex_85.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_tie_of_charts
import Theorems.hex_e6.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chart_compat
import Theorems.hex_bf.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_exists_chart_point
import Theorems.hex_38.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chart_overlap
import Theorems.hex_9e.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_fromZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits ClSch HomogeneousLocalization
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (o : Type) [CommRing o] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (c₀ : κ), x c₀ ≠ 0 → (∀ a : Ω, ∃ g ∈ Algebra.adjoin o (Set.range fun j => x j / x c₀), ∃ h ∈ Algebra.adjoin o (Set.range fun j => x j / x c₀), h ≠ 0 ∧ a = g / h) → ∃ (X : Scheme.{0}) (ξ : Spec (CommRingCat.of Ω) ⟶ X) (s : X ⟶ Spec (CommRingCat.of o)), CoordTie o ξ x ∧ (∀ q : X, genPt ξ ⤳ q) ∧ IsIntegral X ∧ IsProper s ∧ ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap o Ω)) := by
  intro Ω _ o _ _ κ _ x c₀ hc₀ hfrac
  let B : {c // x c ≠ 0} → Type := fun c => Away (grading o x) (coord (o := o) (x := x) c.1)
  let θ : ∀ c : {c // x c ≠ 0}, B c →+* Ω := fun c => chartVal (coord c.1) (unit_coord c.2)
  let j : ∀ c : {c // x c ≠ 0}, Spec (.of (B c)) ⟶ Proj (grading o x) :=
    fun c => Proj.awayι (grading o x) (coord c.1) (coord_mem c.1) one_pos
  haveI : ∀ c, IsOpenImmersion (j c) := fun c => by dsimp only [j]; infer_instance
  let ξ : Spec (CommRingCat.of Ω) ⟶ Proj (grading o x) :=
    Spec.map (CommRingCat.ofHom (θ ⟨c₀, hc₀⟩)) ≫ j ⟨c₀, hc₀⟩
  have hξ : ∀ c, ξ = Spec.map (CommRingCat.ofHom (θ c)) ≫ j c := fun c => chart_compat hc₀ c.2
  obtain ⟨h1, h2, h3⟩ := tie_of_charts o x ξ B θ j
    (fun c => chartVal_injective _ (coord_mem c.1))
    (fun c a => mem_adjoin_iff_mem_range c.2 a) hξ
    (fun q => by
      obtain ⟨c, hc, p, hp⟩ := exists_chart_point q
      exact ⟨⟨c, hc⟩, p, hp⟩)
    (fun c d p s hs hp => chart_overlap c.2 d.2 p s hs hp)
    ⟨c₀, hc₀⟩ hfrac
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (zeroMap (o := o) (x := x)))) :=
    IsClosedImmersion.spec_of_surjective _ zeroMap_surjective
  refine ⟨Proj (grading o x), ξ,
    Proj.toSpecZero (grading o x) ≫ Spec.map (CommRingCat.ofHom (zeroMap (o := o) (x := x))),
    h1, h2, h3, inferInstance, ?_⟩
  have h4 : ξ ≫ Proj.toSpecZero (grading o x) =
      Spec.map (CommRingCat.ofHom (θ ⟨c₀, hc₀⟩)) ≫
        Spec.map (CommRingCat.ofHom (fromZeroRingHom (grading o x) _)) := by
    simp only [ξ, j, Category.assoc, Proj.awayι_toSpecZero]
  rw [← Category.assoc, h4, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  exact (chartVal_fromZero (unit_coord hc₀) (zeroMap r)).trans (ev_algebraMap r)
end GlobalTheory.CompanionTheory.Ar
