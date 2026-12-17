-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PolSpread.exists_fg_span
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:22:34.833248+00:00
-- url     : https://prove2.me/submissions/940d06b2-82ad-4d81-9be4-a21ad85f751d

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianScheme
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_b4.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeSpreadsOutStatement
import Definitions.hex_52.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeModelBaseChangeSubalgebra
import Definitions.hex_05.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_LineBundleSpreadsOut
import Definitions.hex_2c.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsNoethModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolSpread
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] [Algebra S R] (T : Set S)
    (hT : Ideal.span (algebraMap S R '' T) = ⊤) :
    ∃ C : Subalgebra S R, C.FG ∧ Ideal.span (algebraMap S C '' T) = ⊤ := by
  classical
  have h1 : (1:R) ∈ Ideal.span (algebraMap S R '' T) := by rw [hT]; trivial
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun R).1 h1
  refine ⟨Algebra.adjoin S (Set.range c), ⟨Finset.univ.image c, by simp [Finset.coe_image]⟩, ?_⟩
  rw [Ideal.eq_top_iff_one]
  have e : (1 : Algebra.adjoin S (Set.range c)) = ∑ i, (⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin S (Set.range c)) * algebraMap S (Algebra.adjoin S (Set.range c)) (i : S) := by
    apply Subtype.ext
    calc ((1 : Algebra.adjoin S (Set.range c)) : R) = 1 := rfl
      _ = _ := hc.symm
      _ = _ := by simp [smul_eq_mul]
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, ht i.2, rfl⟩)
