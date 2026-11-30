-- Prove2me | solution 1 for GlobalTheory.ProperLimit.hasCover_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:55:34.663855+00:00
-- url     : https://prove2.me/submissions/43dc3e4d-9bb4-493c-bab6-c7852983d8ac

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
import Theorems.hex_98.hex_0f.Thm_GlobalTheory_ProperLimit_hasCover_of_section
import Theorems.hex_fd.hex_77.Thm_GlobalTheory_ArcProper_exists_isOpenImmersion_isProper
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit
namespace GlobalTheory.ProperLimit
theorem _root_.solution {R : Type} [CommRing R] {X U : Scheme.{0}} (p : X ⟶ Sp R) [IsSeparated p]
    [LocallyOfFiniteType p] (i : U ⟶ X) [IsOpenImmersion i] [IsAffine U] : HasCover p (Set.range i) := by
  have : LocallyOfFiniteType (coprod.desc (i ≫ p) (𝟙 (Sp R))) := by
    refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) (coprodOpenCover.{0, 0} U (Sp R)) ?_
    rintro ⟨_ | _⟩
    · change LocallyOfFiniteType (coprod.inl ≫ _)
      rw [coprod.inl_desc]
      infer_instance
    · change LocallyOfFiniteType (coprod.inr ≫ _)
      rw [coprod.inr_desc]
      exact MorphismProperty.id_mem (W := @LocallyOfFiniteType) _
  obtain ⟨P, t, j, _, _, e⟩ := ArcProper.exists_isOpenImmersion_isProper (coprod.desc (i ≫ p) (𝟙 (Sp R)))
  refine hasCover_of_section p i t (coprod.inl ≫ j) (by simp [e]) (coprod.inr ≫ j) (by simp [e]) ?_
  rintro s ⟨u, hu⟩
  exact inl_ne_inr U (Sp R) u s (j.isOpenEmbedding.injective hu)
end GlobalTheory.ProperLimit
