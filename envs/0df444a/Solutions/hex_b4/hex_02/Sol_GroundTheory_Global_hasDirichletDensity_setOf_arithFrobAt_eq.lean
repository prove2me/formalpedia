-- Prove2me | solution 1 for GroundTheory.Global.hasDirichletDensity_setOf_arithFrobAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:06.654394+00:00
-- url     : https://prove2.me/submissions/7bd1df3c-8023-4f4c-949c-04e0e12d66b5

import Mathlib
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Theorems.hex_b7.hex_10.Thm_GroundTheory_Global_ord_eq_one_of_valued_eq_exp
import Theorems.hex_64.hex_16.Thm_GroundTheory_Global_finite_setOf_exists_ramificationIdx_ne_one
import Theorems.hex_37.hex_50.Thm_GroundTheory_Global_InfinitePlace_nonempty_placesOver
import Theorems.hex_b1.hex_96.Thm_GroundTheory_Global_hasDirichletDensity_iff_of_subset_of_isBoundedUnder
import Theorems.hex_a3.hex_11.Thm_GroundTheory_Global_hasDirichletDensity_setOf_map_eq
import Theorems.hex_42.hex_14.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding_eq_arithFrobAt
import Theorems.hex_0f.hex_e0.Thm_GroundTheory_Global_ideleSymbol_surjective
import Theorems.hex_11.hex_b2.Thm_GroundTheory_Global_isBoundedUnder_primeIdealZetaSum_of_finite
import Theorems.hex_23.hex_b9.Thm_GroundTheory_Global_isOpen_ker_ideleSymbol
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set GroundTheory.LocalField
open scoped WithZero
open GroundTheory GroundTheory.Global
open IdeleGroup SemiLocal ValuativeRel
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative Gal(L/K)]
attribute [local instance] galCommGroup
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) :
    {v : HeightOneSpectrum (𝓞 K) | ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = σ}.HasDirichletDensity
      (1 / Nat.card Gal(L/K)) := by
  have hS := hasDirichletDensity_setOf_map_eq (ideleSymbol K L) (isOpen_ker_ideleSymbol L)
    diagonal_range_le_ker_ideleSymbol ideleSymbol_surjective σ
  set S := {v : HeightOneSpectrum (𝓞 K) | ∀ π : (v.adicCompletion K)ˣ,
      Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
        ideleSymbol K L (finiteEmbedding v π) = σ} with hSdef
  set R := {v : HeightOneSpectrum (𝓞 K) | ∃ w : HeightOneSpectrum (𝓞 L),
    w.asIdeal.LiesOver v.asIdeal ∧ w.asIdeal.ramificationIdx (𝓞 K) ≠ 1} with hRdef
  have hR : R.Finite := finite_setOf_exists_ramificationIdx_ne_one K L
  set T := {v : HeightOneSpectrum (𝓞 K) | ∀ w : HeightOneSpectrum (𝓞 L),
    w.asIdeal.LiesOver v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = σ} with hTdef
  have h1 : S \ R ⊆ T := by
    rintro v ⟨hvS, hvR⟩ w hw
    have he : w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
      by_contra h
      exact hvR ⟨w, hw, h⟩
    obtain ⟨π, hπ⟩ := exists_uniformizer v
    refine ⟨he, ?_⟩
    rw [← hvS π hπ]
    exact (ideleSymbol_finiteEmbedding_eq_arithFrobAt v w he (ord_eq_one_of_valued_eq_exp v hπ)).symm
  have h2 : T ⊆ S := by
    intro v hv π hπ
    obtain ⟨⟨w, hw⟩⟩ := nonempty_placesOver L v
    obtain ⟨he, hσ⟩ := hv w hw
    rw [← hσ]
    exact ideleSymbol_finiteEmbedding_eq_arithFrobAt v w he (ord_eq_one_of_valued_eq_exp v hπ)
  have hSR : (S \ R).HasDirichletDensity (1 / Nat.card Gal(L/K)) :=
    (hasDirichletDensity_iff_of_subset_of_isBoundedUnder sdiff_subset
      (isBoundedUnder_primeIdealZetaSum_of_finite (hR.subset fun v hv ↦ by
        by_contra h
        exact hv.2 ⟨hv.1, h⟩)) _).2 hS
  exact (hasDirichletDensity_iff_of_subset_of_isBoundedUnder h1
    (isBoundedUnder_primeIdealZetaSum_of_finite (hR.subset fun v hv ↦ by
      by_contra h
      exact hv.2 ⟨h2 hv.1, h⟩)) _).1 hSR
end GroundTheory.Global
