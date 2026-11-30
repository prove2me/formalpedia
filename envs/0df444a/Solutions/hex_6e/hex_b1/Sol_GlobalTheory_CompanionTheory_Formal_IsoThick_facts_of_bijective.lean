-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Formal.IsoThick.facts_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:41:13.909125+00:00
-- url     : https://prove2.me/submissions/9be17649-3390-4f53-8cef-9d29d81377ff

import Mathlib
import Definitions.hex_6d.hex_1e.Def_PositivityTheory_PublishedTheorems_TowerLemmas_FormalTowerLemmas_Imports
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_55.hex_5f.Def_PositivityTheory_PublishedTheorems_UnitKilling_UnitAnnihilation_UnitAnnihilators_ExistsUnitKillsOfIdempotent
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings
import Theorems.hex_96.hex_18.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_tmul_one_eq_zero_iff
import Theorems.hex_2d.hex_27.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_exists_tmul_one
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Formal GlobalTheory.CompanionTheory.Formal.IsoThick
open TensorProduct
namespace GlobalTheory.CompanionTheory.Formal.IsoThick
theorem _root_.solution {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (φ : A →ₐ[R] B) (K : Ideal R)
    (h : Function.Bijective (Algebra.TensorProduct.map φ (AlgHom.id R (R ⧸ K)))) :
    (∀ a, φ a = 0 → a ∈ K.map (algebraMap R A)) ∧
      ∀ b, ∃ a, b - φ a ∈ K.map (algebraMap R B) := by
  constructor
  · intro a ha
    have h1 : a ⊗ₜ[R] (1 : R ⧸ K) = 0 := by
      apply h.1
      rw [map_zero]
      simp [ha]
    have h2 := (tmul_one_eq_zero_iff K a).1 h1
    rw [Ideal.smul_top_eq_map] at h2
    exact h2
  · intro b
    obtain ⟨y, hy⟩ := h.2 (b ⊗ₜ[R] (1 : R ⧸ K))
    obtain ⟨a, rfl⟩ := exists_tmul_one K y
    refine ⟨a, ?_⟩
    have h1 : (b - φ a) ⊗ₜ[R] (1 : R ⧸ K) = 0 := by
      rw [TensorProduct.sub_tmul, ← hy]
      simp
    have h2 := (tmul_one_eq_zero_iff K _).1 h1
    rw [Ideal.smul_top_eq_map] at h2
    exact h2
end GlobalTheory.CompanionTheory.Formal.IsoThick
