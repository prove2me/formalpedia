-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Formal.IsoThick.ring_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:52.719165+00:00
-- url     : https://prove2.me/submissions/6f833148-860a-43f0-addf-d4c8353c0306

import Mathlib
import Definitions.hex_6d.hex_1e.Def_PositivityTheory_PublishedTheorems_TowerLemmas_FormalTowerLemmas_Imports
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_55.hex_5f.Def_PositivityTheory_PublishedTheorems_UnitKilling_UnitAnnihilation_UnitAnnihilators_ExistsUnitKillsOfIdempotent
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings
import Theorems.hex_b2.hex_4b.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_exists_unit_kills
import Theorems.hex_6e.hex_b1.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_facts_of_bijective
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c7.hex_ce.Thm_KrullIntersectionUnits_KrullIntersectionLemmas_GlobalTheory_CompanionTheory_Formal_IsoThick_exists_unit_kills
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
namespace GlobalTheory.CompanionTheory.Formal.IsoThick
theorem _root_.solution {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsNoetherianRing A] (φ : A →ₐ[R] B) (hφ : φ.toRingHom.Finite) (I : Ideal R)
    (hf : ∀ e : ℕ, Function.Bijective
      (Algebra.TensorProduct.map φ (AlgHom.id R (R ⧸ I ^ (e + 1))))) :
    ∃ s : A, s - 1 ∈ I.map (algebraMap R A) ∧ (∀ k, φ k = 0 → s * k = 0) ∧
      ∀ b, ∃ a, φ s * b = φ a := by
  refine exists_unit_kills φ.toRingHom hφ (I.map (algebraMap R A)) ?_ ?_
  · intro b
    obtain ⟨a, ha⟩ := (facts_of_bijective φ _ (hf 0)).2 b
    refine ⟨a, ?_⟩
    rw [Ideal.map_map]
    have : φ.toRingHom.comp (algebraMap R A) = algebraMap R B := φ.comp_algebraMap
    rw [this]
    simpa using ha
  · intro a ha n
    have h1 := (facts_of_bijective φ _ (hf n)).1 a ha
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_le_pow_right (Nat.le_succ n) h1
end GlobalTheory.CompanionTheory.Formal.IsoThick
