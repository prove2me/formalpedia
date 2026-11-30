-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.coordTie_int_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:29:25.724647+00:00
-- url     : https://prove2.me/submissions/199d1d37-8e4a-4d9a-af1d-48b0905dded7

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Theorems.hex_07.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_coordTie_mul
import Theorems.hex_56.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_coordTie_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (o : Type) [CommRing o] [Algebra o Ω] [Module.Finite ℤ o] (κ : Type) [Finite κ] (x : κ → Ω),
    CoordTie o ξ x → ∃ (N : ℕ) (x' : Fin (N + 1) → Ω), CoordTie ℤ ξ x' := by
  intro X Ω _ ξ o _ _ _ κ _ x hT
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := ℤ) (M := o)
  let w : Option (Fin n) → Ω := fun m => m.elim 1 (fun i => algebraMap o Ω (g i))
  have hwo : ∀ m, w m ∈ (algebraMap o Ω).range := by
    rintro (_ | i)
    · exact ⟨1, map_one _⟩
    · exact ⟨g i, rfl⟩
  have hint : ∀ m, IsIntegral ℤ (w m) := by
    intro m
    obtain ⟨r, hr⟩ := hwo m
    rw [← hr]
    exact (Algebra.IsIntegral.isIntegral (R := ℤ) r).map (algebraMap o Ω).toIntAlgHom
  have hgen : ∀ S : Subring Ω, (∀ m, w m ∈ S) → ∀ r : o, algebraMap o Ω r ∈ S := by
    intro S hS r
    have hr : r ∈ Submodule.span ℤ (Set.range g) := by
      rw [hg]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun r _ => algebraMap o Ω r ∈ S) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨i, rfl⟩
      exact hS (some i)
    · rw [map_zero]
      exact S.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]
      exact S.add_mem ha hb
    · intro k a _ ha
      have e : algebraMap o Ω (k • a) = k • algebraMap o Ω a := map_zsmul _ _ _
      rw [e]
      exact zsmul_mem ha k
  obtain ⟨c, -⟩ := hT.cover ⟨genPt ξ, specializes_rfl⟩
  haveI : Nonempty (κ × Option (Fin n)) := ⟨(c, none)⟩
  have hcard : 0 < Nat.card (κ × Option (Fin n)) := Nat.card_pos
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  exact ⟨N, _, CoordBase.coordTie_reindex (Finite.equivFinOfCardEq hN).symm
    (CoordBase.coordTie_mul (m₀ := none) hT hwo rfl hint hgen)⟩
end GlobalTheory.CompanionTheory.Ar
