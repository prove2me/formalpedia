-- Prove2me | solution 1 for GlobalTheory.K4.exists_map_const_eq_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:22.318872+00:00
-- url     : https://prove2.me/submissions/3cfbbb8f-83c5-48b2-8c89-6d0a1c2083e6

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_7e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapConstEqOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4
namespace GlobalTheory.K4
theorem _root_.solution {Ω L : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℚ Ω]
    [Algebra.IsAlgebraic ℚ Ω] [Field L] (i : Ω →+* L) (σ : L →+* L) (c : Ω) : ∃ c' : Ω, σ (i c) = i c' := by
  letI : Algebra Ω L := i.toAlgebra
  obtain ⟨p, hp, h0⟩ : IsIntegral ℚ c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have e : (σ.comp i).comp (algebraMap ℚ Ω) = i.comp (algebraMap ℚ Ω) := RingHom.ext_rat _ _
  have hint : IsIntegral Ω (σ (i c)) := by
    refine ⟨p.map (algebraMap ℚ Ω), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    show p.eval₂ (i.comp (algebraMap ℚ Ω)) ((σ.comp i) c) = 0
    rw [← e, ← Polynomial.hom_eval₂, h0, map_zero]
  obtain ⟨c', hc'⟩ := minpoly.mem_range_of_degree_eq_one Ω (σ (i c))
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hint))
  exact ⟨c', hc'.symm⟩
end GlobalTheory.K4
