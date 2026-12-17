-- Prove2me | solution 2 for GlobalTheory.HTLine.GrMinor.sep_of_span
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:42:29.161579+00:00
-- url     : https://prove2.me/submissions/df9935b2-3530-40e8-9c44-db79046736da

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PresentationTangentCombination
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.GrMinor
open GlobalTheory.LineNorm
theorem _root_.solution {R S : Type} [CommRing R] [Field S] (ψ : R →+* S) (p : ℕ) (hp : (p : S) ≠ 0) {g J : ℕ}
    (h : Fin J → Fin g → R) (N : ℕ) (hN : ∀ i, Pi.single i ((p : R) ^ N) ∈ Submodule.span R (Set.range h))
    (c : Fin g → S) (hc : ∀ j, ∑ i, ψ (h j i) * c i = 0) : c = 0 := by
  funext i
  show c i = 0
  have key : ∀ v ∈ Submodule.span R (Set.range h), ∑ l, ψ (v l) * c l = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨j, rfl⟩ := hv; exact hc j
    | zero => simp
    | add u w _ _ hu hw => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hu, hw, add_zero]
    | smul r u _ hu =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      simp only [_root_.mul_assoc, ← Finset.mul_sum, hu]; simp
  have := key _ (hN i)
  simp only [Pi.single_apply, apply_ite ψ, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_pow, map_natCast] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hp)
