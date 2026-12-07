-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.fg_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.605803+00:00
-- url     : https://prove2.me/submissions/f1423b4a-38b8-4fb2-a863-78c255617dcd

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Theorems.hex_b8.hex_eb.Thm_AlgebraicCurve_exists_isCurveOver_adjoin_range_eq_top_apply_algEquiv_eq_pow_of_pow_eq_one
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open IntermediateField AlgebraicCurve

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u

theorem _root_.solution {E L : Type*} [Field E] [Field L] [Algebra E L]
    (M : IntermediateField E L) [FiniteDimensional M L]
    (ht : (⊤ : IntermediateField E L).FG) : M.FG := by
  classical
  obtain ⟨t, ht⟩ := ht
  let c : Set L := ⋃ x ∈ (t : Set L), ((minpoly M x).map (algebraMap M L)).coeffs
  have hcfin : c.Finite := Set.Finite.biUnion t.finite_toSet (fun _ _ => Finset.finite_toSet _)
  let N := adjoin E c
  have hNM : N ≤ M := by
    refine adjoin_le_iff.mpr fun y hy => ?_
    simp only [c, Set.mem_iUnion] at hy
    obtain ⟨x, -, hy⟩ := hy
    rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hy
    obtain ⟨n, -, rfl⟩ := hy
    rw [Polynomial.coeff_map]
    exact Subtype.mem _
  have hint : ∀ x ∈ (t : Set L), IsIntegral N x := by
    intro x hx
    have hxM : IsIntegral M x := Algebra.IsIntegral.isIntegral x
    have hsub : (((minpoly M x).map (algebraMap M L)).coeffs : Set L) ⊆ Set.range (algebraMap N L) :=
      fun y hy => by
        have : y ∈ N := subset_adjoin E c (Set.mem_biUnion hx hy)
        exact ⟨⟨y, this⟩, rfl⟩
    have hlifts := (Polynomial.lifts_iff_coeffs_subset_range _).mpr hsub
    obtain ⟨q, hq, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts ((minpoly.monic hxM).map _)
    refine ⟨q, hmon, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  haveI : FiniteDimensional N (adjoin N (t : Set L)) := finiteDimensional_adjoin hint
  have htop : adjoin N (t : Set L) = ⊤ := adjoin_eq_top_of_adjoin_eq_top E ht
  haveI : FiniteDimensional N (⊤ : IntermediateField N L) := htop ▸ inferInstance
  haveI : FiniteDimensional N L := (topEquiv (F := N) (E := L)).toLinearEquiv.finiteDimensional
  haveI : IsNoetherian N L := IsNoetherian.iff_fg.2 inferInstance
  obtain ⟨u, hu⟩ := fg_of_noetherian (extendScalars hNM)
  refine fg_def.2 ⟨c ∪ u, hcfin.union u.finite_toSet, ?_⟩
  rw [← adjoin_adjoin_left, hu]
  rfl

section Cyclic

section Card

open Polynomial

end Card

end Cyclic

section Root

end Root

end WeilConjectures.CurveTrace.Twist

end

end
