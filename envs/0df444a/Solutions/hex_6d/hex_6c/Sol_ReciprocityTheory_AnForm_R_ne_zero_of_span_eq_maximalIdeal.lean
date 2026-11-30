-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.ne_zero_of_span_eq_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:41:49.221134+00:00
-- url     : https://prove2.me/submissions/9e3c4803-47f4-45d3-aa41-3acdc8c5e357

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_2c.hex_92.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RingKrullDimLocRingEqOfMinimalPrime
import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory IsLocalRing
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution {R : Type*} [CommRing R] [IsRegularLocalRing R] {d : ℕ}
    (hd : ringKrullDim R = d) (v : Fin d → R) (hv : Ideal.span (Set.range v) = maximalIdeal R)
    (l : Fin d) : v l ≠ 0 := by
  intro h0
  have hfin : (Set.range v \ {0}).Finite := (Set.finite_range v).sdiff
  have hncard : (Set.range v \ {0}).ncard < d := by
    have h1 : (Set.range v \ {0}).ncard < (Set.range v).ncard :=
      Set.ncard_sdiff_singleton_lt_of_mem ⟨l, h0⟩ (Set.finite_range v)
    have h2 : (Set.range v).ncard ≤ d := by
      calc (Set.range v).ncard ≤ (Set.univ : Set (Fin d)).ncard := by
            rw [← Set.image_univ]; exact Set.ncard_image_le (Set.finite_univ)
        _ = d := by simp
    omega
  have hspan : Ideal.span (Set.range v \ {0}) = maximalIdeal R := by
    rw [Ideal.span_sdiff_singleton_zero, hv]
  have hle : (maximalIdeal R).spanFinrank ≤ (Set.range v \ {0}).ncard := by
    rw [← hspan]; exact Submodule.spanFinrank_span_le_ncard_of_finite hfin
  have hdim := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [hd] at hdim
  have : (d : WithBot ℕ∞) ≤ ((Set.range v \ {0}).ncard : WithBot ℕ∞) :=
    hdim.trans (by exact_mod_cast hle)
  have := (Nat.cast_le (α := WithBot ℕ∞)).mp this
  omega
end ReciprocityTheory.AnForm.R
