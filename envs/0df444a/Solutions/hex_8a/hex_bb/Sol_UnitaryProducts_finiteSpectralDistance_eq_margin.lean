-- Prove2me | solution 1 for UnitaryProducts.finiteSpectralDistance_eq_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:04.144339+00:00
-- url     : https://prove2.me/submissions/e84fc436-d61f-4aa9-bd37-e3b0282ed4ea

module
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
public import Theorems.hex_2b.hex_a1.Thm_UnitaryProducts_finite_distance_to_tight_hull

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (ev ev' : Fin d → ℝ)
    (S R : Finset (Fin d)) (hS : S.Nonempty) (hR : R.Nonempty) {m r : ℝ}
    (hin : ∀ i ∈ S, |ev i - m| ≤ r)
    (hleft : ∃ i ∈ S, ev i = m - r) (hright : ∃ i ∈ S, ev i = m + r)
    (hout : ∀ j ∈ R, r ≤ |ev' j - m|) :
    finiteSpectralDistance ev ev' S R hS hR = R.inf' hR (fun j ↦ |ev' j-m|-r) := by
  unfold finiteSpectralDistance
  rw [Finset.inf'_comm]
  apply Finset.inf'_congr hR rfl
  intro j hj
  exact finite_distance_to_tight_hull ev S hS hin hleft hright (hout j hj)
end UnitaryProducts
