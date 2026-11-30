-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.cauchySeq_of_formCauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:46.125844+00:00
-- url     : https://prove2.me/submissions/3ac1b95b-f923-4510-acdb-7c6887b8dbf4

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace V]
namespace PolyaBridge.CoerciveForm
theorem _root_.solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (u : ℕ → V)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      B (u m - u n) (u m - u n) < ε) : CauchySeq u := by
  obtain ⟨c, hc, hbound⟩ := hB
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hu (c * ε ^ 2) (mul_pos hc (sq_pos_of_pos hε))
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hlt : c * ‖u m - u n‖ ^ 2 < c * ε ^ 2 := by
    calc
      c * ‖u m - u n‖ ^ 2 = c * ‖u m - u n‖ * ‖u m - u n‖ := by ring
      _ ≤ B (u m - u n) (u m - u n) := hbound _
      _ < c * ε ^ 2 := hN m hm n hn
  have hs := (mul_lt_mul_iff_right₀ hc).mp hlt
  nlinarith [norm_nonneg (u m - u n)]
end PolyaBridge.CoerciveForm
