-- Prove2me | solution 1 for MarkovScattering.FiniteReturn.meanVisits_eq
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:18:48.009891+00:00
-- url     : https://prove2.me/submissions/f7e33b16-378c-451a-8cd7-f640a3efee99

import Theorems.hex_99.hex_b8.Thm_MarkovScattering_FiniteReturn_hasSum_beforeReturn
import Definitions.hex_3f.hex_81.Def_MarkovScattering_ExcursionWindow

set_option autoImplicit false
open Filter Topology
open MarkovScattering.FiniteReturn
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem solution {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hr : 0 < μ r) (hstat : ∀ y, ∑ x, μ x * P x y = μ y)
    (hreach : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x r) (B : Finset Ω) :
    meanVisits P r B = (∑ y ∈ B, μ y) / μ r := by
  unfold meanVisits
  have h := hasSum_sum (s := B) (fun y (_ : y ∈ B) =>
    hasSum_beforeReturn r μ hP hrow hμ hr hstat hreach y)
  simpa only [div_eq_mul_inv, Finset.sum_mul] using h.tsum_eq
