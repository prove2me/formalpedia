-- Prove2me | solution 1 for GlobalTheory.tendsto_taylor_sum_of_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:37:53.195008+00:00
-- url     : https://prove2.me/submissions/a8e4d654-cfb7-4fc6-9e8a-002aa696b64c

import Mathlib
import Definitions.hex_3d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorSeriesConverges
import Theorems.hex_5e.hex_ee.Thm_GlobalTheory_iteratedDeriv_comp_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (ψ : SchwartzMap V ℂ) (A ρ : ℝ), (∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j) →
    ∀ x : V, Tendsto (fun m : ℕ => ∑ j ∈ Finset.range (m + 1),
      ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => x)) atTop (𝓝 (ψ x)) := by
  intro V _ _ _ ψ A ρ hA x
  set g : ℝ → ℂ := fun s => ψ (s • x) with hg
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ : V → ℂ) := ψ.smooth ⊤
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    hψ.comp (contDiff_id.smul contDiff_const)
  have hgn : ∀ n : ℕ, ContDiff ℝ n g := fun n => contDiff_infty.mp hgs n
  have hD := iteratedDeriv_comp_line (ψ : V → ℂ) hψ x
  have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hT : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1),
      ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => x) =
        taylorWithinEval g m (Set.Icc 0 1) 0 1 := by
    intro m
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hgn j).contDiffAt (by simp), hD]
    simp
  set c : ℝ := |ρ| * ‖x‖ with hc
  have hbound : ∀ m : ℕ, ‖g 1 - taylorWithinEval g m (Set.Icc 0 1) 0 1‖ ≤
      |A| * c * (c ^ m / m !) := by
    intro m
    have hC : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (m + 1) g (Set.Icc 0 1) y‖ ≤ |A| * c ^ (m + 1) := by
      intro y hy
      rw [iteratedDerivWithin_eq_iteratedDeriv hU (hgn (m + 1)).contDiffAt hy, hD]
      calc ‖iteratedFDeriv ℝ (m + 1) ψ (y • x) (fun _ => x)‖
          ≤ ‖iteratedFDeriv ℝ (m + 1) ψ (y • x)‖ * ∏ _i : Fin (m + 1), ‖x‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ (|A| * |ρ| ^ (m + 1)) * ‖x‖ ^ (m + 1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            gcongr
            refine (hA _ _).trans ?_
            rw [← abs_pow]
            calc A * ρ ^ (m + 1) ≤ |A * ρ ^ (m + 1)| := le_abs_self _
              _ = |A| * |ρ ^ (m + 1)| := abs_mul _ _
        _ = |A| * c ^ (m + 1) := by rw [hc, mul_pow]; ring
    have hcd : ContDiffOn ℝ (m + 1) g (Set.Icc 0 1) := by
      exact_mod_cast (hgn (m + 1)).contDiffOn
    have := taylor_mean_remainder_bound (n := m) (x := 1) zero_le_one hcd (by simp) hC
    refine this.trans_eq ?_
    rw [sub_zero, one_pow, mul_one, pow_succ]
    ring
  have hg1 : g 1 = ψ x := by simp [hg]
  rw [← hg1]
  simp_rw [hT]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun m : ℕ => |A| * c * (c ^ m / m !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop c).const_mul (|A| * c)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hlim
  rw [norm_sub_rev]
  exact hbound m
end GlobalTheory
