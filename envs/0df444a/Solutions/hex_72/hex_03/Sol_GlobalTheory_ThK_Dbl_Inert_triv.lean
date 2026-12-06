-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Inert.triv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:57:36.743494+00:00
-- url     : https://prove2.me/submissions/eb5a842b-513c-41f8-a8cf-74df60f50305

import Definitions.hex_86.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_UnramDoublingInert
import Definitions.hex_3b.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertN
import Theorems.hex_7a.hex_0d.Thm_GlobalTheory_CompanionTheory_InertZetaTop_unramDoublingInert
import Theorems.hex_3a.hex_99.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalSectionVariables_isZonal_one
import Theorems.hex_6c.hex_ab.Thm_GlobalTheory_ThK_Dbl_Inert_prod_fold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Inert
open MeasureTheory Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
theorem solution {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : Lˣ} {σ : L →+* L} {q n : ℕ}
    (hU : IsUnramInv (ϖ : L) σ q) [MeasurableSpace (GU σ n)] [BorelSpace (GU σ n)] (μ : Measure (GU σ n)) [μ.IsHaarMeasure]
    (hμ : μ (KU σ n) = 1) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) {Φ : GD σ n → ℂ} (hΦ : IsSphSec σ q n 1 s Φ) :
    Integrable (fun g => Φ (io1 σ n g)) μ ∧ (∫ g, Φ (io1 σ n g) ∂μ) *
      ∏ i ∈ Finset.range n, (1 - (-1) ^ (n - (i + 1)) * (q : ℂ) ^ (-(2 * s + (i + 1 : ℕ))))⁻¹ =
      ∏ i ∈ Finset.range n, (1 - ((q ^ 2 : ℕ) : ℂ) ^ (-(s + n / 2 - i)))⁻¹ := by
  obtain ⟨α, hα, hw⟩ := isZonal_one hU n
  have h2 : 2 ≤ q := hU.2.2.2.2.2.1
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have lt : ∀ z : ℂ, z.re < 0 → ‖(q : ℂ) ^ z‖ < 1 := fun z hz => by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2) hz
  have y0 : varY q ((1 : Lˣ →* ℂˣ) ϖ) s = (q : ℂ) ^ (-(2 * s + 1)) := by simp [varY]
  have y1 : ∀ i, (q : ℂ) ^ (-(2 * s + 1)) * α i = (q : ℂ) ^ (-(2 * s + 1) + (n - 1 - 2 * (i.val : ℂ))) := fun i => by
    rw [hα, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ hq]; push_cast; rfl
  have y2 : ∀ i, (q : ℂ) ^ (-(2 * s + 1)) / α i = (q : ℂ) ^ (-(2 * s + 1) - (n - 1 - 2 * (i.val : ℂ))) := fun i => by
    rw [hα, ← Complex.cpow_intCast, ← Complex.cpow_sub _ _ hq]; push_cast; rfl
  obtain ⟨h3, h4, -⟩ := (GlobalTheory.CompanionTheory.InertZetaTop.unramDoublingInert L ϖ σ q n hU μ hμ 1 (fun _ _ => rfl) s Φ hΦ α _ hw).1 (by
    rw [y0]
    refine ⟨lt _ (by simp; linarith), fun i => ?_⟩
    have h5 : 2 * (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (by have := i.2; omega : 2 * i.val + 1 ≤ n)
    have h6 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    rw [← norm_mul, ← norm_inv, ← norm_mul, ← div_eq_mul_inv, y1, y2]
    exact ⟨lt _ (by simp; linarith), lt _ (by simp; linarith)⟩)
  simp only [mul_one] at h3 h4
  refine ⟨h3, ?_⟩
  have e : ∀ z : ℂ, ((q ^ 2 : ℕ) : ℂ) ^ z = (q : ℂ) ^ (2 * z) := fun z => by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]; rfl
  rw [h4, closedForm, y0, ← prod_fold (fun i => (1 - ((q ^ 2 : ℕ) : ℂ) ^ (-(s + n / 2 - i)))⁻¹), mul_assoc (Finset.prod _ _), mul_right_comm,
    ← Finset.prod_range_reflect, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  · congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have := i.2
      rw [y1, y2, e, e, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      congr 4 <;> push_cast <;> ring
    · split_ifs with h
      · obtain ⟨m, rfl⟩ := h
        rw [e, show (2 * m + 1) / 2 = m by omega]
        congr 3; push_cast; ring
      · rfl
  · intro i hi
    have hi := Finset.mem_range.1 hi
    have e2 : (-(q : ℂ)) ^ (n - 1 - i) * varX q n ((1 : Lˣ →* ℂˣ) ϖ) s = (-1) ^ (n - (i + 1)) * (q : ℂ) ^ (-(2 * s + (i + 1 : ℕ))) := by
      rw [neg_pow, varX, MonoidHom.one_apply, Units.val_one, one_mul, mul_assoc, ← Complex.cpow_natCast (q : ℂ),
        ← Complex.cpow_add _ _ hq, Nat.cast_sub (by omega), Nat.cast_sub (by omega), show n - 1 - i = n - (i + 1) by omega]
      congr 2; push_cast; ring
    rw [e2]
    refine mul_inv_cancel₀ (sub_ne_zero.2 fun h => ?_)
    have h6 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have := lt (-(2 * s + (i + 1 : ℕ))) (by simp; linarith)
    have h7 := congrArg norm h
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h7
    exact this.ne h7.symm
