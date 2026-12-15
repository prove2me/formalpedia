-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_13_6_1_product
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:08:15.975529+00:00
-- url     : https://prove2.me/submissions/b147ad6f-15f1-4fcf-a7e5-cb57c5caa878

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_10.hex_e1.Def_RamanujanLostNotebook_PartI_ch13_ch13Omega
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib
import Definitions.hex_f2.hex_8d.Def_RNotes_P2M_PartI_entry_13_6_1_product_coeff_r3
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_6_1_product`

Title: Ramanujan product with recursive denominators.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.6.1, p. 297, eq. (13.1.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology NNReal

noncomputable section

/-- F1: the KInf series at `a/q`. -/
lemma e1361_lhs_hasSum (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (a : ℂ) :
    HasSum (fun n : ℕ => a^n * (q:ℂ)^(n*n) / qPoch (q:ℂ) (q:ℂ) n)
      (ch13KInf (q:ℂ) (a / (q:ℂ))) := by
  have hqn : ‖(q:ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ : ‖(q:ℂ)‖ < 1 := by rw [hqn]; linarith
  have hQ0 : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hsum : Summable (fun n : ℕ => (q:ℂ)^(n*n+n) * (a/(q:ℂ))^n / qPoch (q:ℂ) (q:ℂ) n) :=
    e1361KInf_summable (q:ℂ) (a/(q:ℂ)) hQ
  have hterm : ∀ n : ℕ, a^n * (q:ℂ)^(n*n) / qPoch (q:ℂ) (q:ℂ) n
      = (q:ℂ)^(n*n+n) * (a/(q:ℂ))^n / qPoch (q:ℂ) (q:ℂ) n := by
    intro n
    rw [div_pow]
    have hpow : (q:ℂ)^(n*n+n) = (q:ℂ)^(n*n) * (q:ℂ)^n := by
      rw [show n*n+n = n*n + n by rfl, pow_add]
    rw [hpow]
    field_simp [hQ0, qPoch_self_ne (q:ℂ) hQ n]
  simpa [ch13KInf] using hsum.hasSum.congr_fun hterm

/-- F2: the factor identity. -/
lemma e1361_factor_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (a : ℂ) (n : ℕ) :
    1 - (a/(q:ℂ)) / (ch13KInfRoot q (n+1) : ℂ)
      = 1 + a * (q:ℂ)^(2*n+1) / ch13Omega (q:ℂ) (n+1) := by
  have hqnorm : ‖(q:ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ : ‖(q:ℂ)‖ < 1 := by rw [hqnorm]; linarith
  have hQ0 : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hN : 0 < n+1 := Nat.succ_pos n
  have hO : ch13Omega (q:ℂ) (n+1) = -((q:ℂ)^(2*(n+1))) * (ch13KInfRoot q (n+1) : ℂ) := by
    rw [(e1361omega_eq_w q hq0 hq1 (n+1) hN).2]
    exact e1361w_eq_root q hq0 hq1 (n+1) hN
  have hroot_ne : (ch13KInfRoot q (n+1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kinf_root_neg q hq0 hq1 (n+1) hN).ne
  rw [hO]
  have h2n : 2*(n+1) = 2*n+2 := by ring
  rw [h2n]
  have hQs : (q:ℂ)^(2*n+2) = (q:ℂ)^(2*n+1) * (q:ℂ) := by
    rw [show 2*n+2 = (2*n+1)+1 by ring, pow_succ]
  rw [hQs]
  field_simp [hQ0, hroot_ne, pow_ne_zero _ hQ0]
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology NNReal
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (a : ℂ) :
    (∀ N : ℕ, 0 < N →
      Summable (fun i : ℕ => ch13Y (q : ℂ) (i + 1) * (q : ℂ) ^ (N * (i + 1))) ∧
      ch13Omega (q : ℂ) N ≠ 0) ∧
    Multipliable (fun n : ℕ => 1 + a * (q : ℂ) ^ (2 * n + 1) / ch13Omega (q : ℂ) (n + 1)) ∧
    HasSum (fun n : ℕ => a ^ n * (q : ℂ) ^ (n * n) / qPoch (q : ℂ) (q : ℂ) n)
      (∏' n : ℕ, (1 + a * (q : ℂ) ^ (2 * n + 1) / ch13Omega (q : ℂ) (n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    exact ⟨(e1361omega_eq_w q hq0 hq1 N hN).1, e1361omega_ne_zero q hq0 hq1 N hN⟩
  · exact (kinf_product q hq0 hq1 (a/(q:ℂ))).1.congr (fun n => e1361_factor_eq q hq0 hq1 a n)
  · have h1 := e1361_lhs_hasSum q hq0 hq1 a
    rw [(kinf_product q hq0 hq1 (a/(q:ℂ))).2] at h1
    rw [tprod_congr (fun n => e1361_factor_eq q hq0 hq1 a n)] at h1
    exact h1
