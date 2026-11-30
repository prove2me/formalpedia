-- Prove2me | solution 1 for PI.SzCt.W.blockRow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:48:33.619449+00:00
-- url     : https://prove2.me/submissions/16ad3f33-b0e9-431b-93bc-eac8aab4b01e

import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
import Theorems.hex_0f.hex_f3.Thm_PI_SzCt_W_wSz_eq_wj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.W
namespace PI.SzCt.W
theorem _root_.solution (D : D7) (L : SizeData₂ D) (u : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) (i : ℕ)
    (hj : 1 ≤ j) (hm : j ≤ D.R.m) (hk : D.R.k ≤ i) (hi : i < D.R.N (j - 1)) :
    DV.nuRow D u j τ i ≤ 2 * L.etaSz := by

  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, ∀ j', 1 ≤ j' → j' ≤ D.R.m →
      lo ≤ wj D j' τ ∧ wj D j' τ ≤ lo + L.etaSz + 1 := by
    by_cases hth : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
    · exact ⟨L.sc.b, fun j' h1 h2 => L.win_thick j' h1 h2 τ hth⟩
    by_cases htop : ∃ t0 : D.host.TT, (D.eTau τ : D.R.GG) = D.R.tau1 t0
    · obtain ⟨t0, ht0⟩ := htop
      refine ⟨(L.bT t0 : ℝ) + L.sc.b' / L.sc.x, fun j' h1 h2 => ?_⟩
      have hw := L.win_top j' h1 h2 τ t0 ht0
      exact ⟨hw.1, by linarith [hw.2]⟩
    · have hthin : D.host.IsThin (D.eTau τ : D.R.GG) := by
        refine ⟨(D.eTau τ).2, ?_, hth⟩
        intro hmem
        rw [Formalism.BasicNotions.Host.topPlaces, Finset.mem_image] at hmem
        obtain ⟨t0, ht0m, ht0⟩ := hmem
        exact htop ⟨⟨t0, ht0m⟩, ht0.symm⟩
      refine ⟨L.sc.w'' D.R.n, fun j' h1 h2 => ?_⟩
      have hw := L.win_thin j' h1 h2 τ hthin
      exact ⟨hw.1, by linarith [hw.2]⟩

  have ht1 : (1 : ℝ) ≤ D.R.t := by
    have := D.R.rank_add_five_le
    exact_mod_cast (by omega : 1 ≤ D.R.t)
  obtain ⟨b, hbdef⟩ : ∃ b, b = (i - D.R.k) / (D.R.t + 1) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = (i - D.R.k) % (D.R.t + 1) := ⟨_, rfl⟩
  have hN1 : D.R.N (j - 1) = D.R.k + (j - 1) * (D.R.t + 1) := rfl
  have hN2 : D.R.N j = D.R.k + j * (D.R.t + 1) := rfl
  have hdec : i - D.R.k = b * (D.R.t + 1) + r := by
    rw [hbdef, hrdef]
    exact (Nat.div_add_mod' (i - D.R.k) (D.R.t + 1)).symm
  have hbj : b < j - 1 := by
    rw [hbdef, Nat.div_lt_iff_lt_mul (by omega)]
    rw [hN1] at hi
    omega
  have hbm : (i - D.R.k) / (D.R.t + 1) < D.R.m := by
    rw [← hbdef]
    omega
  have hwb : wj D (b + 1) τ = (((D.hc τ).e ⟨b, by omega⟩ : ℚ) : ℝ) := by
    unfold wj
    rw [dif_pos (by omega)]
    rfl
  have hEb : (((D.hc τ).e ⟨(i - D.R.k) / (D.R.t + 1), hbm⟩ : ℚ) : ℝ) = wj D (b + 1) τ := by
    rw [hwb]
    exact congrArg (fun x => (((D.hc τ).e x : ℚ) : ℝ)) (Fin.ext hbdef.symm)
  have hA := hlo j hj hm
  have hB := (hlo (b + 1) (by omega) (by omega)).1
  have hi' : i = D.R.k + b * (D.R.t + 1) + r := by omega
  have hir : (i : ℝ) = D.R.k + b * (D.R.t + 1) + r := by
    rw [hi']
    push_cast
    ring
  have hN1r : ((D.R.N (j - 1) : ℕ) : ℝ) = D.R.k + ((j : ℝ) - 1) * (D.R.t + 1) := by
    rw [hN1, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj]
    push_cast
    ring
  have hN2r : ((D.R.N j : ℕ) : ℝ) = D.R.k + (j : ℝ) * (D.R.t + 1) := by
    rw [hN2]
    push_cast
    ring
  have hbjr : (b : ℝ) + 1 ≤ (j : ℝ) - 1 := by
    have h2 : b + 2 ≤ j := by omega
    have h2' : ((b + 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast h2
    push_cast at h2'
    linarith
  have hprod : ((D.R.t : ℝ) + 1) * 1 ≤ ((D.R.t : ℝ) + 1) * ((j : ℝ) - 1 - b) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold DV.nuRow DV.srcPar
  rw [dif_neg (by omega), dif_pos hbm, wSz_eq_wj D j τ hj hm, D.hcW_e]
  push_cast
  rw [hEb, ← hrdef, hN1r, hN2r, hir]
  nlinarith [hA.1, hA.2, hB]
end PI.SzCt.W
