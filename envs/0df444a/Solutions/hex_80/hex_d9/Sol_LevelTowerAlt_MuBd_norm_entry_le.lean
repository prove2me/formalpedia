-- Prove2me | solution 1 for LevelTowerAlt.MuBd.norm_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:07:28.392583+00:00
-- url     : https://prove2.me/submissions/64a44f21-1b28-4d6f-8e0e-108a0efd3906

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd
namespace LevelTowerAlt.MuBd
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.PosSemidef) {c : ℝ}
    (hc : ((c : ℂ) • (1 : Matrix n n ℂ) - H).PosSemidef) (p q : n) : ‖H p q‖ ≤ c := by
  have hd : ∀ i, 0 ≤ (H i i).re ∧ (H i i).im = 0 ∧ (H i i).re ≤ c := fun i => by
    have h1 := Complex.nonneg_iff.1 (hH.diag_nonneg (i := i))
    have h2 := (Complex.nonneg_iff.1 (hc.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.ofReal_re] at h2
    exact ⟨h1.1, h1.2.symm, by linarith⟩
  have h2 := (Complex.nonneg_iff.1 (hH.submatrix ![p, q]).det_nonneg).1
  rw [det_fin_two] at h2
  simp only [submatrix_apply, cons_val_zero, cons_val_one] at h2
  have e : H q p = starRingEnd ℂ (H p q) := (hH.1.apply q p).symm
  rw [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    (hd p).2.1, zero_mul, sub_zero] at h2
  have h3 : (H p p).re * (H q q).re ≤ c * c := mul_le_mul (hd p).2.2 (hd q).2.2 (hd q).1 ((hd p).1.trans (hd p).2.2)
  exact abs_le_of_sq_le_sq' (by nlinarith) ((hd p).1.trans (hd p).2.2) |>.2
end LevelTowerAlt.MuBd
