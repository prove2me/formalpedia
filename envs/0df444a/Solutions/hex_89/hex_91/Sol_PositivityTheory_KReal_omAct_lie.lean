-- Prove2me | solution 1 for PositivityTheory.KReal.omAct_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:07:12.616531+00:00
-- url     : https://prove2.me/submissions/242ca8fc-aeb8-4069-b888-7dedfa255d4f

import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Theorems.hex_e0.hex_f9.Thm_PositivityTheory_KReal_quadT_sub
import Theorems.hex_6f.hex_d9.Thm_PositivityTheory_KReal_low_low
import Theorems.hex_66.hex_88.Thm_PositivityTheory_KReal_low_rai
import Theorems.hex_34.hex_ad.Thm_PositivityTheory_KReal_omAct_eq
import Theorems.hex_4d.hex_e2.Thm_PositivityTheory_KReal_quadT_mul
import Theorems.hex_41.hex_d0.Thm_PositivityTheory_KReal_quartT_comm
import Theorems.hex_f8.hex_69.Thm_PositivityTheory_KReal_rai_rai


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (M N : Matrix (Ln p q r s) (Ln p q r s) ℂ) :
    omAct p q r s M * omAct p q r s N - omAct p q r s N * omAct p q r s M = omAct p q r s (M * N - N * M) := by
  have h1 := quadT_mul (raiB (p := p) (q := q) (r := r) (s := s)) lowB low_rai M N
  have h2 := quadT_mul (raiB (p := p) (q := q) (r := r) (s := s)) lowB low_rai N M
  have h3 := quartT_comm (raiB (p := p) (q := q) (r := r) (s := s)) lowB rai_rai low_low M N
  have ht : (∑ l, (M * N - N * M) l l * (1 / 2 : ℂ)) = 0 := by
    rw [← Finset.sum_mul]
    have : (∑ l, (M * N - N * M) l l) = (M * N - N * M).trace := rfl
    rw [this, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, zero_mul]
  rw [omAct_eq, omAct_eq, omAct_eq, ht, zero_smul, add_zero, quadT_sub]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, h2, h3, smul_add, smul_smul]
  rw [mul_comm (∑ l, M l l * (1 / 2 : ℂ))]
  abel
end PositivityTheory.KReal
