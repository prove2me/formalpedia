-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.maxCompactPolynomial_blockTimesConjDetPower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:55:00.624644+00:00
-- url     : https://prove2.me/submissions/c4c1b21b-6c3e-4adc-82f2-947a627d93ec

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower
import Theorems.hex_3b.hex_ad.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_adj_bM
import Theorems.hex_0a.hex_5b.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_conj_det_mul
import Theorems.hex_01.hex_25.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_dB_mem
import Theorems.hex_64.hex_d0.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_ev_dB
import Theorems.hex_91.hex_e9.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_ev_detbP
import Theorems.hex_9a.hex_54.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_ev_inl
import Theorems.hex_53.hex_5d.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_ev_inr
import Theorems.hex_1a.hex_72.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_map_bM
import Theorems.hex_68.hex_a6.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_star_entry
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
section
noncomputable section
open MvPolynomial Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev blockAlg detbP)
open scoped ComplexConjugate
namespace GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
variable {n : ℕ}
lemma good (ε : Fin n → Bool) (P : Poly n) : Good ε P := by
  refine MvPolynomial.induction_on P ?_ ?_ ?_
  · intro a
    refine ⟨0, C a, ?_, fun k _ => by simp⟩
    simpa [MvPolynomial.algebraMap_eq] using (blockAlg ε).algebraMap_mem a
  · rintro p q ⟨M1, Q1, h1, e1⟩ ⟨M2, Q2, h2, e2⟩
    refine ⟨M1 + M2, Q1 * dB ε ^ M2 + Q2 * dB ε ^ M1, ?_, fun k hk => ?_⟩
    · exact add_mem (mul_mem h1 (pow_mem (dB_mem ε) _)) (mul_mem h2 (pow_mem (dB_mem ε) _))
    · have hc : ∀ m : ℕ, conj k.det ^ m * k.det ^ m = 1 := fun m => by
        rw [← mul_pow, conj_det_mul hk, one_pow]
      rw [map_add, e1 k hk, e2 k hk]
      simp only [map_mul, map_pow, map_add, ev_detbP, ev_dB hk]
      rw [pow_add]
      linear_combination (-(conj k.det ^ M1 * ev k Q1)) * hc M2 + (-(conj k.det ^ M2 * ev k Q2)) * hc M1
  · rintro p i ⟨M, Q, hQ, e⟩
    rcases i with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨M, Q * ((bM ε a b : blockAlg ε) : Poly n), mul_mem hQ (bM ε a b).2, fun k hk => ?_⟩
      have h : ev k ((bM ε a b : blockAlg ε) : Poly n) = k a b := by
        have := congrFun (congrFun (map_bM hk) a) b
        rw [Matrix.map_apply] at this
        exact this
      rw [map_mul, e k hk, ev_inl]
      simp only [map_mul, h]
      ring
    · refine ⟨M + 1, Q * (((bM ε).adjugate b a : blockAlg ε) : Poly n),
        mul_mem hQ ((bM ε).adjugate b a).2, fun k hk => ?_⟩
      have h : ev k (((bM ε).adjugate b a : blockAlg ε) : Poly n) = k.adjugate b a := adj_bM hk b a
      rw [map_mul, e k hk, ev_inr, star_entry hk]
      simp only [map_mul, map_pow, h, ev_detbP]
      ring
end GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
end
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev blockAlg detbP)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
theorem solution : BlockForm := by
  intro n ε P
  exact BlockEvaluationOffDiagonal.good ε P
