-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_finite_zeros_on_line_f573115867e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:10.168819+00:00
-- url     : https://prove2.me/submissions/c2773163-4b2b-4608-965a-934d38f29021

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
theorem _root_.solution {n : ℕ} (De : MvPolynomial (Fin n) ℂ)
    (h0 : MvPolynomial.eval 0 De ≠ 0) (v : Fin n → ℂ) :
    {t : ℂ | MvPolynomial.eval (t • v) De = 0}.Finite := by
  have hP : ∀ (p : MvPolynomial (Fin n) ℂ) (t : ℂ),
      (MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X) p).eval t =
        MvPolynomial.eval (t • v) p := by
    intro p t
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, map_mul, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]
      ring
  set P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X) De
  have hP0 : P ≠ 0 := by
    intro h
    apply h0
    have h1 := hP De 0
    rw [zero_smul] at h1
    rw [← h1]
    show Polynomial.eval 0 P = 0
    rw [h, Polynomial.eval_zero]
  refine (Polynomial.finite_setOfPred_isRoot hP0).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, P, hP]
  exact ht
end GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
