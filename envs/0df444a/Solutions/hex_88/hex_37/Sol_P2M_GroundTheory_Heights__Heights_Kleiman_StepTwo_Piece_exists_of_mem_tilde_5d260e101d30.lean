-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_of_mem_tilde_5d260e101d30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:46:31.654084+00:00
-- url     : https://prove2.me/submissions/5bbf35dd-b696-4aca-8c8c-faf1468ee50b

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
omit [IsScalarTower S Ω E]
namespace GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
theorem _root_.solution (M : FinGradedSub (S := S) (x := x) E) (I : Chart x) {c : ℤ} {y : E}
    (hy : y ∈ M.tilde c I) : ∃ (t : Poly S N) (d : ℕ), t ∈ monos I.1 ∧ t.IsHomogeneous d ∧
      ∃ n ∈ M.piece (d + c), y = (aeval x t)⁻¹ • n := by
  unfold FinGradedSub.tilde at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, s, a, e, hs, hse, hm, hae, rfl⟩ := hy
    exact ⟨s, e, hs, hse, m, by rwa [show (e : ℤ) + c = a by omega], rfl⟩
  | zero => exact ⟨1, 0, one_mem _, isHomogeneous_one _ _, 0, Submodule.zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨t, d, ht, htd, n, hn, rfl⟩ := hy
    obtain ⟨t', d', ht', htd', n', hn', rfl⟩ := hz
    have h0 := eval_ne_zero_of_mem_monos I ht
    have h0' := eval_ne_zero_of_mem_monos I ht'
    refine ⟨t * t', d + d', mul_mem ht ht', htd.mul htd', aeval x t' • n + aeval x t • n', ?_, ?_⟩
    · have h1 := M.smul_mem d' (d + c) t' n htd' hn
      have h2 := M.smul_mem d (d' + c) t n' htd hn'
      refine add_mem ?_ ?_
      · convert h1 using 2; push_cast; ring
      · convert h2 using 2; push_cast; ring
    · rw [smul_add, smul_smul, smul_smul, map_mul]
      congr 2
      · field_simp
      · field_simp
  | smul a y _ hy =>
    obtain ⟨t, d, ht, htd, n, hn, rfl⟩ := hy
    obtain ⟨f, s, e, hs, hf, hse, ha⟩ := a.2
    have h0 := eval_ne_zero_of_mem_monos I ht
    have hs0 := eval_ne_zero_of_mem_monos I hs
    refine ⟨s * t, e + d, mul_mem hs ht, hse.mul htd, aeval x f • n, ?_, ?_⟩
    · convert M.smul_mem e (d + c) f n hf hn using 2; push_cast; ring
    · change (a : Ω) • ((aeval x t)⁻¹ • n) = _
      rw [ha, smul_smul, smul_smul, map_mul]
      congr 1
      field_simp
end GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
