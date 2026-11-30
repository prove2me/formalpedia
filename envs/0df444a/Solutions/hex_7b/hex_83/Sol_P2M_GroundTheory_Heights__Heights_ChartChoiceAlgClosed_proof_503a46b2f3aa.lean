-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartChoiceAlgClosed_proof_503a46b2f3aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T04:53:02.761588+00:00
-- url     : https://prove2.me/submissions/d7fd7325-72cb-4a19-a932-b9db0556fc7a

import Mathlib
import Definitions.hex_59.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartChoiceAlgClosed
import Definitions.hex_ce.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartChoiceAlgClosed
import Theorems.hex_ad.hex_31.Thm_P2M_GroundTheory_Heights__Heights_ChartChoiceAlgClosed_isChowForm_iff_span_f3a487a9f041
import Theorems.hex_a4.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ChartChoiceAlgClosed_joinFirst_splitFirst_dce0e5f29f44
import Theorems.hex_20.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_ChartChoiceAlgClosed_joinFirst_C_022163f76528
import Theorems.hex_e9.hex_14.Thm_P2M_GroundTheory_Heights__Heights_ChartChoiceAlgClosed_specFirst_rename_shiftVar_f3b2f9ee6aab
import Theorems.hex_eb.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ChartChoiceAlgClosed_specFirst_zero_of_isMultiHomog_24c58bee1b93
import Theorems.hex_9e.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_ChartChoiceAlgClosed_eval_map_splitFirst_2e15af932b36

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open ChartChoiceAlgClosed
namespace GroundTheory.Heights₂.Heights
namespace ChartChoiceAlgClosed
theorem _root_.solution (h₁ : IncIdealPrime.Statement) (h₂ : ChowFormMultiHomog.Statement) :
    ChartChoiceAlgClosed.Statement := by
  intro F _ _ n e I f q hI hf hq
  classical
  obtain ⟨hf0, hspan⟩ := isChowForm_iff_span.mp hf
  have hfp : Prime f := by
    have := h₁ F n (e + 1) I hI.isPrime hI.isRelevant
    rw [hspan] at this
    exact (Ideal.span_singleton_prime hf0).mp this
  obtain ⟨δ, hδ, hhom⟩ := h₂ F n (e + 1) I f hI hf

  have hndvd : ¬ rename (shiftVar e n) q ∣ f := by
    rintro ⟨g, hg⟩
    rcases hfp.2.2 (rename (shiftVar e n) q) g (hg ▸ dvd_refl f) with ⟨h, hh⟩ | ⟨h, hh⟩
    · have := congrArg (fun p => specFirst p 0) hh
      rw [specFirst_rename_shiftVar] at this
      unfold specFirst at this
      rw [map_mul] at this
      have h0 : specFirst f 0 = 0 := specFirst_zero_of_isMultiHomog hδ hhom
      unfold specFirst at h0
      rw [h0, zero_mul] at this
      exact hq.ne_zero this
    · have hunit : IsUnit (rename (shiftVar e n) q) := by
        refine isUnit_iff_exists_inv.mpr ⟨h, ?_⟩
        apply mul_left_cancel₀ hf0
        calc f * (rename (shiftVar e n) q * h) = rename (shiftVar e n) q * (f * h) := by ring
          _ = f * 1 := by rw [← hh, ← hg, mul_one]
      have := hunit.map (bind₁ (specFirstVar (0 : Fin n → F)))
      have h' : bind₁ (specFirstVar (0 : Fin n → F)) (rename (shiftVar e n) q) = q :=
        specFirst_rename_shiftVar q
      rw [h'] at this
      exact hq.not_isUnit this
  set J : Ideal (MvPolynomial (Fin e × Fin n) F) := Ideal.span {q} with hJ
  have : J.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  set P := map (Ideal.Quotient.mk J) (splitFirst F e n f) with hP
  have hP0 : P ≠ 0 := by
    intro h0
    have hmem : splitFirst F e n f ∈ RingHom.ker (map (σ := Fin n) (Ideal.Quotient.mk J)) := by
      rw [RingHom.mem_ker]; exact h0
    rw [MvPolynomial.ker_map, Ideal.mk_ker, hJ, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton] at hmem
    apply hndvd
    have := map_dvd (joinFirst F e n) hmem
    rwa [joinFirst_splitFirst, joinFirst_C] at this

  let g : ℕ ↪ F := Infinite.natEmbedding F
  have hinj : Function.Injective fun k : ℕ => Ideal.Quotient.mk J (C (g k)) := by
    intro a b hab
    apply g.injective
    apply (algebraMap F (MvPolynomial (Fin e × Fin n) F ⧸ J)).injective
    exact hab
  by_contra hall
  push Not at hall
  apply hP0
  refine eq_zero_of_eval_zero_at_prod_finset P
    (fun _ => (Finset.range (P.totalDegree + 1)).image (fun k : ℕ => Ideal.Quotient.mk J (C (g k))))
    (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree P i)
  · choose k _ hk using fun i => Finset.mem_image.mp (hx i)
    have hx' : x = fun m => Ideal.Quotient.mk J (C ((fun m => g (k m)) m)) := by
      funext m
      rw [← hk m]
    rw [hx', hP, eval_map_splitFirst]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hall _))
end ChartChoiceAlgClosed
end GroundTheory.Heights₂.Heights
