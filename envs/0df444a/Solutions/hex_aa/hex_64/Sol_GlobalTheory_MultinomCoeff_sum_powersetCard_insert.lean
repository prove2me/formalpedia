-- Prove2me | solution 1 for GlobalTheory.MultinomCoeff.sum_powersetCard_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:56.541132+00:00
-- url     : https://prove2.me/submissions/60db4a0f-a2ba-4841-9afb-19ecde93826c

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.MultinomCoeff
namespace GlobalTheory.MultinomCoeff
theorem _root_.solution {σ : Type} [DecidableEq σ] (A : Finset σ) (k : ℕ) (f : Finset σ → ℝ) :
    ∑ U ∈ A.powersetCard k, ∑ s ∈ A \ U, f (insert s U)
      = ((k:ℝ) + 1) * ∑ V ∈ A.powersetCard (k+1), f V := by
  have hR : ((k:ℝ) + 1) * ∑ V ∈ A.powersetCard (k+1), f V
      = ∑ V ∈ A.powersetCard (k+1), ∑ s ∈ V, f (insert s (V.erase s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hc := (Finset.mem_powersetCard.1 hV).2
    rw [Finset.sum_congr rfl fun s hs => by rw [Finset.insert_erase hs]]
    rw [Finset.sum_const, hc, nsmul_eq_mul]; push_cast; ring
  rw [hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    obtain ⟨⟨hU, hk⟩, hsA, hsU⟩ := h
    refine ⟨⟨Finset.insert_subset hsA hU, ?_⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hsU, hk]
  · rintro ⟨V, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    obtain ⟨⟨hV, hk⟩, hsV⟩ := h
    refine ⟨⟨(Finset.erase_subset _ _).trans hV, ?_⟩, hV hsV, Finset.notMem_erase _ _⟩
    rw [Finset.card_erase_of_mem hsV, hk]; rfl
  · rintro ⟨U, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨V, s⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨U, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
end GlobalTheory.MultinomCoeff
