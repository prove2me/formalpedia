-- Prove2me | solution 1 for PositivityTheory.KReal.supp_gen_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:08:10.801723+00:00
-- url     : https://prove2.me/submissions/3e9f1a25-c50e-40b3-81c6-22def55c34f6

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_93.hex_a9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSupp
import Theorems.hex_b9.hex_38.Thm_PositivityTheory_KReal_supp_gen_pos
import Theorems.hex_de.hex_23.Thm_PI_FJMP_gR_swap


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
variable {σ κ : Type} [Fintype κ]
namespace PositivityTheory.KReal
theorem _root_.solution {N : ℕ} (pos : κ → Bool) (ρ : Fin N → κ) (hρ : ∀ c, pos c = false ↔ ∃ i, ρ i = c)
    (hρi : Function.Injective ρ) (u : Fin N → κ → σ) (v : κ → σ)
    (hu : Function.Injective (fun x : Fin N × Fin N => u x.1 (ρ x.2)))
    (huv : ∀ j c c', u j c ≠ v c') (hv : Function.Injective v) (P : MvPolynomial σ ℂ) (hP : P ≠ 0)
    (hR : ∀ j, PI.FJMP.gR v (u j) pos P = 0) : ∃ e ∈ P.support, 0 ≤ PI.FJMP.sw e v pos := by
  have hR' : ∀ j, PI.FJMP.gR (u j) v (fun c => !pos c) P = 0 := by
    intro j
    have h := PI.FJMP.gR_swap (u j) v (fun c => !pos c) P
    simp only [Bool.not_not] at h
    rw [hR j] at h
    exact neg_eq_zero.mp h.symm
  obtain ⟨e, he, hsw⟩ := supp_gen_pos (fun c => !pos c) ρ
    (by intro c; rw [← hρ c]; simp) hρi u v hu huv hv P hP hR'
  refine ⟨e, he, ?_⟩
  have hneg : PI.FJMP.sw e v (fun c => !pos c) = - PI.FJMP.sw e v pos := by
    unfold PI.FJMP.sw
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rcases Bool.eq_false_or_eq_true (pos c) with hc | hc <;> simp [hc]
  omega
end PositivityTheory.KReal
