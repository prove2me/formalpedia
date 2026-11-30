-- Prove2me | solution 1 for GlobalTheory.integrableOn_strN_heatKernel_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:20:22.640134+00:00
-- url     : https://prove2.me/submissions/c9ea22ff-4a43-4e72-9e73-92b0e8789042

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomain
import Definitions.hex_24.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelTraceIntegrable
import Theorems.hex_02.hex_b7.Thm_GlobalTheory_integrableOn_periodic_of_isLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g m : ℕ} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ} (β : Fin m → E) (b : E) (u : ℝ) (D : Set (Fl g)), IsLat M → IsAddFundamentalDomain M D volume → ∀ (K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (m + m + g) →L[ℂ] Ext (m + m + g)), IsHeatKernel τ M j h β b u D K → IntegrableOn (fun x => strN (K 1 (per (τ b) x) (per (τ b) x))) D := by
  intro E _ _ g m τ M j h β b u D hM hD K hK
  obtain ⟨hc, hp, -, -⟩ := hK
  have hper : Continuous (per (τ b)) := by
    unfold per
    refine Continuous.add ?_ (by fun_prop)
    exact Continuous.matrix_vecMul (by fun_prop) continuous_const
  have hadd : ∀ x l : Fl g, per (τ b) (x + l) = per (τ b) x + per (τ b) l := by
    intro x l
    funext i
    simp only [per, Matrix.vecMul, dotProduct, Pi.add_apply, Complex.ofReal_add, add_mul,
      Finset.sum_add_distrib]
    ring
  have hKc : Continuous fun x : Fl g => K 1 (per (τ b) x) (per (τ b) x) :=
    hc.continuousOn.comp_continuous
      (f := fun x : Fl g => ((1 : ℝ), per (τ b) x, per (τ b) x))
      (continuous_const.prodMk (hper.prodMk hper))
      (fun x => ⟨(one_pos : (0 : ℝ) < 1), mem_univ _⟩)
  refine GlobalTheory.integrableOn_periodic_of_isLat M hM D hD _ ?_ ?_
  · refine continuous_pi fun S => ?_
    unfold strN
    refine continuous_finsetSum _ fun I _ => continuous_const.mul ?_
    exact (continuous_apply _).comp (hKc.clm_apply continuous_const)
  · intro l hl x
    rw [hadd, (hp 1 one_pos l hl (per (τ b) x) (per (τ b) x + per (τ b) l)).1,
      (hp 1 one_pos l hl (per (τ b) x) (per (τ b) x)).2]
end GlobalTheory
