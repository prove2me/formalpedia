-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.exceptional_ideal_le_span_pos_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:52:20.492296+00:00
-- url     : https://prove2.me/submissions/937ca470-603a-4c64-9ec4-103e683c5c5e

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Theorems.hex_7d.hex_90.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_single_mul_mem_span_tdeg_pos
import Theorems.hex_19.hex_dd.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_tdeg_oneE_inr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution : ∀ {K : Type} [Field K] {n d : ℕ} (S : Finset (Fin d)) (x : R0 K n d S),
    x ∈ I0 n K S → x ∈ Submodule.span K {y : R0 K n d S |
      ∃ (g : Gam n d) (hg : g ∈ (cone S : AddSubmonoid (Gam n d))), 1 ≤ tdeg g ∧ y = mon K g hg} := by
  intro K _ n d S x hx
  unfold I0 Ideal.span at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, _, rfl⟩ := hy
    exact Submodule.subset_span ⟨_, _, by rw [tdeg_oneE_inr], rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul]
    induction c using AddMonoidAlgebra.induction_linear with
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add f g hf hg => rw [add_mul]; exact Submodule.add_mem _ hf hg
    | single m a => exact single_mul_mem_span_tdeg_pos S m a x hx
end GlobalTheory.CompanionTheory.SurjectionOntoH4
