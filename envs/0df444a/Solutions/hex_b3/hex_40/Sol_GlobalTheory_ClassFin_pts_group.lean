-- Prove2me | solution 1 for GlobalTheory.ClassFin.pts_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:22:28.476208+00:00
-- url     : https://prove2.me/submissions/befecec9-ac95-4c5a-9398-d1a24584ceb8

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPtsStatement
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroup
import Theorems.hex_67.hex_3b.Thm_GlobalTheory_ClassFin_ptsGroup_ev_adjugate
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ClassFin_ptsGroup_ev_det
import Theorems.hex_7b.hex_2f.Thm_GlobalTheory_ClassFin_ptsGroup_ev_one
import Theorems.hex_cf.hex_28.Thm_GlobalTheory_ClassFin_ptsGroup_ev_mul
import Theorems.hex_15.hex_90.Thm_P2M_GlobalTheory_T_aeval_sum_elim_eq_zero_of_mem_pts__fa980e0eb4b1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.ClassFin
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → ∀ (R : Type) [CommRing R] [Algebra ℚ R], (1 : Matrix ι ι R) ∈ pts Γ R ∧ (∀ x ∈ pts Γ R, ∀ y ∈ pts Γ R, x * y ∈ pts Γ R) ∧ (∀ x ∈ pts Γ R, x.adjugate ∈ pts Γ R) ∧ ∀ x ∈ pts Γ R, x.det = 1 := by
  intro ι _ _ Γ hΓ R _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    have h1 := hf 1 hΓ.one_mem
    rw [ptsGroup_ev_one] at h1 ⊢
    rw [(map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).1 h1, map_zero]
  · intro x hx y hy f hf
    rw [← ptsGroup_ev_mul]
    refine GlobalTheory.T.aeval_sum_elim_eq_zero_of_mem_pts' ι Γ hΓ.aut_mem _ ?_ R x hx y hy
    intro g hg h hh
    rw [ptsGroup_ev_mul]
    exact hf _ (hΓ.mul_mem g hg h hh)
  · intro x hx f hf
    rw [← ptsGroup_ev_adjugate]
    refine hx _ ?_
    intro g hg
    rw [ptsGroup_ev_adjugate]
    exact hf _ (hΓ.adj_mem g hg)
  · intro x hx
    rw [← sub_eq_zero, ← ptsGroup_ev_det]
    refine hx _ ?_
    intro g hg
    rw [ptsGroup_ev_det, hΓ.det_eq g hg, sub_self]
end GlobalTheory.ClassFin
