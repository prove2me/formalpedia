-- Prove2me | solution 1 for pairFun_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:00.583342+00:00
-- url     : https://prove2.me/submissions/a219d472-eb08-4788-bf3f-08a5ca7eafaf

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_fc.Thm_rankOne_apply
public import Theorems.hex_ef.hex_57.Thm_pairFun_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {n : ℕ} (u v : Fin n → L2N) (ω : Fin n → ℂ) (a : L2N) :
    pairFun u v ω (rankOne a) = ∑ i, ω i * (⟪u i, a⟫_ℂ * ⟪a, v i⟫_ℂ) := by
  rw [pairFun_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rankOne_apply, inner_smul_right, mul_comm ⟪a, v i⟫_ℂ]
