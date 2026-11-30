-- Prove2me | solution 1 for eqOn_of_ode_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:48:26.912781+00:00
-- url     : https://prove2.me/submissions/1c0bd8d7-61ce-41e9-bc53-d5af3c3c6e63

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
omit [CompleteSpace 𝔸]
theorem _root_.solution {v : ℝ → 𝔸 → 𝔸} {K : NNReal} {b : ℝ}
    (hv : ∀ t ∈ Icc 0 b, LipschitzWith K (v t)) {W V : ℝ → 𝔸}
    (hW : ∀ t ∈ Icc 0 b, HasDerivWithinAt W (v t (W t)) (Icc 0 b) t)
    (hV : ∀ t ∈ Icc 0 b, HasDerivWithinAt V (v t (V t)) (Icc 0 b) t) (h0 : W 0 = V 0) :
    EqOn W V (Icc 0 b) := by
  have hmem : ∀ t ∈ Ico 0 b, Icc 0 b ∈ 𝓝[Ici t] t := fun t ht =>
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (K := K)
    (fun t ht => (hv t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (hW t ht).continuousWithinAt)
    (fun t ht => (hW t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem t ht))
    (fun _ _ => mem_univ _)
    (fun t ht => (hV t ht).continuousWithinAt)
    (fun t ht => (hV t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem t ht))
    (fun _ _ => mem_univ _) h0
