-- Prove2me | solution 1 for RSSD.RLN.V_lc
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:11.210421+00:00
-- url     : https://prove2.me/submissions/08e98488-3fa7-4b72-ac95-76f2d884a2cc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
import Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
import Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_5b.hex_8d.Thm_RoughSurfaceScattering_helmholtz_descent_harmonic
import Theorems.hex_a1.hex_11.Thm_RoughSurfaceScattering_harmonic_gradient_estimate_C_R3
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_31.hex_cf.Thm_RoughSurfaceScattering_uprc_rep_every_height
import Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation
import Theorems.hex_53.hex_e2.Thm_RoughSurfaceScattering_helmholtz_gradient_estimate
import Theorems.hex_ed.hex_14.Thm_RoughSurfaceScattering_dirichlet_slab_bound
import Definitions.hex_6d.hex_71.Def_RSSD_core
import Theorems.hex_91.hex_c9.Thm_RSSD_RLN_V_cd

namespace RSSD







section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2R

attribute [local instance] instBS2R

namespace RLM












lemma line_cont' (h : ℝ) : Continuous fun t : ℝ => (pt t h : R2) := by
  have : (fun t : ℝ => (pt t h : R2)) = fun t => t • pt 1 0 + h • pt 0 1 := by
    funext t; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop











end RLM

end

























section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN






lemma V_lc (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 L : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (hL : hi < L)
    (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc) :
    Continuous (fun t : ℝ => V k c0 f c (pt t L)) ∧
    ∀ e : R2, Continuous (fun t : ℝ => fderiv ℝ (V k c0 f c) (pt t L) e) := by
  set U : Set R2 := {x | (hi + L) / 2 < x 1 ∧ x 1 < L + 1}
  have hU : IsOpen U := (isOpen_lt continuous_const (by fun_prop : Continuous fun y : R2 => y 1)).inter
    (isOpen_lt (by fun_prop : Continuous fun y : R2 => y 1) continuous_const)
  have hv := V_cd k hk f hf lo hi c0 ((hi + L) / 2) (L + 1) hlo hhi hc0 (by linarith) c hc Mc hMc
  have hline : ∀ t : ℝ, pt t L ∈ U := fun t => by
    refine ⟨?_, ?_⟩ <;> simp [pt] <;> linarith
  refine ⟨hv.continuousOn.comp_continuous (RLM.line_cont' L) hline, fun e => ?_⟩
  exact ((hv.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous
    (RLM.line_cont' L) hline).clm_apply continuous_const



end RLN

end











end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLN.V_lc := @RSSD.RLN.V_lc
