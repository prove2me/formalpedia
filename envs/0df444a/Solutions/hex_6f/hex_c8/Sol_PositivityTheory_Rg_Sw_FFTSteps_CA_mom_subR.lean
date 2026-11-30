-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.mom_subR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:55:21.863539+00:00
-- url     : https://prove2.me/submissions/6b629c1e-7f74-474e-a340-9e2119231fb9

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_27.hex_11.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_subR
import Theorems.hex_aa.hex_16.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_gs_act
import Theorems.hex_42.hex_64.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mp_act
import Theorems.hex_02.hex_bd.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_continuous_evX
import Theorems.hex_c7.hex_aa.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_continuous_gs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution {c : ℝ} (u : Matrix (Fin m) (Fin m) ℂ) (hu : uᴴ * u = 1) (P : PX m n) :
    mom c (subR u P) = mom c P := by
  unfold mom
  simp_rw [evX_subR]
  have h : (fun x => evX P (act u x) * gs c x) = fun x => (fun y => evX P y * gs c y) (act u x) := by
    funext x; simp only; rw [gs_act c u hu]
  rw [h, ← integral_map (f := fun y => evX P y * gs c y) (mp_act u hu).measurable.aemeasurable
    ((continuous_evX P).mul (continuous_gs c)).aestronglyMeasurable, (mp_act u hu).map_eq]
end PositivityTheory.Rg.Sw.FFTSteps.CA
