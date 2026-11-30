-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.mem_afC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:30:10.608124+00:00
-- url     : https://prove2.me/submissions/af1408e3-270b-4d1e-90c8-2a25de2debd6

import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_b2.hex_d1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BaseFormAnisotropicOrthogonalSingle
import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Theorems.hex_f2.hex_6a.Thm_Formalism_L2_Fam_ThC_sm_smul
import Theorems.hex_bf.hex_1b.Thm_Formalism_L2_Theta_isAutFunSm_const
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (h : SmAdd D) {V : HSp D} {φ : GA D V → ℂ} : φ ∈ afC D V ↔ IsAutFunSm (th0 D) V φ := by
  refine ⟨fun hφ => ?_, fun hφ => Submodule.subset_span hφ⟩
  induction hφ using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isAutFunSm_const _ V 0
  | add x y _ _ hx hy => exact h V x y hx hy
  | smul c x _ hx => exact sm_smul _ V c x hx
end Formalism.L2.Fam.ThC
