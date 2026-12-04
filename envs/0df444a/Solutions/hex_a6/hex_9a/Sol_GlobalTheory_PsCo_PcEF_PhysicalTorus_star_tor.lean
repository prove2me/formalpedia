-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.PhysicalTorus.star_tor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:13:08.667002+00:00
-- url     : https://prove2.me/submissions/c43b53db-92fe-4b44-a316-2ca136216eae

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
import Theorems.hex_8d.hex_84.Thm_GlobalTheory_PsCo_PcEF_PhysicalTorus_norm_tor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PhysicalTorus
variable {n : ℕ}
theorem solution (θ : Fin n → ℝ) (a : Fin n) : star (tor θ a) = (tor θ a)⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_tor]
  simp
