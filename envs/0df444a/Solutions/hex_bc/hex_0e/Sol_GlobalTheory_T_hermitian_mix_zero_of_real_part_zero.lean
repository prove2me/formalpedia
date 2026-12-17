-- Prove2me | solution 1 for GlobalTheory.T.hermitian_mix_zero_of_real_part_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:44:07.493486+00:00
-- url     : https://prove2.me/submissions/f3a217e4-a2a8-4ed7-9b6f-ec04c8044a7d

import Mathlib
import Definitions.hex_79.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMixZeroOfRealPartZero
import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_b2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMixZeroOfRealPartZeroStatement
import Theorems.hex_52.hex_a6.Thm_GlobalTheory_MixDens_mix_eq_zero_of_re_form_eq_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (A M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ), A.IsHermitian → (∀ ξ : V (d + 1), (∑ j, ∑ l, ξ j * M j l * starRingEnd ℂ (ξ l)).re = 0) → mix d A M = 0 := by
  first | exact @GlobalTheory.MixDens.mix_eq_zero_of_re_form_eq_zero | exact GlobalTheory.MixDens.mix_eq_zero_of_re_form_eq_zero | (intros; apply GlobalTheory.MixDens.mix_eq_zero_of_re_form_eq_zero <;> assumption)
end _root_.GlobalTheory.T
