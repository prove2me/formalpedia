-- Prove2me | solution 1 for GlobalTheory.InterpClose.one_le_inv_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:23:34.334889+00:00
-- url     : https://prove2.me/submissions/c5961294-27dc-43c1-95fe-32c62c6d0506

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_9e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparableStatement
import Definitions.hex_4d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidefStatement
import Definitions.hex_d9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialApproximation
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.GradedNorm
open scoped ComplexOrder
open GlobalTheory GlobalTheory.InterpClose
variable {D : D7} {O : Setup D} {x : ToroidalCompactificationData O.s} {P : PolOf x O.Φ}
namespace GlobalTheory.InterpClose
theorem _root_.solution {R : ℝ} (hR : 2 ≤ R) : 1 ≤ (1 - R⁻¹)⁻¹ := by
  have h1 : 0 < 1 - R⁻¹ := by
    have : R⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hR
    linarith
  have h2 : 1 - R⁻¹ ≤ 1 := by have := inv_nonneg.2 (show (0:ℝ) ≤ R by linarith); linarith
  exact one_le_inv₀ h1 |>.2 h2
end GlobalTheory.InterpClose
