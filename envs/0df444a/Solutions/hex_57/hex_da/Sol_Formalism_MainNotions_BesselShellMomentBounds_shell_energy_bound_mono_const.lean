-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_energy_bound_mono_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:34.366053+00:00
-- url     : https://prove2.me/submissions/81d7301e-8024-4bb6-ac34-16007f57a4a2

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_b8.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_sizes
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq C1 C1' : ℝ) (hCg : 1 ≤ Cg) (h0 : 0 ≤ C1) (h : C1 ≤ C1')
    (hb : ShellEnergyBound D Ch Cg Cq C1) : ShellEnergyBound D Ch Cg Cq C1' := by
  intro L lam0 ka b bv Bf μG μS νq P w j hH hl q a ha
  refine (hb L lam0 ka b bv Bf μG μS νq P w j hH hl q a ha).trans ?_
  obtain ⟨hn2, hnb, hbvb, hka, -, -⟩ := sizes D Ch Cg hCg L lam0 ka b bv hH.1 hH.2.1 hH.2.2.1
  apply ENNReal.ofReal_le_ofReal
  have hn0 : (0:ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
  have hbj : (0:ℝ) ≤ b + j + q := by
    have := Nat.cast_nonneg (α := ℝ) j
    have := Nat.cast_nonneg (α := ℝ) q
    linarith
  apply pow_le_pow_left₀
  · exact div_nonneg (mul_nonneg (mul_nonneg h0 hn0) hbj) hka.le
  · apply div_le_div_of_nonneg_right _ hka.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hn0) hbj
end Formalism.MainNotions.BesselShellMomentBounds
