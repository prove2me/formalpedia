-- Prove2me | solution 1 for Formalism.L2.DIV.dualPoly_dualPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:17:23.057875+00:00
-- url     : https://prove2.me/submissions/7c2ab47f-1433-4f94-9dc4-24f603bf2298

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_39.hex_e9.Thm_Formalism_L2_DIV_coeff_dualPoly_of_le
import Theorems.hex_88.hex_18.Thm_Formalism_L2_DIV_coeff_dualPoly_of_lt
import Theorems.hex_6c.hex_73.Thm_Formalism_L2_DIV_ne_zero_of_coeff_zero
import Theorems.hex_d5.hex_9f.Thm_Formalism_L2_DIV_coeff_dualPoly_top
import Theorems.hex_8e.hex_05.Thm_Formalism_L2_DIV_natDegree_dualPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open CyclotomicLifting
open CyclotomicLifting
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K]
namespace Formalism.L2.DIV
theorem _root_.solution {s : K} (hs : s ≠ 0) (R : K[X]) (h0 : R.coeff 0 = 1) :
    dualPoly s (dualPoly s R) = R := by
  have hR := ne_zero_of_coeff_zero h0
  have hlc : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hR
  have hN := natDegree_dualPoly hs R h0
  have hlcD : (dualPoly s R).leadingCoeff = R.leadingCoeff⁻¹ * s ^ R.natDegree := by
    show (dualPoly s R).coeff (dualPoly s R).natDegree = _
    rw [hN]
    exact coeff_dualPoly_top R h0
  ext i
  rcases Nat.lt_or_ge R.natDegree i with hi | hi
  · have hi' : (dualPoly s R).natDegree < i := by rw [hN]; exact hi
    rw [coeff_dualPoly_of_lt s (dualPoly s R) hi', coeff_eq_zero_of_natDegree_lt hi]
  · have hi' : i ≤ (dualPoly s R).natDegree := by rw [hN]; exact hi
    rw [coeff_dualPoly_of_le s (dualPoly s R) hi', hN,
      coeff_dualPoly_of_le s R (Nat.sub_le _ _), Nat.sub_sub_self hi, hlcD]
    have e : s ^ R.natDegree = s ^ (R.natDegree - i) * s ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [e]
    have ha : s ^ (R.natDegree - i) ≠ 0 := pow_ne_zero _ hs
    have hb : s ^ i ≠ 0 := pow_ne_zero _ hs
    calc _ = (R.leadingCoeff * R.leadingCoeff⁻¹) * (s ^ (R.natDegree - i) * (s ^ (R.natDegree - i))⁻¹) *
          (s ^ i * (s ^ i)⁻¹) * R.coeff i := by rw [mul_inv, inv_inv]; ring
      _ = R.coeff i := by rw [mul_inv_cancel₀ hlc, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]; ring
end Formalism.L2.DIV
