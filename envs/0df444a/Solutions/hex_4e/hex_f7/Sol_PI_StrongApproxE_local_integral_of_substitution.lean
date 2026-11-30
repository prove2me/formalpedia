-- Prove2me | solution 1 for PI.StrongApproxE.local_integral_of_substitution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:03.591164+00:00
-- url     : https://prove2.me/submissions/7b10e8ce-0724-4165-97a1-d76a1954d806

import Mathlib
import Definitions.hex_e2.hex_2d.Def_Formalism_PeriodIntegrals_StrongApproxE
import Definitions.hex_f5.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocSmall
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocalIntegralOfSubstitution
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open PI PI.StrongApproxE
open Formalism.MainNotions.S.Loc
namespace PI.StrongApproxE
theorem _root_.solution : LocInt := by
  intro F E _ _ _ _ _ sig p L z e hz he
  have := L.lf
  have h1 : L.ιF z ≤ᵥ L.ιF 1 := (L.val z 1).mpr (by simpa using hz)
  have hzO : L.ιF z ∈ 𝒪[L.Fp] := by
    rw [Valuation.mem_integer_iff]
    have := (Valuation.Compatible.vle_iff_le (v := valuation L.Fp) _ _).mp h1
    simpa using this
  have hE : IsIntegral 𝒪[L.Fp] (L.ιE e) := (map_isIntegral_int L.ιE he).tower_top
  have hA : IsIntegral 𝒪[L.Fp] (algebraMap L.Fp L.Ep (L.ιF z)) := by
    have := isIntegral_algebraMap (R := 𝒪[L.Fp]) (A := L.Ep) (x := ⟨L.ιF z, hzO⟩)
    exact this
  rw [Algebra.smul_def]
  exact L.O.mul_mem ((L.O_def _).mpr hA) ((L.O_def _).mpr hE)
end PI.StrongApproxE
