-- Prove2me | solution 1 for GlobalTheory.LabelledDirections.ge_zero_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:53:53.498888+00:00
-- url     : https://prove2.me/submissions/5dae9fbc-afa5-4c6e-9a62-59d6641dbcd1

import Mathlib
import Definitions.hex_d4.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_HostTraceIdentity
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_d6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EigenvectorMemSpanBlockOfBasis
import Definitions.hex_7b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SaturatedBlocksSummand
import Definitions.hex_7d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_VVAlgebraMapNonnegDvr
import Definitions.hex_97.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GeZeroOfIsIntegral
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj Formalism.L2.FormalSeriesBounds NumberField
open GlobalTheory GlobalTheory.LabelledDirections
namespace GlobalTheory.LabelledDirections
theorem _root_.solution {C : Type} [Field C] (V : VF C) {x : C} (hx : IsIntegral ℤ x) : V.Ge 0 x := by
  let A : ValuationSubring C :=
    { VF.RR V with
      mem_or_inv_mem' := by
        intro z
        by_cases hz : z = 0
        · left; rw [hz]; exact VF.Ge.zero 0
        · by_contra hc
          push Not at hc
          obtain ⟨h1, h2⟩ := hc
          have h1' : V.v z < 0 := lt_of_not_ge h1
          have h2' : V.v z⁻¹ < 0 := lt_of_not_ge h2
          have h3 : V.v (z * z⁻¹) = 0 := by rw [mul_inv_cancel₀ hz]; simp
          rw [V.v.map_mul] at h3
          have h4 : V.v z + V.v z⁻¹ ≤ V.v z + 0 := add_le_add le_rfl h2'.le
          rw [h3, add_zero] at h4
          exact absurd h1' (not_lt.2 h4) }
  have h : IsIntegral A x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (K := C) h
  rw [← hy]
  exact y.2
end GlobalTheory.LabelledDirections
