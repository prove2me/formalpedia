-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEuler.exists_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:42.87699+00:00
-- url     : https://prove2.me/submissions/80090de8-2b72-4e44-a838-730a79071866

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
import Theorems.hex_b0.hex_c1.Thm_GlobalTheory_CompanionTheory_RSEuler_od_mul
import Theorems.hex_3e.hex_a4.Thm_GlobalTheory_CompanionTheory_RSEuler_nm_apply
import Theorems.hex_6f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_hasSum_integral_finiteIdeleMeasure_of_invariant
import Theorems.hex_e4.hex_20.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteIdele_prod_local_mul
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Automorphic_GodementSection_mem_units_iff_ord_eq_zero
import Theorems.hex_51.hex_38.Thm_GroundTheory_Global_HeckeCharacter_exists_ordFinsupp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (adeleAt finUnitAt finUnitsAt intUnitsAtS intUnitsAt
  hasSum_integral_finiteIdeleMeasure_of_invariant integral_finiteIdele_prod_local_mul
  mem_units_iff_ord_eq_zero)
open scoped NumberField.AdeleRing ValuativeRel ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSEuler
theorem _root_.solution (hinj : Function.Injective pOf) (m : ℕ) :
    ∃ c : QQ, ∀ v, od c.out v = m.factorization (pOf v) := by
  obtain ⟨b, hb⟩ := HeckeCharacter.exists_ordFinsupp_eq (nm hinj m)
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (finiteIntegralUnits ℚ) b
  refine ⟨(b : QQ), fun v => ?_⟩
  rw [hw, od_mul w.2, ← nm_apply hinj]
  exact congrArg (fun f => f v) hb
end GlobalTheory.CompanionTheory.RSEuler
