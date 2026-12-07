-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEuler.Gf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:08:37.834493+00:00
-- url     : https://prove2.me/submissions/671c86bf-3d12-4275-82fa-72a1d8c97df2

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
import Theorems.hex_af.hex_f3.Thm_GlobalTheory_CompanionTheory_RSEuler_od_eq_ord
import Theorems.hex_28.hex_27.Thm_GlobalTheory_CompanionTheory_RSEuler_od_unit
import Theorems.hex_6f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_hasSum_integral_finiteIdeleMeasure_of_invariant
import Theorems.hex_e4.hex_20.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteIdele_prod_local_mul
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Automorphic_GodementSection_mem_units_iff_ord_eq_zero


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
theorem _root_.solution {S : Finset Pl} {G : ∀ v : Pl, (Qv v)ˣ → ℂ} {σ : ℝ} (hG : Gd S G σ) (b : Afˣ)
    {w : Afˣ} (hw : w ∈ finiteIntegralUnits ℚ) : Gf S G (b * w) = Gf S G b := by
  refine finprod_congr fun v => ?_
  have e : lf v.1 (b * w) = lf v.1 b * lf v.1 w := map_mul _ _ _
  rw [e]
  exact (hG v.1 v.2).1 _ _ (by rw [← od_eq_ord]; exact od_unit hw v.1)
end GlobalTheory.CompanionTheory.RSEuler
