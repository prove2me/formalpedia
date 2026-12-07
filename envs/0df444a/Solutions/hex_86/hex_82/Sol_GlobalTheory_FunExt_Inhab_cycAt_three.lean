-- Prove2me | solution 1 for GlobalTheory.FunExt.Inhab.cycAt_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:37.189053+00:00
-- url     : https://prove2.me/submissions/e1c2876d-e495-4996-8965-990aea97112d

import Mathlib
import Definitions.hex_f1.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsOrbitProd
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardPrimesOverThreeZ
import Theorems.hex_9a.hex_a6.Thm_GlobalTheory_FunExt_Inhab_finrank_QI
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_FunExt_Inhab_ncard_primesOver_threeZ
import Theorems.hex_4e.hex_42.Thm_GlobalTheory_FunExt_Inhab_placeAbove3_under_int
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.CuspRep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FunExt GlobalTheory.FunExt.Inhab
namespace GlobalTheory.FunExt.Inhab
theorem _root_.solution : CycAt place3 placeAbove3 := by
  refine ⟨inferInstance, by rw [finrank_QI]; exact Nat.prime_two, rfl, fun u' hu' => ?_⟩
  have hu'3 : u'.asIdeal.under ℤ = threeZ := by
    rw [← Ideal.under_under (B := 𝓞 ℚ), ← HeightOneSpectrum.under_asIdeal, hu', place3,
      HeightOneSpectrum.under_asIdeal, Ideal.under_under, placeAbove3_under_int]
  have m1 : u'.asIdeal ∈ threeZ.primesOver (𝓞 QI) := ⟨u'.isPrime, ⟨hu'3.symm⟩⟩
  have m2 : placeAbove3.asIdeal ∈ threeZ.primesOver (𝓞 QI) := primeAbove3.2
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ncard_primesOver_threeZ
  rw [ha] at m1 m2
  exact HeightOneSpectrum.ext (m1.trans m2.symm)
end GlobalTheory.FunExt.Inhab
