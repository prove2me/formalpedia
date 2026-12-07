-- Prove2me | solution 1 for GlobalTheory.LTTateC.mem_range_of_hasSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:42:20.013729+00:00
-- url     : https://prove2.me/submissions/02ed0c2c-e5f0-45d9-94ce-8fb1264ba989

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_ed.hex_46.Thm_GlobalTheory_LTTateC_tsum_mul_term
import Theorems.hex_23.hex_e1.Thm_GlobalTheory_LTTateC_tsum_coe_term
import Theorems.hex_63.hex_fe.Thm_GlobalTheory_LTTateC_norm_intToC
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_86.hex_e6.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_OLC_complete_max
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTateC
theorem _root_.solution (L : FinExt l) (G : PowerSeries ↥(OL L)) (k : ℕ)
    (hk : IsUnit (PowerSeries.coeff k G)) {y : ℂ_[l]} (hy : ‖y‖ < 1)
    (h : HasSum (fun i => intToC L (PowerSeries.coeff i G) * y ^ i) 0) :
    ∃ z : Om l, (z : ℂ_[l]) = y := by
  haveI := Formalism.MainNotions.N.Pv.LocalLengthBound.OLC.complete_max L
  have hG : G.map (IsLocalRing.residue ↥(OL L)) ≠ 0 := fun h0 => by
    have := congrArg (PowerSeries.coeff k) h0
    rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff] at this
    exact this hk
  obtain ⟨P, U, H⟩ := PowerSeries.exists_isWeierstrassFactorization hG
  obtain ⟨V, hV⟩ := H.isUnit.exists_right_inv
  have e : (P : PowerSeries ↥(OL L)) = G * V := by rw [H.eq_mul, mul_assoc, hV, mul_one]
  have h1 := tsum_coe_term (intToC L) y P
  rw [e, tsum_mul_term _ (norm_intToC L) hy, h.tsum_eq, zero_mul] at h1
  have hint : IsIntegral (Om l) y := by
    refine ⟨P.map (L.1.val.toRingHom.comp (OL L).val.toRingHom), H.isDistinguishedAt.monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact h1.symm
  obtain ⟨z, hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Om l)
    (K := ↥(integralClosure (Om l) ℂ_[l]))).2 ⟨y, hint⟩
  exact ⟨z, congrArg Subtype.val hz⟩
end GlobalTheory.LTTateC
