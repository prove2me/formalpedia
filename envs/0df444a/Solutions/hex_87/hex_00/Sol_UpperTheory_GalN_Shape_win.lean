-- Prove2me | solution 1 for UpperTheory.GalN.Shape.win
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:52.577196+00:00
-- url     : https://prove2.me/submissions/fd8fc4f7-1d83-4519-9734-8328f1cb3174

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
import Theorems.hex_9e.hex_b1.Thm_UpperTheory_GalN_Win_iso
import Theorems.hex_64.hex_36.Thm_UpperTheory_GalN_Win_sum
import Theorems.hex_96.hex_1c.Thm_UpperTheory_GalN_Win_mono
import Theorems.hex_89.hex_05.Thm_UpperTheory_GalN_Win_tw
import Theorems.hex_a6.hex_67.Thm_UpperTheory_GalN_win_of_tempered
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_54.hex_8e.Thm_GlobalTheory_LocalInv_one_lt_normV
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_44.hex_13.Thm_GlobalTheory_NJoin_OnGood_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_85.hex_f7.Thm_GlobalTheory_WeilDeligne_WDRep_Tempered_sum
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_07.hex_94.Thm_UpperTheory_Lit_Car_RelA_sum
import Theorems.hex_d3.hex_8a.Thm_UpperTheory_Lit_Car_RelA_tw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
namespace UpperTheory.GalN
namespace Shape
theorem _root_.solution {y : WD h} (hy : Shape y) {a : WDRep h V} (e : WD.mk a = y) : Win a (window w) := by
  obtain ⟨L, hL, rfl⟩ := hy
  have hq : (1 : ℝ) < ((normV w : ℕ) : ℝ) := by exact_mod_cast one_lt_normV w
  have key : ∀ L : List (WD h), (∀ z ∈ L, ∃ (t : WD h) (s : ℝ), t.tempered ∧ |s| < 1 / 2 ∧ z = t.lpTw s) →
      ∃ (n : ℕ) (b : WDRep h (Fin n → ℂ)), WD.mk b = sumList L ∧ Win b (window w) := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨0, _, rfl, fun χ _ r v _ _ hv => absurd (Subsingleton.elim _ _) hv⟩
    | cons z L ih =>
      intro hL
      obtain ⟨n, b, eb, hb⟩ := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
      obtain ⟨t, s, ht, hs, rfl⟩ := hL z List.mem_cons_self
      obtain ⟨k, t, rfl⟩ := t.exists_rep
      obtain ⟨j, c, ec⟩ := (sumList ((WD.mk t).lpTw s :: L)).exists_rep
      refine ⟨j, c, ec, Win.iso (b := (t.tw s).sum b) (WD.mk_eq_mk.1 ?_) (Win.sum ?_ hb)⟩
      · rw [ec, ← WD.lpSum_mk, eb, ← WD.lpTw_mk]
        rfl
      · refine ((win_of_tempered ((WD.tempered_mk _).1 ht)).tw s).mono fun r hr => ?_
        have h1 : r = ((normV w : ℕ) : ℝ) ^ s := by
          have : r / ((normV w : ℕ) : ℝ) ^ s = 1 := hr
          exact (div_eq_one_iff_eq (Real.rpow_pos_of_pos (by linarith) s).ne').1 this
        rw [h1]
        exact ⟨Real.rpow_lt_rpow_of_exponent_lt hq (abs_lt.1 hs).1, Real.rpow_lt_rpow_of_exponent_lt hq (abs_lt.1 hs).2⟩
  obtain ⟨n, b, eb, hb⟩ := key L hL
  exact Win.iso (WD.mk_eq_mk.1 (e.trans eb.symm)) hb
end Shape
end UpperTheory.GalN
