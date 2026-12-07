-- Prove2me | solution 1 for GlobalTheory.TwistValBound.vK_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:20:21.832651+00:00
-- url     : https://prove2.me/submissions/aad7a5fa-4c2b-4e4d-bbf2-a48f94326c5a

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ff.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueValuationLeDivSq
import Theorems.hex_bb.hex_93.Thm_GlobalTheory_TwistValBound_proportional
import Theorems.hex_d5.hex_ce.Thm_GlobalTheory_TwistValBound_ordK_algebraMap
import Theorems.hex_3a.hex_1e.Thm_GlobalTheory_TwistValBound_ordK_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_TwistValBound_ordK_nonneg_of_mem
import Theorems.hex_af.hex_42.Thm_GlobalTheory_TwistValBound_mem_of_ordK_nonneg
import Theorems.hex_ea.hex_3c.Thm_GlobalTheory_TwistValBound_vK_eq
import Theorems.hex_41.hex_93.Thm_GlobalTheory_TwistValBound_ordR_pos
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_2d.hex_84.Thm_Formalism_MainNotions_G_Joints_vK_eq
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField IsDedekindDomain
open GlobalTheory.FunObj.SqNum (nuH halfRank IsTor)
open GlobalTheory.CMVal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.TwistValBound
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {R}
namespace GlobalTheory.TwistValBound
theorem _root_.solution {S : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    (f : FractionRing R →+* FractionRing S) (g : R →+* S)
    (hfg : ∀ a, f (algebraMap R _ a) = algebraMap S _ (g a)) (l : ℕ)
    (hR0 : (l : R) ≠ 0) (hR : ¬ IsUnit (l : R)) (hS0 : (l : S) ≠ 0) (hS : ¬ IsUnit (l : S))
    {x : FractionRing R} (hx : x ≠ 0) : BlochKatoReduction.Gen.vK S l (f x) = BlochKatoReduction.Gen.vK R l x := by
  have h := proportional f (ordK R) (ordK S) ordK_mul ordK_mul (fun y hy h0 => by
      obtain ⟨a, rfl⟩ := mem_of_ordK_nonneg hy h0
      exact ordK_nonneg_of_mem ((map_ne_zero f).2 hy) ⟨g a, (hfg a).symm⟩) hx
    ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hR0)
  rw [hfg, map_natCast g, ordK_algebraMap hR0, ordK_algebraMap hS0] at h
  rw [vK_eq, vK_eq, div_eq_div_iff (ordR_pos hS0 hS).ne' (ordR_pos hR0 hR).ne']
  exact_mod_cast h
end GlobalTheory.TwistValBound
