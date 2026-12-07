-- Prove2me | solution 1 for GlobalTheory.FreeBlockTwist.exists_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:12.776005+00:00
-- url     : https://prove2.me/submissions/4955e389-ce8b-4c81-8fad-5d334d8e4fba

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_a7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelVectorMovedByRootsOfUnity
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_a3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitEmbeddingValuedEqIntValuationInteger
import Definitions.hex_c7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualWeylLatticeExistsNatPowSmulMem
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeLowerBlockVectorMultipleKernelTranslate
import Theorems.hex_f2.hex_fc.Thm_GlobalTheory_FreeBlockTwist_dvd_of_mem
import Theorems.hex_67.hex_95.Thm_GlobalTheory_FreeBlockTwist_val_eq_of_notMem_sq
import Theorems.hex_4d.hex_21.Thm_GlobalTheory_FreeBlockTwist_prime_absNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_ac.hex_66.Thm_GlobalTheory_Dict_DualMark_dvd_of_mem
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_04.hex_d6.Thm_GlobalTheory_HalfPairing_dvd_of_mem
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open GlobalTheory GlobalTheory.FreeBlockTwist
variable {D : D7}
namespace GlobalTheory.FreeBlockTwist
theorem _root_.solution {Q : Finset (Pl D.host.E)} (hQ : IsTwistPlaces D.host.g Q) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ PP ∈ Q, PP.valuation D.host.E (N : D.host.E) = WithZero.exp (-1 : ℤ) := by
  classical
  refine ⟨∏ q ∈ Q.image fun PP => Ideal.absNorm PP.asIdeal, q, Finset.prod_ne_zero_iff.2 fun q hq => ?_, fun PP hPP => ?_⟩
  · obtain ⟨PP, hPP, rfl⟩ := Finset.mem_image.1 hq
    exact (prime_absNorm hQ hPP).1.ne_zero
  · have hv : ∀ q : ℕ, PP.valuation D.host.E (q : D.host.E) = PP.intValuation (q : 𝓞 D.host.E) := fun q => by
      rw [← map_natCast (algebraMap (𝓞 D.host.E) D.host.E), HeightOneSpectrum.valuation_of_algebraMap]
    rw [Nat.cast_prod, map_prod, Finset.prod_eq_single_of_mem _ (Finset.mem_image_of_mem _ hPP), hv,
      val_eq_of_notMem_sq (Ideal.absNorm_mem _) (prime_absNorm hQ hPP).2]
    intro q hq hne
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hq
    rw [hv, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hm
    exact hne ((Nat.prime_dvd_prime_iff_eq (prime_absNorm hQ hPP).1 (prime_absNorm hQ hP').1).1
      (dvd_of_mem PP (prime_absNorm hQ hPP).1 (Ideal.absNorm_mem _) hm)).symm
end GlobalTheory.FreeBlockTwist
