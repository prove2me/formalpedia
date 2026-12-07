-- Prove2me | solution 1 for GlobalTheory.CoverDatum.places_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:06:50.773235+00:00
-- url     : https://prove2.me/submissions/86f1c919-b964-4094-920e-c79d40f54117

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCore
import Definitions.hex_eb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstUpToCenter
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_b8.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReadsOnlyOmegaFree
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_b2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryInGam
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHalfOfSmul
import Definitions.hex_be.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstEqInvChar
import Definitions.hex_17.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfRhoEqZero
import Theorems.hex_84.hex_d8.Thm_GlobalTheory_CoverDatum_prod_le_of_sq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_2f.hex_4a.Thm_GlobalTheory_HalfCompare_exists_prime_under
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
namespace GlobalTheory.CoverDatum
theorem _root_.solution {D : D7} (C : Formalism.L2.Host.CharFrame D) (v : HeightOneSpectrum (𝓞 D.what₂.LL))
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) {I : Ideal (𝓞 D.host.E)} (hp : ((ownAt D v : ℕ) : 𝓞 D.host.E) ∈ I)
    (hI : I ⊔ I.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = ⊤) (Q : Finset (Pl D.host.E)) (hQ : ∀ P ∈ Q, I ≤ P.asIdeal)
    (hpl : IsTwistPlaces D.host.g Q)
    (hram : ∀ P, ¬ (C.delAt (Formalism.EigenvalueLevelCeiling.plc v)).UnrAt P → P ∈ Q ∨ ∃ P' ∈ Q, IsConjPl P' P) :
    ∏ P ∈ Q, P.asIdeal ≤ I := by
  have hδ : (ownAt D v).Prime ∧ Formalism.L2.Host.IsDelta (H := D.host) (ownAt D v) (C.delAt (Formalism.EigenvalueLevelCeiling.plc v)) := by
    unfold ownAt Formalism.L2.Host.CharFrame.delAt
    split_ifs
    exacts [⟨D.host.pde'_prime, C.isDel'⟩, ⟨D.host.pde_prime, C.isDel⟩]
  refine prod_le_of_sq hp (Nat.cast_ne_zero.2 hδ.1.ne_zero) Q (fun P hP => ?_) fun P hP => ?_
  · have hu : ¬ (C.delAt (Formalism.EigenvalueLevelCeiling.plc v)).UnrAt P := fun hu => by
      have h15 := (hδ.2.ine P (hP hp) 1).1 (fun x hx => by rw [pow_one]; exact hu x hx)
      exact absurd (Nat.le_of_dvd one_pos h15) (by norm_num)
    refine (hram P hu).resolve_right ?_
    rintro ⟨P', hP', hc⟩
    refine P.isPrime.ne_top (top_le_iff.1 (hI ▸ sup_le hP (Ideal.map_le_iff_le_comap.2 fun t ht => ?_)))
    obtain ⟨t', h1, h2⟩ := hc t (hQ P' hP' ht)
    rwa [Ideal.mem_comap, show (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) t = t' from
      RingOfIntegers.ext ((H.bar_eq t).trans h2.symm)]
  · obtain ⟨⟨q, hq, hcard, hsq, -⟩, -⟩ := hpl P hP
    obtain ⟨p', hp', hpP⟩ := GlobalTheory.HalfCompare.exists_prime_under P
    have hqP : (q : 𝓞 D.host.E) ∈ P.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hcard, ← nsmul_one]
      exact card_nsmul_eq_zero'
    rw [← (Nat.prime_dvd_prime_iff_eq hp' hδ.1).1 ((hpP _).1 (hQ P hP hp)),
      (Nat.prime_dvd_prime_iff_eq hp' hq).1 ((hpP _).1 hqP)]
    exact hsq
end GlobalTheory.CoverDatum
