-- Prove2me | solution 1 for UpperTheory.V.Af.Tw.eq_one_of_mem_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:24:40.456207+00:00
-- url     : https://prove2.me/submissions/0bef115e-ac86-4709-9cbd-21c318a8cde2

import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_67.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnits
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFFiniteIdeleUpToExtension
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_b4.hex_2e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_ExtAlg
import Definitions.hex_f5.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_EqOneOfMemLev
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_13.hex_5f.Thm_Formalism_L2_S_Pv_PsiTrCore_valued_algebraMap
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_3e.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_Tri_ne
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap
import Theorems.hex_e0.hex_63.Thm_GlobalTheory_NormSum_Denom_norm_natCast
import Theorems.hex_03.hex_69.Thm_GlobalTheory_Pst_norm_eq_one_of_pow_eq_one
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_24.hex_bd.Thm_GlobalTheory_UpIdeleMod_valued_algebraMap
import Theorems.hex_49.hex_2b.Thm_PIW_AdelicOrbitU_norm_one
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap adeleMap finiteCompletionMap)
open GlobalTheory.Mem.Chr (unitIdl)
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Tw
namespace UpperTheory.V.Af.Tw
theorem _root_.solution (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 3 ≤ N) (ε : Kˣ)
    (h : diagUnits K ε ∈ lev K N) (hε : ∀ φ : K →+* ℂ, ‖φ ε‖ = 1) : ε = 1 := by
  have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  by_contra hne
  have hb0 : ((ε : K) - 1) / N ≠ 0 := div_ne_zero (sub_ne_zero.2 fun h => hne (Units.ext h)) hN0
  have hint : IsIntegral ℤ (((ε : K) - 1) / N) := by
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (((ε : K) - 1) / N) fun v => by
      have e : Valued.v (algebraMap K (v.adicCompletion K) ε - 1) ≤ Valued.v (N : v.adicCompletion K) := h.2 v
      rw [← map_one (algebraMap K (v.adicCompletion K)), ← map_sub, ← map_natCast (algebraMap K (v.adicCompletion K)),
        GlobalTheory.UpIdeleMod.valued_algebraMap, GlobalTheory.UpIdeleMod.valued_algebraMap] at e
      rw [map_div₀]
      exact div_le_one_of_le₀ e zero_le
    rw [← hr]
    exact r.isIntegral_coe
  have hlt : ∀ φ : K →+* ℂ, ‖φ (((ε : K) - 1) / N)‖ < 1 := fun φ => by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    rw [map_div₀, map_sub, map_one, map_natCast, norm_div, Complex.norm_natCast, div_lt_one (by linarith)]
    have := norm_sub_le (φ ε) 1
    rw [hε, norm_one] at this
    linarith
  obtain ⟨n, hn, hp⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hb0 hint fun φ => (hlt φ).le
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  exact (hlt φ).ne (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hp, map_one]) hn.ne')
end UpperTheory.V.Af.Tw
