-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LoopBGenIdx.genIdx_psL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:48:20.05165+00:00
-- url     : https://prove2.me/submissions/3fd34c26-6bde-4f58-8727-dcd251975b59

import Mathlib
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_c4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvertibleIdealIndex_SubmodulePiToAddSubgroup
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Definitions.hex_b8.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBGenIdx
import Theorems.hex_4c.hex_f9.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_jLat_piF_one
import Theorems.hex_74.hex_b6.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_fg_piF
import Theorems.hex_ea.hex_b4.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_jdel_piF
import Theorems.hex_6e.hex_1d.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_psL_eq_map
import Theorems.hex_9e.hex_26.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_coords_psL
import Theorems.hex_16.hex_77.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_spanE_psL
import Theorems.hex_f3.hex_b6.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_coords_dual
import Theorems.hex_7c.hex_93.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_nondeg_span
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_04.hex_e0.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_Lat_map
import Theorems.hex_b3.hex_84.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_map
import Theorems.hex_a6.hex_ec.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_pos
import Theorems.hex_e5.hex_48.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_genIdx_dual
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical nonZeroDivisors Pointwise
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBGenIdx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.L2.SG.Pf.LoopBGenIdx
theorem _root_.solution {u : Fin e → S.V} (hu : LinearIndependent E u) {I : Fin e → FractionalIdeal (𝓞 E)⁰ E}
    (hI : ∀ j, I j ≠ 0) (hs : ∀ j, ∀ x ∈ I j, star x ∈ I j) (hH : (gramU u).det ≠ 0) :
    genIdx S (dualIn S (psL u I)) (psL u I) =
      |((Algebra.norm ℚ (gramU u).det : ℚ) : ℝ)| * ∏ j, ((FractionalIdeal.absNorm (I j) : ℚ) : ℝ) ^ 2 := by
  have hM : (psL u I).FG := by rw [psL_eq_map]; exact (fg_piF I).map _
  have hsp := spanE_psL u hI
  obtain ⟨l1, l2, hg⟩ := j_genIdx_dual hu hM hsp (by rw [hsp]; exact nondeg_span hH)
  rw [hg]
  rw [coords_psL hu] at l1 ⊢
  rw [coords_dual hI hs] at l2 ⊢
  set C := gramC u hH
  have hmap : ((piF fun j => (I j)⁻¹).comap (gramO u)).map
      (((C : (Fin e → E) ≃ₗ[E] (Fin e → E)) : (Fin e → E) →ₗ[E] (Fin e → E)).restrictScalars (𝓞 E)) =
      piF fun j => (I j)⁻¹ :=
    Submodule.map_comap_eq_of_surjective (f := gramO u) C.surjective _
  have e1 := j_del_map l2 C
  rw [hmap] at e1
  have hdet : LinearMap.det ((C : (Fin e → E) ≃ₗ[E] (Fin e → E)) : (Fin e → E) →ₗ[E] (Fin e → E)) = (gramU u).det := by
    show LinearMap.det (Matrix.toLin' (gramU u)) = _
    rw [LinearMap.det_toLin']
  rw [hdet] at e1
  have l3 : j_Lat (piF fun j => (I j)⁻¹) := by rw [← hmap]; exact j_Lat_map l2 C
  have e2 := jdel_piF l1
  have e3 := jdel_piF l3
  simp_rw [map_inv₀] at e3
  rw [Finset.prod_inv_distrib] at e3
  have hP := j_del_pos (jLat_piF_one (E := E) (e := e))
  have hn : 0 < ∏ j, FractionalIdeal.absNorm (I j) := Finset.prod_pos fun j _ =>
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm ((FractionalIdeal.absNorm_eq_zero_iff).not.2 (hI j)))
  have hd : 0 < |Algebra.norm ℚ (gramU u).det| := abs_pos.2 (Algebra.norm_ne_zero_iff.2 hH)
  have hB := j_del_pos l2
  have key : (j_del (piF I) : ℚ) / j_del ((piF fun j => (I j)⁻¹).comap (gramO u)) =
      |Algebra.norm ℚ (gramU u).det| * ∏ j, FractionalIdeal.absNorm (I j) ^ 2 := by
    rw [Finset.prod_pow, div_eq_iff hB.ne', e2]
    have : j_del ((piF fun j => (I j)⁻¹).comap (gramO u)) =
        (∏ j, FractionalIdeal.absNorm (I j))⁻¹ * j_del (piF (fun _ : Fin e => (1 : FractionalIdeal (𝓞 E)⁰ E))) /
          |Algebra.norm ℚ (gramU u).det| := by
      rw [eq_div_iff hd.ne', mul_comm, ← e1, e3]
    rw [this]
    field_simp
  have key' := congrArg (fun q : ℚ => (q : ℝ)) key
  push_cast at key'
  rw [← key']
end Formalism.L2.SG.Pf.LoopBGenIdx
