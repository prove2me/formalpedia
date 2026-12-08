-- Prove2me | solution 1 for GlobalTheory.IdeleAA.claimC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:08:35.469654+00:00
-- url     : https://prove2.me/submissions/a93fcb3b-4b11-462c-a1ac-3af9ac40dcf7

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAll
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealLocalGeneratorAtBasePrimeStatement
import Definitions.hex_78.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealGeneratedByOneAlmostEverywhereStatement
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Theorems.hex_e3.hex_e7.Thm_GlobalTheory_IdeleAA_conj_F
import Theorems.hex_fa.hex_cb.Thm_GlobalTheory_IdeleAA_conj_ne_zero
import Theorems.hex_9a.hex_91.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_approx
import Theorems.hex_cc.hex_b4.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_approx
import Theorems.hex_24.hex_92.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_approx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0f.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_ev_ne
import Theorems.hex_ba.hex_c8.Thm_Formalism_FourierDecayAlt_P_S6x6_approx
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_f6.hex_45.Thm_Formalism_L2_NCov_chi_add
import Theorems.hex_f5.hex_0b.Thm_Formalism_L2_NCov_chi_int
import Theorems.hex_14.hex_18.Thm_Formalism_L2_Pj_algebraMap_conj_smul
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_ea.hex_07.Thm_Formalism_L2_Pj_conj_mem_AA
import Theorems.hex_a8.hex_21.Thm_Formalism_L2_Pj_dual_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_fd.hex_3d.Thm_GlobalTheory_FinPl_Conductor_approx
import Theorems.hex_db.hex_de.Thm_GlobalTheory_FinPl_Conductor_chi_add
import Theorems.hex_3b.hex_b3.Thm_GlobalTheory_FinPl_Conductor_chi_int
import Theorems.hex_97.hex_4b.Thm_GlobalTheory_FinPl_Conductor_chi_rat
import Theorems.hex_01.hex_1a.Thm_GlobalTheory_FinPl_Conductor_chi_zero
import Theorems.hex_1c.hex_a5.Thm_GlobalTheory_FinPl_Conductor_ev_ne
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_FinPl_Conductor_ev_same
import Theorems.hex_c9.hex_a6.Thm_GlobalTheory_FinPl_Conductor_lift_mem
import Theorems.hex_e2.hex_6f.Thm_GlobalTheory_FinPl_Conductor_mul_mem_int
import Theorems.hex_15.hex_ae.Thm_GlobalTheory_FinPl_Conductor_psiE_eq_chi
import Theorems.hex_89.hex_2a.Thm_GlobalTheory_FinPl_Conductor_tmul_mem
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_LatVac_approx
import Theorems.hex_a2.hex_75.Thm_GlobalTheory_Mem_ClassFinite_mul_mem_int
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_Mem_DetClass_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_SelfDualAt_algebraMap_placeIdempotent_mul
import Theorems.hex_80.hex_4e.Thm_GlobalTheory_SelfDualAt_cA_alg
import Theorems.hex_59.hex_58.Thm_GlobalTheory_SelfDualAt_evalV_indP
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open Classical
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.IdeleAA
open GlobalTheory.SelfDualAt (cP indP evalV_indP algebraMap_placeIdempotent_mul cA_alg)
open GlobalTheory.FinPl.Conductor (chi chi_add chi_zero psiE_eq_chi approx tmul_mem mul_mem_int lift_mem chi_rat chi_int ev_same ev_ne)
variable {D : D7}
namespace GlobalTheory.IdeleAA
theorem _root_.solution (a : D.host.E) (ha0 : a ≠ 0) (c : 𝓞 D.host.F)
    (hcb : ∀ b ∈ D.host.AA, ∃ o : 𝓞 D.host.E, ((c : D.host.F) : D.host.E) * b = a * (o : D.host.E))
    {z : D.host.E} (hz : z ∈ Dual D) :
    ∃ o : 𝓞 D.host.E, ((c : D.host.F) : D.host.E) * ((c : D.host.F) : D.host.E) *
      (D.host.xi0⁻¹ * a⁻¹ * (D.host.conj a)⁻¹) * z = (o : D.host.E) := by
  have hP := Formalism.IndefR.Fin.factPrincipalDatum
  have hxi := Formalism.L2.Pj.cmHost_imaginaryGenerator_ne_zero hP D
  have hca := conj_ne_zero ha0
  change z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) at hz
  rw [← Formalism.L2.Pj.dual_eq hP D] at hz
  refine FractionalIdeal.mul_induction_on (C := fun z => ∃ o : 𝓞 D.host.E, ((c : D.host.F) : D.host.E) *
      ((c : D.host.F) : D.host.E) * (D.host.xi0⁻¹ * a⁻¹ * (D.host.conj a)⁻¹) * z = (o : D.host.E)) hz ?_ ?_
  · intro m hm n hn
    refine FractionalIdeal.mul_induction_on (C := fun m => ∃ o : 𝓞 D.host.E, ((c : D.host.F) : D.host.E) *
      ((c : D.host.F) : D.host.E) * (D.host.xi0⁻¹ * a⁻¹ * (D.host.conj a)⁻¹) * (m * n) = (o : D.host.E)) hm ?_ ?_
    · intro s hs a1 ha1
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs
      obtain ⟨o1, ho1⟩ := hcb a1 ha1
      obtain ⟨o2, ho2⟩ := hcb _ (Formalism.L2.Pj.conj_mem_AA D hn)
      have hn' : ((c : D.host.F) : D.host.E) * n = D.host.conj a * D.host.conj (o2 : D.host.E) := by
        have := congrArg D.host.conj ho2
        rwa [map_mul, map_mul, conj_F, Formalism.L2.Pj.conj_conj] at this
      refine ⟨r * o1 * (D.host.conj • o2), ?_⟩
      have e2 : ((D.host.conj • o2 : 𝓞 D.host.E) : D.host.E) = D.host.conj (o2 : D.host.E) :=
        Formalism.L2.Pj.algebraMap_conj_smul D o2
      have e1 : (((r * o1 * (D.host.conj • o2)) : 𝓞 D.host.E) : D.host.E) =
          (r : D.host.E) * (o1 : D.host.E) * D.host.conj (o2 : D.host.E) := by
        rw [← e2]; push_cast; ring
      rw [e1, Algebra.smul_def]
      have e3 : ((c : D.host.F) : D.host.E) * ((c : D.host.F) : D.host.E) *
          (D.host.xi0⁻¹ * a⁻¹ * (D.host.conj a)⁻¹) * (algebraMap (𝓞 D.host.E) D.host.E r * D.host.xi0 * a1 * n) =
          algebraMap (𝓞 D.host.E) D.host.E r * (((c : D.host.F) : D.host.E) * a1) *
            (((c : D.host.F) : D.host.E) * n) * (D.host.xi0⁻¹ * D.host.xi0) * (a⁻¹ * (D.host.conj a)⁻¹) := by ring
      rw [e3, ho1, hn', inv_mul_cancel₀ hxi]
      field_simp
    · rintro x y ⟨o, ho⟩ ⟨o', ho'⟩
      exact ⟨o + o', by rw [add_mul, mul_add, ho, ho']; push_cast; rfl⟩
  · rintro x y ⟨o, ho⟩ ⟨o', ho'⟩
    exact ⟨o + o', by rw [mul_add, ho, ho']; push_cast; rfl⟩
end GlobalTheory.IdeleAA
