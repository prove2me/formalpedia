-- Prove2me | solution 1 for PsiCondAllPf.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:18:07.631259+00:00
-- url     : https://prove2.me/submissions/a6fdb9cd-635c-4709-aa65-b7f3ec8169c7

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Theorems.hex_2e.hex_d2.Thm_PsiCondAllPf_intAd_at
import Theorems.hex_13.hex_e1.Thm_PsiCondAllPf_exists_diff_not_mem
import Theorems.hex_16.hex_f1.Thm_PsiCondAllPf_mul_diff_int
import Theorems.hex_17.hex_b0.Thm_PsiCondAllPf_approxF
import Theorems.hex_ce.hex_ce.Thm_PsiCondAllPf_approxE
import Theorems.hex_bb.hex_8a.Thm_PsiCondAllPf_tT_ew
import Theorems.hex_81.hex_c7.Thm_PsiCondAllPf_tT_incl
import Theorems.hex_bd.hex_14.Thm_PsiCondAllPf_trace_of_psi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e0.hex_bb.Thm_Formalism_UG_P_afsplitI_eval
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self
import Theorems.hex_80.hex_ce.Thm_Formalism_UG_P_afsplit_sub_apply
import Theorems.hex_1f.hex_38.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_alg_int_mem
import Theorems.hex_5c.hex_40.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_int_of_alg_mem
import Theorems.hex_6d.hex_8f.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_tT_mem
import Theorems.hex_1d.hex_20.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_tau_int
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable (I : AutInst)
namespace PsiCondAllPf
theorem _root_.solution (psiEf : I.E ⊗[I.F] Af I.F → ℂ)
    (hadd : ∀ x y, psiEf (x + y) = psiEf x * psiEf y)
    (hint : ∀ x ∈ IntAf I.F I.E, psiEf x = 1)
    (hrat : ∀ x : I.E, psiEf (Formalism.UG.inclE (F := I.F) (Af I.F) x) * Formalism.L2.SG.HidaSetting.psiEinf I x = 1)
    (g : ℕ) (ew : I.E ⊗[I.F] Af I.F) (v : HeightOneSpectrum (𝓞 I.F))
    (htr : Formalism.L2.SG.Pf.TypedLoc.trV I v (Formalism.UG.prV (E := I.E) v ew) = 1)
    (hg : v.valuation I.F ((g : ℕ) : I.F) = WithZero.exp (-1 : ℤ))
    (hun : Algebra.IsUnramifiedAt ℤ v.asIdeal) :
    ∃ o ∈ v.adicCompletionIntegers I.F,
      psiEf (Formalism.L2.SG.HidaSetting.divN I g (ew * ((1 : I.E) ⊗ₜ[I.F] Formalism.UG.P.afsplitI v o))) ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy⟩ := approxF ((((g : ℕ) : I.F)⁻¹) • Formalism.UG.P.afsplitI v (1 : v.adicCompletion I.F))
  have htrz : ∀ z : 𝓞 I.F, ∃ n : ℤ, Algebra.trace ℚ I.F (y * algebraMap (𝓞 I.F) I.F z) = n := by
    intro z
    set o : v.adicCompletion I.F := (algebraMap I.F (Af I.F) (algebraMap (𝓞 I.F) I.F z)) v with ho
    have hoO : o ∈ v.adicCompletionIntegers I.F := intAd_at (PI.ScPsiExists.UnitaryGroupMassFormula.alg_int_mem I.F z) v
    set b := Formalism.L2.SG.HidaSetting.divN I g (ew * ((1 : I.E) ⊗ₜ[I.F] Formalism.UG.P.afsplitI v o)) with hb
    have hb1 : psiEf b = 1 := hcon o hoO
    obtain ⟨x, hx⟩ := approxE I.F I.E b
    have hbx : psiEf (Formalism.UG.inclE (F := I.F) (Af I.F) x) = 1 := by
      have := hadd (Formalism.UG.inclE (F := I.F) (Af I.F) x) (b - Formalism.UG.inclE (F := I.F) (Af I.F) x)
      rw [add_sub_cancel, hb1, hint _ hx, mul_one] at this
      exact this.symm
    have hinf : Formalism.L2.SG.HidaSetting.psiEinf I x = 1 := by
      have := hrat x
      rwa [hbx, one_mul] at this
    obtain ⟨n, hn⟩ := trace_of_psi I x hinf
    have htb : PI.ScPsiExists.UnitaryGroupMassFormula.tT (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed) b =
        ((((g : ℕ) : I.F)⁻¹) • Formalism.UG.P.afsplitI v (1 : v.adicCompletion I.F)) *
          algebraMap I.F (Af I.F) (algebraMap (𝓞 I.F) I.F z) := by
      rw [hb, Formalism.L2.SG.HidaSetting.divN, ← Algebra.smul_def, map_smul, tT_ew I ew v htr, ho,
        Formalism.UG.P.afsplitI_eval, smul_mul_assoc]
    have hmem : algebraMap I.F (Af I.F) (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed x -
        y * algebraMap (𝓞 I.F) I.F z) ∈ Formalism.UG.intAd I.F := by
      have e1 : algebraMap I.F (Af I.F) (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed x -
          y * algebraMap (𝓞 I.F) I.F z) =
          ((((g : ℕ) : I.F)⁻¹) • Formalism.UG.P.afsplitI v (1 : v.adicCompletion I.F) - algebraMap I.F (Af I.F) y) *
            algebraMap I.F (Af I.F) (algebraMap (𝓞 I.F) I.F z) -
          PI.ScPsiExists.UnitaryGroupMassFormula.tT (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed)
            (b - Formalism.UG.inclE (F := I.F) (Af I.F) x) := by
        rw [map_sub (PI.ScPsiExists.UnitaryGroupMassFormula.tT (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed)), htb, tT_incl,
          map_sub, map_mul]
        ring
      rw [e1]
      exact sub_mem (mul_mem hy (PI.ScPsiExists.UnitaryGroupMassFormula.alg_int_mem I.F z))
        (PI.ScPsiExists.UnitaryGroupMassFormula.tT_mem _ (PI.ScPsiExists.UnitaryGroupMassFormula.tau_int I.cm.fixed) _ hx)
    obtain ⟨d, hd⟩ := PI.ScPsiExists.UnitaryGroupMassFormula.int_of_alg_mem I.F _ hmem
    have hdi : ∃ k : ℤ, Algebra.trace ℚ I.F (algebraMap (𝓞 I.F) I.F d) = k := by
      have hi : IsIntegral ℤ (Algebra.trace ℚ I.F (algebraMap (𝓞 I.F) I.F d)) :=
        Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe d)
      obtain ⟨k, hk⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 hi
      exact ⟨k, by rw [← hk]; simp⟩
    obtain ⟨k, hk⟩ := hdi
    refine ⟨n - k, ?_⟩
    have e2 : y * algebraMap (𝓞 I.F) I.F z =
        PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed x - algebraMap (𝓞 I.F) I.F d := by
      rw [hd]; ring
    rw [e2, map_sub, hn, hk]
    push_cast
    ring
  obtain ⟨d, hd, hdv⟩ := exists_diff_not_mem v hun
  obtain ⟨c, hc⟩ := mul_diff_int y htrz d hd
  have hvd : v.valuation I.F (algebraMap (𝓞 I.F) I.F d) = 1 := by
    rw [valuation_of_algebraMap, intValuation_eq_one_iff.2 hdv]
  have hvy : v.valuation I.F y ≤ 1 := by
    have h1 : v.valuation I.F (algebraMap (𝓞 I.F) I.F c) ≤ 1 := HeightOneSpectrum.valuation_le_one v c
    rw [hc, map_mul, hvd, mul_one] at h1
    exact h1
  have h1 := intAd_at hy v
  rw [Formalism.UG.P.afsplit_sub_apply, Formalism.UG.P.afsplit_smul_apply, Formalism.UG.P.afsplitI_self,
    FiniteAdeleRing.algebraMap_apply] at h1
  have h2 : ((y : I.F) : v.adicCompletion I.F) ∈ v.adicCompletionIntegers I.F := by
    rw [mem_adicCompletionIntegers, valuedAdicCompletion_eq_valuation']
    exact hvy
  have h3 := add_mem h1 h2
  rw [sub_add_cancel, Algebra.smul_def, mul_one, mem_adicCompletionIntegers] at h3
  have e3 : algebraMap I.F (v.adicCompletion I.F) (((g : ℕ) : I.F)⁻¹) =
      ((((g : ℕ) : I.F)⁻¹ : I.F) : v.adicCompletion I.F) := rfl
  rw [e3, valuedAdicCompletion_eq_valuation', map_inv₀, hg, ← WithZero.exp_neg, neg_neg,
    ← WithZero.exp_zero, WithZero.exp_le_exp] at h3
  omega
end PsiCondAllPf
