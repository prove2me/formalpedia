-- Prove2me | solution 1 for PI.CntNotIntW.ell_not_mem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:14.196349+00:00
-- url     : https://prove2.me/submissions/206f9e68-5421-4f5c-982d-0e9cd57662f1

import Mathlib
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Definitions.hex_ae.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_ValOneOfNotMem
import Definitions.hex_d5.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDiff
import Theorems.hex_1b.hex_5c.Thm_PI_CntNotIntW_vle_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace PI.CntNotIntW
theorem _root_.solution (p : PlF D)
    (sg : Loc.SplitAt (D.s.atP p).Fp (D.s.atP p).Ep (D.s.atP p).cj (Loc.resChar p)) :
    ((Loc.resChar p : ℕ) : 𝓞 D.host.F) ∉ p.asIdeal ^ 2 := by
  intro hmem
  obtain ⟨π, hπ⟩ := p.intValuation_exists_uniformizer
  have hx1 : ¬ (p.valuation D.host.F 1 ≤ p.valuation D.host.F (algebraMap (𝓞 D.host.F) D.host.F π)) := by
    rw [map_one, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hπ, ← WithZero.exp_zero,
      WithZero.exp_le_exp]
    norm_num
  have hxlt : valuation (D.s.atP p).Fp ((D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F π)) < 1 := by
    have h1 := mt (vle_iff p 1 (algebraMap (𝓞 D.host.F) D.host.F π)).1 hx1
    simp only [map_one] at h1
    exact not_le.1 h1
  have hvl : p.valuation D.host.F (algebraMap (𝓞 D.host.F) D.host.F ((Loc.resChar p : ℕ) : 𝓞 D.host.F)) ≤
      p.valuation D.host.F (algebraMap (𝓞 D.host.F) D.host.F (π ^ 2)) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, map_pow, hπ, ← WithZero.exp_nsmul]
    have h2 := (p.intValuation_le_pow_iff_mem _ 2).2 hmem
    convert h2 using 2 <;> norm_num
  have hq : valuation (D.s.atP p).Fp (sg.q : (D.s.atP p).Fp) ≤
      valuation (D.s.atP p).Fp ((D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F π)) ^ 2 := by
    have h1 := (vle_iff p _ _).2 hvl
    simp only [map_natCast, map_pow] at h1
    rw [sg.q_eq]
    exact h1
  have hxmem : (D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F π) ∈ 𝒪[(D.s.atP p).Fp] :=
    (Valuation.mem_integer_iff _ _).2 hxlt.le
  have hI := Valuation.integer.integers (valuation (D.s.atP p).Fp)
  have hdvd : (⟨_, hxmem⟩ : 𝒪[(D.s.atP p).Fp]) ^ 2 ∣ sg.q := by
    apply hI.dvd_of_le
    change valuation _ (sg.q : (D.s.atP p).Fp) ≤
      valuation _ (((D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F π)) ^ 2)
    rw [map_pow]
    exact hq
  obtain ⟨c, hc⟩ := hdvd
  have hsplit : sg.q = (⟨_, hxmem⟩ : 𝒪[(D.s.atP p).Fp]) * ((⟨_, hxmem⟩ : 𝒪[(D.s.atP p).Fp]) * c) := by
    rw [hc]
    ring
  rcases sg.q_irr.isUnit_or_isUnit hsplit with hu | hu
  · have h1 := hI.isUnit_iff_valuation_eq_one.1 hu
    exact (ne_of_lt hxlt) h1
  · have h1 := hI.isUnit_iff_valuation_eq_one.1 hu
    have h2 : valuation (D.s.atP p).Fp
        ((D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F π) * (c : (D.s.atP p).Fp)) = 1 := h1
    rw [map_mul] at h2
    have hc1 : valuation (D.s.atP p).Fp (c : (D.s.atP p).Fp) ≤ 1 := (Valuation.mem_integer_iff _ _).1 c.2
    have h5 := mul_le_of_le_one_right'
      (a := valuation (D.s.atP p).Fp ((D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F π))) hc1
    rw [h2] at h5
    exact absurd hxlt (not_lt.2 h5)
end PI.CntNotIntW
