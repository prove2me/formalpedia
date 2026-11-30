-- Prove2me | solution 1 for GlobalTheory.EtaProduct.exists_coprime_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:06:59.038533+00:00
-- url     : https://prove2.me/submissions/e2a600e2-5a6e-4059-b601-1ae16e57bace

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
import Theorems.hex_73.hex_1f.Thm_GlobalTheory_EtaProduct_sup_eq_top_of_forall
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaProduct
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.EtaProduct
theorem _root_.solution {m : 𝓞 F} (hm : m ≠ 0) (a : F)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), m ∈ v.asIdeal → v.valuation F a = 1) :
    ∃ y z : 𝓞 F, z ≠ 0 ∧ IsCoprime y m ∧ IsCoprime z m ∧ a * z = y := by
  let D : Ideal (𝓞 F) :=
    Submodule.comap (LinearMap.toSpanSingleton (𝓞 F) F a) (1 : Submodule (𝓞 F) F)
  have hD : ∀ z, z ∈ D ↔ ∃ y : 𝓞 F, a * z = y := by
    intro z
    simp only [D, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Submodule.mem_one,
      Algebra.smul_def]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, by rw [mul_comm]; exact hy.symm⟩
    · rintro ⟨y, hy⟩; exact ⟨y, by rw [mul_comm]; exact hy.symm⟩
  have htop : D ⊔ Ideal.span {m} = ⊤ := by
    apply sup_eq_top_of_forall hm
    intro v hv hle
    obtain ⟨y, z, hz⟩ := v.exists_primeCompl_mul_eq_of_integer a (h v hv).le
    exact z.2 (hle ((hD z).mpr ⟨y, hz⟩))
  obtain ⟨z, hzD, hz0, hzc⟩ : ∃ z ∈ D, z ≠ 0 ∧ IsCoprime z m := by
    obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp (htop.ge (Submodule.mem_top (x := 1)))
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ht
    by_cases hz0 : z = 0
    · obtain ⟨y, z', hz', hyz⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
      have hz'0 := nonZeroDivisors.ne_zero hz'
      refine ⟨z', (hD z').mpr ⟨y, ?_⟩, hz'0, 0, s, by rw [← hzt, hz0]; ring⟩
      rw [← hyz]
      exact div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr hz'0)
    · exact ⟨z, hz, hz0, 1, s, by rw [one_mul]; exact hzt⟩
  obtain ⟨y, hy⟩ := (hD z).mp hzD
  refine ⟨y, z, hz0, ?_, hzc, hy⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  apply sup_eq_top_of_forall hm
  intro v hv hle
  rw [Ideal.span_singleton_le_iff_mem] at hle
  have hzv : z ∉ v.asIdeal := fun hz => by
    obtain ⟨r, s, hrs⟩ := hzc
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hrs ▸ add_mem (Ideal.mul_mem_left _ _ hz) (Ideal.mul_mem_left _ _ hv)))
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)] at hle hzv
  apply hzv
  have := congrArg (v.valuation F) hy
  rw [map_mul, h v hv, one_mul] at this
  exact this.trans_lt hle
end GlobalTheory.EtaProduct
