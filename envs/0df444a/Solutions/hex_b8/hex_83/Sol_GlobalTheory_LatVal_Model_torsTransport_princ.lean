-- Prove2me | solution 1 for GlobalTheory.LatVal.Model.torsTransport_princ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:04:59.823368+00:00
-- url     : https://prove2.me/submissions/0a5948f3-18d6-4ce2-ad90-89aa4a7ddf0d

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_HasSumLocallyUniformlyWeierstrassZetaExcept
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsValuedHeckeCharRamified
import Definitions.hex_a8.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransportPrinc
import Theorems.hex_f2.hex_d3.Thm_GlobalTheory_LatVal_Model_int_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_57.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ToricSymbols_coe_conjChar
import Theorems.hex_00.hex_49.Thm_GlobalTheory_IsHomothetic_G_eq
import Theorems.hex_57.hex_ea.Thm_GlobalTheory_IsHomothetic_derivWeierstrassP_mul
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_IsHomothetic_weierstrassP_mul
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar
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
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp c_vp cE_vp a0 n_vp)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt upIdele IsInvIdealOf IsLatOf)
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVal GlobalTheory.LatVal.Model
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.LatVal.Model
theorem _root_.solution (ι : K →+* ℂ) (α : Kˣ) (Λ₀ : PeriodPair) (Ω₀ : ℂ) (hΩ : Ω₀ ≠ 0) (hΛ : IsLatOf ι 1 Λ₀) :
    ∃ Λ₁, TorsTransport ι (RingEquiv.refl ℂ) (princId α) Λ₀ Λ₁ Ω₀ (ι α * Ω₀) := by
  have ha : ι α ≠ 0 := by simp
  have hc : (ι α)⁻¹ ≠ 0 := inv_ne_zero ha
  have H := isHomothetic_scalePeriods Λ₀ _ hc
  have hmem : ∀ z, z ∈ Λ₀.lattice ↔ ∃ x ∈ (1 : FractionalIdeal (𝓞 K)⁰ K), ι x = z := fun z => by
    have := Set.ext_iff.1 hΛ z
    simpa using this
  have hid : ∀ x : K, ((princId α : (Af K)ˣ) : Af K) * algebraMap K (Af K) x = algebraMap K (Af K) (α * x) := fun x => by
    rw [map_mul]; rfl
  refine ⟨scalePeriods Λ₀ _ hc, hΩ, mul_ne_zero ha hΩ, fun _ => rfl, hΛ,
    ⟨FractionalIdeal.spanSingleton _ (α : K)⁻¹, fun x => ?_, ?_⟩, ?_, ?_, fun x x' hx hv => ?_⟩
  · rw [hid, int_iff, FractionalIdeal.mem_spanSingleton, FractionalIdeal.mem_one_iff]
    refine exists_congr fun r => ?_
    rw [Algebra.smul_def]
    constructor
    · rintro rfl; field_simp
    · intro h; rw [h]; field_simp
  · ext z
    have := H (ι α * z)
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
    simp only [SetLike.mem_coe, Set.mem_image, FractionalIdeal.mem_coe, this, hmem, FractionalIdeal.mem_spanSingleton,
      FractionalIdeal.mem_one_iff]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, h⟩
      refine ⟨_, ⟨r, rfl⟩, ?_⟩
      rw [Algebra.smul_def, map_mul, h, map_inv₀]; field_simp
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      refine ⟨_, ⟨r, rfl⟩, ?_⟩
      rw [Algebra.smul_def, map_mul, map_inv₀]; field_simp
  · simp only [RingEquiv.refl_apply, PeriodPair.g₂, H.G_eq]; field_simp
  · simp only [RingEquiv.refl_apply, PeriodPair.g₃, H.G_eq]; field_simp
  · rw [hid, ← map_sub, int_iff] at hv
    have hl : ι (α * x' - x) ∈ Λ₀.lattice := (hmem _).2 ⟨_, hv, rfl⟩
    have e : ι x' = (ι α)⁻¹ * (ι x + ((⟨_, hl⟩ : Λ₀.lattice) : ℂ)) := by
      simp only [map_sub, map_mul]; field_simp; ring
    rw [e, H.weierstrassP_mul, H.derivWeierstrassP_mul, Λ₀.weierstrassP_add_coe, Λ₀.derivWeierstrassP_add_coe]
    simp only [RingEquiv.refl_apply]
    constructor <;> field_simp
end GlobalTheory.LatVal.Model
