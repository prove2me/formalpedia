-- Prove2me | solution 1 for GlobalTheory.LocStab.lt_one_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:35:31.96074+00:00
-- url     : https://prove2.me/submissions/6732f3e0-57e5-40ff-83e4-35a0a5cc0214

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroup
import Theorems.hex_e0.hex_92.Thm_GlobalTheory_LocStab_exists_compare
import Theorems.hex_de.hex_f2.Thm_GlobalTheory_LocStab_norm_int_le
import Theorems.hex_de.hex_fc.Thm_GlobalTheory_LocStab_norm_unit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LocStab
theorem _root_.solution (c c' : E →+* PadicAlgCl l) (v : HeightOneSpectrum (𝓞 E))
    (hc : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1)
    (hc' : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c' (x : E)‖ < 1) (x : E) (hx : ‖c x‖ < 1) :
    ‖c' x‖ < 1 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨a, b, hbm, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
  have hb : (b : E) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbm
  subst hab
  have hcb : ∀ φ : E →+* PadicAlgCl l, ‖φ (b : E)‖ ≠ 0 := fun φ => by
    rw [norm_ne_zero_iff]
    exact (map_ne_zero φ).mpr hb
  obtain ⟨d, t, hd, h | h⟩ := exists_compare v a b
  ·
    exfalso
    have ha : (a : E) ≠ 0 := by
      intro ha
      apply hx0
      show (a : E) / (b : E) = 0
      rw [ha, zero_div]
    have hE : (d : E) * b = t * a := by exact_mod_cast congrArg (fun z : 𝓞 E => (z : E)) h
    have hmul : ‖c (d : E)‖ * ‖c (b : E)‖ = ‖c (t : E)‖ * ‖c (a : E)‖ := by
      rw [← norm_mul, ← norm_mul, ← map_mul c, ← map_mul c, hE]
    rw [norm_unit c v hc hd, one_mul] at hmul
    have hca : 0 < ‖c (a : E)‖ := norm_pos_iff.mpr ((map_ne_zero c).mpr ha)
    have hct : 0 < ‖c (t : E)‖ := by
      rcases (norm_nonneg (c (t : E))).lt_or_eq with h' | h'
      · exact h'
      · rw [← h', zero_mul] at hmul
        exact absurd hmul (hcb c)
    have htle := norm_int_le c t
    change ‖c ((a : E) / (b : E))‖ < 1 at hx
    rw [map_div₀, norm_div, hmul, div_lt_one (mul_pos hct hca)] at hx
    nlinarith
  ·
    have hE : (d : E) * a = t * b := by exact_mod_cast congrArg (fun z : 𝓞 E => (z : E)) h
    have hmul : ∀ φ : E →+* PadicAlgCl l, (∀ y : 𝓞 E, y ∈ v.asIdeal ↔ ‖φ (y : E)‖ < 1) →
        ‖φ (a : E)‖ = ‖φ (t : E)‖ * ‖φ (b : E)‖ := by
      intro φ hφ
      have h1 : ‖φ (d : E)‖ * ‖φ (a : E)‖ = ‖φ (t : E)‖ * ‖φ (b : E)‖ := by
        rw [← norm_mul, ← norm_mul, ← map_mul φ, ← map_mul φ, hE]
      rwa [norm_unit φ v hφ hd, one_mul] at h1
    change ‖c ((a : E) / (b : E))‖ < 1 at hx
    rw [map_div₀, norm_div, hmul c hc, mul_div_assoc, div_self (hcb c), mul_one] at hx
    have ht : t ∈ v.asIdeal := (hc t).mpr hx
    have h2 := (hc' t).mp ht
    show ‖c' ((a : E) / (b : E))‖ < 1
    rw [map_div₀, norm_div, hmul c' hc', mul_div_assoc, div_self (hcb c'), mul_one]
    exact h2
end GlobalTheory.LocStab
