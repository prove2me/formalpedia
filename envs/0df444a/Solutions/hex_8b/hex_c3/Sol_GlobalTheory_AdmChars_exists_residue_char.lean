-- Prove2me | solution 1 for GlobalTheory.AdmChars.exists_residue_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:38.61472+00:00
-- url     : https://prove2.me/submissions/87ff3dcd-429d-46fd-9b43-a76aae7d7e86

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Theorems.hex_98.hex_33.Thm_GlobalTheory_AdmChars_valuation_int_eq_one
import Theorems.hex_44.hex_82.Thm_GlobalTheory_AdmChars_not_valuation_natCast_lt_one
import Theorems.hex_20.hex_57.Thm_GlobalTheory_AdmChars_valuation_root
import Theorems.hex_61.hex_71.Thm_GlobalTheory_AdmChars_exists_kummer_char
import Theorems.hex_ea.hex_35.Thm_GlobalTheory_AdmChars_valuation_pow_sub_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_95.hex_fe.Thm_Formalism_HC_D7_eq_of_pow_eq_one
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_HeckeGal_IsLAdicOf_pow_eq_one
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_63.hex_f1.Thm_ReciprocityTheory_Gal_eq_of_pow_eq_one
import Theorems.hex_d3.hex_0d.Thm_ReciprocityTheory_Gal_eq_one_of_pow_eq_one
import Theorems.hex_86.hex_ea.Thm_ReciprocityTheory_Gal_valuation_eq_one_of_pow_eq_one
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.AdmChars
theorem _root_.solution [IsAlgClosure E Ω] {N : ℕ} {P : HeightOneSpectrum (𝓞 E)} (hN : (N : 𝓞 E) ∉ P.asIdeal)
    {A : ValuationSubring Ω} (hA : IsPlaceOver A P) {σ : G E Ω} (hF : IsFrob A (normV P) σ)
    (hσ : ∀ y : Ω, y ^ N = 1 → σ y = y) :
    ∃ ω : Eˣ →* Multiplicative (ZMod N),
      (∀ (α : Eˣ) (y : Ω), y ^ N = algebraMap E Ω (α : E) → σ y = y → ω α = 1) ∧
      (∀ (α : Eˣ) (x : 𝓞 E), (α : E) = x → x - 1 ∈ P.asIdeal → ω α = 1) ∧
      ∀ c, ∃ (α : Eˣ) (x : 𝓞 E), (α : E) = x ∧ x ∉ P.asIdeal ∧ ω α = c := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (by simp)
  have : NeZero N := ⟨hN0⟩
  have : NeZero (N : Ω) := ⟨Nat.cast_ne_zero.2 hN0⟩
  have hNA := not_valuation_natCast_lt_one hA hN
  have : P.asIdeal.IsMaximal := P.isMaximal
  let : Field (𝓞 E ⧸ P.asIdeal) := Ideal.Quotient.field _
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (𝓞 E ⧸ P.asIdeal)ˣ)
  have hq : normV P = orderOf g + 1 := by
    have : 0 < Nat.card (𝓞 E ⧸ P.asIdeal) := Nat.card_pos
    rw [hg, Nat.card_units, normV]
    omega
  have hcong : ∀ y : Ω, A.valuation y = 1 → A.valuation (σ y / y - y ^ orderOf g) < 1 := fun y hy => by
    have h0 : y ≠ 0 := by rintro rfl; simp at hy
    have e : σ y / y - y ^ orderOf g = (σ y - y ^ normV P) / y := by rw [hq]; field_simp; ring
    rw [e, map_div₀, hy, div_one]
    exact hF.2 y hy.le
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω N
  obtain ⟨m, hm⟩ : N ∣ orderOf g := by
    have h1 := hcong ζ (valuation_eq_one_of_pow_eq_one A hN0 hζ.pow_eq_one)
    rw [hσ ζ hζ.pow_eq_one, div_self (hζ.ne_zero hN0)] at h1
    exact hζ.dvd_of_pow_eq_one _ (eq_of_pow_eq_one A hNA (one_pow _)
      (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) h1).symm
  obtain ⟨ω, hω⟩ := exists_kummer_char (N := N) σ hσ
  have hres : ∀ (α : Eˣ) (x : 𝓞 E), (α : E) = x → x ∉ P.asIdeal → ∀ k : ℕ,
      (ω α ^ k = 1 ↔ x ^ (m * k) - 1 ∈ P.asIdeal) := fun α x e hx k => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E Ω (α : E)) (NeZero.pos N)
    have h1 : A.valuation y = 1 := valuation_root hN0 (by rw [hy, e]; exact valuation_int_eq_one hA hx)
    have h2 := hcong y h1
    rw [← hω α y hy] at h2
    have hr : ∀ z : rootsOfUnity N Ω, ((z : Ωˣ) : Ω) ^ N = 1 := fun z => (mem_rootsOfUnity' _ _).1 z.2
    have h3 := valuation_pow_sub_pow (valuation_eq_one_of_pow_eq_one A hN0 (hr _)).le
      (by rw [map_pow, h1, one_pow]) h2 k
    have e2 : algebraMap E Ω ((x ^ (m * k) - 1 : 𝓞 E) : E) = (y ^ orderOf g) ^ k - 1 := by
      rw [hm, ← pow_mul, mul_assoc, pow_mul y N, hy, e]
      simp
    have e3 : (((ω α : rootsOfUnity N Ω) : Ωˣ) : Ω) ^ k = (((ω α ^ k : rootsOfUnity N Ω) : Ωˣ) : Ω) := by simp
    rw [e3] at h3
    rw [← hA, e2]
    constructor
    · intro h
      rw [h] at h3
      rw [Valuation.map_sub_swap]
      exact h3
    · intro h
      refine Subtype.ext (Units.ext (eq_one_of_pow_eq_one A hNA (hr _) ?_))
      have := Valuation.map_add_lt _ h3 h
      rwa [sub_add_sub_cancel] at this
  have hcard : Nat.card (rootsOfUnity N Ω) = N := HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N
  let ι : rootsOfUnity N Ω ≃* Multiplicative (ZMod N) := mulEquivOfCyclicCardEq (by rw [hcard]; simp)
  refine ⟨ι.toMonoidHom.comp ω, fun α y hy h => ?_, fun α x e hx => ?_, fun c => ?_⟩
  · have h0 : y ≠ 0 := fun h => by
      rw [h, zero_pow hN0] at hy
      simpa using hy.symm
    have : ω α = 1 := Subtype.ext (Units.ext (by rw [hω α y hy, h, div_self h0]; rfl))
    rw [MonoidHom.comp_apply, this, map_one]
  · have hx' : x ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using P.asIdeal.sub_mem h hx))
    have := (hres α x e hx' 1).2 (by
      rw [← Ideal.Quotient.eq, map_one] at hx ⊢
      rw [map_pow, hx, one_pow])
    rw [pow_one] at this
    rw [MonoidHom.comp_apply, this, map_one]
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 E ⧸ P.asIdeal)
    have hx' : x ∉ P.asIdeal := fun h => g.ne_zero (by rw [← hx]; exact Ideal.Quotient.eq_zero_iff_mem.2 h)
    have h0 : (x : E) ≠ 0 := fun h => hx' (by rw [show x = 0 by exact_mod_cast h]; exact zero_mem _)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact (orderOf_pos g).ne' hm)
    have hord : orderOf (ω (Units.mk0 _ h0)) = N := by
      refine Nat.dvd_antisymm ((orderOf_dvd_natCard _).trans hcard.dvd) ?_
      have := (hres (Units.mk0 _ h0) x rfl hx' _).1 (pow_orderOf_eq_one _)
      rw [← Ideal.Quotient.eq, map_one, map_pow, hx, ← Units.val_pow_eq_pow_val, Units.val_eq_one,
        ← orderOf_dvd_iff_pow_eq_one, hm, mul_comm] at this
      exact Nat.dvd_of_mul_dvd_mul_left hm0 this
    have htop : Subgroup.zpowers (ω (Units.mk0 _ h0)) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 (htop ▸ Subgroup.mem_top (ι.symm c)) :
      ι.symm c ∈ Submonoid.powers (ω (Units.mk0 _ h0)))
    refine ⟨Units.mk0 _ h0 ^ k, x ^ k, by simp, fun h => hx' (P.isPrime.mem_of_pow_mem k h), ?_⟩
    have hk' : ω (Units.mk0 _ h0) ^ k = ι.symm c := hk
    rw [MonoidHom.comp_apply, map_pow, hk']
    exact ι.apply_symm_apply c
end GlobalTheory.AdmChars
