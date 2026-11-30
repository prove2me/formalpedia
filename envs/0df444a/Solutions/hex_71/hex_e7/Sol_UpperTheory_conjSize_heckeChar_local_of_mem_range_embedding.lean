-- Prove2me | solution 1 for UpperTheory.conjSize_heckeChar_local_of_mem_range_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:58:07.638898+00:00
-- url     : https://prove2.me/submissions/fd6bb106-67bb-4a91-9ebf-02aad91ffbf7

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_0a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharLocPowEqOneOnLocalUnitsStatement
import Definitions.hex_7c.hex_f6.Def_Development_AutomorphicArithmetic_DivisorFrames_ConjSizeHeckeCharLocalOfMemRangeEmbedding
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a8.hex_d8.Thm_GlobalTheory_HeckeProduct_hchar_productRule
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_HeckeVal_root_value
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_0c.hex_4c.Thm_GlobalTheory_Mem_ValAlg_locK_pow
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_05.hex_70.Thm_GlobalTheory_T_heckeChar_loc_pow_eq_one_on_localUnits
import Theorems.hex_58.hex_ba.Thm_GlobalTheory_T_heckeCharacter_unramified_ae_and_exists_level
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
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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


section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.ConjSize
private theorem exists_pow_eq_span {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) :
    ∃ (h : ℕ) (a : 𝓞 L), 0 < h ∧ a ≠ 0 ∧ v.asIdeal ^ h = Ideal.span {a} := by
  classical
  have hI : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 L)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have hpow : v.asIdeal ^ Fintype.card (ClassGroup (𝓞 L)) ∈ nonZeroDivisors (Ideal (𝓞 L)) :=
    pow_mem hI _
  have hone : ClassGroup.mk0 ⟨_, hpow⟩ = 1 := by
    have h1 := pow_card_eq_one (x := ClassGroup.mk0 ⟨v.asIdeal, hI⟩)
    rw [← map_pow] at h1
    convert h1
    simp
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff hpow).1 hone).principal
  refine ⟨_, a, Fintype.card_pos, ?_, ha⟩
  rintro rfl
  apply nonZeroDivisors.ne_zero hpow
  rw [ha]
  simp
private theorem exists_global {L : Type} [Field L] [NumberField L] (χ : HChar L) (w : HeightOneSpectrum (𝓞 L)) :
    ∃ (k : Lˣ) (N : ℕ), 0 < N ∧ Valued.v ((atFin w k : (w.adicCompletion L)ˣ) : w.adicCompletion L) ≠ 1 ∧
      (χ.inf k * χ.locK w k) ^ N = 1 := by
  classical
  obtain ⟨h, a, hh, ha0, hspan⟩ := exists_pow_eq_span w
  have haw : a ∈ w.asIdeal := by
    have hmem : a ∈ w.asIdeal ^ h := by
      rw [hspan]
      exact Ideal.mem_span_singleton_self a
    exact Ideal.pow_le_self hh.ne' hmem
  have hav : ∀ v : HeightOneSpectrum (𝓞 L), v ≠ w → a ∉ v.asIdeal := by
    intro v hvw hva
    apply hvw
    have hle : w.asIdeal ^ h ≤ v.asIdeal := by
      rw [hspan, Ideal.span_le, Set.singleton_subset_iff]
      exact hva
    have hwv := v.isPrime.le_of_pow_le hle
    exact (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hwv)).symm
  set k := GlobalTheory.Mem.ValAlg.uOf a ha0 with hk
  set S := (GlobalTheory.T.heckeCharacter_unramified_ae_and_exists_level L χ).1.toFinset ∪ {w} with hS
  have hwS : w ∈ S := by simp [hS]
  choose Nf hNf hNa using fun v => GlobalTheory.Mem.ValAlg.locK_pow χ v
  refine ⟨k, ∏ v ∈ S.erase w, Nf v, Finset.prod_pos (fun v _ => hNf v), ?_, ?_⟩
  · have hval : Valued.v ((atFin w k : (w.adicCompletion L)ˣ) : w.adicCompletion L) =
        w.intValuation a := by
      change Valued.v (algebraMap L (w.adicCompletion L) (algebraMap (𝓞 L) L a)) = _
      rw [← IsScalarTower.algebraMap_apply (𝓞 L) L]
      exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation w a).trans
        (HeightOneSpectrum.valuation_of_algebraMap w a)
    rw [hval]
    exact ((HeightOneSpectrum.intValuation_lt_one_iff_mem w a).2 haw).ne
  · have hrule := GlobalTheory.HeckeProduct.hchar_productRule L χ S (by
      intro v hv
      by_contra hc
      exact hv (by simp [hS, hc])) k
    have hfin : ∏ᶠ (v) (_ : v ∉ S), χ.val v ^ ordF v k = 1 := by
      apply finprod_eq_one_of_forall_eq_one
      intro v
      rw [finprod_eq_if]
      split_ifs with hv
      · rfl
      · have hvw : v ≠ w := fun e => hv (by simp [hS, e])
        have h0 : ordF v k = 0 := by
          simp [Formalism.L2.Host.ordF, hk, GlobalTheory.Mem.ValAlg.uOf, HeightOneSpectrum.valuation_of_algebraMap,
            HeightOneSpectrum.intValuation_eq_one_iff.2 (hav v hvw)]
        rw [h0, zpow_zero]
    rw [hfin, mul_one, ← Finset.mul_prod_erase S (fun v => χ.locK v k) hwS, ← mul_assoc] at hrule
    have hrest : (∏ v ∈ S.erase w, χ.locK v k) ^ (∏ v ∈ S.erase w, Nf v) = 1 := by
      rw [← Finset.prod_pow]
      apply Finset.prod_eq_one
      intro v hv
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Nf hv
      rw [hc, pow_mul, hNa v a ha0 (hav v (Finset.ne_of_mem_erase hv)), one_pow]
    have hpow := congrArg (fun z => z ^ (∏ v ∈ S.erase w, Nf v)) hrule
    rw [mul_pow, hrest, mul_one, one_pow] at hpow
    exact hpow
private theorem exists_pow_inf {L : Type} [Field L] [NumberField L] (χ : HChar L) (w : HeightOneSpectrum (𝓞 L))
    (x : (w.adicCompletion L)ˣ) : ∃ (b : Lˣ) (M : ℕ), 0 < M ∧ χ.loc w x ^ M * χ.inf b = 1 := by
  obtain ⟨k, N, hN, hk1, hkN⟩ := exists_global χ w
  set y := atFin w k with hy
  have hx0 : Valued.v (x : w.adicCompletion L) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
  have hy0 : Valued.v (y : w.adicCompletion L) ≠ 0 := (Valuation.ne_zero_iff _).2 y.ne_zero
  obtain ⟨p, hp⟩ : ∃ p : ℤ, Valued.v (x : w.adicCompletion L) = WithZero.exp p :=
    ⟨_, (WithZero.exp_log hx0).symm⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, Valued.v (y : w.adicCompletion L) = WithZero.exp q :=
    ⟨_, (WithZero.exp_log hy0).symm⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hk1 (by rw [hq, WithZero.exp_zero])
  have hunit : IsUnitAt w (x ^ q * y ^ (-p)) := by
    show Valued.v ((x ^ q * y ^ (-p) : (w.adicCompletion L)ˣ) : w.adicCompletion L) = 1
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
      map_zpow₀, hp, hq, ← WithZero.exp_zsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add,
      WithZero.exp_eq_one, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨m, hm, hmx⟩ := GlobalTheory.T.heckeChar_loc_pow_eq_one_on_localUnits L χ w _ hunit
  have hinf : (χ.locK w k) ^ N = (χ.inf k ^ N)⁻¹ := by
    rw [mul_pow] at hkN
    exact eq_inv_of_mul_eq_one_right hkN
  have key : (χ.loc w x) ^ (q * m * N) * χ.inf (k ^ (p * m * N)) = 1 := by
    rw [map_mul, map_zpow, map_zpow] at hmx
    have hly : χ.loc w y = χ.locK w k := rfl
    rw [hly] at hmx
    rw [map_zpow]
    have hY : (χ.locK w k) ^ (-(p * m * N)) = (χ.inf k) ^ (p * m * N) := by
      rw [show -(p * (m : ℤ) * N) = (N : ℤ) * (-(p * m)) by ring, zpow_mul, zpow_natCast, hinf,
        inv_zpow', neg_neg, ← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    rw [← hY]
    have hmN := congrArg (fun z => z ^ N) hmx
    simp only [one_pow] at hmN
    rw [← hmN, ← pow_mul, ← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul]
    congr 2 <;> push_cast <;> ring
  have hQ : q * m * N ≠ 0 := by positivity
  rcases Int.natAbs_eq (q * m * N) with h | h
  · refine ⟨k ^ (p * m * N), (q * m * N).natAbs, Int.natAbs_pos.2 hQ, ?_⟩
    rw [← zpow_natCast, ← h]
    exact key
  · refine ⟨(k ^ (p * m * N))⁻¹, (q * m * N).natAbs, Int.natAbs_pos.2 hQ, ?_⟩
    rw [h, zpow_neg, zpow_natCast] at key
    rw [map_inv, ← inv_mul_eq_one.1 key, mul_inv_cancel]
private theorem exists_qbar_embedding_lift {K : Type} [Field K] [NumberField K] (ι τ : K →+* ℂ) (y : K) :
    ∃ ψ : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ, ∃ hy : ι y ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, ψ ⟨ι y, hy⟩ = τ y := by
  have hjmem : ∀ t : K, ι t ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := fun t =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algHom ι.toRatAlgHom)
  haveI hQ : Algebra.IsAlgebraic ℚ Formalism.MainNotions.TaylorLogMetric.Qbar := algebraicClosure.isAlgebraic ℚ ℂ
  let j : K →+* Formalism.MainNotions.TaylorLogMetric.Qbar := ι.codRestrict Formalism.MainNotions.TaylorLogMetric.Qbar hjmem
  letI : Algebra K Formalism.MainNotions.TaylorLogMetric.Qbar := j.toAlgebra
  letI : Algebra K ℂ := τ.toAlgebra
  haveI : IsScalarTower ℚ K Formalism.MainNotions.TaylorLogMetric.Qbar := IsScalarTower.of_algebraMap_eq fun r =>
    congrArg (fun f : ℚ →+* Formalism.MainNotions.TaylorLogMetric.Qbar => f r)
      (Subsingleton.elim (algebraMap ℚ Formalism.MainNotions.TaylorLogMetric.Qbar)
        ((algebraMap K Formalism.MainNotions.TaylorLogMetric.Qbar).comp (algebraMap ℚ K)))
  haveI : Algebra.IsAlgebraic K Formalism.MainNotions.TaylorLogMetric.Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  refine ⟨(IsAlgClosed.lift : Formalism.MainNotions.TaylorLogMetric.Qbar →ₐ[K] ℂ).toRingHom, hjmem y, ?_⟩
  exact (IsAlgClosed.lift : Formalism.MainNotions.TaylorLogMetric.Qbar →ₐ[K] ℂ).commutes y
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.ConjSize
namespace UpperTheory
theorem _root_.solution :
    ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (χ : Formalism.L2.Host.HChar L) {I : Type} [Fintype I] (φ : I → L →+* ℂ) (n : I → ℤ), χ.HasInf φ n → ∀ {K : Type} [Field K] [NumberField K] (ι τ : K →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (x : (w.adicCompletion L)ˣ), ((χ.loc w x : ℂˣ) : ℂ) ∈ Set.range ι → GlobalTheory.ConjSize.Un ι τ ((χ.loc w x : ℂˣ) : ℂ) := by
  intro L _ _ _ χ I _ φ n hχ K _ _ ι τ w x hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨b, M, hM, hb⟩ := exists_pow_inf χ w x
  have hz : ((χ.loc w x : ℂˣ) : ℂ) ^ M * ∏ i, ((φ i) (b : L) / (‖(φ i) (b : L)‖ : ℂ)) ^ n i = 1 := by
    rw [← hχ b]
    have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) hb
    simpa using h1
  obtain ⟨hzQ, hψ⟩ := GlobalTheory.HeckeVal.root_value φ n b _ M hM hz
  obtain ⟨ψ, hyQ, hψy⟩ := exists_qbar_embedding_lift ι τ y
  refine ⟨y, hy, ?_⟩
  have heq : (⟨_, hzQ⟩ : Formalism.MainNotions.TaylorLogMetric.Qbar) = ⟨ι y, hyQ⟩ := Subtype.ext hy.symm
  rw [← hψy, ← heq]
  apply hψ ℂ ψ
  intro σ
  rw [← RingHom.comp_apply ψ σ, ← RingHom.comp_apply ψ σ, IsCMField.complexEmbedding_complexConj]
  simp
end UpperTheory
