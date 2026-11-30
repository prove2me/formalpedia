-- Prove2me | solution 1 for GlobalTheory.TameDesign.firstLocalChar_wild_eq_one_away_from_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:27:31.358303+00:00
-- url     : https://prove2.me/submissions/978d60b7-f1e7-44f3-b2d6-9126ced2af46

import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_44.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConditionsEveryLocalisation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def
import Theorems.hex_fb.hex_ed.Thm_GlobalTheory_mem_of_wild_of_pow_mem_open_normal
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
namespace GlobalTheory.TameDesign
open scoped Pointwise
private theorem wild_mem_Ine {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    {A : ValuationSubring Ω} {σ : Formalism.ConjugateSelfDual.G E Ω}
    (hσ : ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1) : σ ∈ Ine (F := E) A := by
  have hv : ∀ y : Ω, A.valuation (σ y) = A.valuation y := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have h := A.valuation.map_one_add_of_lt (hσ y hy)
    rw [add_sub_cancel, map_div₀, div_eq_one_iff_eq (by simpa using hy)] at h
    exact h
  refine ⟨?_, fun x hx => ?_⟩
  · show σ • A = A
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      ← A.valuation_le_one_iff, ← A.valuation_le_one_iff, ← hv, mul_inv_apply]
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have e : σ x - x = (σ x / x - 1) * x := by field_simp
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hx) (hσ x hx0)
section General
variable {Γ R : Type} [Group Γ] [CommRing R]
private theorem mem_ker_char_iff (J : Ideal R) (χ : Γ →* Rˣ) (g : Γ) :
    g ∈ ((Units.map (Ideal.Quotient.mk J).toMonoidHom).comp χ).ker ↔ ((χ g : Rˣ) : R) - 1 ∈ J := by
  rw [MonoidHom.mem_ker, Units.ext_iff, ← Ideal.Quotient.eq]
  rfl
private theorem isOpen_ker_char [TopologicalSpace Γ] [TopologicalSpace R] [IsTopologicalRing R]
    (J : Ideal R) (hJ : IsOpen (J : Set R)) (χ : Γ →* Rˣ)
    (hχ : Continuous fun g => ((χ g : Rˣ) : R)) :
    IsOpen (((Units.map (Ideal.Quotient.mk J).toMonoidHom).comp χ).ker : Set Γ) := by
  have : (((Units.map (Ideal.Quotient.mk J).toMonoidHom).comp χ).ker : Set Γ) =
      (fun g => ((χ g : Rˣ) : R) - 1) ⁻¹' (J : Set R) := by
    ext g
    simp only [SetLike.mem_coe, mem_ker_char_iff, Set.mem_preimage]
  rw [this]
  exact hJ.preimage (hχ.sub continuous_const)
end General
section Wild
variable {E Ω R : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)}
omit [TopologicalSpace R] [IsTopologicalRing R] in
private theorem eq_zero_of_mem_pow (x : R) (h : ∀ m, x ∈ IsLocalRing.maximalIdeal R ^ (m + 1)) : x = 0 := by
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top, Ideal.mem_iInf]
  exact fun m => Ideal.pow_le_pow_right (Nat.le_succ m) (h m)
private theorem char_eq_one_of_wild (hR : IsAdic (IsLocalRing.maximalIdeal R)) (hA : IsPlaceOver A v) (n : ℕ)
    (hv : ((n : ℕ) : 𝓞 E) ∉ v.asIdeal) (χ : Formalism.ConjugateSelfDual.G E Ω →* Rˣ) (hχ : Continuous fun g => ((χ g : Rˣ) : R))
    (σ : Formalism.ConjugateSelfDual.G E Ω) (hσ : ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1) (h1 : χ σ ^ n = 1) : χ σ = 1 := by
  rw [Units.ext_iff, Units.val_one, ← sub_eq_zero]
  refine eq_zero_of_mem_pow _ fun m => ?_
  rw [← mem_ker_char_iff]
  refine GlobalTheory.mem_of_wild_of_pow_mem_open_normal E Ω A v hA _ inferInstance
    (isOpen_ker_char _ ((isAdic_iff.mp hR).1 _) χ hχ) σ n hv hσ ?_
  rw [mem_ker_char_iff, map_pow, h1]
  simp
end Wild
end GlobalTheory.TameDesign
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.TameDesign
open scoped Pointwise
namespace GlobalTheory.TameDesign
theorem _root_.solution (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E))
    (hvl : v ∉ placesOver D.host.E (D.nd.l i)) (σ : GE D.nd) (hσ : σ ∈ wildSet D.nd (D.nd.plOm.1 v)) :
    D.nd.chi i 1 σ = 1 := by
  have hA : IsPlaceOver (D.nd.plOm.1 v) v := D.nd.plOm.2 v
  have hI : σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 v) := wild_mem_Ine hσ
  have hvl' : v ∉ placesOver D.host.E (D.ntw.l (D.ntw.twOf i)) := by rwa [D.ntw.twOf_l]

  have hψ : D.ntw.psiL i σ = 1 := by
    obtain ⟨n, hn⟩ := D.ntw.psiL_ord i σ
    have hmem := GlobalTheory.mem_of_wild_of_pow_mem_open_normal _ _ (D.nd.plOm.1 v) v hA (D.ntw.psiL i).ker
      inferInstance (D.ntw.psiL_open i) σ (D.nd.l i ^ n) ?_ hσ (by rw [MonoidHom.mem_ker, map_pow, hn])
    · exact hmem
    · intro h
      apply hvl
      have hp : (D.nd.l i).Prime := Fact.out
      exact v.isPrime.mem_of_pow_mem n (by simpa using h)

  have hc : D.ntw.chi1 (D.ntw.twOf i) (D.nd.j i) (D.ntw.twSide i) σ = 1 := by
    by_cases hpD : v ∈ D.ntw.pD (D.ntw.twOf i)
    · have h15 := D.ntw.delta_15 (D.ntw.twOf i) v hpD _ hA
      have hd : D.ntw.delta (D.ntw.twOf i) σ ^ 15 = 1 := by
        have h := pow_card_eq_one'
          (G := (Ine (F := D.host.E) (D.nd.plOm.1 v)).map (D.ntw.delta (D.ntw.twOf i)))
          (x := ⟨_, σ, hI, rfl⟩)
        rw [h15] at h
        exact congrArg Subtype.val h
      have h15v : ((15 : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal := by
        intro h
        have hN := D.ntw.delta_tame (D.ntw.twOf i) v hpD
        have hm : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal := Ideal.absNorm_mem _
        have e : Ideal.absNorm v.asIdeal = 15 * (Ideal.absNorm v.asIdeal / 15) + 1 := by omega
        rw [e] at hm
        push_cast at hm
        have h1 : (1 : 𝓞 D.host.E) ∈ v.asIdeal := by
          have := v.asIdeal.sub_mem hm (v.asIdeal.mul_mem_right (((Ideal.absNorm v.asIdeal / 15 : ℕ)) : 𝓞 D.host.E) (by simpa using h))
          simpa using this
        exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      refine char_eq_one_of_wild (D.ntw.twistBaseCoefficientRing_isAdic _) hA 15 h15v _
        (D.ntw.twistCharacterFamily_continuous _ _ _) σ hσ ?_
      rw [D.ntw.twistCharacterFamily_at_auxiliaryPlaces _ _ _ v hpD _ hA σ hI]
      split_ifs
      · exact hd
      · rw [inv_pow, hd, inv_one]
    · by_cases hg : ∃ k, v ∈ placesOver D.host.E (D.host.g k)
      · obtain ⟨k, hvg⟩ := hg
        have hg1 : ((D.host.g k - 1 : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal := fun hm => by
          refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
          have := v.asIdeal.sub_mem hvg hm
          rwa [Nat.cast_sub (D.host.g_prime k).one_le, Nat.cast_one, sub_sub_cancel] at this
        exact char_eq_one_of_wild (D.ntw.twistBaseCoefficientRing_isAdic _) hA _ hg1 _
          (D.ntw.twistCharacterFamily_continuous _ _ _) σ hσ (D.ntw.twistCharacterFamily_tame _ _ _ k v hvg hvl' _ hA σ hI)
      · push_neg at hg
        exact D.ntw.twistCharacterFamily_unramified _ _ _ v hvl' hg hpD _ hA σ hI
  rw [D.ntw.chi_tw i]
  simp [hψ, hc]
end GlobalTheory.TameDesign
