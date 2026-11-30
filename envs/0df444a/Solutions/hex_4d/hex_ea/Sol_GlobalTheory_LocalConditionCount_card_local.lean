-- Prove2me | solution 1 for GlobalTheory.LocalConditionCount.card_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:42:59.421454+00:00
-- url     : https://prove2.me/submissions/cef23054-ebc4-41e6-bb86-96b5b1c9c629

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_82.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisEmbeddingCount
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralNormLe
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetup
import Theorems.hex_d7.hex_de.Thm_GlobalTheory_LocalConditionCount_card_span
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_LocalConditionCount_finite_and_finrank
import Theorems.hex_30.hex_fa.Thm_GlobalTheory_LocalConditionCount_card_subquotient
import Theorems.hex_5f.hex_b3.Thm_GlobalTheory_LocalConditionCount_finrank_eq_add_quotient
import Theorems.hex_28.hex_f2.Thm_GlobalTheory_LocalConditionCount_B1_le_Z1f
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ae.hex_ec.Thm_GlobalTheory_BlochKatoIntegralScalars_compactSpace_GK
import Theorems.hex_75.hex_64.Thm_GlobalTheory_BlochKatoRank_exists_integral
import Theorems.hex_aa.hex_7f.Thm_GlobalTheory_EmbInj_toLL_inj
import Theorems.hex_4d.hex_08.Thm_GlobalTheory_LocalH1Finiteness_finite_continuous_cocycles_localGaloisRep
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_LocalH1Finiteness_rep_apply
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
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.LocalConditionCount
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O)
set_option maxHeartbeats 1600000
namespace GlobalTheory.LocalConditionCount
theorem _root_.solution [IsDiscreteValuationRing O] [IsTopologicalRing O] (hO : IsAdic (IsLocalRing.maximalIdeal O))
    (hfin : Formalism.GaloisCohomology.LocalFinitenessK) (P : LocPrime l) {m : ℕ} (T : ↥Gw →* GL (Fin m) O)
    (hT : Continuous fun g => ((T g : GL (Fin m) O) : Matrix (Fin m) (Fin m) O))
    (h0 : Formalism.WeaklyAdmissibleFiltrations.H0V (Bw.rep T) = ⊥) {Λ K : Type} [CommRing Λ] [Algebra O Λ] [AddCommGroup K] [Module Λ K] [Finite K]
    [TopologicalSpace K] [DiscreteTopology K]
    (hK : ∀ a ∈ IsLocalRing.maximalIdeal O, ∀ b : K, algebraMap O Λ a • b = 0)
    (ρ : Representation Λ ↥Gw (Fin m → K))
    (hρ : ∀ g x a, ρ g x a = ∑ b, algebraMap O Λ ((T g : Matrix (Fin m) (Fin m) O) a b) • x b) :
    Nat.card (Submodule.span Λ {x : H1 ρ | ∃ (z : Z1 ρ) (c : ↥(GK Bw.Kw) → Fin m → ↥Bw.LL.1) (y : ↥Gw → Fin m → O) (b : K),
      c ∈ Formalism.WeaklyAdmissibleFiltrations.finiteCocycles (P.PD Bw.Kw) (Bw.rep T) ∧ (∀ g a, c (Bw.e g) a = Bw.toLL (y g a)) ∧
      (∀ g a, (z : ↥Gw → Fin m → K) g a = algebraMap O Λ (y g a) • b) ∧ x = Submodule.Quotient.mk z}) =
    Nat.card (H0 ρ) * Nat.card K ^ Module.finrank ↥Bw.LL.1 (Formalism.WeaklyAdmissibleFiltrations.FiniteCohomology (P.PD Bw.Kw) (Bw.rep T)) := by
  classical
  letI := Bw.toLL.toAlgebra
  haveI := isFractionRing_LL Bw
  haveI := GlobalTheory.BlochKatoIntegralScalars.compactSpace_GK Bw.Kw
  have hinj := GlobalTheory.EmbInj.toLL_inj Bw
  set W := Formalism.WeaklyAdmissibleFiltrations.finiteCocycles (P.PD Bw.Kw) (Bw.rep T) with hWdef
  haveI := GlobalTheory.LocalH1Finiteness.finite_continuous_cocycles_localGaloisRep Bw hfin T hT
  haveI : FiniteDimensional ↥Bw.LL.1 W :=
    Submodule.finiteDimensional_of_le (S₂ := Formalism.WeaklyAdmissibleFiltrations.continuousCocycles (Bw.rep T)) fun c hc => hc.1
  have hsm : ∀ (c : O) (y : ↥Gw → Fin m → O), (fun h a => Bw.toLL ((c • y) (Bw.e.symm h) a)) =
      Bw.toLL c • fun h a => Bw.toLL (y (Bw.e.symm h) a) := fun c y => by funext h a; simp
  let Z : Submodule O (↥Gw → Fin m → O) :=
    { carrier := {y | (fun h a => Bw.toLL (y (Bw.e.symm h) a)) ∈ W}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, map_zero]
        exact W.zero_mem
      add_mem' := fun {a b} ha hb => by
        have := W.add_mem ha hb
        simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add]
        exact this
      smul_mem' := fun c y hy => by
        rw [Set.mem_ofPred_eq, hsm]
        exact W.smul_mem _ hy }
  have hZ : ∀ y, y ∈ Z ↔ (fun h a => Bw.toLL (y (Bw.e.symm h) a)) ∈ W := fun _ => Iff.rfl
  obtain ⟨hZf, hZr⟩ := finite_and_finrank Bw.e.toEquiv W Z hZ fun w hw => by
    obtain ⟨d, hd, f, -, hf⟩ := GlobalTheory.BlochKatoRank.exists_integral Bw w hw.1.1
    exact ⟨d, hd, f, hf⟩
  have hcard := card_span hK Z fun c z hc hz => by
    rw [hZ, hsm] at hz
    exact (W.smul_mem_iff ((map_ne_zero_iff _ hinj).2 hc)).1 hz
  have hBW := B1_le_Z1f Bw P T hT
  have hcob : Function.Injective (Formalism.WeaklyAdmissibleFiltrations.cob (Bw.rep T)) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have : x ∈ Formalism.WeaklyAdmissibleFiltrations.H0V (Bw.rep T) := (Submodule.mem_iInf _).2 fun g => congrFun hx g
    rwa [h0] at this
  have hdim : Module.finrank ↥Bw.LL.1 W = m + Module.finrank ↥Bw.LL.1 (Formalism.WeaklyAdmissibleFiltrations.FiniteCohomology (P.PD Bw.Kw) (Bw.rep T)) := by
    have := finrank_eq_add_quotient _ hcob W hBW
    rw [Module.finrank_fin_fun] at this
    exact this
  set S : Set (↥Gw → Fin m → K) := {f | ∃ y ∈ Z, ∃ b : K, ∀ g a, f g a = algebraMap O Λ (y g a) • b} with hS
  have hb : ∀ b : K, Continuous fun o : O => algebraMap O Λ o • b := fun b => by
    let μ : O →+ K := ⟨⟨fun o => algebraMap O Λ o • b, by simp⟩, fun _ _ => by simp [add_smul]⟩
    refine continuous_of_continuousAt_zero μ ?_
    rw [ContinuousAt, map_zero, nhds_discrete K, Filter.tendsto_pure]
    have ho : IsOpen ((IsLocalRing.maximalIdeal O ^ 1 : Ideal O) : Set O) := (isAdic_iff.1 hO).1 1
    rw [pow_one] at ho
    filter_upwards [ho.mem_nhds (zero_mem _)] with o ho
    exact hK o ho b
  have hSZ : ∀ f ∈ S, f ∈ Z1 ρ := by
    rintro f ⟨y, hy, b, hf⟩
    have hy' := ((hZ y).1 hy).1
    constructor
    · refine continuous_pi fun a => ?_
      simp only [hf]
      refine (hb b).comp ?_
      have h1 : Continuous fun g => Bw.toLL (y (Bw.e.symm (Bw.e g)) a) :=
        ((continuous_apply a).comp hy'.1).comp Bw.e_cont
      simp only [MulEquiv.symm_apply_apply] at h1
      have h2 : Continuous fun g => Bw.eO (y g a) := h1.subtype_mk fun g => (Bw.eO (y g a)).2
      exact (Bw.eO_symm_cont.comp h2).congr fun g => Bw.eO.symm_apply_apply _
    · intro g h
      funext a
      have h1 := congrFun (hy'.2 (Bw.e g) (Bw.e h)) a
      simp only [← map_mul, MulEquiv.symm_apply_apply, Pi.add_apply, GlobalTheory.LocalH1Finiteness.rep_apply, ← map_sum,
        ← map_add] at h1
      simp only [Pi.add_apply, hρ, hf, hinj h1, map_add, map_sum, map_mul, add_smul, Finset.sum_smul, mul_smul]
  have hBS : B1 ρ ≤ Submodule.span Λ S := by
    rintro _ ⟨x, rfl⟩
    rw [← Finset.univ_sum_single x, map_sum]
    refine Submodule.sum_mem _ fun j _ => Submodule.subset_span
      ⟨fun g a => (T g : Matrix (Fin m) (Fin m) O) a j - (Pi.single j 1 : Fin m → O) a, ?_, x j, fun g a => ?_⟩
    · rw [hZ]
      refine hBW ⟨Pi.single j 1, funext fun h => funext fun a => ?_⟩
      change Bw.rep T h (Pi.single j 1) a - (Pi.single j 1 : Fin m → ↥Bw.LL.1) a = _
      rw [GlobalTheory.LocalH1Finiteness.rep_apply]
      simp [Pi.single_apply, apply_ite Bw.toLL]
    · rw [amitsur_d0_apply, Pi.sub_apply, hρ]
      simp [Pi.single_apply, apply_ite (algebraMap O Λ), sub_smul, ite_smul]
  have hspan : Submodule.span Λ {x : H1 ρ | ∃ (z : Z1 ρ) (c : ↥(GK Bw.Kw) → Fin m → ↥Bw.LL.1) (y : ↥Gw → Fin m → O) (b : K),
      c ∈ W ∧ (∀ g a, c (Bw.e g) a = Bw.toLL (y g a)) ∧
      (∀ g a, (z : ↥Gw → Fin m → K) g a = algebraMap O Λ (y g a) • b) ∧ x = Submodule.Quotient.mk z} =
      ((Submodule.span Λ S).comap (Z1 ρ).subtype).map ((B1 ρ).comap (Z1 ρ).subtype).mkQ := by
    have e1 : Submodule.span Λ S = (Submodule.span Λ ((Z1 ρ).subtype ⁻¹' S)).map (Z1 ρ).subtype := by
      rw [Submodule.map_span, Set.image_preimage_eq_of_subset fun f hf => ⟨⟨f, hSZ f hf⟩, rfl⟩]
    rw [e1, Submodule.comap_map_eq_of_injective (Z1 ρ).subtype_injective, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨z, c, y, b, hc, hy, hz, rfl⟩
      refine ⟨z, ⟨y, ?_, b, hz⟩, rfl⟩
      rw [hZ]
      simp only [← hy, MulEquiv.apply_symm_apply]
      exact hc
    · rintro ⟨z, ⟨y, hy, b, hz⟩, rfl⟩
      exact ⟨z, _, y, b, (hZ y).1 hy, fun g a => by rw [MulEquiv.symm_apply_apply], hz, rfl⟩
  have h1 := card_subquotient (B1 ρ) (Submodule.span Λ S) (Z1 ρ) hBS (Submodule.span_le.2 hSZ)
  have hk : LinearMap.ker (d0 ρ) = H0 ρ := by
    ext x
    simp [mem_riemannRochSpace_iff_regularAt_everywhere, funext_iff (f := d0 ρ x), sub_eq_zero]
  have h2 : Nat.card K ^ m = Nat.card (H0 ρ) * Nat.card (B1 ρ) := by
    rw [← hk, B1, ← Nat.card_congr (d0 ρ).quotKerEquivRange.toEquiv, ← Submodule.card_eq_card_quotient_mul_card,
      Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
  have h3 : Nat.card (B1 ρ) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact pow_ne_zero m Nat.card_pos.ne' h2
  rw [hcard, hZr, hdim, pow_add, h2, ← hspan] at h1
  apply mul_left_cancel₀ h3
  rw [← h1]
  ring
end GlobalTheory.LocalConditionCount
