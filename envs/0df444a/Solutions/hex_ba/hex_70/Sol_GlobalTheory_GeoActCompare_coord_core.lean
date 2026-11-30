-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.coord_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:31.847651+00:00
-- url     : https://prove2.me/submissions/442259e3-baa8-487d-9895-780309ae6fb0

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix nonZeroDivisors
namespace GlobalTheory.GeoActCompare
theorem _root_.solution {O R : Type} [CommRing O] [CommRing R] (S : Subring R) (o : O →+* S) {n : ℕ} (M : ℕ)
    (hM : ∀ x : R, M • x = 0 → x = 0) (t a₀ : R) (m : O) (h1 : (1 : R) = M * (o m : R) + t * a₀)
    (N : AddSubgroup (Fin n → R)) (hN1 : ∀ w ∈ N, ∀ i, t * w i ∈ S)
    (hN2 : ∀ s : Fin n → S, (fun i => a₀ * (s i : R)) ∈ N)
    (hN3 : ∀ (b : O), ∀ w ∈ N, (fun i => (o b : R) * w i) ∈ N)
    (hN4 : ∀ (y : Matrix (Fin n) (Fin n) S), ∀ w ∈ N, (y.map S.subtype) *ᵥ w ∈ N)
    {La : Type} [AddCommGroup La] [Module O La] (φ : La →+ (Fin n → R))
    (hφ : ∀ (b : O) (a : La), φ (b • a) = fun i => (o b : R) * φ a i) (hinj : Function.Injective φ)
    (hmem : ∀ a, φ a ∈ N) (happ : ∀ z ∈ N, ∃ a, ∃ w ∈ N, z = φ a + M • w)
    (hrat : ∀ a, ∀ w ∈ N, φ a = M • w → ∃ a', a = M • a') :
    ∃ ρ : La →+ (Fin n → S), (∀ (b : O) (a : La), ρ (b • a) = o b • ρ a) ∧
      (∀ s : Fin n → S, ∃ (a : La) (s' : Fin n → S), s = ρ a + M • s') ∧
      (∀ I J : Ideal O, I * J = Ideal.span {(M : O)} → ∀ a : La, (∀ i, ρ a i ∈ I.map o) →
        a ∈ I • (⊤ : Submodule O La)) ∧
      ∀ (y : Matrix (Fin n) (Fin n) S) (a a' : La),
        (∃ w ∈ N, (y.map S.subtype) *ᵥ φ a - φ a' = M • w) ↔ ∃ s : Fin n → S, y *ᵥ ρ a - ρ a' = M • s := by
  let ρ : La →+ (Fin n → S) :=
    { toFun := fun a i => ⟨t * φ a i, hN1 _ (hmem a) i⟩
      map_zero' := by funext i; apply Subtype.ext; simp
      map_add' := fun a b => by funext i; apply Subtype.ext; simp [mul_add] }
  have hρ : ∀ a i, (ρ a i : R) = t * φ a i := fun _ _ => rfl
  have key : ∀ z ∈ N, ∀ u : Fin n → S, (∀ i, t * z i = M * (u i : R)) → ∃ w ∈ N, z = M • w := by
    intro z hz u hu
    refine ⟨_, add_mem (hN3 m z hz) (hN2 u), ?_⟩
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul]
    linear_combination (z i) * h1 + a₀ * hu i
  have hlin : ∀ (b : O) (a : La), ρ (b • a) = o b • ρ a := by
    intro b a
    funext i
    apply Subtype.ext
    rw [hρ, hφ, Pi.smul_apply, smul_eq_mul, Subring.coe_mul, hρ]
    ring
  refine ⟨ρ, hlin, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨a, w, hw, h⟩ := happ _ (hN2 s)
    refine ⟨a, fun i => ⟨t * w i, hN1 w hw i⟩ + o m * s i, ?_⟩
    funext i
    apply Subtype.ext
    have := congrFun h i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at this
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    simp only [Subring.coe_add, Subring.coe_mul, hρ,
      Subring.coe_natCast]
    linear_combination (s i : R) * h1 + t * this
  · intro I J hIJ a ha
    have hc : ∀ c ∈ J, ∃ a', c • a = M • a' := by
      intro c hc
      have h2 : ∀ i, ∃ u : S, ρ (c • a) i = M * u := by
        intro i
        have : ρ (c • a) i ∈ (I * J).map o := by
          rw [hlin, Ideal.map_mul, Pi.smul_apply, smul_eq_mul, mul_comm (o c)]
          exact Ideal.mul_mem_mul (ha i) (Ideal.mem_map_of_mem _ hc)
        rw [hIJ, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at this
        exact this
      choose u hu using h2
      obtain ⟨w, hw, h⟩ := key _ (hmem (c • a)) u (fun i => by
        rw [← hρ, hu i, Subring.coe_mul, Subring.coe_natCast])
      exact hrat _ w hw h
    have h3 : ∀ x ∈ I * J, ∃ a' ∈ I • (⊤ : Submodule O La), x • a = M • a' := by
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro b hb c hc'
        obtain ⟨a', h⟩ := hc c hc'
        exact ⟨b • a', Submodule.smul_mem_smul hb trivial, by rw [mul_smul, h, smul_comm]⟩
      · rintro x y ⟨a1, h1, e1⟩ ⟨a2, h2, e2⟩
        exact ⟨a1 + a2, add_mem h1 h2, by rw [add_smul, e1, e2, smul_add]⟩
    obtain ⟨a', ha', e⟩ := h3 M (by rw [hIJ]; exact Ideal.mem_span_singleton_self _)
    rw [Nat.cast_smul_eq_nsmul] at e
    have : a = a' := by
      apply hinj
      funext i
      rw [← sub_eq_zero]
      apply hM
      have := congrFun (congrArg φ e) i
      rw [map_nsmul, map_nsmul] at this
      rw [smul_sub]
      exact sub_eq_zero.2 this
    rw [this]
    exact ha'
  · intro y a a'
    have hz : (y.map S.subtype) *ᵥ φ a - φ a' ∈ N := sub_mem (hN4 y _ (hmem a)) (hmem a')
    have he : ∀ i, ((y *ᵥ ρ a - ρ a') i : R) = t * ((y.map S.subtype) *ᵥ φ a - φ a') i := by
      intro i
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, mul_sub, Finset.mul_sum]
      push_cast
      simp only [hρ, Subring.coe_subtype]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨fun i => ⟨t * w i, hN1 w hw i⟩, ?_⟩
      funext i
      apply Subtype.ext
      rw [he, h]
      simp only [Pi.smul_apply, nsmul_eq_mul, Subring.coe_mul, Subring.coe_natCast]
      ring
    · rintro ⟨s, h⟩
      refine key _ hz s fun i => ?_
      rw [← he, h]
      simp only [Pi.smul_apply, nsmul_eq_mul, Subring.coe_mul, Subring.coe_natCast]
end GlobalTheory.GeoActCompare
