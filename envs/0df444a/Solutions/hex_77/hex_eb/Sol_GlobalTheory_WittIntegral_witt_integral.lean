-- Prove2me | solution 1 for GlobalTheory.WittIntegral.witt_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:07:17.863673+00:00
-- url     : https://prove2.me/submissions/91d71036-73f7-4603-b75d-dc1079f766c2

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_89.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlaces
import Theorems.hex_40.hex_31.Thm_GlobalTheory_WittIntegral_exists_isUnit_sub
import Theorems.hex_3d.hex_67.Thm_GlobalTheory_WittIntegral_exists_unitary
import Theorems.hex_52.hex_10.Thm_GlobalTheory_WittIntegral_exists_three
import Theorems.hex_de.hex_3b.Thm_GlobalTheory_WittIntegral_ae_mem
import Theorems.hex_01.hex_60.Thm_GlobalTheory_WittIntegral_ae_incl
import Theorems.hex_f2.hex_7e.Thm_GlobalTheory_WittIntegral_ae_algebraMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_40.hex_f1.Thm_GlobalTheory_GaugeEx_IntBasis_main
import Theorems.hex_9c.hex_0c.Thm_GlobalTheory_SelfDualLatticeCompare_hR_self
import Theorems.hex_41.hex_aa.Thm_GlobalTheory_SelfDualLatticeCompare_sigR_sigR
import Theorems.hex_39.hex_67.Thm_GlobalTheory_SelfDualLatticeCompare_trace_tensor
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.WittIntegral
namespace GlobalTheory.WittIntegral
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (x : Fin 1 → Fin M → E) (β : F), IsHermND σ J → β ≠ 0 → hE σ J (x 0) (x 0) = algebraMap F E β → ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ y ∈ latV (M := M) (n := 1) b v, qR (Fv F v) σ J (y 0) = algebraMap F (Fv F v) β → ∃ g : HA (Fv F v) σ J, g • ratTup (F := F) (Fv F v) x = y ∧ ∀ i j, ((HA.mat (Fv F v) σ J g : GL (Fin M) (Fv F v ⊗[F] E)) : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) i j ∈ intV b v ∧ ((HA.mat (Fv F v) σ J g⁻¹ : GL (Fin M) (Fv F v ⊗[F] E)) : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) i j ∈ intV b v := by
  intro F E _ _ _ _ _ σ h d b M J x β hJ hβ hx
  obtain ⟨u, hui, hu⟩ := exists_three h
  filter_upwards [(GlobalTheory.GaugeEx.IntBasis.main F E σ d b).2.1, ae_algebraMap b, ae_mem (2⁻¹ : F), ae_mem β, ae_mem β⁻¹,
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ae_incl b (J i j),
    Filter.eventually_all.2 fun i => ae_incl b (x 0 i),
    Filter.eventually_all.2 fun i => ae_incl b (u i),
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ae_incl b (u i - u j)⁻¹]
    with v ⟨h1, hmul, hsig⟩ halg h2 hb hb' hJO hxO huO hdO y hy hq
  let O : Subring (Fv F v ⊗[F] E) :=
    { carrier := intV b v
      one_mem' := h1
      mul_mem' := fun {p q} hp hq => hmul p hp q hq
      zero_mem' := fun k => by simp
      add_mem' := fun {p q} hp hq k => by
        rw [map_add, Finsupp.add_apply]; exact add_mem (hp k) (hq k)
      neg_mem' := fun {p} hp k => by
        rw [map_neg, Finsupp.neg_apply]; exact neg_mem (hp k) }
  have hss := GlobalTheory.SelfDualLatticeCompare.sigR_sigR (Fv F v) h
  have hsi : ∀ e, sigR (Fv F v) σ (inclR (Fv F v) e) = inclR (Fv F v) (σ e) := fun e => rfl
  let s : O →+* O := (sigR (Fv F v) σ).restrict O O hsig
  let φ : v.adicCompletionIntegers F →+* O :=
    ((algebraMap (Fv F v) (Fv F v ⊗[F] E)).comp (v.adicCompletionIntegers F).subtype).codRestrict O
      fun a => (halg a).2 a.2
  have hinj : Function.Injective (algebraMap (Fv F v) (Fv F v ⊗[F] E)) :=
    Algebra.TensorProduct.includeLeft_injective (S := F) (algebraMap F E).injective
  have hunit : ∀ a : F, a ≠ 0 → ∀ (p : algebraMap F (Fv F v) a ∈ v.adicCompletionIntegers F),
      algebraMap F (Fv F v) a⁻¹ ∈ v.adicCompletionIntegers F →
      IsUnit (⟨_, p⟩ : v.adicCompletionIntegers F) := by
    intro a ha p q
    refine IsUnit.of_mul_eq_one ⟨_, q⟩ (Subtype.ext ?_)
    change algebraMap F (Fv F v) a * algebraMap F (Fv F v) a⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  have h2u : IsUnit (2 : v.adicCompletionIntegers F) := by
    refine IsUnit.of_mul_eq_one ⟨_, h2⟩ (Subtype.ext ?_)
    change (2 : Fv F v) * algebraMap F (Fv F v) 2⁻¹ = 1
    rw [← map_ofNat (algebraMap F (Fv F v)) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hloc : ∀ a : Fin 3 → O, (∀ i, s (a i) = a i) → ∑ i, a i = 2 → ∃ i, IsUnit (a i) := by
    intro a ha hsum
    have hex : ∀ i, ∃ α : v.adicCompletionIntegers F, φ α = a i := by
      intro i
      have e1 : sigR (Fv F v) σ (a i) = a i := congrArg Subtype.val (ha i)
      have e2 := GlobalTheory.SelfDualLatticeCompare.trace_tensor (Fv F v) h (a i : Fv F v ⊗[F] E)
      have e3 : algebraMap (Fv F v) (Fv F v ⊗[F] E)
          (2⁻¹ * Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (a i)) = a i := by
        have e4 : (2 : Fv F v) ≠ 0 := (h2u.map (v.adicCompletionIntegers F).subtype).ne_zero
        rw [map_mul, e2, e1, ← two_mul, ← mul_assoc,
          ← map_ofNat (algebraMap (Fv F v) (Fv F v ⊗[F] E)) 2, ← map_mul, inv_mul_cancel₀ e4, map_one,
          one_mul]
      exact ⟨⟨_, (halg _).1 (by rw [e3]; exact (a i).2)⟩, Subtype.ext e3⟩
    choose α hα using hex
    have hφ : Function.Injective φ := fun p q hpq =>
      Subtype.ext (hinj (congrArg Subtype.val hpq))
    have hs2 : ∑ i, α i = 2 := hφ (by rw [map_sum, map_ofNat, ← hsum]; simp only [hα])
    obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum (hs2 ▸ h2u)
    exact ⟨i, hα i ▸ hi.map φ⟩
  have hJO' : ∀ i j, JR (Fv F v) J i j ∈ O := hJO
  have hxO' : ∀ i, ratTup (F := F) (Fv F v) x 0 i ∈ O := hxO
  have hyO : ∀ i, y 0 i ∈ O := hy 0
  have htO : Formalism.UG.hform (sigR (Fv F v) σ) (JR (Fv F v) J) (y 0) (ratTup (F := F) (Fv F v) x 0) ∈ O :=
    O.sum_mem fun i _ => O.sum_mem fun j _ => O.mul_mem (O.mul_mem (hsig _ (hyO i)) (hJO' i j)) (hxO' j)
  obtain ⟨i, hi⟩ := exists_isUnit_sub s (fun z => Subtype.ext (hss z)) (φ ⟨_, hb⟩) ⟨_, htO⟩
    ((hunit β hβ hb hb').map φ) (fun i => s ⟨_, huO i⟩) (fun i j hij => by
      rw [← map_sub]
      refine IsUnit.map s (IsUnit.of_mul_eq_one ⟨_, hdO i j⟩ (Subtype.ext ?_))
      change (inclR (F := F) (Fv F v) (u i) - inclR (F := F) (Fv F v) (u j)) *
        inclR (F := F) (Fv F v) (u i - u j)⁻¹ = 1
      rw [← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.2 (hui.ne hij)), map_one]) hloc
  obtain ⟨c, hc⟩ := hi.exists_right_inv
  have hxx : Formalism.UG.hform (sigR (Fv F v) σ) (JR (Fv F v) J) (ratTup (F := F) (Fv F v) x 0)
      (ratTup (F := F) (Fv F v) x 0) = algebraMap (Fv F v) _ (algebraMap F (Fv F v) β) := by
    have e := congrArg (inclR (F := F) (Fv F v)) hx
    simp only [hE, Formalism.UG.hform, map_sum, map_mul] at e
    refine Eq.trans e ?_
    rw [← IsScalarTower.algebraMap_apply]
    exact (Algebra.TensorProduct.includeRight : E →ₐ[F] Fv F v ⊗[F] E).commutes β
  have hyy : Formalism.UG.hform (sigR (Fv F v) σ) (JR (Fv F v) J) (y 0) (y 0) =
      algebraMap (Fv F v) _ (algebraMap F (Fv F v) β) := by
    rw [← hq]
    exact GlobalTheory.SelfDualLatticeCompare.hR_self (Fv F v) h hJ (y 0)
  obtain ⟨g, hg, hgx, hgO, hgO'⟩ := exists_unitary (sigR (Fv F v) σ) hss O hsig (JR (Fv F v) J)
    (fun i j => congrArg (inclR (F := F) (Fv F v)) (hJ.1 i j)) hJO' _ _ hxO' hyO
    (algebraMap (Fv F v) _ (algebraMap F (Fv F v) β)) hxx hyy (inclR (Fv F v) (u i)) (huO i)
    (by rw [hsi, ← map_mul, hu, map_one]) c c.2 (congrArg Subtype.val hc)
  refine ⟨(⟨g, hg⟩ : HR (Fv F v) σ J), ?_, fun i j => ⟨hgO i j, hgO' i j⟩⟩
  funext a
  rw [Subsingleton.elim a 0]
  exact hgx
end GlobalTheory.WittIntegral
